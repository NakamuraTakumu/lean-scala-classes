import ObjectClass.Deferred

open Lean Elab Command Parser.Command

namespace ObjectClass

/-! private なメンバーと内部クラスの記録と、参照の検査。 -/

/-- private なメンバーの定数と、それを宣言したクラスの名前。 -/
initialize privateMemberExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun members (constant, owner) => members.insert constant owner
    addImportedFn := fun modules =>
      modules.foldl (fun members entries =>
        entries.foldl (fun members (constant, owner) => members.insert constant owner) members) {}
  }

/-- private な内部クラスの名前（その宣言の名前の先頭部分）と、それを宣言したクラスの名前。 -/
initialize privateClassExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun classes (head, owner) => classes.insert head owner
    addImportedFn := fun modules =>
      modules.foldl (fun classes entries =>
        entries.foldl (fun classes (head, owner) => classes.insert head owner) classes) {}
  }

/-- 関数の型 type の引数の種類を、前から順に並べる。 -/
def binderInfos (type : Expr) : Array BinderInfo := Id.run do
  let mut infos := #[]
  let mut current := type
  repeat
    match current with
    | .forallE _ _ body info =>
      infos := infos.push info
      current := body
    | _ => break
  return infos

/-- 式 e の中で、明示的な位置に現れる定数を集める。
    推論された暗黙の引数とインスタンス引数は、書いた参照ではないので調べない。 -/
partial def explicitConstants (env : Environment) (e : Expr) :
    StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (visited, found) => (visited.insert e, found)
  match e with
  | .const name _ => modify fun (visited, found) => (visited, found.insert name)
  | .app .. =>
    let function := e.getAppFn
    explicitConstants env function
    let infos := match function with
      | .const name _ => match env.find? name with
        | some (info : ConstantInfo) => binderInfos info.type
        | none => #[]
      | _ => #[]
    let arguments := e.getAppArgs
    for i in [0:arguments.size] do
      if (infos[i]?.getD .default).isExplicit then
        explicitConstants env arguments[i]!
  | .lam _ type body _ | .forallE _ type body _ =>
    explicitConstants env type
    explicitConstants env body
  | .letE _ type value body _ =>
    explicitConstants env type
    explicitConstants env value
    explicitConstants env body
  | .mdata _ body | .proj _ _ body => explicitConstants env body
  | _ => pure ()

/-- クラス owner が生成した宣言 decl が、ほかのクラスの private なメンバーを使っていれば報告する。
    使ってよいのは、owner 自身と、owner を内部クラスとして含むクラスの private なメンバーである。
    decl から作られた補助の宣言（match など）も調べる。 -/
def checkPrivateUse (owner decl : Name) (ref : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let members := privateMemberExt.getState env
  let classes := privateClassExt.getState env
  let mut seen : NameSet := {}
  let mut reported : NameSet := {}
  let mut pending := #[decl]
  while h : pending.size > 0 do
    let current := pending[pending.size - 1]
    pending := pending.pop
    if seen.contains current then continue
    seen := seen.insert current
    let some info := env.find? current | continue
    -- 証明責務の命題は、使った宣言から引き継いだものなので、書いた参照としては調べない
    let obligations := obligationArity env info.type
    let rec peel : Nat → Expr → Expr
      | k + 1, .forallE _ _ body _ => peel k body
      | k + 1, .lam _ _ body _ => peel k body
      | _, e => e
    let terms := #[peel obligations info.type] ++
      (info.value? (allowOpaque := true)).toArray.map (peel obligations)
    let (_, (_, used)) := (terms.forM (explicitConstants env)).run ({}, {})
    for constant in used do
      if let some declaredIn := members.find? constant then
        unless declaredIn.isPrefixOf owner || reported.contains constant do
          reported := reported.insert constant
          logErrorAt ref
            m!"'{constant}' is private in class '{declaredIn}' and cannot be used in class '{owner}'"
      -- private な内部クラスから生成された宣言は、名前の先頭部分がその内部クラスの名前になる。
      let mut current := constant
      while !current.isAnonymous do
        if let some declaredIn := classes.find? current then
          unless declaredIn.isPrefixOf owner || reported.contains current do
            reported := reported.insert current
            logErrorAt ref
              m!"class '{current}' is private in class '{declaredIn}' and cannot be used in class '{owner}'"
          break
        current := current.getPrefix
      if decl.isPrefixOf constant && constant != decl then
        pending := pending.push constant

end ObjectClass
