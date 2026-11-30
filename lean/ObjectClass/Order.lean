import ObjectClass.Deferred

open Lean Elab Command

namespace ObjectClass

/-!
メンバーを書いた順によらずに読む仕組み。
メンバーを書いた順に試しに読み、読めなかったものは状態を元に戻して保留にする。
ほかのメンバーが読めるたびに、保留のものを書いた順に読み直す。進まなくなったら、保留のものを
書いた順にそのまま読み、エラーを報告する。書いた順で読めるクラスは、一度も保留にならない。
-/

register_option objectclass.reorder : Bool := {
  defValue := true
  descr := "クラスのメンバーを書いた順によらずに読む（読めなかったメンバーを保留にして読み直す）"
}

initialize registerTraceClass `objectclass.reorder

register_option objectclass.fieldless : Bool := {
  defValue := true
  descr := "本体に field も prop もない class（trait でないもの）は値をもたないものとし、メソッドと実装に self を取らせない"
}

def fieldlessEnabled [Monad m] [MonadOptions m] : m Bool :=
  return objectclass.fieldless.get (← getOptions)

/-- `trace.objectclass.reorder` なら、保留にしたメンバーと、外の instance の検査を、info として知らせる（検査用）。 -/
def reorderTracing [Monad m] [MonadOptions m] : m Bool :=
  return (← getOptions).getBool `trace.objectclass.reorder

def reorderEnabled [Monad m] [MonadOptions m] : m Bool :=
  return objectclass.reorder.get (← getOptions)

section
variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT CommandElabM m] [MonadStateOf σ m]
  [MonadExceptOf Exception m]

/-- x を実行し、その結果を返す。展開の状態 σ とコマンドの状態（環境、メッセージ、info tree など）は、
    成否によらず x の前に戻す。証明も遅らせずに読む。 -/
def withRestoring {α : Type} (x : m α) : m α := do
  let savedState ← getThe σ
  let saved ← monadLift (get : CommandElabM Command.State)
  monadLift (modify fun state => { state with
    messages := {}
    scopes := match state.scopes with
      | scope :: rest => { scope with opts := Elab.async.set scope.opts false } :: rest
      | [] => [] } : CommandElabM Unit)
  let restore : m Unit := do
    set savedState
    monadLift (set saved : CommandElabM Unit)
  let result ← try x catch exception => do restore; throw exception
  restore
  return result

/-- x を試す。証明も遅らせずに読む（遅れて届くエラーを見落とさないため）。
    エラーも例外もなければ、結果を残して true を返す。
    あれば、展開の状態 σ とコマンドの状態（環境、メッセージ、info tree など）をすべて x の前に戻し、false を返す。 -/
def attemptRestoring (x : m Unit) : m Bool := do
  let savedState ← getThe σ
  let saved ← monadLift (get : CommandElabM Command.State)
  monadLift (modify fun state => { state with
    messages := {}
    scopes := match state.scopes with
      | scope :: rest => { scope with opts := Elab.async.set scope.opts false } :: rest
      | [] => [] } : CommandElabM Unit)
  let ok ← try
      x
      pure !(← monadLift (get : CommandElabM Command.State)).messages.hasErrors
    catch exception =>
      if exception.isInterrupt then throw exception
      pure false
  if ok then
    monadLift (modify fun state => { state with
      messages := state.messages.toList.foldl (·.add ·) saved.messages
      scopes := saved.scopes } : CommandElabM Unit)
  else
    set savedState
    monadLift (set saved : CommandElabM Unit)
  return ok

/-- items を書いた順に読む。読めなかったものは保留にし、ほかのものが読めるたびに、保留のものを書いた順に読み直す。
    進まなくなったら、保留のものを stuck に渡し、書いた順にそのまま読む（そのエラーを報告する）。最後に finish を実行する。
    run の第一引数は、試しに読むときは、まだ読んでいないほかのものの名前（names で与える）、そのまま読むときは none。
    ref は、保留を知らせる位置である。 -/
def elaborateReordering {α : Type} (items : Array α) (run : Option NameSet → α → m Unit)
    (names : α → Array Name := fun _ => #[]) (ref : α → Syntax := fun _ => .missing)
    (finish : m Unit := pure ()) (stuck : Array α → m Unit := fun _ => pure ()) : m Unit := do
  unless ← monadLift (reorderEnabled : CommandElabM Bool) do
    for item in items do run none item
    finish
    return
  let trace ← monadLift (reorderTracing : CommandElabM Bool)
  -- まだ読んでいないものの番号。
  let mut unread : Array Nat := Array.range items.size
  let mut pending : Array Nat := #[]
  let others (unread : Array Nat) (index : Nat) : NameSet :=
    unread.foldl (fun set other =>
      if other == index then set
      else ((items[other]?.map names).getD #[]).foldl NameSet.insert set) {}
  for (item, index) in items.zipIdx do
    if ← attemptRestoring (σ := σ) (run (some (others unread index)) item) then
      unread := unread.erase index
      -- 保留のものを、読めなくなるまで書いた順に読み直す。
      let mut progressed := true
      while progressed do
        progressed := false
        for waiting in pending do
          let some waitingItem := items[waiting]? | continue
          if ← attemptRestoring (σ := σ) (run (some (others unread waiting)) waitingItem) then
            pending := pending.erase waiting
            unread := unread.erase waiting
            progressed := true
            break
    else
      if trace then
        monadLift (logInfoAt (ref item) "objectclass.reorder: 保留にする" : CommandElabM Unit)
      pending := pending.push index
  -- 進まなくなった。保留のものを知らせてから、書いた順にそのまま読む。
  stuck (pending.filterMap (items[·]?))
  for index in pending do
    if let some item := items[index]? then run none item
  finish

end

end ObjectClass
