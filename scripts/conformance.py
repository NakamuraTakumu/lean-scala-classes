#!/usr/bin/env python3
"""ObjectClass の適合表。

references/syntax.md の「メンバーの位置と参照の規則」を、メンバーの種類 × 参照する場所 × 文脈の
すべての組合せで確かめる。組合せごとに小さな Lean ファイルを作って読ませ、結果を規則から計算した期待と比べる。

期待は規則から計算する（関数 expected）。メンバーは書いた順によらずに読むので、通らないのは次の場合だけである。
- 規則 4：フィールドの型が、構造体の後で決まるメンバーを使うか、読む順で法則を省いた実装の後にある。
- フィールドのないクラス：値をもたないので、単独の self と、内部クラスでの単独の C.self はエラーになる。

文脈 fieldless は、外側のクラスを、フィールドのないクラス（本体に field も prop もない class）にする。
フィールド k の代わりに引数 n を使い、クラスの外ではメンバーを C.x (n := 0) と名前で呼ぶ。
フィールドの種類（field）、フィールドの値を作る static def（static-class）、外側にフィールドを足す場所
（field-type）は、フィールドのないクラスにはないので、この文脈では作らない。
文脈 before-position-fieldless は、文脈 before-position の B をフィールドのないクラスにしたものである。
この二つは class だけの文脈なので、--trait では確かめない。

使い方（ObjectClass をビルドしたプロジェクトのフォルダで）:
    lake env python3 <このフォルダ>/scripts/conformance.py <出力フォルダ> [--forced] [-j 並列数]

--forced は、証明責務を引数にする展開（objectclass.forceThreaded）で同じ表を確かめる。
食い違いがあれば、その組合せとエラーの先頭を表示し、終了コード 1 で終わる。
"""
import argparse, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

PRE = '''import ObjectClass
class Mag (X : Type) where
  mul : X → X → X
  assoc : ∀ a b c : X, mul (mul a b) c = mul a (mul b c)
structure Fun (A B : Type) where
  app : A → B
  law : ∀ a : A, app a = app a
class Marked (n : Nat) where
  marked : n = n
class Tag (X : Type) where
  tag : X
  tag_eq : tag = tag
class Law (X : Type) : Prop where
  holds : ∀ x : X, x = x
structure Fun.Extra {A B : Type} (F : Fun A B) where
  pt : A
  ok : F.app pt = F.app pt
class Fun.Good {A B : Type} (F : Fun A B) where
  pt : A
  ok : F.app pt = F.app pt
namespace N1
structure Amb (X : Type) where
  val : X
  h : val = val
end N1
namespace N2
structure Amb (f : Nat → Nat) where
  val : Nat
  h : f val = f val
end N2
open N1 N2
'''
# target: name -> dict(header, lines, nat(prefix kind), kinds)
# prefix kinds: 'bare' (types), 'self' (own body), 'outer' (inner class, C.self.), 'out' (outside, c.)
def pref(kind, isparam=False, static=False):
    if static: return {'bare':'', 'self':'', 'outer':'', 'out':'C.'}[kind]
    if isparam: return {'bare':'', 'self':'', 'outer':'C.self.', 'out':None}[kind]
    return {'bare':'', 'self':'self.', 'outer':'C.self.', 'out':'c.'}[kind]
T = {
 'param':   dict(header=None, lines=[], nat=lambda k: (pref(k,isparam=True)+'n') if pref(k,isparam=True) is not None else None),
 'field':   dict(header=None, lines=[], nat=lambda k: pref(k)+'k'),
 'method':  dict(header=None, lines=['def m : Nat := self.k + 1'], nat=lambda k: pref(k)+'m'),
 'deferred':dict(header=None, lines=['def d : { x : Nat // x = x } := ⟨self.k, deferred⟩'], nat=lambda k: pref(k)+'d.val'),
 'whole':   dict(header=None, lines=['def w : Nat := (id self).k'], nat=lambda k: pref(k)+'w'),
 'static':  dict(header=None, lines=['static def z : Nat := 3'], nat=lambda k: pref(k,static=True)+'z'),
 'static-class': dict(header=None, lines=['static def make (n : Nat) (k : Nat) : C n := { k := k }'], nat=lambda k: '(C.make 0 5).k'),
 'toMag':   dict(header='Mag Nat', lines=['override def mul (a b : Nat) : Nat := a','override lemma assoc (a b c : Nat) : mul (mul a b) c = mul a (mul b c) := rfl'], nat=lambda k: pref(k)+'toMag.mul 1 2'),
 'toMag-omitted': dict(header='Mag Nat', lines=['override def mul (a b : Nat) : Nat := a'], nat=lambda k: pref(k)+'toMag.mul 1 2'),
 'inst':    dict(header='Mag Nat', lines=['override def mul (a b : Nat) : Nat := a','override lemma assoc (a b c : Nat) : mul (mul a b) c = mul a (mul b c) := rfl'], nat=lambda k: 'Mag.mul (1 : Nat) 2' if k!='out' else None),
 'inst-omitted': dict(header='Mag Nat', lines=['override def mul (a b : Nat) : Nat := a'], nat=lambda k: 'Mag.mul (1 : Nat) 2' if k!='out' else None),
 'toFun':   dict(header='Fun Nat Nat', lines=['override def app (a : Nat) : Nat := a','override lemma law (a : Nat) : app a = app a := rfl'], nat=lambda k: pref(k)+'toFun.app 1'),
 'toFun-omitted': dict(header='Fun Nat Nat', lines=['override def app (a : Nat) : Nat := a'], nat=lambda k: pref(k)+'toFun.app 1'),
 'dot-param': dict(params='(F : Fun Nat Nat)', header='F.Good', lines=['override def pt : Nat := self.k','override lemma ok : F.app pt = F.app pt := rfl'], nat=lambda k: pref(k)+'toGood.pt'),
 'dot-param-omitted': dict(params='(F : Fun Nat Nat)', header='F.Good', lines=['override def pt : Nat := self.k'], nat=lambda k: pref(k)+'toGood.pt'),
 'dot-param-inst': dict(params='(F : Fun Nat Nat)', header='F.Good', lines=['override def pt : Nat := self.k','override lemma ok : F.app pt = F.app pt := rfl'], nat=lambda k: ('Fun.Good.pt '+pref(k,isparam=True)+'F') if k!='out' else None),
 'dot-param-inst-omitted': dict(params='(F : Fun Nat Nat)', header='F.Good', lines=['override def pt : Nat := self.k'], nat=lambda k: ('Fun.Good.pt '+pref(k,isparam=True)+'F') if k!='out' else None),
 'dot-member': dict(header='Fun Nat Nat, toFun.Extra', lines=['override def app (a : Nat) : Nat := a','override lemma law (a : Nat) : app a = app a := rfl','override def pt : Nat := self.k','override lemma ok : toFun.app pt = toFun.app pt := rfl'], nat=lambda k: pref(k)+'toExtra.pt'),
 'dot-member-omitted': dict(header='Fun Nat Nat, toFun.Extra', lines=['override def app (a : Nat) : Nat := a','override def pt : Nat := self.k'], nat=lambda k: pref(k)+'toExtra.pt'),
 'ambiguous': dict(header='Amb Nat', lines=['override def val : Nat := self.k','override lemma h : val = val := rfl'], nat=lambda k: pref(k)+'toAmb.val'),
 'ambiguous-omitted': dict(header='Amb Nat', lines=['override def val : Nat := self.k'], nat=lambda k: pref(k)+'toAmb.val'),
 'instdef': dict(header=None, lines=['instance def mag : Mag Nat := { mul := fun a _ => a, assoc := fun _ _ _ => rfl }'], nat=lambda k: 'Mag.mul (1 : Nat) 2' if k!='out' else None),
 'instdef-late': dict(header=None, lines=['instance def mag : Mag Nat := { mul := fun a _ => a, assoc := deferred }'], nat=lambda k: 'Mag.mul (1 : Nat) 2' if k!='out' else None),
 'inner':   dict(header=None, lines=['class In:','  field j : Nat','  prop hj : j = C.self.k'], prop=lambda k: f'∀ i : {pref(k)}In, i.j = i.j', proof='fun _ => rfl'),
 'inner-value': dict(header=None, lines=['class In:','  field j : Nat','  def whole : Nat := (id C.self).k'], prop=lambda k: f'∀ i : {pref(k)}In, i.j = i.j', proof='fun _ => rfl'),
}
def prop(t, k):
    d = T[t]
    if 'prop' in d: return d['prop'](k)
    n = d['nat'](k)
    return None if n is None else f'({n}) = ({n})'
def proof(t): return T[t].get('proof', 'rfl')
SITES = ['binder-type','inner-param','inner2-field-type','inner2-method-body','field-type','method-type','method-body','lemma-deferred','inner-field-type','inner-field-type-explicit','inner-method-body','inner-header','own-header','outside','outside-instance']
def fieldless_line(line):
    """フィールドのないクラスでは、フィールド k の代わりに引数 n を使う。"""
    line = re.sub(r'\bC\.self\.k\b', 'C.self.n', line)
    return re.sub(r'(?<![\w.)])self\.k\b', 'n', line)
def build(t, s, ctx='plain'):
    d = T[t]
    headers = [d['header']] if d['header'] else []
    body = ['field k : Nat'] + d['lines']
    fieldless = ctx == 'fieldless'
    if fieldless:
        if t in ('field', 'static-class') or s in ('field-type', 'outside-instance'): return None
        body = [fieldless_line(l) for l in d['lines']]
    if ctx == 'after-omitted':
        headers = ['Tag Nat'] + headers
        body = ['field k : Nat', 'override def tag : Nat := 0'] + d['lines']
    if ctx == 'after-empty':
        headers = ['Law Nat'] + headers
    after = ''
    params = d.get('params','')
    if s == 'binder-type':
        p = prop(t,'bare'); body += [f'def s (h : {p}) : Nat := 0']
    elif s == 'inner-param':
        p = prop(t,'bare'); body += [f'class J (h : {p}):', '  field q : Nat']
    elif s == 'inner2-field-type':
        p = prop(t,'outer'); body += ['class J:', '  field q : Nat', '  class K:', f'    prop s : {p}']
    elif s == 'inner2-method-body':
        p = prop(t,'outer'); body += ['class J:', '  field q : Nat', '  class K:', f'    def s : Prop := {p}']
    elif s == 'field-type':
        p = prop(t,'bare'); body += [f'prop s : {p}']
    elif s == 'method-type':
        p = prop(t,'bare'); body += [f'lemma s : {p} := {proof(t)}']
    elif s == 'method-body':
        p = prop(t,'self'); body += [f'def s : Prop := {p}']
    elif s == 'lemma-deferred':
        p = prop(t,'bare'); body += [f'lemma s : {p} := deferred']
    elif s == 'inner-field-type':
        p = prop(t,'bare'); body += ['class J:', f'  prop s : {p}']
    elif s == 'inner-field-type-explicit':
        p = prop(t,'outer'); body += ['class J:', f'  prop s : {p}']
    elif s == 'inner-method-body':
        p = prop(t,'outer'); body += ['class J:', f'  def s : Prop := {p}']
    elif s == 'inner-header':
        if 'nat' not in d: return None
        n = d['nat']('outer'); p = n
        if n is None: return None
        body += [f'class J implements Marked ({n}):', f'  override lemma marked : ({n}) = ({n}) := rfl']
    elif s == 'own-header':
        if 'nat' not in d: return None
        n = d['nat']('bare'); p = n
        if n is None: return None
        headers.append(f'Marked ({n})')
        body += [f'override lemma marked : ({n}) = ({n}) := rfl']
    elif s == 'outside' and fieldless:
        # 値がないので、メンバーは名前で、クラスの引数を名前付きで渡して呼ぶ。
        p = prop(t,'out')
        if p is None: return None
        named = '(C.\\1 (n := 0)' + (' (F := F)' if params else '') + ')'
        p = re.sub(r'\bc\.(\w+)', named, p)
        after = f'example {params} : {p} := {proof(t)}\n'
    elif s == 'outside':
        p = prop(t,'out')
        if p is None: return None
        after = f'example {params} (c : C 0{" F" if params else ""}) : {p} := {proof(t)}\n' if t != 'static' else f'example : {p} := {proof(t)}\n'
    elif s == 'outside-instance':
        # trait らしい使い方：クラスの外で instance を置き、メンバーを名前で呼ぶ。
        p = prop(t,'out')
        if p is None or KEYWORD != 'trait' or t in ('static', 'static-class'): return None
        named = '(C.\\1 (n := 0)' + (' (F := F)' if params else '') + ')'
        p = re.sub(r'\bc\.(\w+)', named, p)
        after = f'example {params} [C 0{" F" if params else ""}] : {p} := {proof(t)}\n'
    if p is None: return None
    head = ('class' if fieldless else KEYWORD) + ' C (n : Nat) ' + params + (' implements ' + ', '.join(headers) if headers else '') + ':'
    return PRE + head + '\n' + ''.join('  ' + l + '\n' for l in body) + after

# 構造体の後で決まるメンバー（規則 3）。
LATE = {'deferred', 'whole', 'static-class', 'toMag-omitted', 'inst-omitted', 'toFun-omitted',
        'dot-param-omitted', 'dot-param-inst-omitted', 'dot-member-omitted', 'ambiguous-omitted',
        'inner-value', 'instdef-late'}
CONTEXTS = ['plain', 'after-omitted', 'after-empty']
KEYWORD = 'class'

# 文脈 before-position：本体の途中でできる実装を、それより前に書いたメンバーが instance として使う（規則 2）。
# メンバーは、構造体より前に決まるもの、単独の self を使うもの、証明を後回しにしたもの、内部クラスの四通り。
# 前の一つは実装の後に読み、後の三つは書いた位置で読めなければ本体のすべての instance を使って読み直すので、どれも通る。
BEFORE = {
    'plain': 'def early (x : X) : X := Mag.mul x x',
    'whole': 'def early (x : X) : X × B X := (Mag.mul x x, self)',
    'deferred': 'def early (x : X) : { y : X // y = y } := ⟨Mag.mul x x, deferred⟩',
    'inner': 'class Inner:\n    field whole : B X\n    def early (x : X) : X := Mag.mul x x',
}
# 文脈 before-position-fieldless：同じことを、フィールドのないクラスで確かめる（単独の self は使えないので除く）。
BEFORE_FIELDLESS = {
    'plain': 'def early (x : X) : X := Mag.mul x x',
    'deferred': 'def early (x : X) : { y : X // y = y } := ⟨Mag.mul x x, deferred⟩',
    'inner': 'class Inner:\n    field v : X\n    def early (x : X) : X := Mag.mul x x',
}
def build_before_fieldless(kind):
    return ('import ObjectClass\nclass Mag (X : Type) where\n  mul : X → X → X\n  unit : X\n'
            'class B (X : Type) [Inhabited X] implements Mag X:\n  override def mul (x y : X) : X := x\n'
            f'  {BEFORE_FIELDLESS[kind]}\n  override def unit : X := default\n')

def build_before(kind):
    return ('import ObjectClass\nclass Mag (X : Type) where\n  mul : X → X → X\n  unit : X\n'
            f'{KEYWORD} B (X : Type) implements Mag X:\n  override field mul : X → X → X\n'
            f'  {BEFORE[kind]}\n  override field unit : X\n')

def expected(ctx, t, s):
    """規則から計算した期待。pass（通る）か error（規則 4）。
    文脈 after-empty（フィールドを一つも override しない型を implements の先頭に並べる）でも、後に並べた型の実装は
    その型を待たずに本体の途中でできるので、ほかの文脈と同じになる。"""
    if ctx in ('before-position', 'before-position-fieldless'): return 'pass'
    # フィールドのないクラスは値をもたないので、単独の self（whole）と C.self（inner-value）はエラーになる。
    if ctx == 'fieldless': return 'no-value' if t in ('whole', 'inner-value') else 'pass'
    # 規則 4：フィールドの型は、構造体より前に決まるメンバーだけを使える。
    return 'error' if s == 'field-type' and (ctx == 'after-omitted' or t in LATE) else 'pass'

# 期待ごとのエラーメッセージ。no-instance（instance がない、Lean のエラー）は期待にはないが、食い違いの表示に使う。
MESSAGES = {
    'error': ['は、法則を省いた実装', 'の型は、メンバー', 'は、フィールドの型では使えない', 'static def を使えない',
              'の後には置けない'],
    'no-value': ['フィールドのないクラスは値をもたない'],
    'no-instance': ['failed to synthesize instance'],
}
ERROR = re.compile(r': error[:(]')

def run(cell, path, extra):
    try:
        r = subprocess.run(['lean', *extra, path], capture_output=True, text=True, timeout=300)
        code, log = r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        code, log = 124, 'timeout'
    errors = [l for l in log.splitlines() if ERROR.search(l)]
    actual = 'other'
    if code == 0 and not errors: actual = 'pass'
    elif code == 1 and errors:
        for kind, messages in MESSAGES.items():
            # 実装がまだないときは、そのエラーに続けて Lean が別のエラーも出すので、最初のエラーで決める。
            lines = errors if kind == 'error' else errors[:1]
            if all(any(m in l for m in messages) for l in lines): actual = kind
    return cell, actual, (errors or [log.strip()[:300]])

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('out'); parser.add_argument('--forced', action='store_true')
    parser.add_argument('--trait', action='store_true')
    parser.add_argument('--contexts', default=','.join(CONTEXTS + ['fieldless', 'before-position', 'before-position-fieldless']),
                        help='確かめる文脈（コンマ区切り）。省略すると、すべて')
    parser.add_argument('-j', type=int, default=3)
    args = parser.parse_args()
    extra = ['-D', 'objectclass.forceThreaded=true'] if args.forced else []
    global KEYWORD
    if args.trait: KEYWORD = 'trait'
    cells = os.path.join(os.path.abspath(args.out), 'cells'); os.makedirs(cells, exist_ok=True)
    jobs = []
    selected = args.contexts.split(',')
    if args.trait: selected = [c for c in selected if c not in ('fieldless', 'before-position-fieldless')]
    for ctx in [c for c in CONTEXTS + ['fieldless'] if c in selected]:
        for t in T:
            for s in SITES:
                source = build(t, s, ctx)
                if source is None: continue
                path = os.path.join(cells, f'{ctx}__{t}__{s}.lean')
                open(path, 'w').write(source); jobs.append(((ctx, t, s), path))
    if 'before-position' in selected:
        for kind in BEFORE:
            path = os.path.join(cells, f'before-position__{kind}__member.lean')
            open(path, 'w').write(build_before(kind)); jobs.append((('before-position', kind, 'member'), path))
    if 'before-position-fieldless' in selected:
        for kind in BEFORE_FIELDLESS:
            path = os.path.join(cells, f'before-position-fieldless__{kind}__member.lean')
            open(path, 'w').write(build_before_fieldless(kind))
            jobs.append((('before-position-fieldless', kind, 'member'), path))
    with ThreadPoolExecutor(args.j) as pool:
        results = list(pool.map(lambda job: run(job[0], job[1], extra), jobs))
    count = {'pass': 0, 'error': 0, 'no-value': 0}; mismatches = []
    for (ctx, t, s), actual, errors in results:
        if actual == expected(ctx, t, s): count[actual] += 1
        else: mismatches.append((ctx, t, s, actual, errors))
    print(f'{len(results)} 通り：通る {count["pass"]}、規則 4 のエラー {count["error"]}、'
          f'値のないクラスの self のエラー {count["no-value"]}、食い違い {len(mismatches)}')
    for ctx, t, s, actual, errors in mismatches:
        print(f'食い違い {ctx} / {t} / {s}：期待 {expected(ctx, t, s)}、実際 {actual}')
        for l in errors[:2]: print('   ', l.split('.lean:')[-1][:300])
    sys.exit(1 if mismatches else 0)

if __name__ == '__main__':
    main()
