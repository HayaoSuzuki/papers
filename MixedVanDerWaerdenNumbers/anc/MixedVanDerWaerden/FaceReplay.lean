module
public meta import Lean
public meta import MixedVanDerWaerden.FaceTrace

/-! Proof-term construction for the two side-eight certificates.

Each record lists a learned clause, a zero and a sequence of hints.
Positive hints refer to earlier records. Negative hints identify
hypotheses or applications of Rules.face and Rules.pair by their
row and position, as encoded by eight_traces.py. Hints supply no
proof of their own. The result is a nested sequence of local
lemmas, ending with a proof of False. -/

public meta section
namespace MixedVanDerWaerden.Eight
open Lean Elab Tactic

private structure Clause where
  lits : Array Int
  proof : Expr
  deriving Inhabited

private def rflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool)
  (mkConst ``Bool.true)

private def atom (p : Expr) (lit : Int) := mkApp p (mkNatLit (lit.natAbs - 1))

private def fact (p : Expr) (lit : Int) :=
  if lit < 0 then mkNot (atom p lit) else atom p lit

private def pairs : Array (Nat × Nat) := Id.run do
  let mut v := #[]
  for i in [:8] do
    for j in [i+1:8] do v := v.push (i,j)
  return v

private def original (p rules : Expr) (id : Nat) : Clause := Id.run do
  let row := (id - 1) / 29
  let which := (id - 1) % 29
  let (L, hit, f) := if row < 10000 then
    let a := row%10
    let b := row/10%10
    let c := row/100%10
    let d := row/1000
    let args := #[a,b,c,d].map mkNatLit
    (mkAppN (mkConst ``line) args,
      mkApp (mkAppN (mkApp2 (mkConst ``Rules.face) p rules) args) rflTrue,
      line a b c d)
  else
    let j := (row-10000)/32
    let u := (row-10000)/4%8
    let a := row%4
    let args := #[j,u,a].map mkNatLit
    (mkAppN (mkConst ``corner) args,
      mkApp (mkAppN (mkApp2 (mkConst ``Rules.pair) p rules) args) rflTrue,
      corner j u a)
  if which == 0 then
    return ⟨(Array.range 8).map fun t => Int.ofNat (f t + 1), mkApp3 (mkConst ``present) p L hit⟩
  let (i,j) := pairs[which-1]!
  return ⟨#[-Int.ofNat (f i+1), -Int.ofNat (f j+1)],
    mkApp6 (mkConst ``exclusive) p L hit (mkNatLit i) (mkNatLit j) rflTrue⟩

/-- A learned clause is a function taking proofs that all its literals
are false to a contradiction. Each unit step leaves one argument open. -/
private def derive (p rules : Expr) (units : Array Clause) (prev : Array (Array Int))
    (ls hints : Array Int) : Except String (Expr × Expr) := do
  let mut used : Std.HashMap Int Nat := {}
  for l in ls do used := used.insert (-l) used.size
  let mut steps : Array (Expr × Expr) := #[]
  for hint in hints do
    let n := hint.natAbs
    let h := if hint > 0 then Clause.mk prev[n-1]! (mkBVar (prev.size-n))
      else if n > 300000 then units[n-300001]! else original p rules n
    let mut hole : Int := 0
    for l in h.lits do
      unless used.contains (-l) do
        if hole != 0 then throw s!"non-unit clause {hint}"
        hole := l
    let depth := ls.size + steps.size
    let d := if hole == 0 then depth else depth+1
    -- Earlier lemmas are outside the assumptions and local unit steps.
    -- When a literal remains, the innermost binder assumes its negation.
    let mut e := h.proof.liftLooseBVars 0 d
    for l in h.lits do
      e := mkApp e (if l == hole then mkBVar 0 else mkBVar (d-1-used[-l]!))
    if hole == 0 then
      for (type,value) in steps.reverse do e := mkLet `unit type value e
      let mut ty := mkConst ``False
      for l in ls.reverse do
        let t := fact p (-l)
        ty := mkForall `a .default t ty
        e := mkLambda `a .default t e
      return (ty,e)
    let proof := mkLambda `except .default (fact p (-hole)) e
    let value := if hole > 0 then
      mkApp2 (mkConst ``Classical.byContradiction) (atom p hole) proof else proof
    steps := steps.push (fact p hole,value)
    used := used.insert hole depth
  throw "missing contradiction"

private def readProof (p rules : Expr) (units : Array Clause) (input : String) :
    Except String Expr := do
  let mut prev := #[]
  let mut lets := #[]
  for row in input.splitOn "\n" do
    if row.isEmpty then continue
    let xs := (row.splitOn " ").map String.toInt!
    let ls := (xs.takeWhile (· != 0)).toArray
    let hints := (xs.drop (ls.size+1)).toArray
    let (ty,value) ← derive p rules units prev ls hints
    if ls.isEmpty then
      let mut e := value
      for (t,v) in lets.reverse do e := mkLet `step t v e
      return e
    lets := lets.push (ty,value)
    prev := prev.push ls
  throw "no empty clause"

elab "face_conflict " path:str : tactic => withMainContext do
  let get (n : Name) := do return (← Lean.Meta.getLocalDeclFromUserName n).toExpr
  let p ← get `P
  let rules ← get `h
  let mut units := #[]
  for tag in #[`p0,`p1] do
    let decl ← Lean.Meta.getLocalDeclFromUserName tag
    let some v ← Lean.Meta.getNatValue? decl.type.appArg! | throwError "expected numeral"
    units := units.push (Clause.mk #[Int.ofNat (v+1)] (mkLambda `n .default
      (mkNot decl.type) (mkApp (mkBVar 0) decl.toExpr)))
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let input ← IO.FS.readFile (dir / path.getString)
  match readProof p rules units input with
  | .error msg => throwError msg
  | .ok e => closeMainGoal `face_conflict e

end MixedVanDerWaerden.Eight
end
