module
public meta import MixedVanDerWaerden.FaceReplay
public meta import MixedVanDerWaerden.StarTrace

/-! The star traces use the same propagation proof builder as the face
certificates. A header specifies atoms, then applications of the rules.
The rule applications are checked in the final proof by the kernel. -/

public meta section
namespace MixedVanDerWaerden.Eight
open Lean Elab Tactic

private def ruleNames := #[ ``total_clause, ``RowRules.single, ``RowRules.distinct,
  ``RowRules.fixed, ``RowRules.parallel, ``line_clause, ``RowRules.collision, ``block_clause,
  ``RowRules.even]

private def alignedNames := #[ ``Aligned.zero, ``Aligned.other, ``Aligned.agree,
  ``Aligned.odd, ``Aligned.equal, ``Aligned.unmarked]

private def instantiate (D h first second : Expr) (caseNo : Nat)
    (header : String) : Clause := Id.run do
  let parts := header.splitOn " | "
  let data := (parts[0]!.splitOn " ").map String.toNat!
  let lits := ((parts[1]!.splitOn " ").map String.toInt!).toArray
  let rule := data.head!
  let args := data.tail!.toArray.map mkNatLit
  if rule == 9 then
    let hyp := if caseNo == 1 then (if data[2]! == 0 then first else second)
      else if data[1]! == 0 then mkApp first args[1]!
      else if caseNo == 2 then second else mkApp second args[1]!
    return ⟨lits,mkLambda `n .default
      (mkNot (mkAppN (mkApp (mkConst ``StarData.tag) D) args)) (mkApp (mkBVar 0) hyp)⟩
  if rule >= 10 then
    let pr := mkAppN (mkApp3 (mkConst alignedNames[rule-10]!) D (mkNatLit (caseNo-3)) first) args
    if rule >= 13 then return ⟨lits,mkApp pr rflTrue⟩
    let pr := if rule == 12 then mkApp pr rflTrue else pr
    let pos := if rule == 10 then mkApp2 (mkConst ``StarData.cell) D (mkNatLit 0)
      else if rule == 11 then mkApp2 (mkConst ``StarData.cell) D (mkNatLit (if caseNo == 4 then 1 else 9))
      else mkApp4 (mkConst ``StarData.tag) D (mkNatLit (data[1]!-(caseNo-3))) args[1]! (mkNatLit 0)
    return ⟨lits,mkLambda `n .default (mkNot pos) (mkApp (mkBVar 0) pr)⟩
  let mode := mkConst (if caseNo < 4 then ``Bool.true else ``Bool.false)
  let fn := if rule == 7 then mkConst (if caseNo < 4 then ``block_clause else ``lift_block_clause)
    else mkApp (mkConst ruleNames[rule]!) mode
  let pr := mkAppN (mkApp2 fn D h) args
  let pr := if rule == 2 || rule == 8 then mkApp pr rflTrue else pr
  return ⟨lits,if rule == 0 || rule == 2 then pr else mkApp pr rflTrue⟩

private def atoms (D : Expr) (src : String) : Std.HashMap Nat Expr := Id.run do
  let mut out : Std.HashMap Nat Expr := {}
  for line in src.splitOn "\n" do
    let ns := (line.splitOn " ").map String.toNat!
    let args := ns.tail!.toArray.map mkNatLit
    let tag := if args.size == 3 then ``StarData.tag else ``StarData.onLine
    out := out.insert ns.head! (mkAppN (mkApp (mkConst tag) D) args)
  return out

elab "star_conflict " caseNo:num : tactic => withMainContext do
  let get (n : Name) := do return (← Lean.Meta.getLocalDeclFromUserName n).toExpr
  let D ← get `D
  let h ← get `h
  let first ← get `first
  let second ← if caseNo.getNat < 4 then get `second else pure first
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let input ← IO.FS.readFile (dir / s!"Star{caseNo.getNat}.rup")
  let [vars,initial,steps] := input.splitOn "\n\n" | throwError "invalid trace"
  let extra := atoms D vars
  let cell := mkApp (mkConst ``StarData.cell) D
  let atom (x : Int) := if x.natAbs ≤ 4096 then mkApp cell (mkNatLit (x.natAbs-1))
    else extra[x.natAbs]!
  let clauses := (initial.splitOn "\n").toArray.map (instantiate D h first second caseNo.getNat)
  match readProof atom (fun i => clauses[i-1]!) steps with
  | .error msg => throwError msg
  | .ok e => closeMainGoal `star_conflict e

end MixedVanDerWaerden.Eight
end
