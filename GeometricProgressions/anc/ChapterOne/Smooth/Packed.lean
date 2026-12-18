module
public meta import Lean.Elab.Term
public import ChapterOne.Smooth.Leaf

/-! Compact literals for the bit columns. This elaborator only constructs
natural numbers. The kernel checks them with `checked`, independently of
both this decoder and the external search program. -/
namespace MasterThesis.SmoothProof

/-- Read six-bit digits from the high end. A run of zero digits is written
as a positive length in base 24 immediately before the next digit. -/
public meta def unpack (s : String) : Nat := Id.run do
  let mut n := 0
  let mut run := 0
  for c in s.toUTF8 do
    let digit := c.toNat - (if c.toNat > 92 then 36 else 35)
    if digit < 64 then
      n := (n <<< (6*(run+1))) + digit
      run := 0
    else
      run := 24*run + (digit-64)
  return n <<< (6*run)

elab "packed% " s:str : term => do
  return Lean.mkRawNatLit (unpack s.getString)

end MasterThesis.SmoothProof
