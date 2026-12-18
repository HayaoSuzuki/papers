module
public import ChapterTwo.Quaternion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic.Quaternion
open SimpleGraph Finset
open scoped Classical

def radius {R : Type} [CommRing R] (b : Bool) : R := if b then 2 else 1

abbrev Point (p : ℕ) := {x : Bool × Q (ZMod p) // norm x.2 = radius x.1}

variable {p : ℕ} [hp : Fact p.Prime]

instance : Nonempty (Point p) :=
  ⟨⟨(false,one _),by simp [one,norm,radius]⟩⟩

lemma card_bound : Fintype.card (Point p) ≤ 4*p^3 := by
  let encode : Point p → Bool × ZMod p × ZMod p × ZMod p × Bool := fun q =>
    let (b,x,y,z,w) := q.val
    (b,y,z,w,decide (x.val ≤ (-x-y-w).val))
  have hi : Function.Injective encode := by
    rintro ⟨⟨b,x,y,z,w⟩,hx⟩ ⟨⟨b',x',y',z',w'⟩,hx'⟩ he
    simp only [encode,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,he⟩ := he
    simp only [norm] at hx hx'
    have hh : (x-x')*(x+x'+y+w) = 0 := by
      linear_combination hx - hx'
    rcases mul_eq_zero.mp hh with h|h
    · exact Subtype.ext (by simp [sub_eq_zero.mp h])
    · have h1 : -x-y-w = x' := by linear_combination -h
      have h2 : -x'-y-w = x := by linear_combination -h
      rw [h1,h2] at he
      have := ZMod.val_injective p (show x.val = x'.val by
        simp at he
        omega)
      exact Subtype.ext (by simp [this])
  refine (Fintype.card_le_of_injective encode hi).trans ?_
  simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
  exact le_of_eq (by ring)

variable (h : 2 < p)
include h

lemma two : (2:ZMod p) ≠ 0 := by
  have hh := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)
  simpa using hh

lemma radius_ne (b : Bool) : (radius b : ZMod p) ≠ 0 := by
  cases b <;> simp [radius,two h]

def move (h : 2 < p) (i : Label) (q : Point p) : Point p :=
  ⟨(!q.val.1,scale (radius q.val.1)⁻¹ (step q.val.1 i q.val.2)),by
    simp only [norm_scale,norm_step,q.property]
    cases q.val.1 <;> simp [radius]
    have := two h
    field_simp
  ⟩

lemma back (i : Label) (q : Point p) : move h i (move h i q) = q := by
  apply Subtype.ext
  simp only [move,step_scale,step_step,scale_scale,Bool.not_not]
  have h1 : ((radius (!q.val.1) : ZMod p)⁻¹ * (radius q.val.1)⁻¹) * 2 = 1 := by
    cases q.val.1 <;> simp [radius,two h]
  rw [← mul_assoc,h1]
  simp [scale]

lemma cancel_mul (q : Point p) {x y : Q (ZMod p)} (he : mul q.val.2 x = mul q.val.2 y) :
    x = y := by
  have hh := congrArg (mul (conj q.val.2)) he
  rw [cancel,cancel,q.property] at hh
  simpa [scale_scale,radius_ne h,show ∀ z : Q (ZMod p), scale 1 z = z by
    intro z; simp [scale]] using congrArg (scale (radius q.val.1)⁻¹) hh

lemma distinct (q : Point p) : Function.Injective (fun i => move h i q) := by
  intro i j he
  have hh := congrArg (fun x : Point p => scale (radius q.val.1) x.val.2) he
  simp only [move,scale_scale,mul_inv_cancel₀ (radius_ne h _)] at hh
  have hs : step q.val.1 i (one (ZMod p)) = step q.val.1 j (one (ZMod p)) := by
    apply cancel_mul h q
    rw [mul_step,mul_step,mul_one]
    simpa [scale,Prod.ext_iff] using hh
  cases hb : q.val.1 <;> rw [hb] at hs <;> fin_cases i <;> fin_cases j <;>
    simp [step,one,U,V,Prod.ext_iff] at hs ⊢

def graph (h : 2 < p) : SimpleGraph (Point p) where
  Adj q r := ∃ i, move h i q = r
  symm := by
    constructor
    rintro q r ⟨i,rfl⟩
    exact ⟨i,back h i q⟩
  loopless := by
    constructor
    rintro q ⟨i,he⟩
    have := congrArg (fun x : Point p => x.val.1) he
    simp [move] at this

lemma regular (q : Point p) : (graph h).degree q = 3 := by
  rw [← card_neighborFinset_eq_degree]
  have he : (graph h).neighborFinset q = univ.image (fun i => move h i q) := by
    ext r
    rw [mem_neighborFinset,mem_image]
    simp [graph]
  rw [he,card_image_of_injective _ (distinct h q),card_univ,Fintype.card_fin]



lemma path_parity {x y : Point p} (w : (graph h).Walk x y) :
    w.length % 2 = if x.val.1 = y.val.1 then 0 else 1 := by
  induction w with
  | nil => simp
  | @cons x z y e w ih =>
    obtain ⟨i,rfl⟩ := (show ∃ i, move h i x = z from e)
    rw [Walk.length_cons]
    rw [Nat.add_mod,ih]
    exact (show ∀ a b : Bool, ((if (!a) = b then 0 else 1) + 1%2)%2 =
      if a = b then 0 else 1 by decide) x.val.1 y.val.1

/-- Extend an integral product along a trail. The only label that could
annihilate its reduction modulo two traverses the preceding edge again. -/
lemma follow (a : Q (ZMod p)) {x y : Point p} (w : (graph h).Walk x y)
    (ht : w.IsTrail) (q : Q ℤ) (t : ZMod p)
    (he : mul a (cast (ZMod p) q) = scale t x.val.2)
    (hn : cast (ZMod 2) q ≠ 0)
    (hr : ∀ i, s(x,move h i x) ∈ w.edges → step x.val.1 i (cast (ZMod 2) q) ≠ 0) :
    ∃ (z : Q ℤ) (s : ZMod p), norm z = norm q * 2^w.length ∧
      cast (ZMod 2) z ≠ 0 ∧ mul a (cast (ZMod p) z) = scale s y.val.2 := by
  induction w generalizing q t with
  | nil => exact ⟨q,t,by simp,hn,he⟩
  | @cons x z y e w ih =>
    obtain ⟨i,rfl⟩ := (show ∃ i, move h i x = z from e)
    obtain ⟨hw,hskip⟩ := (Walk.isTrail_cons _ _).mp ht
    have hi := hr i (by simp)
    let q' := step x.val.1 i q
    have he' : mul a (cast (ZMod p) q') =
        scale (t*radius x.val.1) (move h i x).val.2 := by
      unfold q'
      rw [cast_step,mul_step,he,step_scale]
      simp only [move,scale_scale,mul_assoc,mul_inv_cancel₀ (radius_ne h _),_root_.mul_one]
    have hn' : cast (ZMod 2) q' ≠ 0 := by unfold q'; rwa [cast_step]
    have ready : ∀ j, s(move h i x,move h j (move h i x)) ∈ w.edges →
        step (move h i x).val.1 j (cast (ZMod 2) q') ≠ 0 := by
      intro j hj
      have ne : j ≠ i := by
        rintro rfl
        rw [back,Sym2.eq_swap] at hj
        exact hskip hj
      unfold q'
      rw [cast_step]
      exact preserve _ i j _ ne hi
    obtain ⟨u,s,hu,hv,hs⟩ := ih hw q' _ he' hn' ready
    refine ⟨u,s,?_,hv,hs⟩
    rw [hu,Walk.length_cons,pow_succ]
    unfold q'
    rw [norm_step]
    ring

theorem long {j : ℕ} (hl : 2^(j+1) < p) (x : Point p) (w : (graph h).Walk x x)
    (hw : w.IsTrail) (hw' : 0 < w.length) : 4*j ≤ w.length := by
  obtain ⟨z,s,hz,hn,he⟩ := follow h x.val.2 w hw (one ℤ) 1
    (by simp [cast,one,scale,mul,Prod.ext_iff]) (by simp [cast,one,Prod.ext_iff])
    (fun i _ => by simpa [cast,one] using initial x.val.1 i)
  have hc : cast (ZMod p) z = (s,0,0,0) := cancel_mul h x (by rw [he,mul_scalar])
  have hp' := path_parity h w
  simp only [ite_true] at hp'
  let r := w.length / 2
  have hr : w.length = 2*r := by unfold r; omega
  have hp'' : 0 < r := by omega
  rw [hr]
  apply length_bound hl hp'' z _ hn s hc
  simpa [one,norm,hr] using hz

end MasterThesis.LowerBound.Cubic.Quaternion
