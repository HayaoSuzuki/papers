module
public import ChapterTwo.Section2_3.FirstMoment
public import ChapterTwo.Section2_2.«2_6»
public import Mathlib.Data.Sym.Card
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open SimpleGraph Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def pairs (S : Finset V) := S.offDiag.image Sym2.mk.uncurry

omit [Fintype V] in
lemma mem_pairs {x y : V} {S : Finset V} :
    s(x,y) ∈ pairs S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  simp only [pairs, mem_image, Prod.exists, mem_offDiag, Function.uncurry_apply_pair, Sym2.eq_iff]
  grind

def encode (l : List V) : Finset (Sym2 V) :=
  if h : l = [] then ∅ else (List.zipWith (s(·,·)) (l.getLast h :: l) l).toFinset

def codes (V : Type) [Fintype V] [DecidableEq V] (i : ℕ) :=
  (univ.image fun f : Fin i → V => encode ((Equiv.vectorEquivFin V i).symm f).val).filter
    fun S => #S = i ∧ S.Nonempty

lemma cycle_code {G : SimpleGraph V} {v : V} {p : G.Walk v v} (h : p.IsCycle) :
    p.edges.toFinset ∈ codes V p.length := by
  have hl : p.support.tail.length = p.length := by simp
  have hn : p.support.tail ≠ [] := by
    have := h.three_le_length
    intro e
    rw [e, List.length_nil] at hl
    omega
  have hc : #p.edges.toFinset = p.length := by
    rw [List.toFinset_card_of_nodup h.edges_nodup, Walk.length_edges]
  refine mem_filter.mpr ⟨?_,hc,card_pos.mp (by have := h.three_le_length; omega)⟩
  let vct : List.Vector V p.length := ⟨_,hl⟩
  refine mem_image.mpr ⟨(Equiv.vectorEquivFin V _) vct, mem_univ _, ?_⟩
  have he : ((Equiv.vectorEquivFin V _).symm ((Equiv.vectorEquivFin V _) vct)).val = p.support.tail :=
    congrArg Subtype.val ((Equiv.vectorEquivFin V _).symm_apply_apply vct)
  have hg : p.support.tail.getLast hn = v := by
    rw [← List.getLast_cons (a:=v) hn]
    simp only [p.cons_tail_support, p.getLast_support]
  rw [he, encode, dite_eq_right hn, hg, p.cons_tail_support, Walk.edges_eq_zipWith_support]

def coin (p : ℝ) (b : Bool) := if b then p else 1-p
def mass {I : Type} [Fintype I] (p : ℝ) (x : I → Bool) := ∏ i, coin p (x i)

lemma pattern {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) (S : Finset I) (b : Bool) :
    (∑ x : I → Bool, mass p x * (if ∀ i ∈ S, x i = b then (1:ℝ) else 0)) =
      coin p b ^ #S := by
  let f (i : I) (a : Bool) := if i ∈ S → a = b then coin p a else 0
  calc
    _ = ∑ x : I → Bool, ∏ i, f i (x i) := by
      apply sum_congr rfl
      intro x _
      unfold f mass
      rw [Fintype.prod_ite_zero]
      split <;> simp_all
    _ = ∏ i, if i ∈ S then coin p b else 1 := by
      rw [← Fintype.prod_sum f]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> cases b <;> simp [f, hi, coin]
    _ = _ := by rw [prod_ite]; simp

def countEvents {I J : Type} [DecidableEq I] (F : Finset J)
    (sets : J → Finset I) (b : Bool) (x : I → Bool) :=
  F.filter (fun j => ∀ i ∈ sets j, x i = b)

lemma moment {I J : Type} [Fintype I] [DecidableEq I] (p : ℝ) (F : Finset J)
    (sets : J → Finset I) (b : Bool) (r : ℕ) (h : ∀ j ∈ F, #(sets j) = r) :
    (∑ x : I → Bool, mass p x * (#(countEvents F sets b x) : ℝ)) =
      #F * coin p b ^ r := by
  simp only [countEvents, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  exact (sum_congr rfl fun j hj => (pattern p (sets j) b).trans (by rw [h j hj])).trans
    (by simp)

lemma mem_count {I J : Type} [DecidableEq I] {F : Finset J}
    {sets : J → Finset I} {b : Bool} {x : I → Bool} {j : J} :
    j ∈ countEvents F sets b x ↔ j ∈ F ∧ ∀ i ∈ sets j, x i = b := mem_filter

def present (x : Sym2 V → Bool) := countEvents (pairs (univ : Finset V)) (fun e => {e}) true x
def bad (x : Sym2 V → Bool) (i : ℕ) := countEvents (codes V i) id true x

private lemma sum_div {α : Type} {F : Finset α} (f : α → ℝ) (d : ℝ) :
    (∑ a ∈ F, f a) / d = ∑ a ∈ F, f a / d := by simp_rw [div_eq_mul_inv, sum_mul]

set_option maxHeartbeats 1000000 in
/-- Counting all encodings costs at most 12^i per length. Even without
dividing by 2i the probability budget suffices. -/
theorem sample (m k : ℕ) (hm : 4 ≤ m) (he : expected m ≤ 1/1000)
    (hv : Fintype.card V = 3*m) :
    ∃ x : Sym2 V → Bool,
      countEvents (univ.powersetCard m) pairs false x = ∅ ∧
      (#(present x) : ℝ) ≤ 18.05*m ∧
      (∑ i ∈ range k, (#(bad x i) : ℝ)) ≤ 100*12^k := by
  have h : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  let p : ℝ := 4/m
  let A (x : Sym2 V → Bool) := (#(countEvents (univ.powersetCard m) pairs false x) : ℝ)
  let D (x : Sym2 V → Bool) := (#(present x) : ℝ) / (18.05*m)
  let C (x : Sym2 V → Bool) := (∑ i ∈ range k, (#(bad x i) : ℝ)) / (100*12^k)
  have hw (x : Sym2 V → Bool) : 0 ≤ mass p x := by
    apply prod_nonneg
    intro i _
    unfold coin p
    split
    · positivity
    · exact sub_nonneg.mpr ((div_le_one hp).mpr h)
  have hs : ∑ x : Sym2 V → Bool, mass p x = 1 := by
    simpa using pattern p (∅ : Finset (Sym2 V)) true
  have ha : ∑ x, mass p x * A x ≤ 1/1000 := by
    unfold A
    rw [moment p _ _ _ (m.choose 2) (by
      intro j hj
      rw [pairs, Sym2.card_image_offDiag, (mem_powersetCard.mp hj).2]),
      card_powersetCard, card_univ, hv]
    exact he
  have hd : ∑ x, mass p x * D x ≤ 360/361 := by
    unfold D present
    simp_rw [← mul_div_assoc]
    rw [← sum_div, moment p _ _ _ 1 (by simp), pairs, Sym2.card_image_offDiag,
      card_univ, hv, pow_one]
    have hc : 2 * (3*m).choose 2 ≤ (3*m)^2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hc' : 2 * ((3*m).choose 2 : ℝ) ≤ (3*(m:ℝ))^2 := by exact_mod_cast hc
    simp only [coin, p, ite_true]
    field_simp
    nlinarith
  have hc : ∑ x, mass p x * C x ≤ 1/1100 := by
    unfold C
    simp_rw [← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    refine le_trans (b := ∑ i ∈ range k, (12:ℝ)^i) (sum_le_sum ?_) ?_
    · intro i _
      unfold bad
      rw [moment p _ _ _ i (fun _ hj => (mem_filter.mp hj).2.1)]
      have hc : #(codes V i) ≤ (3*m)^i := by
        refine (card_filter_le _ _).trans (card_image_le.trans ?_)
        simp [hv]
      have hcr : (#(codes V i) : ℝ) ≤ (3*(m:ℝ))^i := by exact_mod_cast hc
      refine (mul_le_mul_of_nonneg_right hcr (by simp [coin,p]; positivity)).trans_eq ?_
      rw [← mul_pow, show 3*(m:ℝ)*coin p true = 12 by simp [coin,p]; field_simp; ring]
    · have hh := geom_sum_mul_add (11:ℝ) k
      norm_num at hh
      linarith
  obtain ⟨x,hx,hy,hz⟩ := good_sample (mass p) A D C hw hs
    (by intro x; unfold A D C; exact ⟨by positivity,by positivity,by positivity⟩) ha hd hc
  refine ⟨x,?_, (div_le_one (by positivity : (0:ℝ) < 18.05*m)).mp hy,
    (div_le_one (by positivity : (0:ℝ) < 100*12^k)).mp hz⟩
  unfold A at hx
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hx)))

end MasterThesis.LowerBound
