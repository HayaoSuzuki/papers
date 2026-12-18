module
public import ChapterOne.Smooth.Idle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MasterThesis.SmoothProof
open Finset Density

abbrev Label := PairId × PointId

def starts (n : ℕ) (z : Label) :=
  seeds (modulus z.1) (n / upper z.1 z.2) (n / lower z.1 z.2)

def tickets (n : ℕ) := (univ : Finset Label).sigma (starts n)

def spareHoles (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Density.holes A n).filter (Spare n)

variable {n a b s t : ℕ} {A : Set ℕ} {i i' : PairId} {j j' : PointId}

lemma seed_bounds (h : a ∈ starts n (i,j)) :
    0 < a ∧ (modulus i).Coprime a ∧ n < upper i j * a ∧ lower i j * a ≤ n := by
  obtain ⟨hi,hc⟩ := mem_filter.mp h
  obtain ⟨lo,up⟩ := mem_Ioc.mp hi
  obtain ⟨hl,hu⟩ := intervalFacts i j
  exact ⟨(Nat.zero_le _).trans_lt lo, hc,
    by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (hl.trans hu)).mp lo,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hl).mp up⟩

lemma base_pos (i : PairId) (ha : 0 < a) (t : ℕ) : 0 < base i a t := by
  have hp := (pairFacts i).1.pos
  have hq := hp.trans (pairFacts i).2.1
  unfold base; positivity

lemma valid_extra (ha : a ∈ starts n (i,j)) (ht : t ≤ 2)
    (hm : base i a t * point j ∉ A) : base i a t * point j ∈ spareHoles A n := by
  classical
  obtain ⟨pos,hc,lo,up⟩ := seed_bounds ha
  obtain ⟨hl,hu⟩ := termBounds (pairFacts i).2.1.le ht a
  change left i ^ 2 * a ≤ base i a t at hl
  change base i a t ≤ right i ^ 2 * a at hu
  have hpos := base_pos i pos t
  have hn : n < first j * base i a t := by
    apply lo.trans_le
    unfold upper
    rw [mul_comm (left i ^ 2),mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  have hit : base i a t * point j ≤ n := by
    refine (Nat.mul_le_mul_right _ hu).trans ?_
    rw [mul_right_comm]
    exact up
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨mul_pos hpos (pointFacts j).1,hit⟩,hm⟩,_,_,hpos,base_prime hc,(pointFacts j).2,rfl,?_⟩
  intro x y z hx xy yz e he
  have := (Nat.div_lt_iff_lt_mul hpos).mpr hn
  exact point_quiet j x y z hx xy yz e (by omega)

lemma unique_extra (ha : a ∈ starts n (i,j)) (hb : b ∈ starts n (i',j'))
    (hs : s ≤ 2) (ht : t ≤ 2)
    (e : base i a s * point j = base i' b t * point j') :
    i = i' ∧ j = j' ∧ a = b := by
  obtain ⟨pa,ca,_⟩ := seed_bounds ha
  obtain ⟨pb,cb,_⟩ := seed_bounds hb
  obtain ⟨eq,pt⟩ := unique_parts (base_pos i pa s) (base_prime ca) (base_prime cb)
    (pointFacts j).2 (pointFacts j').2 e
  have same : i = i' := by
    rcases lt_trichotomy i i' with h|h|h
    · exact (base_ne h cb _ _ _ eq).elim
    · exact h
    · exact (base_ne h ca _ _ _ eq.symm).elim
  subst i'
  have v := congrArg (fun x : ℕ => x.factorization (left i)) eq
  change (base i a s).factorization (left i) = (base i b t).factorization (left i) at v
  rw [base_index pa ca, base_index pb cb] at v
  have : s = t := by omega
  subst t
  have hp := (pairFacts i).1.pos
  have hq := hp.trans (pairFacts i).2.1
  exact ⟨rfl,point_unique _ _ pt,
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < left i^(2-s) * right i^s) eq⟩

/-- Count the original tickets in any collection containing their possible omissions. -/
theorem reserve_in (hf : GPFree A 3) (n : ℕ) (Y : Finset ℕ)
    (accept : ∀ {i j a t}, a ∈ starts n (i,j) → t ≤ 2 →
      base i a t * point j ∉ A → base i a t * point j ∈ Y) :
    #(tickets n) ≤ #Y := by
  classical
  let val (z : ↥(tickets n)) (t : ℕ) :=
    base z.val.1.1 z.val.2 t * point z.val.1.2
  have pick (z : ↥(tickets n)) : ∃ t ≤ 2, val z t ∉ A := by
    rcases z with ⟨⟨⟨i,j⟩,a⟩,hz⟩
    have ha : a ∈ starts n (i,j) := (mem_sigma.mp hz).2
    obtain ⟨t,ht,hm⟩ := missingRatio (d := 2) hf
      (mul_pos (seed_bounds ha).1 (pointFacts j).1) (pairFacts i).1.pos (pairFacts i).2.1
    exact ⟨t,ht,by simpa only [val,base,mul_assoc] using hm⟩
  choose f hi hm using pick
  have hv (z : ↥(tickets n)) : val z (f z) ∈ Y :=
    accept (mem_sigma.mp z.property).2 (hi z) (hm z)
  let g : ↥(tickets n) → ↥Y := fun z => ⟨_,hv z⟩
  have inj : Function.Injective g := by
    intro x y e
    have eq : val x (f x) = val y (f y) := congrArg Subtype.val e
    apply Subtype.ext
    obtain ⟨p,q,u⟩ := unique_extra (mem_sigma.mp x.property).2
      (mem_sigma.mp y.property).2 (hi x) (hi y) eq
    exact Sigma.ext (Prod.ext p q) (heq_of_eq u)
  simpa using Fintype.card_le_of_injective g inj

theorem reserve (hf : GPFree A 3) (n : ℕ) : #(tickets n) ≤ #(spareHoles A n) := by
  exact reserve_in hf n _ (fun ha ht hm => valid_extra ha ht hm)

theorem finite (hf : GPFree A 3) (n : ℕ) (hl : ∀ t ∈ seven, 0 < t) :
    countA A n + (total n seven + ∑ z : Label, #(starts n z)) ≤ n := by
  classical
  have h1 := block_bound hf n
  rw [interchange hl] at h1
  have h2 := reserve hf n
  rw [tickets, card_sigma] at h2
  have hc : countA A n + #(Density.holes A n) = n := by
    unfold countA Density.holes
    rw [card_filter_add_card_filter_not,Nat.card_Ioc,Nat.sub_zero]
  have hc' : #(spareHoles A n) + #(regular A n) = #(Density.holes A n) :=
    card_filter_add_card_filter_not (s := Density.holes A n) (Spare n)
  omega

end MasterThesis.SmoothProof
