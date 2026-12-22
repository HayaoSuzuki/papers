module
public import ChapterOne.Smooth.Combined
public import ChapterOne.Section1_3.«1_4».Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace MasterThesis.SmoothProof
open Finset Density

variable {A : Set ℕ} {n a b x y z t : ℕ}

/-- The point v occurs in no nonconstant triple whose last term is below h. -/
def Quiet (v h : ℕ) := ∀ x y z : ℕ, 0 < x → x < y → y < z → x*z = y*y →
  z < h → v ≠ x ∧ v ≠ y ∧ v ≠ z

def Spare (n w : ℕ) := ∃ a v : ℕ, 0 < a ∧ Nat.Coprime 210 a ∧ v ∣ 210^16 ∧
  a*v = w ∧ Quiet v (n/a+1)

/-- The unique decomposition into a cofactor and a supported multiplier. -/
lemma unique_parts (ha : 0 < a) (ca : Nat.Coprime 210 a) (cb : Nat.Coprime 210 b)
    (hx : x ∣ 210^16) (hy : y ∣ 210^16) (h : a*x = b*y) : a = b ∧ x = y := by
  have ab : a ∣ b := (Nat.Coprime.of_dvd_right hy (ca.symm.pow_right 16)).dvd_of_dvd_mul_right
    (h ▸ dvd_mul_right a x)
  have ba : b ∣ a := (Nat.Coprime.of_dvd_right hx (cb.symm.pow_right 16)).dvd_of_dvd_mul_right
    (h.symm ▸ dvd_mul_right b y)
  have e := Nat.dvd_antisymm ab ba
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha h⟩

lemma avoid_of_free (hf : GPFree A 3) : Avoid A := by
  intro x y z hx xy yz eq mx my mz
  let u : ℕ → ℕ := fun i => if i = 0 then x else if i = 1 then y else z
  obtain ⟨i,hi,miss⟩ := hf u ((y : ℝ) / x)
    ((one_lt_div (by positivity)).mpr (by exact_mod_cast xy)) hx (by
      intro j hj
      have he : (x:ℝ)*z = y*y := by exact_mod_cast eq
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · simp [u,div_mul_cancel₀ _ (by positivity : (x:ℝ) ≠ 0)]
      · norm_num [u]
        field_simp
        linarith only [he])
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact miss mx
  · exact miss my
  · exact miss mz

/-- Put all isolated points back before applying the finite certificates. -/
def filled (A : Set ℕ) (n a : ℕ) : Set ℕ :=
  {v | v ≤ n/a ∧ (a*v ∈ A ∨ Quiet v (n/a+1))}

lemma avoid_filled (hf : GPFree A 3) (ha : 0 < a) : Avoid (filled A n a) := by
  intro x y z hx hxy hyz e mx my mz
  have hz : z < n/a+1 := Nat.lt_succ_of_le mz.1
  exact (avoid_of_free hf).scale ha x y z hx hxy hyz e
    (mx.2.resolve_right fun h => (h x y z hx hxy hyz e hz).1 rfl)
    (my.2.resolve_right fun h => (h x y z hx hxy hyz e hz).2.1 rfl)
    (mz.2.resolve_right fun h => (h x y z hx hxy hyz e hz).2.2 rfl)

def fibre (A : Set ℕ) (n a : ℕ) :=
  (holes (filled A n a) (box (210^16) (n/a))).image (a * ·)

lemma mem_fibre {w : ℕ} (h : w ∈ fibre A n a) :
    ∃ x, 0 < x ∧ x ≤ n/a ∧ x ∣ 210^16 ∧ a*x = w ∧ w ∉ A ∧ ¬ Quiet x (n/a+1) := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hv,hm⟩ := mem_filter.mp hx
  obtain ⟨⟨hp,ht⟩,hd⟩ := mem_box.mp hv
  exact ⟨x,hp,ht,hd,rfl,fun h => hm ⟨ht,.inl h⟩,fun h => hm ⟨ht,.inr h⟩⟩

lemma rough {w : ℕ} (ha : a ∈ seeds 210 0 w) : 0 < a ∧ Nat.Coprime 210 a :=
  ⟨(mem_Ioc.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩

def regular (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Density.holes A n).filter (fun x => ¬ Spare n x)

theorem block_bound_of {l : List ℕ} (hl : Valid (210^16) l) (hf : GPFree A 3) (n : ℕ) :
    (∑ a ∈ seeds 210 0 n, cost l (n/a)) ≤ #(regular A n) := by
  classical
  have dis : (↑(seeds 210 0 n) : Set ℕ).PairwiseDisjoint (fibre A n) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro w h1 h2
    obtain ⟨x,_,_,dx,ex,_⟩ := mem_fibre h1
    obtain ⟨y,_,_,dy,ey,_⟩ := mem_fibre h2
    exact ne (unique_parts (rough ha).1 (rough ha).2 (rough hb).2 dx dy (ex.trans ey.symm)).1
  refine le_trans (b := ∑ a ∈ seeds 210 0 n, #(fibre A n a)) (sum_le_sum ?_) ?_
  · intro a ha
    have pos := (rough ha).1
    unfold fibre
    rw [card_image_of_injective _ (show Function.Injective (a * ·) from
      fun _ _ e => Nat.eq_of_mul_eq_mul_left pos e)]
    exact hl _ _ (avoid_filled hf pos)
  rw [← card_biUnion dis]
  apply card_le_card
  intro w hw
  obtain ⟨a,ha,hw⟩ := mem_biUnion.mp hw
  obtain ⟨pa,ca⟩ := rough ha
  obtain ⟨x,px,ht,dx,rfl,miss,hq⟩ := mem_fibre hw
  rw [Nat.le_div_iff_mul_le pa,Nat.mul_comm] at ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos pa px,ht⟩,miss⟩,?_⟩
  rintro ⟨b,y,_,cb,dy,ey,quiet⟩
  obtain ⟨rfl,rfl⟩ := unique_parts pa ca cb dx dy ey.symm
  exact hq quiet

theorem block_bound (hf : GPFree A 3) (n : ℕ) :
    (∑ a ∈ seeds 210 0 n, cost seven (n/a)) ≤ #(regular A n) :=
  block_bound_of valid_seven hf n

def total (n : ℕ) (l : List ℕ) := (l.map fun t => #(seeds 210 0 (n/t))).sum

lemma interchange {l : List ℕ} (hl : ∀ t ∈ l, 0 < t) :
    (∑ a ∈ seeds 210 0 n, cost l (n/a)) = total n l := by
  induction l with
  | nil => simp [total,cost]
  | cons t l ih =>
    have ht := hl t (by simp)
    have sub : (seeds 210 0 n).filter (fun a => t ≤ n/a) = seeds 210 0 (n/t) := by
      ext a
      simp only [seeds,mem_filter,mem_Ioc]
      by_cases ha : 0 < a
      · simp only [Nat.le_div_iff_mul_le ha,Nat.le_div_iff_mul_le ht,Nat.mul_comm t]
        have := Nat.le_mul_of_pos_right a ht
        omega
      · simp [ha]
    simp only [cost_cons,sum_add_distrib,← sum_filter, sum_const, smul_eq_mul,mul_one,sub,
      ih (fun x hx => hl x (by simp [hx]))]
    simp [total]

end MasterThesis.SmoothProof
