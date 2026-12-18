module
public import ChapterOne.Simplex.Quiet
public import ChapterOne.Smooth.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Six further multipliers for 13/11, disjoint from the original 35 families. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Across
open Finset Filter Topology SmoothProof

def elevenThirteen : PrimeSupport.Outside 210 :=
  ⟨11,13,by decide,by decide,by decide,by decide,by decide,by decide⟩

def extra : Labels := {(6,9),(15,25),(21,49),(35,49),(70,98),(105,147)}

theorem divides : ∀ l ∈ extra, l.1 ∣ 210^16 := by decide +kernel

theorem extra_valid : Valid elevenThirteen 2 extra := valid_of_pow (e := 16) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem extra_quiet : ∀ l ∈ extra, Across.Quiet 2 l.1 l.2 := by
  have ht : ∀ l ∈ extra, test 2 l.1 l.2 13 = true := by decide +kernel
  exact fun l hl => quiet_of_test (ht l hl)

lemma to_quiet {v h : ℕ} (hq : Across.Quiet 2 v h) : SmoothProof.Quiet v h := by
  intro x y z hx xy yz eq hz
  let u : ℕ → ℕ := fun i => if i = 0 then x else if i = 1 then y else z
  obtain ⟨a,q,r,ha,hq',hr,_,he⟩ := ratio_form (by decide : 1 ≤ 2) (u := u)
    (c := (y : ℝ)/x) ((one_lt_div (by positivity)).mpr (by exact_mod_cast xy)) hx (by
      intro j hj
      have e : (x:ℝ)*z = y*y := by exact_mod_cast eq
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · simp [u,div_mul_cancel₀ _ (by positivity : (x:ℝ) ≠ 0)]
      · norm_num [u]
        field_simp
        linarith only [e])
  have top : z = a*r^2 := by simpa [u] using he 2 le_rfl
  have ne (i : ℕ) (hi : i ≤ 2) : v ≠ u i := by
    intro e
    exact hz.not_ge (top.symm ▸ hq a q r i ha hq' hr hi ((he i hi).symm.trans e.symm))
  exact ⟨ne 0 (by decide),ne 1 (by decide),ne 2 le_rfl⟩

variable {A : Set ℕ}

lemma spare {n z : ℕ} (h : Reserved 210 extra n z) : Spare n z := by
  obtain ⟨b,l,hl,hb,hc,lo,rfl⟩ := h
  refine ⟨b,l.1,hb,hc,divides l hl,rfl,?_⟩
  intro x y z hx xy yz e hz
  have := (Nat.div_lt_iff_lt_mul hb).mpr lo
  exact to_quiet (extra_quiet l hl) x y z hx xy yz e (by omega)

theorem old_count (hf : GPFree A 3) (n : ℕ) :
    total n seven + ∑ z : Label, #(starts n z) ≤ #(rest 210 extra A n) := by
  classical
  have h1 := block_bound hf n
  rw [interchange positive_steps] at h1
  let Y := (rest 210 extra A n).filter (Spare n)
  have h2 : #(tickets n) ≤ #Y := by
    apply reserve_in hf n
    intro i j a t ha ht hm
    obtain ⟨hh,hs⟩ := mem_filter.mp (valid_extra ha ht hm)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hh,?_⟩,hs⟩
    rintro ⟨b,l,hl,hb,hc,_,eq⟩
    obtain ⟨_,pt⟩ := unique_parts hb hc (base_prime (seed_bounds ha).2.1)
      (divides l hl) (pointFacts j).2 eq
    have dis : ∀ l ∈ extra, ∀ j, l.1 ≠ point j := by decide +kernel
    exact dis l hl j pt
  rw [tickets,card_sigma] at h2
  have h3 : regular A n ⊆ (rest 210 extra A n).filter (fun z => ¬Spare n z) := by
    intro z hz
    obtain ⟨h,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,fun e => hz' (spare e)⟩,hz'⟩
  have h4 := h1.trans (card_le_card h3)
  rw [add_comm]
  exact (Nat.add_le_add h2 h4).trans_eq
    (card_filter_add_card_filter_not (s := rest 210 extra A n) (Spare n))

theorem combined (hf : GPFree A 3) :
    Density.upperDensity A ≤ 1 - (loss seven + ∑ z : Label, price z +
      ∑ l ∈ extra, gain elevenThirteen 2 l) := by
  apply boost (by decide) extra_valid hf (old_count hf)
  have hy : Tendsto (fun n : ℕ => ∑ z : Label, (#(starts n z) : ℝ) / n)
      atTop (𝓝 (∑ z : Label, price z)) := by
    apply tendsto_finsetSum
    intro z _
    obtain ⟨h₁,h₂⟩ := intervalFacts z.1 z.2
    have hm := (pairFacts z.1).2.2.2.2.2.2.2
    simpa only [starts,price,pow_one] using
      Density.massLimit (modulus z.1) 1 _ _ hm h₁ h₂.le
  simpa only [Nat.cast_add,Nat.cast_sum,div_eq_mul_inv,add_mul,Finset.sum_mul] using
    (total_limit seven positive_steps).add hy

private lemma phi2310 : Nat.totient 2310 = 480 := phi_eq 0

set_option maxHeartbeats 2000000 in
theorem extra_gain : (∑ l ∈ extra, gain elevenThirteen 2 l) = 886136/17359667325 := by
  norm_num [gain,Density.mass,Density.weight,elevenThirteen,extra,Finset.sum_insert,phi2310]

theorem bound_three (hf : GPFree A 3) : Density.upperDensity A < 0.769934916 := by
  have hb := rounded_loss seven positive_steps
  have he := Finset.sum_le_sum (s := (univ : Finset Label)) (fun z _ => tick_le z)
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ticks] at he
  rw [← div_eq_mul_inv] at he
  rw [units_seven] at hb
  refine (combined hf).trans_lt ((sub_le_sub_left
    (add_le_add_left (add_le_add hb he) _) _).trans_lt ?_)
  norm_num [scale,extra_gain]

end MasterThesis.Simplex.Across
