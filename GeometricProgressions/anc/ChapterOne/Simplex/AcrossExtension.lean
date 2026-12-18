module
public import ChapterOne.Simplex.Across
import Mathlib.Tactic.Positivity

/-! The decrease in the extremal density when a pair of primes is added.
All the multipliers are charged simultaneously, before taking the limsup. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Across
open Finset Density PrimeSupport

variable {M d n a u v i : ℕ} {w : Outside M} {V : Labels} {A : Set ℕ}

lemma unreserved (hq : ∀ l ∈ V, Quiet d l.1 l.2) (ha : 0 < a) (hu : 0 < u)
    (huv : u < v) (su : Smooth M u) (sv : Smooth M v) (hi : i ≤ d) (top : v^d*a ≤ n) :
    ¬ Reserved M V n (u^(d-i)*v^i*a) := by
  rintro ⟨b,l,hl,hb,hc,lo,eq⟩
  have cop {z : ℕ} (hz : Smooth M z) : b.Coprime z :=
    (Nat.coprime_of_dvd fun p hp hd =>
      hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (hz p hp hd) hc)).symm
  have hd : b ∣ a := ((cop su).pow_right (d-i) |>.mul_right ((cop sv).pow_right i)).dvd_of_dvd_mul_left
    (eq ▸ dvd_mul_right b l.1)
  obtain ⟨c,rfl⟩ := hd
  have pc : 0 < c := Nat.pos_of_ne_zero (by intro e; simp [e] at ha)
  have e : c*(u^(d-i)*v^i) = l.1 := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← mul_assoc, mul_comm (b*c)]
    exact eq.symm
  have le := hq l hl c u v i pc hu huv hi e
  apply lo.not_ge
  refine (Nat.mul_le_mul_right b le).trans ?_
  rwa [mul_comm c, mul_assoc, mul_comm c b]

lemma restore (hq : ∀ l ∈ V, Quiet d l.1 l.2)
    (hf : Restricted M d A) (n : ℕ) : n ≤ maximum M d n + #(rest M V A n) := by
  classical
  let B := Ioc 0 n \ rest M V A n
  have free : Free M d B := by
    intro a u v ha hu hv su sv
    by_contra! hall
    have top : v^d*a ≤ n := by
      have h := (mem_Ioc.mp (mem_sdiff.mp (hall d le_rfl)).1).2
      simpa using h
    obtain ⟨i,hi,miss⟩ := hf a u v ha hu hv su sv
    obtain ⟨hz,out⟩ := mem_sdiff.mp (hall i hi)
    exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,miss⟩,unreserved hq ha hu hv su sv hi top⟩)
  have le : #B ≤ maximum M d n :=
    le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,free⟩)
  have sub : rest M V A n ⊆ Ioc 0 n :=
    (filter_subset _ (holes A n)).trans (filter_subset _ _)
  unfold B at le
  rw [card_sdiff_of_subset sub, Nat.card_Ioc,Nat.sub_zero] at le
  omega

theorem finite_extension (hv : Valid w d V) (hq : ∀ l ∈ V, Quiet d l.1 l.2) (n : ℕ) :
    maximum (M*w.p*w.q) d n + ∑ l ∈ V, #(interval w d n l) ≤ maximum M d n := by
  classical
  let s := ((Ioc 0 n).powerset).filter (Free (M*w.p*w.q) d)
  have ne : s.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro a u v _ _ _ _ _
    exact ⟨0,Nat.zero_le _,by simp⟩
  obtain ⟨B,hB,he⟩ := Finset.exists_mem_eq_sup s ne card
  obtain ⟨sub,hf⟩ := mem_filter.mp hB
  have eq : countA (↑B : Set ℕ) n = #B := by
    unfold countA
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, Finset.mem_coe]
    exact and_iff_right_of_imp fun h => (mem_powerset.mp sub) h
  have hs : Restricted M d B := by
    intro a u v ha hu huv su sv
    have hd : M ∣ M*w.p*w.q := dvd_mul_of_dvd_left (dvd_mul_right M _) _
    exact hf a u v ha hu huv (fun r hr h => (su r hr h).trans hd)
      (fun r hr h => (sv r hr h).trans hd)
  have h₁ := finite hv (A := ↑B) hf n
  have h₂ := restore hq hs n
  change s.sup card + _ ≤ _
  rw [he,← eq]
  omega

theorem extension (hm : 0 < M) (hv : Valid w d V) (hq : ∀ l ∈ V, Quiet d l.1 l.2) :
    ceiling (M*w.p*w.q) d + ∑ l ∈ V, gain w d l ≤ ceiling M d :=
  comparison_of_limit (maximum (M*w.p*w.q) d) _ (gain_limit hm hv) (finite_extension hv hq)

lemma unit_valid (w : Outside M) (d : ℕ) : Valid w d {(1,2^d)} := by
  refine valid_of_pow (e := 0) ?_ ?_
  · intro l hl
    obtain rfl := mem_singleton.mp hl
    have le := Nat.pow_le_pow_left w.gap.le d
    simpa [mul_pow,mul_comm] using le
  · simp

lemma unit_quiet (d : ℕ) : ∀ l ∈ ({(1,2^d)} : Labels), Quiet d l.1 l.2 := by
  intro l hl
  obtain rfl := mem_singleton.mp hl
  intro a q r i ha hq hr _ _
  exact (Nat.pow_le_pow_left (by omega : 2 ≤ r) d).trans (Nat.le_mul_of_pos_left _ ha)

/-- With just the unit multiplier this recovers the original decrease. -/
theorem unit_case (hm : 0 < M) (w : Outside M) (d : ℕ) :
    ceiling (M*w.p*w.q) d + saving w d ≤ ceiling M d := by
  simpa [saving,gain,Density.mass,mul_pow,mul_comm] using
    extension hm (unit_valid w d) (unit_quiet d)

end MasterThesis.Simplex.Across
