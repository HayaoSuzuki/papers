module
public import ChapterOne.Simplex.Chains.Packing
import Mathlib.Tactic.Ring

/-! Exact minimum cover for one ratio and one interval of starts, including
the empty interval. Vertices are the terms before multiplying by v. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Finset Filter Topology

def selected (r : Ratio) (d L U n T : ℕ) :=
  (range T).sigma (fun j => heads r L U n ((d+1)*j))

def covers (r : Ratio) (d L U n : ℕ) (S : Finset ℕ) :=
  ∀ b ∈ row r L U n 0, ∃ i ≤ d, point r d 0 b i ∈ S

variable {r : Ratio} {d L U n T j b : ℕ}

lemma original (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (hb : b ∈ heads r L U n j) : r.p^j*b ∈ row r L U n 0 := by
  obtain ⟨h,c,lo,up⟩ := (mem_row hr hl hu).mp (mem_sdiff.mp hb).1
  rw [mem_row hr hl hu,pow_zero,pow_zero,one_mul]
  exact ⟨mul_pos (pow_pos hr.hp _) h,(hr.mp.pow_right _).mul_right c,lo,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hr.lt.le j))).trans up⟩

/-- A crude uniform stopping index, independent of n. -/
lemma stop_exists (hr : Sound r) (hl : 0 < L) (d U : ℕ) :
    ∃ T, U*r.p^((d+1)*T) ≤ L*r.q^((d+1)*T) := by
  have growth (j : ℕ) : (r.p+j)*r.p^j ≤ r.p*r.q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (r.p+j)*r.p^j*(r.p+1) := by
          rw [pow_succ]
          have e : (r.p+j)*r.p^j*(r.p+1) =
              (r.p+(j+1))*(r.p^j*r.p) + j*r.p^j := by ring
          rw [e]
          exact Nat.le_add_right _ _
        _ ≤ r.p*r.q^j*r.q := Nat.mul_le_mul ih hr.lt
        _ = _ := by rw [pow_succ,mul_assoc]
  refine ⟨r.p*U,?_⟩
  let j := (d+1)*(r.p*U)
  have le : r.p*U ≤ r.p+j := (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans
    (Nat.le_add_left _ _)
  have h := (Nat.mul_le_mul_right (r.p^j) le).trans (growth j)
  rw [mul_assoc] at h
  exact (Nat.le_of_mul_le_mul_left h hr.hp).trans (Nat.le_mul_of_pos_left _ hl)

lemma cut (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (stop : U*r.p^((d+1)*T) ≤ L*r.q^((d+1)*T))
    (h : b ∈ heads r L U n ((d+1)*j)) : j < T := by
  obtain ⟨_,_,lo,up⟩ := (mem_row hr hl hu).mp (mem_sdiff.mp h).1
  by_contra! le
  have hle := Nat.mul_le_mul_left (d+1) le
  obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le hle
  have cmp : U*r.p^((d+1)*j) ≤ L*r.q^((d+1)*j) := by
    rw [ex,pow_add,pow_add r.q,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul stop (Nat.pow_le_pow_left hr.lt.le x)
  rw [← mul_assoc] at lo up
  exact lo.not_ge ((Nat.mul_le_mul_right _ cmp).trans up)

/-- A cover has at least one distinct vertex per selected progression,
even if the count stops at an arbitrary number of layers. -/
theorem lower (hr : Sound r) (hl : 0 < L) (hu : 0 < U) (T : ℕ)
    {S : Finset ℕ} (h : covers r d L U n S) : #(selected r d L U n T) ≤ #S := by
  let I := selected r d L U n T
  have mem (x : ↥I) : x.val.2 ∈ heads r L U n ((d+1)*x.val.1) := (mem_sigma.mp x.property).2
  have pick (x : ↥I) : ∃ i ≤ d, point r d ((d+1)*x.val.1) x.val.2 i ∈ S := by
    simpa only [point,pow_zero,one_mul] using h _ (original hr hl hu (mem x))
  choose f hi hf using pick
  let g : ↥I → ↥S := fun x => ⟨_,hf x⟩
  have inj : Function.Injective g := by
    intro x y e
    obtain ⟨hj,hb⟩ := packing hr hl hu (mem x) (mem y) (hi x) (hi y)
      (congrArg Subtype.val e)
    exact Subtype.ext (Sigma.ext hj (heq_of_eq hb))
  simpa [I] using Fintype.card_le_of_injective g inj

/-- The selected progressions are pairwise disjoint by packing. Their first
terms cover every progression when the next row is empty by the cutoff. -/
theorem minmax (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (stop : U*r.p^((d+1)*T) ≤ L*r.q^((d+1)*T)) (n : ℕ) :
    ∃ S, covers r d L U n S ∧ #S = ∑ j ∈ range T, #(heads r L U n ((d+1)*j)) ∧
      ∀ S', covers r d L U n S' → #S ≤ #S' := by
  let S := (selected r d L U n T).image fun x => point r d ((d+1)*x.1) x.2 0
  have cover : covers r d L U n S := by
    intro a ha
    obtain ⟨j,b,hb,i,hi,e⟩ := transversal hr hl hu d ha
    exact ⟨i,hi,mem_image.mpr ⟨⟨j,b⟩,mem_sigma.mpr
      ⟨mem_range.mpr (cut hr hl hu stop hb),hb⟩,e.symm⟩⟩
  have le : #S ≤ #(selected r d L U n T) := card_image_le
  refine ⟨S,cover,?_,fun _ h => le.trans (lower hr hl hu T h)⟩
  rw [le_antisymm le (lower hr hl hu T cover),selected,card_sigma]

theorem limit (hr : Sound r) (hl : 0 < L) (hu : 0 < U) (d T : ℕ) :
    Tendsto (fun n : ℕ => (#(selected r d L U n T) : ℝ) / n)
      atTop (𝓝 (∑ j ∈ range T, price r L U ((d+1)*j))) := by
  have h : Tendsto (fun n : ℕ => ∑ j ∈ range T, (#(heads r L U n ((d+1)*j)) : ℝ) / n)
      atTop (𝓝 (∑ j ∈ range T, price r L U ((d+1)*j))) :=
    tendsto_finsetSum _ (fun _ _ => head_limit hr hl hu _)
  simpa only [selected,card_sigma,Nat.cast_sum,div_eq_mul_inv,sum_mul] using h

end MasterThesis.Simplex.Chains
