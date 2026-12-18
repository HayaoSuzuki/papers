module
public import ChapterOne.Simplex.Quiet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For starts n/U < a ≤ n/L, coprime to m, the possible moves a ↦ a*q/p
form disjoint paths. A row at depth j parametrizes all paths with j moves
available, with a = p^j*b. The difference of successive row sizes counts
starts at distance exactly j from their largest admissible start. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Finset Density Filter Topology

structure Ratio where
  p : ℕ
  q : ℕ
  m : ℕ
  deriving DecidableEq

structure Sound (r : Ratio) : Prop where
  hp : 0 < r.p
  lt : r.p < r.q
  cop : r.p.Coprime r.q
  mp : r.m.Coprime r.p
  mq : r.m.Coprime r.q
  hm : 0 < r.m

variable {r : Ratio} {n L U j b a : ℕ}

def row (r : Ratio) (L U n j : ℕ) :=
  seeds r.m (n / (U*r.p^j)) (n / (L*r.q^j))

def heads (r : Ratio) (L U n j : ℕ) :=
  row r L U n j \ (row r L U n (j+1)).image (r.p * ·)

lemma mem_row (hr : Sound r) (hl : 0 < L) (hu : 0 < U) :
    b ∈ row r L U n j ↔ 0 < b ∧ r.m.Coprime b ∧
      n < U*(r.p^j*b) ∧ L*(r.q^j*b) ≤ n := by
  have hp := hr.hp
  have hq := hp.trans hr.lt
  simp only [row,seeds,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul
    (by positivity : 0 < U*r.p^j),Nat.le_div_iff_mul_le (by positivity : 0 < L*r.q^j)]
  rw [mul_comm b (U*r.p^j),mul_comm b (L*r.q^j),mul_assoc,mul_assoc]
  exact ⟨fun ⟨⟨h,g⟩,c⟩ => ⟨Nat.pos_of_ne_zero (by intro e; simp [e] at h),c,h,g⟩,
    fun ⟨_,c,h,g⟩ => ⟨⟨h,g⟩,c⟩⟩

lemma row_step (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (h : b ∈ row r L U n (j+1)) : r.p*b ∈ row r L U n j := by
  rw [mem_row hr hl hu] at h ⊢
  obtain ⟨hb,hc,lo,up⟩ := h
  rw [pow_succ,mul_assoc (r.p^j)] at lo
  rw [pow_succ,mul_assoc (r.q^j)] at up
  exact ⟨mul_pos hr.hp hb,hr.mp.mul_right hc,lo,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr.lt.le))).trans up⟩

lemma head_count (hr : Sound r) (hl : 0 < L) (hu : 0 < U) (n j : ℕ) :
    (#(heads r L U n j) : ℝ) = #(row r L U n j) - (#(row r L U n (j+1)) : ℝ) := by
  have sub : (row r L U n (j+1)).image (r.p * ·) ⊆ row r L U n j := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact row_step hr hl hu hb
  rw [heads,card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),
    card_image_of_injective _ (show Function.Injective (r.p * ·) from
      fun _ _ e => Nat.eq_of_mul_eq_mul_left hr.hp e)]

def Peak (r : Ratio) (L n y : ℕ) :=
  0 < y ∧ L*y ≤ n ∧ (r.p ∣ y → n*r.p < L*y*r.q)

lemma peak_iff (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (h : b ∈ row r L U n j) :
    b ∈ heads r L U n j ↔ Peak r L n (r.q^j*b) := by
  obtain ⟨hb,hc,lo,up⟩ := (mem_row hr hl hu).mp h
  have hq := hr.hp.trans hr.lt
  have eq (x : ℕ) : L*(r.q^j*(r.p*x))*r.q = L*(r.q^(j+1)*x)*r.p := by ring
  constructor
  · intro hh
    refine ⟨by positivity,up,fun hd => ?_⟩
    obtain ⟨x,rfl⟩ := (hr.cop.pow_right j).dvd_of_dvd_mul_left hd
    rw [eq,Nat.mul_lt_mul_right hr.hp]
    by_contra! le
    apply (mem_sdiff.mp hh).2
    refine mem_image.mpr ⟨x,(mem_row hr hl hu).mpr ⟨?_,(Nat.coprime_mul_iff_right.mp hc).2,?_,le⟩,rfl⟩
    · exact Nat.pos_of_ne_zero (by intro e; simp [e] at hb)
    · rwa [pow_succ,mul_assoc (r.p^j)]
  · intro hp
    refine mem_sdiff.mpr ⟨h,?_⟩
    intro he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have bad := hp.2.2 (dvd_mul_of_dvd_right (dvd_mul_right r.p x) _)
    rw [eq,Nat.mul_lt_mul_right hr.hp] at bad
    exact bad.not_ge ((mem_row hr hl hu).mp hx).2.2.2

def volume (r : Ratio) (L U j : ℕ) :=
  mass r.m 1 (L*r.q^j) (max (L*r.q^j) (U*r.p^j))

lemma row_limit (hr : Sound r) (hl : 0 < L) (hu : 0 < U) (j : ℕ) :
    Tendsto (fun n : ℕ => (#(row r L U n j) : ℝ) / n) atTop (𝓝 (volume r L U j)) := by
  have hq := hr.hp.trans hr.lt
  have hp := hr.hp
  by_cases le : L*r.q^j ≤ U*r.p^j
  · simpa only [row,volume,max_eq_right le,pow_one] using
      massLimit r.m 1 _ _ hr.hm (by positivity) le
  · have empty (n : ℕ) : row r L U n j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hx).1
      exact l.not_ge (u.trans (Nat.div_le_div_left (le_of_not_ge le) (by positivity)))
    simp [empty,volume,max_eq_left (le_of_not_ge le),mass]

def price (r : Ratio) (L U j : ℕ) := volume r L U j - volume r L U (j+1)

lemma head_limit (hr : Sound r) (hl : 0 < L) (hu : 0 < U) (j : ℕ) :
    Tendsto (fun n : ℕ => (#(heads r L U n j) : ℝ) / n) atTop (𝓝 (price r L U j)) := by
  simpa only [price,head_count hr hl hu,sub_div] using
    (row_limit hr hl hu j).sub (row_limit hr hl hu (j+1))

end MasterThesis.Simplex.Chains
