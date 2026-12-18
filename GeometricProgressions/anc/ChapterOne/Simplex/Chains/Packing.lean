module
public import ChapterOne.Simplex.Chains.Rows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first start on each path, then every (d+1)-st start, gives a packing.
The first terms of this packing form a transversal of every admissible edge. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains
open Finset Density

variable {r : Ratio} {n L U j t b c x y d i s : ℕ}

lemma peak_not_above (hr : Sound r) (hx : Peak r L n x) (hy : Peak r L n y)
    (a : ℕ) (e : x*r.q^(a+1) = y*r.p^(a+1)) : False := by
  have dv : r.p ∣ x*r.q^(a+1) := e.symm ▸ dvd_mul_of_dvd_right
    (dvd_pow_self r.p (Nat.succ_ne_zero a)) y
  have bad := hx.2.2 ((hr.cop.pow_right _).dvd_of_dvd_mul_right dv)
  have le : x*r.q ≤ y*r.p := by
    apply le_of_mul_le_mul_right _ (pow_pos hr.hp a)
    calc
      x*r.q*r.p^a ≤ x*r.q*r.q^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr.lt.le _)
      _ = y*r.p*r.p^a := by simpa only [pow_succ',mul_assoc] using e
  apply bad.not_ge
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left L le).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hy.2.1)

lemma peak_order (hr : Sound r) (hx : Peak r L n x) (hy : Peak r L n y)
    {A B C D : ℕ} (bal : A+C = B+D)
    (e : x*r.p^A*r.q^C = y*r.p^B*r.q^D) : B ≤ A := by
  by_contra! lt
  obtain ⟨a,ea⟩ : ∃ a, B = A+(a+1) := ⟨B-A-1,by omega⟩
  have ec : C = D+(a+1) := by omega
  rw [ea,ec,pow_add r.q D,pow_add r.p A] at e
  apply peak_not_above hr hx hy a
  have hp := hr.hp
  have hq := hp.trans hr.lt
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r.p^A*r.q^D)
  calc
    _ = x*r.p^A*(r.q^D*r.q^(a+1)) := by ring
    _ = y*r.p^A*r.p^(a+1)*r.q^D := by rw [mul_assoc y]; exact e
    _ = _ := by ring

def point (r : Ratio) (d j b i : ℕ) := r.p^(d-i)*r.q^i*(r.p^j*b)

lemma step_unique (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (hb : b ∈ heads r L U n j) (hc : c ∈ heads r L U n t)
    (hi : i ≤ d) (hs : s ≤ d) (eq : point r d j b i = point r d t c s) :
    j+(d-i) = t+(d-s) := by
  have px := (peak_iff hr hl hu (mem_sdiff.mp hb).1).mp hb
  have py := (peak_iff hr hl hu (mem_sdiff.mp hc).1).mp hc
  have e : (r.q^j*b)*r.p^(j+(d-i))*r.q^(i+t) =
      (r.q^t*c)*r.p^(t+(d-s))*r.q^(s+j) := by
    calc
      _ = point r d j b i * (r.q^j*r.q^t) := by simp only [point,pow_add]; ring
      _ = point r d t c s * (r.q^j*r.q^t) := by rw [eq]
      _ = _ := by simp only [point,pow_add]; ring
  exact le_antisymm (peak_order hr py px (by omega) e.symm) (peak_order hr px py (by omega) e)

theorem packing (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (hb : b ∈ heads r L U n ((d+1)*j)) (hc : c ∈ heads r L U n ((d+1)*t))
    (hi : i ≤ d) (hs : s ≤ d)
    (eq : point r d ((d+1)*j) b i = point r d ((d+1)*t) c s) :
    j = t ∧ b = c := by
  have e := step_unique hr hl hu hb hc hi hs eq
  have jt : j = t := by
    rcases lt_trichotomy j t with lt|same|gt
    · have h := Nat.mul_le_mul_left (d+1) (show j+1 ≤ t from lt)
      rw [Nat.mul_succ] at h
      omega
    · exact same
    · have h := Nat.mul_le_mul_left (d+1) (show t+1 ≤ j from gt)
      rw [Nat.mul_succ] at h
      omega
  subst t
  have : i = s := by omega
  subst s
  have hp := hr.hp
  have hq := hp.trans hr.lt
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (pow_pos hp _)
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r.p^(d-i)*r.q^i) eq)⟩

lemma reach_peak (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (h : b ∈ row r L U n j) :
    ∃ t c, c ∈ heads r L U n t ∧ r.p^j*b = r.p^t*c := by
  suffices ∀ fuel j b : ℕ, n - L*(r.q^j*b) < fuel → b ∈ row r L U n j →
      ∃ t c, c ∈ heads r L U n t ∧ r.p^j*b = r.p^t*c from
    this (n+1) j b (by omega) h
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro j b hf h
    by_cases hh : b ∈ heads r L U n j
    · exact ⟨j,b,hh,rfl⟩
    have hmem : b ∈ (row r L U n (j+1)).image (r.p * ·) := by
      by_contra hn
      exact hh (mem_sdiff.mpr ⟨h,hn⟩)
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hmem
    have pos := ((mem_row hr hl hu).mp hc).1
    have hi := ((mem_row hr hl hu).mp hc).2.2.2
    have hq := hr.hp.trans hr.lt
    have lt : L*(r.q^j*(r.p*c)) < L*(r.q^(j+1)*c) := by
      rw [pow_succ,mul_assoc (r.q^j)]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hr.lt pos) (by positivity)) hl
    obtain ⟨t,a,ha,eq⟩ := ih (j+1) c (by omega) hc
    exact ⟨t,a,ha,by rwa [← mul_assoc,← pow_succ]⟩

lemma back (hr : Sound r) (hl : 0 < L) (hu : 0 < U)
    (h : b ∈ heads r L U n (j+t)) : r.q^t*b ∈ heads r L U n j := by
  have hrow := (mem_sdiff.mp h).1
  have pk := (peak_iff hr hl hu hrow).mp h
  obtain ⟨hb,hc,lo,up⟩ := (mem_row hr hl hu).mp hrow
  have hq := hr.hp.trans hr.lt
  rw [pow_add,mul_assoc (r.q^j)] at pk up
  rw [pow_add,mul_assoc (r.p^j)] at lo
  have le := Nat.mul_le_mul_right b (Nat.pow_le_pow_left hr.lt.le t)
  exact (peak_iff hr hl hu ((mem_row hr hl hu).mpr
    ⟨by positivity,(hr.mq.pow_right _).mul_right hc,
     lo.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)),up⟩)).mpr pk

theorem transversal (hr : Sound r) (hl : 0 < L) (hu : 0 < U) (d : ℕ)
    (h : b ∈ row r L U n 0) :
    ∃ j c, c ∈ heads r L U n ((d+1)*j) ∧
      ∃ i ≤ d, point r d 0 b i = point r d ((d+1)*j) c 0 := by
  obtain ⟨t,a,ha,e⟩ := reach_peak hr hl hu h
  obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i ≤ d ∧ t = (d+1)*j+i :=
    ⟨t/(d+1),t%(d+1),Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos d)),
      (Nat.div_add_mod t (d+1)).symm⟩
  refine ⟨j,_,back hr hl hu ha,i,hi,?_⟩
  unfold point
  rw [e,pow_add r.p ((d+1)*j),Nat.sub_zero,pow_zero, mul_one]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hi,pow_add]
  ring

end MasterThesis.Simplex.Chains
