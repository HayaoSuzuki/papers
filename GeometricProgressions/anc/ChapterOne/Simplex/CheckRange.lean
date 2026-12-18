module
public import ChapterOne.Simplex.Range
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite interval verification: move X to the top of the interval on
which the two packing widths are fixed, then check the required exchanges. -/
@[expose] public section
namespace MasterThesis.Simplex
namespace CheckRange
open Finset
variable {d X n b i j : ℕ}

def used (d X i : ℕ) : Bool :=
  let j := Nat.log 3 (X / 2^(d+i))
  decide (2^(d+i)*3^j ≤ X ∧ X < 2^(d+i+1)*3^j)

lemma used_of_busy (h : Busy d X i) : used d X i = true := by
  obtain ⟨j,lo,hi⟩ := h
  have top : X < 2^(d+i)*3^(j+1) := hi.trans_le (by rw [pow_succ,pow_succ]; ring_nf; omega)
  rw [mul_comm] at lo top
  have he := Nat.log_eq_of_pow_le_of_lt_pow
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^(d+i))).mpr lo)
    ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(d+i))).mpr top)
  rw [mul_comm] at lo
  simp only [used,he,decide_eq_true_eq]
  exact ⟨lo,hi⟩

def high (d X n b : ℕ) :=
  ((List.range (n-b)).map (b+·)).filter (used d X)

lemma mem_high (h : High d X n b i) : i ∈ high d X n b := by
  obtain ⟨le,lt,hb⟩ := h
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i-b,List.mem_range.mpr (by omega),by omega⟩,
    used_of_busy hb⟩

def exchangeTest (d X n b : ℕ) (ts : List ℕ) (L R : ℕ → ℕ) :=
  ts.all fun s =>
    decide (L s < R s ∧ R s < b ∧ s ≤ L s + R s + 1 ∧ 2*(n-b) ≤ R s) &&
    !used d X (L s) && !used d X (R s) &&
    ts.all fun t => decide ((L s = L t → s = t) ∧ (R s = R t → s = t) ∧ L s ≠ R t)

theorem checked {L R : ℕ → ℕ}
    (h : exchangeTest d X n b (high d X n b) L R = true) : Nonempty (Pairs d X n b) := by
  simp only [exchangeTest,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at h
  refine ⟨⟨L,R,?_,?_,?_,?_⟩⟩
  · intro s hs
    obtain ⟨⟨⟨⟨a,c,e,f⟩,hl⟩,hr⟩,_⟩ := h s (mem_high hs)
    exact ⟨a,c,fun h => by simp [used_of_busy h] at hl,
      fun h => by simp [used_of_busy h] at hr,e,f⟩
  · intro s t hs ht
    exact ((h s (mem_high hs)).2 t (mem_high ht)).1
  · intro s t hs ht
    exact ((h s (mem_high hs)).2 t (mem_high ht)).2.1
  · intro s t hs ht
    exact ((h s (mem_high hs)).2 t (mem_high ht)).2.2

def cap (d n b : ℕ) :=
  min (4^d) (min (2^n*3^d) (2^(d+n)*3^b)) - 1

def test (d n b : ℕ) :=
  let Y := cap d n b
  let ts := high d Y n b
  let free := (List.range b).reverse.filter fun i => !used d Y i
  decide (7*(n-b)+1 ≤ b) || decide (2^(n-1)*3^d > Y) ||
    decide (2^(d+n)*3^(b-1) > Y) ||
    exchangeTest d Y n b ts
      (fun s => free[2*ts.length-1-ts.idxOf s]?.getD 0)
      (fun s => free[ts.idxOf s]?.getD 0)

lemma capped (hw : Width d X n b) (hx : X < 4^d) :
    X ≤ cap d n b ∧ Width d (cap d n b) n b ∧ cap d n b < 4^d := by
  have h1 : X < 2^n*3^d := lt_of_not_ge fun h => lt_irrefl n ((hw.1 n).mpr h)
  have h2 : X < 2^(d+n)*3^b := lt_of_not_ge fun h => lt_irrefl b ((hw.2 b).mpr h)
  have h : X ≤ cap d n b := by unfold cap; omega
  refine ⟨h,⟨fun i => ⟨fun hi => ((hw.1 _).mp hi).trans h,?_⟩,
    fun j => ⟨fun hj => ((hw.2 _).mp hj).trans h,?_⟩⟩,by unfold cap; omega⟩
  · intro e
    by_contra! hi
    have := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi)).trans e
    unfold cap at this
    omega
  · intro e
    by_contra! hj
    have := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) hj)).trans e
    unfold cap at this
    omega

lemma from_test (hw : Width d X n b) (hx : X < 4^d) (hn : 0 < n) (hb : 0 < b)
    (ht : test d n b = true) : ∃ C, #C ≤ b+n ∧ Truncated d X C := by
  obtain ⟨le,hw',hx'⟩ := capped hw hx
  have ex : Nonempty (Pairs d (cap d n b) n b) := by
    simp only [test,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht with ((h|h)|h)|h
    · exact wide_pairs h
    · exact False.elim (h.not_ge ((hw'.1 _).mp (by omega)))
    · exact False.elim (h.not_ge ((hw'.2 _).mp (by omega)))
    · exact checked h
  obtain ⟨C,hc,h₁,h₂,h₃⟩ :=
    cover_of_pairs hw' ((hx'.trans_le (four_le d)).trans_le (cutoff_small d)) ex
  exact ⟨C,hc,fun i j h => h₁ i j (h.trans le), fun i j h => h₂ i j (h.trans le),
    fun i j h => h₃ i j (h.trans le)⟩

def sweep (d : ℕ) :=
  let B := (369*d+368)/1000
  let N := (417*d+999)/1000
  decide (7*(N-B)+1 ≤ B) ||
    (List.range 3).all fun i => (List.range 3).all fun j => test d (N-i) (B+j)

def block (a len : ℕ) := (List.range len).all fun i => sweep (a+i)

lemma via_sweep (hd : 35 ≤ d) (hw : Width d X n b) (hx : X < 4^d)
    (hs : sweep d = true) : ∃ C, #C ≤ b+n ∧ Truncated d X C := by
  have hc := (hx.trans_le (four_le d)).trans_le (cutoff_small d)
  by_cases hn : n ≤ b
  · exact cover_of_pairs hw hc (easy_pairs hn)
  by_cases h : 7*(n-b)+1 ≤ b
  · exact cover_of_pairs hw hc (wide_pairs h)
  have := width_ratio hw (by omega)
  have := width_top hw (by omega) (hx.trans_le (four_le d))
  let B := (369*d+368)/1000
  let N := (417*d+999)/1000
  have hb : B ≤ b := by unfold B; omega
  have ht : n ≤ N := by unfold N; omega
  have h1 : N-n < 3 := by unfold N; omega
  have h2 : b-B < 3 := by unfold B; omega
  simp only [sweep,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hs
  rcases hs with h'|h'
  · unfold B N at *; omega
  have good := h' (N-n) h1 (b-B) h2
  change test d (N-(N-n)) (B+(b-B)) = true at good
  rw [show N-(N-n)=n by omega,show B+(b-B)=b by omega] at good
  exact from_test hw hx (by omega) (by omega) good

end CheckRange
end MasterThesis.Simplex
