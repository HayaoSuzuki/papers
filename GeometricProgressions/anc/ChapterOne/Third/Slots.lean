module
public import ChapterOne.Third.Layout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two hits in a long row have opposite parity. The first can
also meet the last vertical start of a column not already assigned. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

def Ends (d X i j : ℕ) : Prop :=
  2^i*3^(d+j) ≤ X ∧ X < 2^i*3^(d+(j+1)) ∧ ¬Busy d X i

lemma ends_unique {u : ℕ} (h : Ends d X i j) (g : Ends d X u j) : i = u := by
  suffices upper : ∀ v w, Ends d X v j → Ends d X w j → v ≤ w by
    exact le_antisymm (upper _ _ h g) (upper _ _ g h)
  intro v w hv hw
  by_contra! lt
  have vu : v = w+1 := by
    by_contra bad
    apply hw.2.1.not_ge
    refine le_trans ?_ hv.1
    rw [← Nat.add_assoc,pow_succ,mul_left_comm, mul_comm _ 3]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w+2 ≤ v by omega)
    rw [pow_add] at this
    rw [mul_comm (3^(d+j))]
    exact Nat.mul_le_mul_right _ (by omega)
  have low : 2^(d+w) ≤ X := by
    rw [add_comm,pow_add]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) d).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))).trans hw.1
  let t := Nat.log 3 (X/2^(d+w))
  have A : 2^(d+w)*3^t ≤ X := by
    rw [mul_comm,← Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.pow_log_le_self _ (Nat.div_pos low (by positivity)).ne'
  have B : X < 2^(d+w)*3^(t+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have C : 2^(d+w+1)*3^t ≤ X := le_of_not_gt fun e => hw.2.2 ⟨t,A,e⟩
  apply hv.2.2
  refine ⟨t,by rwa [vu,← Nat.add_assoc],?_⟩
  rw [vu,← Nat.add_assoc,pow_succ,pow_succ]
  rw [pow_succ] at B
  nlinarith

lemma ends_exists (h : 2^i*3^d ≤ X) (free : ¬Busy d X i) : ∃ j, Ends d X i j := by
  let t := Nat.log 3 (X/2^i)
  have ge : d ≤ t := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact h))
  refine ⟨t-d,?_,?_,free⟩
  · rw [Nat.add_sub_cancel' ge,mul_comm,← Nat.le_div_iff_mul_le (by positivity)]
    have hh : 3^d ≤ X / 2^i := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact h)
    exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (3:ℕ)^d) hh))
  · rw [← Nat.add_assoc,Nat.add_sub_cancel' ge,mul_comm,← Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_pow_succ_log_self (by decide) _

open Classical in
def left (d X a j : ℕ) :=
  if h : ∃ i, Ends d X i j then h.choose else 2*a

def right (d X a j : ℕ) :=
  d+a + ((d+a+left d X a j+1)%2)

open Classical in
def line (p : Layout d X a) (r b j : ℕ) :=
  if j < r then right d X a j
  else if b ≤ j then
    if h : ∃ i, Last d X i j then h.choose else d
  else p.row j

def cover (p : Layout d X a) (r b c J : ℕ) :=
  ((range r).image fun j => (left d X a j,j)) ∪
  ((range J).image fun j => (line p r b j,j)) ∪
  ((range c).image fun i => (i,p.col i))

namespace Band
variable (w : Band d X a n b r c J) (p : Layout d X a)
local notation "C" => cover p r b c J
include w

lemma card_cover : #C ≤ 2*r + F d (index d) (X/3^r) := by
  have := w.dims
  rw [count_eq (by omega) (index_spec d).1 (index_spec d).2 w.reduced]
  unfold cover
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    card_image_le).trans ?_)
  rw [card_range,card_range,card_range]
  omega

omit w in
lemma vert (hi : i < c) : (i,p.col i) ∈ C :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))

lemma both (hj : j < r) : (left d X a j,j) ∈ C ∧ (right d X a j,j) ∈ C := by
  have := w.dims
  refine ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hj))),?_⟩
  have e : line p r b j = right d X a j := ite_eq_left hj
  rw [← e]
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega : j < J))))

lemma normal (h : r ≤ j) (hj : j < b) : (p.row j,j) ∈ C := by
  have := w.dims
  have e : line p r b j = p.row j := by rw [line,ite_eq_right h.not_gt,ite_eq_right hj.not_ge]
  rw [← e]
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega : j < J))))

lemma last (e : Last d X i j) (hi : i < n) : (i,j) ∈ C := by
  by_cases h : i < c
  · simpa [p.busy i j e] using vert p h
  have := w.middle e
  have := w.dims
  have ex : ∃ u, Last d X u j := ⟨i,e⟩
  have he := ex.choose_spec
  have eq : ex.choose = i := by
    rcases lt_trichotomy ex.choose i with l|l|l
    · exact absurd ((Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (show d+ex.choose+1 ≤ d+i by omega))).trans e.1) he.2.not_ge
    · exact l
    exact absurd ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (show d+i+1 ≤ d+ex.choose by omega))).trans he.1) e.2.not_ge
  have u : line p r b j = i := by
    rw [line,ite_eq_right (by omega),ite_eq_left (by omega),dite_eq_left ex,eq]
  rw [← u]
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega : j < J))))

lemma left_bounds (hj : j < r) : 2*a ≤ left d X a j ∧ left d X a j ≤ d := by
  have := w.dims
  unfold left
  split
  · rename_i g
    have e := g.choose_spec
    have h := w.max_col e.1
    have u : c ≤ g.choose := by
      by_contra! lt
      exact e.2.1.not_ge ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hj _))).trans ((w.cols _).mp lt))
    omega
  omega

lemma vertical (fit : 2^i*3^(d+l) ≤ X) : ∃ t ≤ d, (i,l+t) ∈ C := by
  have dims := w.dims
  have sn := w.max_col fit
  suffices g : ∃ j, l ≤ j ∧ j ≤ d ∧ (i,j) ∈ C by
    obtain ⟨j,h,h',e⟩ := g
    exact ⟨j-l,by omega,by rwa [Nat.add_sub_cancel' h]⟩
  by_cases busy : Busy d X i
  · obtain ⟨j,hj⟩ := busy
    exact ⟨j,vertical_start fit hj,(w.last_row hj).le,w.last p hj (by omega)⟩
  by_cases small : i < c
  · refine ⟨p.col i,?_,?_,vert p small⟩
    · rcases p.vertical i busy with h|h
      · omega
      by_contra! bad
      have hn := (start_lt w.width fit).2
      have e : 2^n ≤ 2^i*3^l := calc
        _ ≤ 2^(i+(n-i)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (pow23 (by omega))
      exact hn.not_ge e
    · have := p.vertical i busy
      omega
  obtain ⟨j,hj⟩ := ends_exists ((w.width.1 i).mp (by omega)) busy
  have jr : j < r := by
    by_contra! bad
    exact small ((w.cols _).mpr ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left bad _))).trans hj.1))
  have lj : l ≤ j := by
    by_contra! bad
    exact hj.2.1.not_ge ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left bad _))).trans fit)
  have e : ∃ u, Ends d X u j := ⟨i,hj⟩
  have eq : left d X a j = i := by rw [left,dite_eq_left e,ends_unique e.choose_spec hj]
  exact ⟨j,lj,by omega,eq ▸ (w.both p jr).1⟩

end Band
end MasterThesis.Simplex.Third
