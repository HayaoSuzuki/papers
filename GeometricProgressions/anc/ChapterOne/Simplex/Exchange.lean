module
public import ChapterOne.Simplex.Rows
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MasterThesis.Simplex
open Finset
variable {d X n b i j l r s : ℕ}

def High (d X n b s : ℕ) := b ≤ s ∧ s < n ∧ Busy d X s

/-- Each obstructing diagonal gets two distinct free column labels. -/
structure Pairs (d X n b : ℕ) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  ok : ∀ s, High d X n b s →
    left s < right s ∧ right s < b ∧ ¬Busy d X (left s) ∧ ¬Busy d X (right s) ∧
    s ≤ left s + right s + 1 ∧ 2*(n-b) ≤ right s
  il : ∀ s t, High d X n b s → High d X n b t → left s = left t → s = t
  ir : ∀ s t, High d X n b s → High d X n b t → right s = right t → s = t
  sep : ∀ s t, High d X n b s → High d X n b t → left s ≠ right t

theorem easy_pairs (h : n ≤ b) : Nonempty (Pairs d X n b) := by
  have no (s) (hs : High d X n b s) : False := by unfold High at hs; omega
  exact ⟨⟨id,id, fun s hs => (no s hs).elim, fun s _ hs => (no s hs).elim,
    fun s _ hs => (no s hs).elim, fun s _ hs => (no s hs).elim⟩⟩

/-- Two blocks of u disjoint intervals of length three, in opposite orders. -/
theorem wide_pairs (h : 7*(n-b)+1 ≤ b) : Nonempty (Pairs d X n b) := by
  choose f hf using gap d X
  let L := fun s => b-6*(n-b)+3*(s-b)
  let R := fun s => b-3-3*(s-b)
  have facts (s) (hs : High d X n b s) :
      b-6*(n-b) ≤ f (L s) ∧ f (L s) < b-3*(n-b) ∧
      b-3*(n-b) ≤ f (R s) ∧ f (R s) < b ∧ s ≤ f (L s) + f (R s) + 1 := by
    have := hf (L s)
    have := hf (R s)
    unfold High at hs
    unfold L R at *
    omega
  refine ⟨⟨fun s => f (L s),fun s => f (R s),?_,?_,?_,?_⟩⟩
  · intro s hs
    have := facts s hs
    exact ⟨by omega,by omega,(hf _).2.2,(hf _).2.2,by omega,by omega⟩
  · intro s t hs ht eq
    have := hf (L s)
    have := hf (L t)
    unfold High at hs ht
    unfold L at *
    omega
  · intro s t hs ht eq
    have := hf (R s)
    have := hf (R t)
    unfold High at hs ht
    unfold R at *
    omega
  · intro s t hs ht
    have := facts s hs
    have := facts t ht
    omega

noncomputable section
namespace Pairs
variable (p : Pairs d X n b)

open Classical in
def row (j : ℕ) : ℕ :=
  if h : ∃ s, High d X n b s ∧ p.right s = j then d+h.choose-j else d

open Classical in
def col (i : ℕ) : ℕ :=
  if h : Busy d X i then h.choose
  else if g : ∃ s, High d X n b s ∧ p.left s = i then p.right g.choose else d

def points : Finset (ℕ × ℕ) :=
  ((range b).image fun j => (p.row j,j)) ∪ ((range n).image fun i => (i,p.col i))

lemma size : #p.points ≤ b+n := by
  apply (card_union_le _ _).trans
  simpa using Nat.add_le_add (card_image_le (f := fun j => (p.row j,j)) (s := range b))
    (card_image_le (f := fun i => (i,p.col i)) (s := range n))

lemma horiz (h : j < b) : (p.row j,j) ∈ p.points :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr h))

lemma vert (h : i < n) : (i,p.col i) ∈ p.points :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr h))

lemma at_last (a : Last d X i j) : p.col i = j := by
  have h : Busy d X i := ⟨j,a⟩
  rw [col, dite_eq_left h]
  exact Last.unique h.choose_spec a

lemma at_left (hs : High d X n b s) : p.col (p.left s) = p.right s := by
  have e : ∃ t, High d X n b t ∧ p.left t = p.left s := ⟨s,hs,rfl⟩
  rw [col,dite_eq_right (p.ok s hs).2.2.1,dite_eq_left e,p.il _ _ e.choose_spec.1 hs e.choose_spec.2]

lemma at_right (hs : High d X n b s) : p.row (p.right s) = d+s-p.right s := by
  have e : ∃ t, High d X n b t ∧ p.right t = p.right s := ⟨s,hs,rfl⟩
  rw [row,dite_eq_left e,p.ir _ _ e.choose_spec.1 hs e.choose_spec.2]

lemma retained (hs : High d X n b s) : p.col (p.right s) = d := by
  have e : ¬ ∃ t, High d X n b t ∧ p.left t = p.right s :=
    fun ⟨t,ht,he⟩ => p.sep t s ht hs he
  rw [col,dite_eq_right (p.ok s hs).2.2.2.1,dite_eq_right e]

lemma row_cases (j) : p.row j = d ∨ ∃ s, High d X n b s ∧ p.right s = j := by
  unfold row
  split
  · exact Or.inr ‹_›
  · exact Or.inl rfl

lemma horizontal (hw : Width d X n b) (hn : n ≤ d)
    (h : 2^(d+i)*3^j ≤ X) (hi : i ≤ d) : ∃ t ≤ d, (i+t,j) ∈ p.points := by
  by_cases hj : j < b
  · have hr := p.horiz hj
    rcases p.row_cases j with e|⟨s,hs,rfl⟩
    · exact ⟨d-i,by omega,by rwa [show i+(d-i)=p.row j by omega]⟩
    have ok := p.ok s hs
    have he := p.at_right hs
    have hb := hs.1
    have sn := hs.2.1
    by_cases hleft : i ≤ p.left s
    · have hv := p.vert (show p.left s < n by omega)
      rw [p.at_left hs] at hv
      exact ⟨p.left s-i,by omega,by rwa [show i+(p.left s-i)=p.left s by omega]⟩
    exact ⟨p.row (p.right s)-i,by omega,by rwa [Nat.add_sub_cancel' (by omega : i ≤ p.row (p.right s))]⟩
  obtain ⟨a,le,ha⟩ := last_exists h
  have an : a < n := by
    by_contra! he
    exact hj ((hw.2 j).mpr ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left he d))).trans ha.1))
  have hv := p.vert an
  rw [p.at_last ha] at hv
  exact ⟨a-i,by omega,by rwa [show i+(a-i)=a by omega]⟩

lemma vertical (hw : Width d X n b) (hn : n ≤ d)
    (bound : ∀ a j, Last d X a j → j ≤ d)
    (h : 2^i*3^(d+l) ≤ X) : ∃ t ≤ d, (i,l+t) ∈ p.points := by
  have e := start_lt hw h
  have hi : i+l < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (e.1.trans_lt e.2)
  have hv := p.vert (show i < n by omega)
  suffices l ≤ p.col i ∧ p.col i ≤ d by
    exact ⟨p.col i-l,by omega,by rwa [show l+(p.col i-l)=p.col i by omega]⟩
  by_cases hb : Busy d X i
  · obtain ⟨j,hj⟩ := hb
    rw [p.at_last hj]
    exact ⟨vertical_start h hj,bound _ _ hj⟩
  by_cases hp : ∃ s, High d X n b s ∧ p.left s = i
  · obtain ⟨s,hs,rfl⟩ := hp
    rw [p.at_left hs]
    have ok := p.ok s hs
    have sb := hs.1
    have sn := hs.2.1
    refine ⟨?_,by omega⟩
    by_contra! ht
    have he : 2^n ≤ 2^(p.left s)*3^l := calc
      _ ≤ 2^(p.left s+(n-p.left s)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (pow23 (by omega))
    exact e.2.not_ge he
  rw [col,dite_eq_right hb,dite_eq_right hp]
  omega

lemma diagonal (hw : Width d X n b) (hn : n ≤ d)
    (h : 2^i*3^(d+l) ≤ X) : ∃ t ≤ d, (i+(d-t),l+t) ∈ p.points := by
  have e := start_lt hw h
  have sn : i+l < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (e.1.trans_lt e.2)
  suffices good : ∃ j, l ≤ j ∧ j ≤ d ∧ (d+(i+l)-j,j) ∈ p.points by
    obtain ⟨j,hj,hjd,hp⟩ := good
    exact ⟨j-l,by omega,by rwa [show i+(d-(j-l))=d+(i+l)-j by omega,
      show l+(j-l)=j by omega]⟩
  by_cases hb : i+l < b
  · rcases p.row_cases (i+l) with he|⟨s,hs,he⟩
    · have hr := p.horiz hb
      rw [he] at hr
      exact ⟨i+l,by omega,by omega,by simpa using hr⟩
    · have hv := p.vert sn
      rw [← he,p.retained hs] at hv
      exact ⟨d,by omega,le_rfl,by simpa [he] using hv⟩
  by_cases ha : Busy d X (i+l)
  · have hs : High d X n b (i+l) := ⟨by omega,sn,ha⟩
    have ok := p.ok _ hs
    have hr := p.horiz ok.2.1
    rw [p.at_right hs] at hr
    refine ⟨_,?_,by omega,hr⟩
    by_contra! hl
    have he : 2^n ≤ 2^i*3^l := calc
      _ ≤ 2^(i+(n-i)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (pow23 (by omega))
    exact e.2.not_ge he
  have ho : ¬∃ s, High d X n b s ∧ p.left s = i+l := by
    rintro ⟨s,hs,hh⟩
    have := p.ok _ hs
    omega
  have hv := p.vert sn
  rw [col,dite_eq_right ha,dite_eq_right ho] at hv
  exact ⟨d,by omega,le_rfl,by simpa using hv⟩

end Pairs

/-- For larger X the horizontal starts are restricted to i ≤ d. -/
def Truncated (d X : ℕ) (C : Finset (ℕ × ℕ)) :=
  (∀ i j : ℕ, 2^(d+i)*3^j ≤ X → i ≤ d → ∃ t ≤ d, (i+t,j) ∈ C) ∧
  (∀ i j : ℕ, 2^i*3^(d+j) ≤ X → ∃ t ≤ d, (i,j+t) ∈ C) ∧ Diag d X C

theorem cover_of_pairs (hw : Width d X n b) (hx : X < 2^d*3^d)
    (hp : Nonempty (Pairs d X n b)) :
    ∃ C, #C ≤ b+n ∧ Truncated d X C := by
  obtain ⟨p⟩ := hp
  have hn : n ≤ d := le_of_not_gt fun h => hx.not_ge ((hw.1 d).mp h)
  have bound (a j) (e : Last d X a j) : j ≤ d := by
    by_contra! gt
    exact hx.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      (Nat.pow_le_pow_right (by decide) gt.le)).trans e.1)
  exact ⟨p.points,p.size,fun _ _ => p.horizontal hw hn,
    fun _ _ => p.vertical hw hn bound,fun _ _ => p.diagonal hw hn⟩

theorem full_of_truncated {C} (hx : X < 4^d) (h : Truncated d X C) :
    Axes d X C ∧ Diag d X C := by
  refine ⟨⟨fun i j he => h.1 _ _ he ?_,h.2.1⟩,h.2.2⟩
  by_contra! hi
  have e : 4^d ≤ 2^(d+i)*3^j := calc
    _ = 2^(d+d) := by rw [pow_add,← mul_pow]; rfl
    _ ≤ _ := (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hi.le d)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact hx.not_ge (e.trans he)

end
end MasterThesis.Simplex
