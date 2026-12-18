module
public import ChapterTwo.Section2_3.«2_5»
public import ChapterTwo.Section2_2.«2_4»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound
open SimpleGraph Finset Real
open scoped Classical

open MasterThesis.Layers
namespace Blowup

abbrev Space (d b z : ℕ) := (Fin (d+1) × Fin b) ⊕ Fin z
variable {d b z : ℕ}

def pos (d i : ℕ) : Fin (d+1) := if h : i ≤ d then ⟨i,by omega⟩ else 0

def pt (d z i : ℕ) (x : Fin b) : Space d b z := .inl (pos d i,x)

def graph (d b z : ℕ) : SimpleGraph (Space d b z) :=
  fromEdgeSet {e | ∃ i ≤ d, ∃ x y : Fin b, e = s(pt d z i x,pt d z (i+1) y)}

def phase : Space d b z → ℤ
  | .inl (i,_) => i.val
  | .inr _ => 0

lemma advance (d z : ℕ) {i : ℕ} (hi : i ≤ d) (x y : Fin b) :
    ∃ t : ℤ, phase (pt d z (i+1) y) - phase (pt d z i x) + t*(d+1) = 1 := by
  by_cases hi' : i+1 ≤ d
  · exact ⟨0,by simp [phase,pt,pos,hi,hi']⟩
  · exact ⟨1,by simp [phase,pt,pos,hi,hi']; omega⟩

lemma displacement {u v : Space d b z} (p : (graph d b z).Walk u v) :
    ∃ t r : ℤ, phase v - phase u + t*(d+1) = r ∧
      -(p.length:ℤ) ≤ r ∧ r ≤ p.length ∧ r % 2 = (p.length:ℤ) % 2 := by
  induction p with
  | nil => exact ⟨0,0,by simp⟩
  | @cons a c w e q ih =>
    obtain ⟨t,r,ht,h₁,h₂,h₃⟩ := ih
    obtain ⟨i,hi,x,y,eq⟩ := ((fromEdgeSet_adj _).mp e).1
    obtain ⟨s',hs⟩ := advance d z hi x y
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨t+s',r+1,by linarith,?_⟩
      rw [Walk.length_cons]; omega
    · refine ⟨t-s',r-1,by linarith,?_⟩
      rw [Walk.length_cons]; omega

lemma odd_length {v : Space d b z} (p : (graph d b z).Walk v v) (ho : Odd p.length) :
    d+1 ≤ p.length := by
  obtain ⟨t,r,ht,h₁,h₂,h₃⟩ := displacement p
  rw [Nat.odd_iff] at ho
  have h : t ≠ 0 := by
    intro he
    rw [he] at ht
    simp at ht
    omega
  have hd : (0:ℤ) ≤ (d:ℤ)+1 := by omega
  suffices (d:ℤ)+1 ≤ p.length by omega
  rcases lt_or_gt_of_ne h with h | h
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (by omega : t+1 ≤ 0) hd]
  · nlinarith [mul_nonneg (by omega : 0 ≤ t-1) hd]

/-- Alternate the two coordinates and use their sum in the final class.
Each consecutive pair of coordinates determines the entire transversal. -/
def pick (d i : ℕ) (a : Fin b × Fin b) :=
  if i = d then a.1 + a.2 else if d < i ∨ i % 2 = 0 then a.1 else a.2

def vertex (d z i : ℕ) (a : Fin b × Fin b) := pt d z i (pick d i a)

lemma unique [NeZero b] (hd : 2 ≤ d) (ho : Odd (d+1)) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d)
    {a c : Fin b × Fin b}
    (he : s(vertex d z i a,vertex d z (i+1) a) =
      s(vertex d z j c,vertex d z (j+1) c)) : a = c := by
  rw [Nat.odd_iff] at ho
  simp only [Sym2.eq_iff,vertex,pt,Sum.inl.injEq,Prod.mk.injEq] at he
  have posval (i : ℕ) : (pos d i).val = if i ≤ d then i else 0 := by
    by_cases h : i ≤ d <;> simp [pos,h]
  rcases he with ⟨⟨h,hx⟩,_,hy⟩ | ⟨⟨h,_⟩,h',_⟩
  · have hij : i = j := by
      have hh := congrArg Fin.val h
      simpa [posval,hi,hj] using hh
    subst j
    by_cases h : i = d
    · simp [pick,h] at hx hy
      exact Prod.ext hy (add_left_cancel (hy ▸ hx : c.1+a.2 = c.1+c.2))
    by_cases h' : i+1 = d
    · simp [pick,h,h',Nat.not_lt.mpr hi,show i%2 ≠ 0 by omega] at hx hy
      exact Prod.ext (add_right_cancel (hx ▸ hy : a.1+c.2 = c.1+c.2)) hx
    by_cases hu : i%2 = 0
    · simp [pick,h,h',Nat.not_lt.mpr hi,show ¬ d < i+1 by omega,hu,show (i+1)%2 ≠ 0 by omega] at hx hy
      exact Prod.ext hx hy
    · simp [pick,h,h',Nat.not_lt.mpr hi,show ¬ d < i+1 by omega,hu,show (i+1)%2 = 0 by omega] at hx hy
      exact Prod.ext hy hx
  · have h₁ := congrArg Fin.val h
    have h₂ := congrArg Fin.val h'
    simp only [posval] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega

lemma edge_cost [NeZero b] (hd : 2 ≤ d) (ho : Odd (d+1))
    (z : ℕ) {r : ℝ} (hc : Covered (graph d b z) true r) : (b:ℝ)^2 ≤ r := by
  obtain ⟨c,F,hF,cover⟩ := hc
  have hit (a : Fin b × Fin b) : ∃ e ∈ F, ∃ i ≤ d,
      s(e.1,e.2) = s(vertex d z i a,vertex d z (i+1) a) := by
    let f (i : ℕ) := c (vertex d z i a)
    have mono : ∃ i ≤ d, f i = f (i+1) := by
      by_contra! hn
      have alt (i : ℕ) (hi : i ≤ d+1) : f i = f 0 ↔ i%2 = 0 := by
        induction i with
        | zero => simp
        | succ i ih =>
          have := ih (by omega)
          have := hn i (by omega)
          omega
      have h : f (d+1) = f 0 := by
        have h₁ : d ≠ 0 := by omega
        simp [f,vertex,pt,pick,pos,h₁.symm]
      rw [Nat.odd_iff] at ho
      have := (alt _ le_rfl).mp h
      omega
    obtain ⟨i,hi,he⟩ := mono
    have adj : (graph d b z).Adj (vertex d z i a) (vertex d z (i+1) a) := by
      refine (fromEdgeSet_adj _).mpr ⟨⟨i,hi,_,_,rfl⟩,?_⟩
      intro eq
      have h := congrArg (phase (d:=d) (b:=b) (z:=z)) eq
      by_cases hu : i+1 ≤ d <;> simp [phase,vertex,pt,pos,hi,hu] at h; omega
    rcases cover _ _ adj he with h | h
    · exact ⟨_,h,i,hi,rfl⟩
    · exact ⟨_,h,i,hi,Sym2.eq_swap⟩
  choose e he hi using hit
  have hl : #(univ : Finset (Fin b × Fin b)) ≤ #F := by
    apply card_le_card_of_injOn e (fun a _ => he a)
    intro a _ c _ eq
    obtain ⟨i,h₁,h₂⟩ := hi a
    obtain ⟨j,h₃,h₄⟩ := hi c
    rw [eq] at h₂
    exact unique hd ho h₁ h₃ (h₂.symm.trans h₄)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at hl
  exact le_trans (by rw [sq]; exact_mod_cast hl : (b:ℝ)^2 ≤ (#F:ℝ)) hF

end Blowup

def OddLong {V : Type} (G : SimpleGraph V) (g : ℝ) :=
  ∀ v : V, ∀ p : G.Walk v v, p.IsCycle → Odd p.length → g ≤ p.length

theorem edge_lower (n : ℕ) (ε : ℝ) (hp : 0 < ε) (hu : ε ≤ 1/4) (hn : 2 ≤ ε*n) :
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ OddLong G (ε*n) ∧
      ∀ r, Covered G true r → 1/(16*ε^2) ≤ r := by
  obtain ⟨d,ho,hl,hh⟩ := chooseOdd (ε*n) (by positivity)
  have hd : 2 ≤ d := by
    have h : 1 ≤ (d:ℝ) := by linarith
    have h' : 1 ≤ d := by exact_mod_cast h
    rw [Nat.odd_iff] at ho
    omega
  let b := n/(d+1)
  let z := n-(d+1)*b
  have hb : 1/(4*ε) ≤ (b:ℝ) := by
    have h : (n:ℝ) < ((d:ℝ)+1)*(b+1:ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by omega : 0 < d+1)
    have h' : (d:ℝ)+1 ≤ 2*ε*n := by linarith
    have h'' : (n:ℝ)*1 < (n:ℝ)*(2*ε*((b:ℝ)+1)) := by
      linarith [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (b:ℝ)+1)]
    have hn' : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < ε*n) hp.le
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*ε)).mpr
    linarith [lt_of_mul_lt_mul_left h'' hn'.le]
  have hb' : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb
  have : NeZero b := ⟨(show 0 < b by exact_mod_cast hb').ne'⟩
  refine ⟨Blowup.Space d b z,inferInstance,Blowup.graph d b z,?_,?_,?_⟩
  · have h : (d+1)*b ≤ n := Nat.mul_div_le _ _
    simp [Blowup.Space,z]
    omega
  · intro v p _ h
    exact hl.trans (by exact_mod_cast Blowup.odd_length p h)
  · intro r h
    refine le_trans ?_ (Blowup.edge_cost hd ho z h)
    convert pow_le_pow_left₀ (by positivity) hb 2 using 1
    rw [div_pow]
    ring

end MasterThesis.LowerBound
