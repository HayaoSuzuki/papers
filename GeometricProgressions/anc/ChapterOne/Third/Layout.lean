module
public import ChapterOne.Third.Band
import Mathlib.Tactic.Positivity

/-! Disjoint exchanges for three groups of diagonals. The auxiliary
indices are chosen outside the set of last horizontal starts. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Third
open Finset Strips
variable {d X a n b r c J i j l s : ℕ}

structure Layout (d X a : ℕ) where
  row : ℕ → ℕ
  col : ℕ → ℕ
  busy : ∀ i j, Last d X i j → col i = j
  vertical : ∀ i, ¬Busy d X i → col i = d ∨
    (i + col i + col i/2 ≥ 418*a ∧ col i < 369*a-1)
  horizontal : ∀ j, row j = d ∨
    (10*a ≤ j ∧ j < 369*a-1 ∧ col j = d ∧
      ((row j ≤ d ∧ d ≤ row j+j) ∨
        ∃ i < 369*a-1, col i = j ∧ d ≤ row j ∧ row j ≤ d+i+1))
  low : ∀ s < a, ∃ j, 10*a ≤ j ∧ j < 369*a-1 ∧ row j+j = d+s
  high : ∀ s, 369*a-1 ≤ s → s < 418*a →
    ∃ j, 200*a ≤ j ∧ j < 369*a-1 ∧ row j+j = d+s
  fourth : ∀ s, 2*s < 3*a →
    ∃ j, 360*a ≤ j ∧ j < 369*a-1 ∧ row j+2*j = 2*d+s

private def L (a u : ℕ) :=
  if u ≤ 49*a then 64*a-6+3*u else 358*a+3*(u-(49*a+1))
private def R (a u : ℕ) :=
  if u ≤ 49*a then 358*a-3-3*u else 363*a+3*(u-(49*a+1))
private def rightX (d a u j : ℕ) :=
  if u ≤ 49*a then d+(369*a-1+u)-j else 2*d+(u-(49*a+1))-2*j

private def valid (a u : ℕ) := 2*u < 2*(49*a+1)+3*a

set_option maxHeartbeats 600000 in
theorem layout_exists (ha : 1000 ≤ a) (hd : 1000*a ≤ d) (hd' : d < 1000*a+1000)
    (X : ℕ) : Nonempty (Layout d X a) := by
  classical
  choose f hf using gap d X
  let l := fun u => f (L a u)
  let r := fun u => f (R a u)
  let z := fun s => f (10*a+3*s)
  have iv (u v) (e : f u = f v) : u < v+3 ∧ v < u+3 := by
    have := hf u
    have := hf v
    omega
  have il (u v) (hu : valid a u) (hv : valid a v) (e : l u = l v) : u = v := by
    have := iv _ _ e
    unfold L at *
    unfold valid at *
    split_ifs at * <;> omega
  have ir (u v) (hu : valid a u) (hv : valid a v) (e : r u = r v) : u = v := by
    have := iv _ _ e
    unfold R at *
    unfold valid at *
    split_ifs at * <;> omega
  have sep (u v) (hu : valid a u) (hv : valid a v) (e : l u = r v) : False := by
    have := iv _ _ e
    unfold L R at *
    unfold valid at *
    split_ifs at * <;> omega
  have facts (u) (hu : valid a u) :
      50*a ≤ l u ∧ l u < 369*a-1 ∧ 200*a ≤ r u ∧ r u < 369*a-1 ∧
      418*a ≤ l u + r u + r u/2 ∧
      d ≤ rightX d a u (r u) ∧ rightX d a u (r u) ≤ d+l u+1 := by
    have h := hf (L a u)
    have h' := hf (R a u)
    unfold l r rightX L R
    unfold L at h
    unfold R at h'
    unfold valid at hu
    split_ifs at * <;> omega
  have low (s) (hs : s < a) : 10*a ≤ z s ∧ z s < 13*a := by
    have := hf (10*a+3*s)
    unfold z
    omega
  let col := fun i => if h : Busy d X i then h.choose else
    if g : ∃ u, valid a u ∧ l u = i then r g.choose else d
  let row := fun j => if g : ∃ u, valid a u ∧ r u = j then rightX d a g.choose j else
    if h : ∃ s < a, z s = j then d+h.choose-j else d
  have atL (u) (hu : valid a u) : col (l u) = r u := by
    have g : ∃ v, valid a v ∧ l v = l u := ⟨u,hu,rfl⟩
    rw [show col (l u) = _ from dite_eq_right (hf (L a u)).2.2,dite_eq_left g,
      il _ _ g.choose_spec.1 hu g.choose_spec.2]
  have atR (u) (hu : valid a u) : row (r u) = rightX d a u (r u) := by
    have g : ∃ v, valid a v ∧ r v = r u := ⟨u,hu,rfl⟩
    unfold row
    rw [dite_eq_left g,ir _ _ g.choose_spec.1 hu g.choose_spec.2]
  have keep (u) (hu : valid a u) : col (r u) = d := by
    have g : ¬∃ v, valid a v ∧ l v = r u := by
      rintro ⟨v,hv,e⟩
      exact sep v u hv hu e
    unfold col
    rw [dite_eq_right (hf (R a u)).2.2,dite_eq_right g]
  have atZ (s) (hs : s < a) : row (z s) = d+s-z s ∧ col (z s) = d := by
    have g : ¬∃ v, valid a v ∧ r v = z s := by
      rintro ⟨v,hv,e⟩
      have := facts v hv
      have := low s hs
      omega
    have g' : ¬∃ v, valid a v ∧ l v = z s := by
      rintro ⟨v,hv,e⟩
      have := facts v hv
      have := low s hs
      omega
    have h : ∃ t < a, z t = z s := ⟨s,hs,rfl⟩
    have eq : h.choose = s := by
      have := iv _ _ h.choose_spec.2
      omega
    unfold row col
    rw [dite_eq_right g,dite_eq_left h,eq,dite_eq_right (hf (10*a+3*s)).2.2,dite_eq_right g']
    exact ⟨rfl,rfl⟩
  refine ⟨⟨row,col,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i j e
    have h : Busy d X i := ⟨j,e⟩
    unfold col
    rw [dite_eq_left h]
    exact Last.unique h.choose_spec e
  · intro i h
    by_cases g : ∃ u, valid a u ∧ l u = i
    · obtain ⟨u,hu,rfl⟩ := g
      rw [atL _ hu]
      have := facts u hu
      exact .inr (by omega)
    left
    unfold col
    rw [dite_eq_right h,dite_eq_right g]
  · intro j
    by_cases g : ∃ u, valid a u ∧ r u = j
    · obtain ⟨u,hu,rfl⟩ := g
      have := facts u hu
      rw [atR _ hu]
      exact .inr ⟨by omega,by omega,keep u hu,.inr ⟨l u,by omega,atL u hu,by omega⟩⟩
    by_cases h : ∃ s < a, z s = j
    · obtain ⟨s,hs,rfl⟩ := h
      have := low s hs
      rw [(atZ s hs).1]
      exact .inr ⟨by omega,by omega,(atZ s hs).2,.inl (by omega)⟩
    left
    unfold row
    rw [dite_eq_right g,dite_eq_right h]
  · intro s hs
    have := low s hs
    refine ⟨z s,by omega,by omega,?_⟩
    rw [(atZ s hs).1]
    omega
  · intro s hs ht
    let u := s-(369*a-1)
    have hu : valid a u := by unfold valid u; omega
    have := facts u hu
    refine ⟨r u,by omega,by omega,?_⟩
    rw [atR _ hu,rightX,ite_eq_left (show u ≤ 49*a by unfold u; omega)]
    unfold u at *
    omega
  · intro s hs
    let u := 49*a+1+s
    have hu : valid a u := by unfold valid u; omega
    have := facts u hu
    have ge : 363*a ≤ r u := by
      apply le_trans _ (hf _).1
      simp [R,u,show ¬49*a+1+s ≤ 49*a by omega]
    refine ⟨r u,by omega,by omega,?_⟩
    rw [atR _ hu,rightX,ite_eq_right (show ¬u ≤ 49*a by unfold u; omega)]
    unfold u at *
    omega

end MasterThesis.Simplex.Third
