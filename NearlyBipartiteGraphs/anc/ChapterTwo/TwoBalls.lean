module
public import ChapterTwo.AngleCut
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers
open SimpleGraph Finset Real
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A cover by ordered pairs, oriented outwards. -/
def Cut (G : SimpleGraph V) (S : Set V) (r : ℝ) :=
  ∃ F : Finset (V × V), (#F:ℝ) ≤ r ∧ ∀ x y, G.Adj x y → x ∈ S → y ∉ S → (x,y) ∈ F

def row (G : SimpleGraph V) (B : Finset V) (x : V) := B.filter (G.Adj x)

omit [Fintype V] in
lemma row_count (G : SimpleGraph V) (A B : Finset V) (d : ℕ)
    (hd : ∀ x ∈ A, #(row G B x) ≤ d) :
    ∃ F : Finset (V × V), #F ≤ #A*d ∧ ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → (x,y) ∈ F := by
  let f (x : V) := (row G B x).image (fun y => (x,y))
  refine ⟨A.biUnion f,?_,?_⟩
  · apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=A) (f:=fun x => #(f x)) (g:=fun _ => d)
      (fun x hx => card_image_le.trans (hd x hx))
  · intro x hx y hy e
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩,rfl⟩⟩

omit [Fintype V] in
/-- A radius-two ball absorbs enough of either end of the cut to
leave at most one quarter of the full product outside the ball. -/
lemma quarter (G : SimpleGraph V) (A B : Finset V) (v : V) :
    ∃ (w : V) (F : Finset (V × V)), (w ∈ A ∨ w ∈ B ∨ w = v) ∧
      4*#F ≤ #A*#B ∧ ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → y ∉ distanceBall G w 2 → (x,y) ∈ F := by
  by_cases ha : A.Nonempty
  swap
  · exact ⟨v,∅,.inr (.inr rfl),by simp,fun x hx => (ha ⟨x,hx⟩).elim⟩
  by_cases hb : B.Nonempty
  swap
  · exact ⟨v,∅,.inr (.inr rfl),by simp,fun _ _ y hy => (hb ⟨y,hy⟩).elim⟩
  obtain ⟨a,ha,da⟩ := exists_max_image A (fun x => #(row G B x)) ha
  obtain ⟨b,hb,db⟩ := exists_max_image B (fun y => #(row G A y)) hb
  have calcBound (s t u v : ℕ) (hs : 0 < s) (hu : u ≤ s) (he : s*v ≤ t*u) :
      4*((s-u)*v) ≤ s*t := by
    have h1 := Nat.mul_le_mul_left (s-u) he
    have h2 : 4*((s-u)*u) ≤ s*s := by
      have eq : s = (s-u)+u := by omega
      have aux : 4*((s-u)*u) ≤ (s-u+u)*(s-u+u) := by
        have gen (a b : ℕ) : 4*(a*b) ≤ (a+b)*(a+b) := by
          zify
          nlinarith [sq_nonneg ((a:ℤ)-b)]
        exact gen _ _
      rwa [← eq] at aux
    apply Nat.le_of_mul_le_mul_left _ hs
    nlinarith only [h1,Nat.mul_le_mul_right t h2]
  rcases le_total (#B * #(row G A b)) (#A * #(row G B a)) with h|h
  · obtain ⟨F,hF,cover⟩ := row_count G (B \ row G B a) A (#(row G A b))
      (fun y hy => db y (mem_sdiff.mp hy).1)
    refine ⟨a,F.image Prod.swap,.inl ha,?_,?_⟩
    · have hl := (card_image_le (f:=@Prod.swap V V)).trans hF
      have sub : row G B a ⊆ B := filter_subset _ _
      rw [card_sdiff_of_subset sub] at hl
      rw [mul_comm #A]
      exact (Nat.mul_le_mul_left 4 hl).trans (calcBound _ _ _ _ (card_pos.mpr ⟨b,hb⟩)
        (card_le_card sub) h)
    · intro x hx y hy e far
      have hout : y ∉ row G B a := by
        intro h
        have hadj := (mem_filter.mp h).2
        exact far ⟨hadj.reachable,by rw [dist_eq_one_iff_adj.mpr hadj]; decide⟩
      exact mem_image.mpr ⟨(y,x),cover y (mem_sdiff.mpr ⟨hy,hout⟩) x hx e.symm,rfl⟩
  · obtain ⟨F,hF,cover⟩ := row_count G (A \ row G A b) B (#(row G B a))
      (fun x hx => da x (mem_sdiff.mp hx).1)
    refine ⟨b,F,.inr (.inl hb),?_,?_⟩
    · have sub : row G A b ⊆ A := filter_subset _ _
      rw [card_sdiff_of_subset sub] at hF
      exact (Nat.mul_le_mul_left 4 hF).trans (calcBound _ _ _ _ (card_pos.mpr ⟨a,ha⟩)
        (card_le_card sub) h)
    · intro x hx y hy e far
      have hout : x ∉ row G A b := by
        intro h
        have hadj := (mem_filter.mp h).2
        have hh := e.reachable.dist_triangle_right b
        rw [dist_eq_one_iff_adj.mpr hadj,dist_eq_one_iff_adj.mpr e] at hh
        exact far ⟨hadj.reachable.trans e.reachable,hh⟩
      exact cover x (mem_sdiff.mpr ⟨hx,hout⟩) y hy e

def boundary (G : SimpleGraph V) (v : V) (i : ℕ) : ℝ :=
  (#(layer G v i):ℝ) * #(layer G v (i+1))

lemma single (G : SimpleGraph V) (v : V) (i : ℕ) :
    Cut G (distanceBall G v i) (boundary G v i) := costCut true v i

lemma local_cut {m : ℕ} (hm : 20 ≤ m) {w : V} {a : ℝ}
    (hs : size G w (6*m) ≤ Fintype.card V * a^2 / 2) :
    ∃ j : ℕ, 2 ≤ j ∧ j+1 < 6*m ∧
      Cut G (distanceBall G w j) ((0.085*a^2*Fintype.card V/m)^2) := by
  let f (i : ℕ) := size G w (2*i+2)
  have hm' : (20:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have sum : ∑ i ∈ range (3*m-1), (f (i+1)-f i) ≤
      ∑ _ ∈ range (3*m-1), 2*(0.085*a^2*Fintype.card V/m) := by
    rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega)]
    push_cast
    have hf : f (3*m-1) ≤ Fintype.card V * a^2 / 2 := by
      unfold f
      rwa [show 2*(3*m-1)+2 = 6*m by omega]
    refine (sub_le_self _ (show 0 ≤ f 0 from Nat.cast_nonneg _)).trans (hf.trans ?_)
    field_simp
    linarith [show 0 ≤ a^2 * Fintype.card V by positivity,mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ a^2 * Fintype.card V)]
  obtain ⟨r,hr,hh⟩ := exists_le_of_sum_le (show (range (3*m-1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) sum
  replace hr := mem_range.mp hr
  let j := 2*r+2
  have bound : (#(layer G w j):ℝ) + #(layer G w (j+1)) ≤
      2*(0.085*a^2*Fintype.card V/m) := by
    rw [← size_step,← size_step]
    have eq : f (r+1) = size G w (j+1+1) := by unfold f j; congr 1
    rw [eq] at hh
    change size G w (j+1+1) - size G w j ≤ _ at hh
    linarith
  obtain ⟨F,hF,h⟩ := single G w j
  refine ⟨j,by unfold j; omega,by unfold j; omega,F,hF.trans ?_,h⟩
  unfold boundary
  nlinarith [pow_le_pow_left₀ (by positivity) bound 2,
    sq_nonneg ((#(layer G w j):ℝ) - #(layer G w (j+1)))]

lemma two_balls {m : ℕ} (hm : 20 ≤ m) (v : V) {i : ℕ} (hi : i < 34*m)
    {a : ℝ} (hs : ∀ w, size G w (6*m) ≤ Fintype.card V * a^2 / 2) :
    ∃ S, distanceBall G v i ⊆ S ∧ S ⊆ distanceBall G v (40*m-1) ∧
      Cut G S (boundary G v i / 4 + (0.085*a^2*Fintype.card V/m)^2) := by
  obtain ⟨w,F,hw,hF,hcross⟩ := quarter G (layer G v i) (layer G v (i+1)) v
  have hw' : w ∈ distanceBall G v (i+1) := by
    rcases hw with hw|hw|rfl
    · obtain ⟨_,h,e⟩ := mem_filter.mp hw
      exact ⟨h,e.le.trans (Nat.le_succ i)⟩
    · obtain ⟨_,h,e⟩ := mem_filter.mp hw
      exact ⟨h,e.le⟩
    · exact ⟨.rfl,by simp⟩
  obtain ⟨j,hj,hu,T,hT,hcover⟩ := local_cut hm (hs w)
  refine ⟨distanceBall G v i ∪ distanceBall G w j, Set.subset_union_left,?_,F ∪ T,?_,?_⟩
  · rintro x (hx|hx)
    · exact ⟨hx.1,hx.2.trans (by omega)⟩
    · have ht := hx.1.dist_triangle_right v
      have := hw'.2
      have := hx.2
      exact ⟨hw'.1.trans hx.1,by omega⟩
  · have h : 4*(#F:ℝ) ≤ boundary G v i := by unfold boundary; exact_mod_cast hF
    refine (Nat.cast_le.mpr (card_union_le F T)).trans ?_
    rw [Nat.cast_add]
    linarith
  · intro x y e hx hy
    have h1 : y ∉ distanceBall G v i := fun h => hy (.inl h)
    have h2 : y ∉ distanceBall G w j := fun h => hy (.inr h)
    rcases hx with hx|hx
    · obtain ⟨hu,hv⟩ := boundaryEdge hx h1 e
      exact mem_union_left _ (hcross x (mem_filter.mpr ⟨mem_univ _,hx.1,hu⟩) y
        (mem_filter.mpr ⟨mem_univ _,hx.1.trans e.reachable,hv⟩) e
          (fun h => h2 ⟨h.1,h.2.trans hj⟩))
    · exact mem_union_right _ (hcover x y e hx h2)

end MasterThesis.Layers
