module
public import ChapterTwo.Codegree
public import ChapterTwo.LinearCore
public import ChapterTwo.Section2_4.Blowup
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k n d h : ℕ}

def common (G : SimpleGraph V) (x y : V) := #(G.neighborFinset x ∩ G.neighborFinset y)

/-- Fix the first vertex, then choose the opposite vertex and two distinct common neighbours. -/
def fourAt (G : SimpleGraph V) (x : V) :=
  ∑ y ∈ univ.erase x, common G x y * (common G x y - 1)

def orderedFours (G : SimpleGraph V) := ∑ x, fourAt G x

lemma paths_lower {S : Finset V} (hs : CoreSet G d S) {x : V} (hx : x ∈ S) :
    (d+1)*d ≤ ∑ y ∈ S.erase x, common G x y := by
  apply le_trans (Nat.mul_le_mul_right d (hs.2 x hx))
  rw [← smul_eq_mul,← sum_const]
  refine le_trans (b:=∑ w ∈ row G S x, #((S.erase x).bipartiteAbove G.Adj w)) ?_ ?_
  · apply sum_le_sum
    intro w hw
    have hd := hs.2 w (mem_filter.mp hw).1
    have he : x ∈ row G S w := mem_filter.mpr ⟨hx,(mem_filter.mp hw).2.symm⟩
    have le : d ≤ #((row G S w).erase x) := by rw [card_erase_of_mem he]; omega
    apply le.trans
    apply card_le_card
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,(mem_filter.mp hz).1⟩,(mem_filter.mp hz).2⟩
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply sum_le_sum
  intro y _
  apply card_le_card
  intro w hw
  obtain ⟨hw,e⟩ := mem_filter.mp hw
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2,
    (mem_neighborFinset _ _ _).mpr e.symm⟩

omit [Fintype V] in
lemma collisions (T : Finset V) (f : V → ℕ) {D : ℕ} (hd : D ≤ ∑ y ∈ T, f y) :
    D^2 ≤ #T*((∑ y ∈ T, f y * (f y - 1)) + D) := by
  let A := ∑ y ∈ T, f y
  let C := ∑ y ∈ T, f y * (f y - 1)
  have cs : A^2 ≤ #T*(C+A) := by
    have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) f
    have eq : C+A = ∑ y ∈ T, f y ^ 2 := by
      unfold C A
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases f i <;> simp
      ring
    rw [eq]
    simpa [A] using h
  change D ≤ A at hd
  change D^2 ≤ #T*(C+D)
  rcases le_total D #T with le|le
  · exact (show D^2 ≤ #T*D by rw [sq]; exact Nat.mul_le_mul_right D le).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · have h : #T*A + D^2 ≤ #T*D + A^2 := by
      have t : 0 ≤ ((A:ℤ)-D)*((A:ℤ)+D-#T) :=
        mul_nonneg (by omega) (by omega)
      zify
      linarith only [t]
    linarith only [h,cs]

lemma core_fours {S : Finset V} (hs : CoreSet G d S) :
    ((d+1)*d)^2 ≤ (∑ x ∈ S, fourAt G x) + #S*((d+1)*d) := by
  let D := (d+1)*d
  have each (x : V) (hx : x ∈ S) : D^2 ≤ #S*(fourAt G x+D) := by
    apply (collisions _ _ (paths_lower hs hx)).trans
    apply Nat.mul_le_mul (card_le_card (erase_subset _ _))
    exact Nat.add_le_add (sum_le_sum_of_subset (erase_subset_erase _ (subset_univ _))) le_rfl
  have h := sum_le_sum each
  rw [sum_const,smul_eq_mul,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (card_pos.mpr hs.1)

lemma packed_fours {U : Finset V} (hp : Packs G d h U) :
    h*((d+1)*d)^2 ≤ (∑ x ∈ U, fourAt G x) + #U*((d+1)*d) := by
  induction h generalizing U with
  | zero => simp
  | succ h ih =>
    obtain ⟨S,sub,hs,rest⟩ := hp
    rw [Nat.succ_mul]
    apply (Nat.add_le_add (ih rest) (core_fours hs)).trans
    rw [add_add_add_comm,← add_mul,card_sdiff_add_card_eq_card sub,
      sum_sdiff sub]

theorem four_bound (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (cost : allowance k (Fintype.card V) d h)
    (lim : orderedFours G + Fintype.card V*((d+1)*d) < (h+1)*((d+1)*d)^2) : Sharp G k := by
  apply packing_bound hk hg cost
  intro hp
  exact lim.not_ge (by simpa only [orderedFours,card_univ] using packed_fours hp)

lemma four_scale {g C : ℕ} (hg : 0 < g) (hn : 4000*g ≤ n)
    (lim : 400000*g^3*C ≤ n^4) :
    let d := n/(10*g)+1
    let D := (d+1)*d
    C + n*D < (g/20+1)*D^2 := by
  intro d D
  have hd : n < 10*g*d := Nat.lt_mul_div_succ n (by positivity : 0 < 10*g)
  have hs : n^2 ≤ 100*g^2*D := by
    apply (Nat.pow_le_pow_left hd.le 2).trans
    unfold D
    nlinarith only [Nat.zero_le (g^2*d)]
  have big : 40*n ≤ g*D := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hs,Nat.mul_le_mul_right n hn]
  have few : 40*C ≤ g*D^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < g^3 by positivity)
    linarith only [lim,Nat.pow_le_pow_left hs 2]
  have hp : 0 < D := by unfold D d; positivity
  have hh := (Nat.mul_lt_mul_right (show 0 < D^2 by positivity)).mpr
    (Nat.lt_mul_div_succ g (by decide : 0 < 20))
  linarith only [few,Nat.mul_le_mul_right D big,hh]

theorem few_fours (hk : 221 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hn : 4000*(2*k+1) ≤ Fintype.card V)
    (lim : 400000*(2*k+1)^3*orderedFours G ≤ (Fintype.card V)^4) : Sharp G k :=
  four_bound (by omega) hg (large_allowance hk (by omega)) (four_scale (by omega) hn lim)

def outer (G : SimpleGraph V) (v : V) (k : ℕ) :=
  innerSet G v (k+1) \ innerSet G v (2*((2*k+1+15)/16))

def outerFours (G : SimpleGraph V) (v : V) (k : ℕ) :=
  ∑ x ∈ outer G v k, fourAt G x

lemma many_outer (hk : 221 ≤ 2*k+1) (hn : Fintype.card V ≤ n)
    (hs : 4000*(2*k+1) ≤ n) {v : V} (hb : Fast G v k n) :
    n^4 < 400000*(2*k+1)^3*outerFours G v k := by
  by_contra! few
  have pack := packed_shells (by omega) hn (large_allowance hk (by omega)) hb
  have le : #(outer G v k) ≤ n := (card_le_univ _).trans hn
  exact (four_scale (by omega) hs few).not_ge
    ((packed_fours pack).trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ le)))

/-- A single induced subgraph witnesses all the obstructions at the original order. -/
theorem residual (hk : 221 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hs : 4000*(2*k+1) ≤ Fintype.card V) (bad : ¬Sharp G k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧ Nonempty (H ↪g G) ∧
      OddGirthAtLeast H (2*k+1) ∧ ¬Sharp H k ∧ Expands H k (Fintype.card V) ∧
      (¬∃ f : W → Fin (2*(2*k)), Ladder.Valid H f) ∧
      ∀ v, Fast H v k (Fintype.card V) ∧
        7*(2*k+1) < 100*#(radii H v k (Fintype.card V)) + 250 ∧
        (∀ d h, allowance k (Fintype.card V) d h → Packs H d (h+1) (outer H v k)) ∧
        (Fintype.card V)^4 < 400000*(2*k+1)^3*outerFours H v k := by
  unfold Sharp budget at bad
  rw [div_pow,sq (Fintype.card V:ℝ)] at bad
  obtain ⟨X,i,J,ne,⟨e⟩,hh,done,he⟩ := linear_witness hg le_rfl bad
  have fast := expand_fast he hh
  have le := Fintype.card_le_of_injective e e.injective
  refine ⟨X,i,J,ne,⟨e⟩,hh,done,he,?_,fun v => ⟨fast v,many_radii (by omega) (fast v) le,
    fun d h cost => packed_shells (by omega) le cost (fast v),many_outer hk le hs (fast v)⟩⟩
  rintro ⟨f,hf⟩
  exact done (mapped (by omega) hf)

theorem unit_bound {ε : ℝ} (hp : 0 < ε) (hx : 221 ≤ ε * Fintype.card V)
    (hg : LowerBound.OddLong G (ε * Fintype.card V))
    (sparse : (∃ μ : ℕ, 0 < μ ∧ CodegreeBound G μ ∧ 1010*ε*μ ≤ 1) ∨
      (4040*ε ≤ 1 ∧ 412500*ε^3*orderedFours G ≤ Fintype.card V)) :
    Covered G true (1/ε^2) := by
  let n := Fintype.card V
  let t := ⌈(ε*n-1)/2⌉₊
  let g := 2*t+1
  have ge : ε*n ≤ g := by
    unfold g
    push_cast
    linarith [show (ε*n-1)/2 ≤ t from Nat.le_ceil _]
  have h0 : 221 ≤ ε*n := hx
  have ht : 221 ≤ 2*t+1 := by exact_mod_cast h0.trans ge
  have le : (g:ℝ) ≤ 1.01*ε*n := by
    have hh : (t:ℝ) < (ε*n-1)/2+1 := Nat.ceil_lt_add_one (by linarith)
    unfold g
    push_cast
    linarith
  have odd : OddGirthAtLeast G (2*t+1) := by
    intro v w hw ho
    have h := hg v w hw ho
    obtain ⟨k,hk⟩ := ho
    rw [hk] at h
    push_cast at h
    have hki : t ≤ k := Nat.ceil_le.mpr (by unfold n; linarith)
    omega
  have result : Sharp G t := by
    rcases sparse with ⟨μ,hm,hc,small⟩|⟨he,small⟩
    · apply bounded_codegree (by omega) odd hm hc
      right
      refine ⟨ht,?_⟩
      have hs : 1000*(g:ℝ)*μ ≤ n := by
        linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) n),
          mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) μ)]
      exact_mod_cast hs
    · apply few_fours ht odd
      · have hs : 4000*(g:ℝ) ≤ n := by
          linarith only [le,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)]
        exact_mod_cast hs
      have hs : 400000*(g:ℝ)^3*orderedFours G ≤ (n:ℝ)^4 := by
        have ha := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3) (Nat.cast_nonneg (α:=ℝ) (orderedFours G))
        change 412500*ε^3*orderedFours G ≤ n at small
        have hb := mul_le_mul_of_nonneg_right small (show 0 ≤ (n:ℝ)^3 by positivity)
        linarith only [ha,hb,show 0 ≤ (n:ℝ)^4 by positivity]
      exact_mod_cast hs
  apply Covered.weaken result
  change ((n:ℝ)/g)^2 ≤ _
  rw [← one_pow 2,← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_iff₀ (by unfold g; positivity) hp).mpr (by linarith)) _

end MasterThesis.Layers.Bridge
