module
public import ChapterOne.Simplex.Chains.FullReward
import Mathlib.Tactic.Positivity

/-! Outside prime pairs can be chosen independently on disjoint classes
of smooth multipliers. The finite count is combined before taking limits. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across Filter Topology
variable {M d K : ℕ} {P : Fin K → ℕ × ℕ} {V U : Labels} {x y : ℚ}

def Credit (M d : ℕ) (V : Labels) (x : ℚ) : Prop :=
  ∀ A, GPFree A (d+1) → ∃ f : ℕ → ℕ,
    (∀ n, countA A n + (#(rest M V A n) + f n) ≤ n) ∧
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (weight M * (x : ℝ)))

theorem credit_plan (hs : Schedule M (plan M P))
    (pr : ∀ i, (P i).1.Prime ∧ (P i).2.Prime) (hv : Points M d V) (T : ℕ) :
    Credit M d V (rewardQ d T V (List.ofFn (plan M P))) := by
  intro A hf
  refine ⟨fun n => #(tickets (plan M P) V d n T),fun n => finite hs hv hf n T,?_⟩
  rw [exact_reward,← identify hs pr]
  exact limit hs hv T

lemma restrict_points (hv : Points M d V) (h : U ⊆ V) : Points M d U :=
  ⟨fun l hl => hv.good l (h hl),
   fun l hl m hm => hv.unique l (h hl) m (h hm),fun l hl => hv.quiet l (h hl)⟩

lemma rest_partition (hv : Points M d (V ∪ U)) (dis : Disjoint V U)
    (A : Set ℕ) (n : ℕ) :
    #(rest M V A n) + #(rest M U A n) = #(holes A n) + #(rest M (V ∪ U) A n) := by
  classical
  have hu : rest M V A n ∪ rest M U A n = holes A n := by
    ext z
    simp only [rest,mem_union,mem_filter]
    refine ⟨fun h => h.elim And.left And.left,fun hz => ?_⟩
    by_cases h : Reserved M V n z
    · refine Or.inr ⟨hz,?_⟩
      obtain ⟨a,l,hl,ha,ca,_,ea⟩ := h
      rintro ⟨b,m,hm,_,cb,_,eb⟩
      have h₁ := mem_union_left U hl
      have h₂ := mem_union_right V hm
      have e := parts ha ca cb ⟨16,(hv.good _ h₁).2.2⟩ ⟨16,(hv.good _ h₂).2.2⟩
        (ea.trans eb.symm)
      exact disjoint_left.mp dis hl ((hv.unique _ h₁ _ h₂ e.2).symm ▸ hm)
    · exact Or.inl ⟨hz,h⟩
  have hi : rest M V A n ∩ rest M U A n = rest M (V ∪ U) A n := by
    ext z
    rw [Finset.mem_inter]
    unfold rest
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    unfold Reserved
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨⟨hz,hv'⟩,_,hu'⟩
      refine ⟨hz,?_⟩
      rintro ⟨b,l,hl,hb⟩
      exact hl.elim (fun h => hv' ⟨b,l,h,hb⟩) (fun h => hu' ⟨b,l,h,hb⟩)
    · rintro ⟨hz,h⟩
      refine ⟨⟨hz,?_⟩,hz,?_⟩
      · rintro ⟨b,l,hl,hb⟩
        exact h ⟨b,l,.inl hl,hb⟩
      · rintro ⟨b,l,hl,hb⟩
        exact h ⟨b,l,.inr hl,hb⟩
  rw [← hu,← hi,card_union_add_card_inter]

theorem Credit.add (a : Credit M d V x) (b : Credit M d U y)
    (hv : Points M d (V ∪ U)) (dis : Disjoint V U) : Credit M d (V ∪ U) (x+y) := by
  intro A hf
  obtain ⟨f,hf₁,tf⟩ := a A hf
  obtain ⟨g,hg₁,tg⟩ := b A hf
  refine ⟨fun n => f n + g n,fun n => ?_,?_⟩
  · have hc : countA A n + #(holes A n) = n := by
      unfold countA holes
      rw [card_filter_add_card_filter_not,Nat.card_Ioc,Nat.sub_zero]
    have := rest_partition hv dis A n
    specialize hf₁ n
    specialize hg₁ n
    dsimp only
    omega
  · simp only [Nat.cast_add,add_div,Rat.cast_add,mul_add]
    exact tf.add tg

theorem Credit.upper (a : Credit M d V x) (hm : 0 < M) (hd : 1 < d) (hv : Points M d V) :
    alpha (d+1) ≤ 1 - (weight M * (∑' i, 1 / (W (PrimeSet.tau M (d+1)) i : ℝ)) +
      weight M * (x : ℝ)) := by
  apply uniform (by omega)
  intro A hf
  obtain ⟨f,hf₁,tf⟩ := a A hf
  have eq := PrimeSupport.Limit.optimal_cost hm hd
  have avail (n : ℕ) : ∑ a ∈ seeds M 0 n, PrimeSet.tau M (d+1) (n/a) ≤ #(rest M V A n) := by
    have := restore hv.quiet (PrimeSupport.restrict M hf) n
    have := eq n
    omega
  have ht := threshold_limit hm (PrimeSet.tau_mono M (Nat.succ_pos d))
    (PrimeSet.tau_zero M (Nat.succ_pos d))
    (fun n => (Nat.le_add_left _ _).trans (eq n).le)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.add tf)
  rw [← h.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
    _ (Eventually.of_forall fun n => by positivity)) h.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_sub_iff_add_le,← add_div,← add_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.add_le_add_left (Nat.add_le_add_right (avail n) _) _).trans (hf₁ n)

lemma plan_order (M : ℕ) (P : Fin K → ℕ × ℕ) (i j : Fin K) (lt : i < j) :
    (plan M P i).p * (plan M P i).q ∣ (plan M P j).m := by
  change (P i).1 * (P i).2 ∣ M * ∏ t : Fin j.val, (P (prev j t)).1 * (P (prev j t)).2
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_prod_of_mem (fun t : Fin j.val => (P (prev j t)).1 * (P (prev j t)).2)
    (mem_univ (⟨i.val,lt⟩ : Fin j.val))

def narrow (d : ℕ) (V : Labels) := V.filter fun l => l.2 ≤ min d 4 * l.1
def wide (d : ℕ) (V : Labels) := V.filter fun l => ¬ l.2 ≤ min d 4 * l.1

theorem split_credit {J : ℕ} {R : Fin J → ℕ × ℕ}
    (hv : Points M d V)
    (a : Schedule M (plan M P)) (pa : ∀ i, (P i).1.Prime ∧ (P i).2.Prime)
    (b : Schedule M (plan M R)) (pb : ∀ i, (R i).1.Prime ∧ (R i).2.Prime) (T : ℕ) :
    Credit M d V (rewardQ d T (wide d V) (List.ofFn (plan M P)) +
      rewardQ d T (narrow d V) (List.ofFn (plan M R))) := by
  have eq : wide d V ∪ narrow d V = V := by
    ext l
    simp only [mem_union,wide,narrow,mem_filter]
    tauto
  have dis : Disjoint (wide d V) (narrow d V) :=
    disjoint_left.mpr fun _ h g => (mem_filter.mp h).2 (mem_filter.mp g).2
  have ha := credit_plan a pa (restrict_points hv (show wide d V ⊆ V from filter_subset _ _)) T
  have hb := credit_plan b pb (restrict_points hv (show narrow d V ⊆ V from filter_subset _ _)) T
  have h := ha.add hb (eq.symm ▸ hv : Points M d (wide d V ∪ narrow d V)) dis
  rw [eq] at h
  exact h

end MasterThesis.Simplex.Chains.Lift
