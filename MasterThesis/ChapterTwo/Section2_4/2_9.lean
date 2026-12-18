module
public import ChapterTwo.Section2_4.Blowup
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

variable {V : Type} {G : SimpleGraph V}

/-- Exact numbers of vertices or unordered edges that can be deleted
to leave a proper two-coloring. Colors on deleted vertices are ignored. -/
def costs (G : SimpleGraph V) (edge : Bool) : Set ℕ :=
  if edge then {m | ∃ (c : V → Fin 2) (F : Finset (Sym2 V)), #F = m ∧
    (↑F : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ a b, G.Adj a b → s(a,b) ∉ F → c a ≠ c b}
  else {m | ∃ (c : V → Fin 2) (S : Finset V), #S = m ∧
    ∀ a b, G.Adj a b → a ∉ S → b ∉ S → c a ≠ c b}

def X (G : SimpleGraph V) (edge : Bool) := sInf (costs G edge)

theorem upper {edge : Bool} {r : ℝ} (h : Covered G edge r) :
    (X G edge : ℝ) ≤ r ∧ (costs G edge).Nonempty := by
  obtain ⟨c,F,hF,hc⟩ := h
  suffices ∃ m ∈ costs G edge, m ≤ #F by
    obtain ⟨m,hm,h⟩ := this
    exact ⟨(Nat.cast_le.mpr ((Nat.sInf_le hm).trans h)).trans hF,⟨m,hm⟩⟩
  cases edge with
  | false =>
    refine ⟨_,⟨c,F.image Prod.fst,rfl,?_⟩,card_image_le⟩
    intro a b hab ha hb he
    rcases hc a b hab he with h | h
    · exact ha (mem_image_of_mem _ h)
    · exact hb (mem_image_of_mem _ h)
  | true =>
    let T := (F.image Sym2.mk.uncurry).filter (· ∈ G.edgeSet)
    refine ⟨_,⟨c,T,rfl,fun _ h => (mem_filter.mp h).2,?_⟩,(card_filter_le _ _).trans card_image_le⟩
    intro a b hab ha he
    apply ha
    refine mem_filter.mpr ⟨?_,hab⟩
    rcases hc a b hab he with h | h
    · exact mem_image.mpr ⟨(a,b),h,rfl⟩
    · exact mem_image.mpr ⟨(b,a),h,Sym2.eq_swap⟩

lemma lower_v {r : ℝ} (hn : (costs G false).Nonempty) (hh : Hard G r) :
    r ≤ (X G false : ℝ) := by
  have h : X G false ∈ costs G false := Nat.sInf_mem hn
  obtain ⟨c,S,he,hc⟩ := h
  rw [← he]
  exact hh S c hc

lemma lower_e {r : ℝ} (hn : (costs G true).Nonempty)
    (hh : ∀ t, Covered G true t → r ≤ t) : r ≤ (X G true : ℝ) := by
  have h : X G true ∈ costs G true := Nat.sInf_mem hn
  obtain ⟨c,F,he,_,hc⟩ := h
  apply hh
  refine ⟨c,F.image (fun e => e.out),Nat.cast_le.mpr (card_image_le.trans he.le),?_⟩
  intro a b hab heq
  have hf : s(a,b) ∈ F := by by_contra hn; exact hc a b hab hn heq
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a,b)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl (mem_image.mpr ⟨_,hf,Prod.ext h₁ h₂⟩)
  · exact Or.inr (mem_image.mpr ⟨_,hf,Prod.ext h₁ h₂⟩)

def values (n : ℕ) (ε : ℝ) (edge : Bool) : Set ℕ :=
  {m | ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ OddLong G (ε*n) ∧ X G edge = m}

def Bounds (n : ℕ) (ε : ℝ) (edge : Bool) (l u : ℝ) : Prop :=
  ∃ m : ℕ, IsGreatest (values n ε edge) m ∧ l ≤ m ∧ (m:ℝ) ≤ u

lemma extrema {n : ℕ} {ε : ℝ} {edge : Bool} {l u : ℝ}
    (hu : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → OddLong G (ε*n) → Covered G edge u)
    (hl : ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ OddLong G (ε*n) ∧ ((costs G edge).Nonempty → l ≤ (X G edge : ℝ))) :
    Bounds n ε edge l u := by
  obtain ⟨W,inst,H,hw,hg,hh⟩ := hl
  have hm : X H edge ∈ values n ε edge := ⟨W,inst,H,hw,hg,rfl⟩
  have hub : ∀ a ∈ values n ε edge, (a:ℝ) ≤ u := by
    rintro _ ⟨V,i,G,hv,h,rfl⟩
    exact (upper (hu V G hv h)).1
  have hb : BddAbove (values n ε edge) :=
    ⟨⌈u⌉₊,fun _ h => Nat.cast_le.mp ((hub _ h).trans (Nat.le_ceil _))⟩
  have hmax := Nat.sSup_mem ⟨_,hm⟩ hb
  exact ⟨_,⟨hmax,fun _ h => le_csSup hb h⟩,
    (hh (upper (hu W H hw hg)).2).trans (Nat.cast_le.mpr (le_csSup hb hm)),hub _ hmax⟩

/-- Corollary 2.9. Both maxima are attained. Their maximizing graphs
need not be the same. The choice of K is uniform in κ. -/
theorem corollary_2_9 (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 1 < K ∧ ∀ κ : ℝ, 0 < κ →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ n : ℕ, 221 * (log (κ/ε) / ε) ≤ n →
    Bounds n ε false (0.022 * (log (κ/ε) / ε)) ((2+δ)/ε * log (K/ε)) ∧
    Bounds n ε true (1/(16*ε^2)) (36/ε^2) := by
  obtain ⟨K,hK,hup⟩ := theorem_2_4.{0} δ hd
  refine ⟨K,hK,?_⟩
  intro κ hκ
  obtain ⟨ε₀,h₀,hlo⟩ := theorem_2_5 κ hκ
  refine ⟨min ε₀ (min (1/4) (κ/exp 1)),by positivity,?_⟩
  intro ε hp hu n hn
  obtain ⟨he,h⟩ := le_min_iff.mp hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have hlog : 1 ≤ log (κ/ε) := by
    rw [← exp_le_exp,exp_log (by positivity)]
    exact (le_div_iff₀ hp).mpr (by linarith [(le_div_iff₀ (exp_pos 1)).mp h₂])
  have hn' : 2 ≤ ε*n := by
    rw [← mul_div_assoc] at hn
    linarith [(div_le_iff₀ hp).mp hn]
  have htop (V : Type) [Fintype V] (G : SimpleGraph V) (hv : Fintype.card V = n)
      (hg : OddLong G (ε*n)) :=
    hup V G ε hp (by linarith) (by rw [hv]; exact hg)
  constructor
  · apply extrema (fun V _ G hv hg => (htop V G hv hg).1)
    obtain ⟨W,i,H,hw,hg,hh⟩ := hlo ε hp he n hn
    exact ⟨W,i,H,hw,fun v p h _ => hg v p h,fun h => lower_v h hh⟩
  · apply extrema (fun V _ G hv hg => (htop V G hv hg).2)
    obtain ⟨W,i,H,hw,hg,hh⟩ := edge_lower n ε hp h₁ hn'
    exact ⟨W,i,H,hw,hg,fun h => lower_e h hh⟩

end MasterThesis.LowerBound
