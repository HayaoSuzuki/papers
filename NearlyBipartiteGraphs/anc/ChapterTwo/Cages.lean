module
public import ChapterTwo.QuaternionGraph
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic.Quaternion
open SimpleGraph Finset
open scoped Classical

section Packing
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (G : SimpleGraph X) (f : (Fin n × X) ↪ Y)

/-- Disjoint copies on the image of an embedding, with all other vertices isolated. -/
def copies : SimpleGraph Y where
  Adj a b := ∃ i x y, f (i,x) = a ∧ f (i,y) = b ∧ G.Adj x y
  symm := by
    constructor
    rintro a b ⟨i,x,y,hx,hy,e⟩
    exact ⟨i,y,x,hy,hx,e.symm⟩
  loopless := by
    constructor
    rintro a ⟨i,x,y,hx,hy,e⟩
    exact e.ne (congrArg Prod.snd (f.injective (hx.trans hy.symm)))

omit [Fintype X] [Fintype Y] in
lemma adjacent {i : Fin n} {x : X} {v : Y} (e : (copies G f).Adj (f (i,x)) v) :
    ∃ y, v = f (i,y) ∧ G.Adj x y := by
  obtain ⟨i',x',y,hx,rfl,ha⟩ := e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (f.injective hx)
  exact ⟨y,rfl,ha⟩

lemma degree_at (i : Fin n) (x : X) :
    (copies G f).degree (f (i,x)) = G.degree x := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  have he : (copies G f).neighborFinset (f (i,x)) =
      (G.neighborFinset x).image (fun y => f (i,y)) := by
    ext v
    rw [mem_neighborFinset,mem_image]
    constructor
    · intro e
      obtain ⟨y,rfl,ha⟩ := adjacent G f e
      exact ⟨y,(mem_neighborFinset _ _ _).mpr ha,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨i,x,y,rfl,rfl,(mem_neighborFinset _ _ _).mp hy⟩
  rw [he,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (f.injective h)).2)]

lemma pack_degree (hd : ∀ x, G.degree x = 3) :
    Subcubic (copies G f) ∧ 3 * (n * Fintype.card X) ≤ 2 * #(copies G f).edgeFinset := by
  constructor
  · intro v
    by_cases hv : v ∈ (copies G f).support
    · obtain ⟨_,⟨i,x,y,rfl,_,_⟩⟩ := (mem_support _).mp hv
      rw [degree_at,hd]
    · rw [(degree_eq_zero_iff_notMem_support _ _).mpr hv]
      decide
  · rw [← sum_degrees_eq_twice_card_edges]
    have eq : ∑ v ∈ univ.image f, (copies G f).degree v = 3 * (n * Fintype.card X) := by
      rw [sum_image f.injective.injOn]
      have he (z : Fin n × X) : (copies G f).degree (f z) = 3 := by
        obtain ⟨i,x⟩ := z
        rw [degree_at,hd]
      simp [he,mul_comm]
    rw [← eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

omit [Fintype X] [Fintype Y] in
lemma project {a b : Y} (w : (copies G f).Walk a b) (i : Fin n) (x : X)
    (hx : a = f (i,x)) :
    ∃ y, b = f (i,y) ∧ ∃ u : G.Walk x y,
      u.edges.map (Sym2.map (fun t => f (i,t))) = w.edges := by
  induction w generalizing x with
  | nil => exact ⟨x,hx,.nil,rfl⟩
  | @cons a b c h w ih =>
    subst a
    obtain ⟨z,hz,ha⟩ := adjacent G f h
    obtain ⟨y,hy,u,hu⟩ := ih z hz
    refine ⟨y,hy,.cons ha u,?_⟩
    rw [Walk.edges_cons,Walk.edges_cons,List.map_cons,hu]
    subst b
    rfl

omit [Fintype X] [Fintype Y] in
lemma pack_thin (k : ℕ) (hl : ∀ x, ∀ w : G.Walk x x, w.IsTrail → 0 < w.length → k ≤ w.length) :
    Thin (copies G f) k := by
  intro H inst hH hs a w hw
  have ht := hw.isTrail.length_le_card_edgeFinset
  have ha : ∃ b, H.Adj a b := by
    exact ⟨_,w.adj_snd hw.not_nil⟩
  obtain ⟨b,e⟩ := ha
  obtain ⟨i,x,_,hx,_,_⟩ := hH e
  let w' := w.map (Hom.ofLE hH)
  obtain ⟨y,hy,u,hu⟩ := project G f w' i x hx.symm
  obtain rfl := (Prod.mk.inj (f.injective (hx.trans hy))).2
  have hu' : u.IsTrail := by
    rw [Walk.isTrail_def]
    apply List.Nodup.of_map (Sym2.map (fun t => f (i,t)))
    rw [hu]
    exact (hw.isTrail.map (f:=Hom.ofLE hH) Function.injective_id).edges_nodup
  have hlen : u.length = w.length := by
    have hh := congrArg List.length hu
    simpa [Walk.length_edges,w',Walk.length_map] using hh
  have hh := hl x u hu' (by rw [hlen]; exact lt_of_lt_of_le (by decide) hw.three_le_length)
  omega

end Packing

theorem packed : CageInput := by
  refine ⟨1536,?_⟩
  intro m k hk
  let j := (k+2)/3
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(j+1)) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have h : 2 < p := by
    rw [pow_succ] at hl
    have hpos : 0 < 2^j := by positivity
    omega
  let d := Fintype.card (Point p)
  have hd : 0 < d := Fintype.card_pos
  have hb : d ≤ 1024*2^k := by
    calc
      d ≤ 4*p^3 := card_bound
      _ ≤ 4*(2*2^(j+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = 256*2^(j*3) := by rw [pow_succ, pow_mul]; ring
      _ ≤ 256*2^(k+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (by unfold j; omega))
      _ = _ := by rw [pow_add]; ring
  let n := 5000*m/d
  have hc : Fintype.card (Fin n × Point p) ≤ Fintype.card (Fin (5000*m)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.div_mul_le_self _ _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨hs,he⟩ := pack_degree (graph h) f (regular h)
  refine ⟨copies (graph h) f,hs,pack_thin _ _ _ (long h hl),?_⟩
  have hr : 5000*m < n*d + d := by
    have ha := Nat.mod_add_div (5000*m) d
    have hm := Nat.mod_lt (5000*m) hd
    rw [mul_comm n d]
    unfold n
    omega
  change 3*(n*d) ≤ _ at he
  omega

theorem vertex_lower : Lower 0.1165 := from_cages packed

end MasterThesis.LowerBound.Cubic.Quaternion
