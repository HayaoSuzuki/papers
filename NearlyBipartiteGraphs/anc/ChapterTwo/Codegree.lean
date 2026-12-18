module
public import ChapterTwo.Annulus
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k n d h μ : ℕ}

def CodegreeBound (G : SimpleGraph V) (μ : ℕ) :=
  ∀ x y : V, x ≠ y → #(G.neighborFinset x ∩ G.neighborFinset y) ≤ μ

omit [Fintype V] in
def seconds (G : SimpleGraph V) (S : Finset V) (x : V) :=
  S.filter fun z => ∃ w ∈ row G S x, G.Adj w z

lemma count_seconds (hc : CodegreeBound G μ) {S : Finset V}
    (hs : CoreSet G d S) {x : V} (hx : x ∈ S) :
    (d+1)*d + μ ≤ #(seconds G S x)*μ := by
  let T := (seconds G S x).erase x
  have h : #(row G S x)*d ≤ #T*μ := by
    apply card_mul_le_card_mul G.Adj
    · intro w hw
      have hdeg := hs.2 w (mem_filter.mp hw).1
      have le : d ≤ #((row G S w).erase x) := by
        rw [card_erase_of_mem (show x ∈ row G S w from
          mem_filter.mpr ⟨hx,(mem_filter.mp hw).2.symm⟩)]
        omega
      apply le.trans
      apply card_le_card
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hz,w,hw,e⟩⟩,e⟩
    · intro z hz
      apply le_trans _ (hc x z (mem_erase.mp hz).1.symm)
      apply card_le_card
      intro w hw
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2,
        (mem_neighborFinset _ _ _).mpr e.symm⟩
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.zero_le d |>.trans_lt (hs.2 x hx))
  have he : #T+1 = #(seconds G S x) :=
    card_erase_add_one (mem_filter.mpr ⟨hx,w,hw,(mem_filter.mp hw).2.symm⟩)
  rw [← he,add_mul #T,one_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_right d (hs.2 x hx)).trans h) le_rfl

lemma core_order (hk : 7 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hc : CodegreeBound G μ) {S : Finset V} (hs : CoreSet G d S) :
    2*((d+1)*d + μ) ≤ #S*μ := by
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_le d |>.trans_lt (hs.2 x hx))
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  have dis : Disjoint (seconds G S x) (seconds G S y) := by
    rw [Finset.disjoint_left]
    intro z ha hb
    obtain ⟨_,a,ha,az⟩ := mem_filter.mp ha
    obtain ⟨_,b,hb,bz⟩ := mem_filter.mp hb
    let w : G.Walk x x := cons e (cons (mem_filter.mp hb).2
      (cons bz (cons az.symm (cons (mem_filter.mp ha).2.symm nil))))
    have len : w.length = 5 := by simp [w]
    obtain ⟨u,c,cyc,odd,le⟩ := oddCycleOfClosedWalk w (by rw [len]; decide)
    have := hg u c cyc odd
    omega
  have le : #(seconds G S x ∪ seconds G S y) ≤ #S :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at le
  rw [two_mul]
  exact (add_le_add (count_seconds hc hs hx) (count_seconds hc hs hy)).trans
    (by rw [← add_mul]; exact Nat.mul_le_mul_right _ le)

lemma pack_order (hk : 7 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hc : CodegreeBound G μ) {U : Finset V} (hp : Packs G d h U) :
    h*(2*((d+1)*d + μ)) ≤ #U*μ := by
  induction h generalizing U with
  | zero => simp
  | succ h ih =>
    obtain ⟨S,sub,hs,rest⟩ := hp
    rw [Nat.succ_mul]
    apply (Nat.add_le_add (ih rest) (core_order hk hg hc hs)).trans
    rw [← add_mul,card_sdiff_add_card_eq_card sub]

theorem codegree_bound (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hc : CodegreeBound G μ) (cost : allowance k (Fintype.card V) d h)
    (lim : Fintype.card V*μ < (h+1)*(2*((d+1)*d + μ))) : Sharp G k := by
  apply packing_bound hk hg cost
  intro hp
  exact lim.not_ge (by simpa only [card_univ] using pack_order (by omega) hg hc hp)

lemma scale_order {g c m : ℕ} (hc : 0 < c) (hm : 0 < m) (hg : 0 < g)
    (low : m*c^2*g*μ ≤ 2*n) :
    n*μ < (g/m+1)*(2*((n/(c*g)+1+1)*(n/(c*g)+1) + μ)) := by
  let d := n/(c*g)+1
  let h := g/m
  have hd : n < c*g*d := Nat.lt_mul_div_succ n (by positivity : 0 < c*g)
  have hh : g < m*(h+1) := Nat.lt_mul_div_succ g hm
  have hsq : n^2 < (c*g*d)^2 := Nat.pow_lt_pow_left hd (by decide)
  have h1 := Nat.mul_le_mul_right (n*g) low
  have h2 := (Nat.mul_lt_mul_right hg).mpr hsq
  have h3 := (Nat.mul_lt_mul_right (show 0 < c^2*g^2*d^2 by unfold d; positivity)).mpr hh
  apply Nat.lt_of_mul_lt_mul_left (a:=m*c^2*g^2)
  change m*c^2*g^2*(n*μ) < m*c^2*g^2*((h+1)*(2*((d+1)*d+μ)))
  have h4 := Nat.mul_le_mul_left (m*c^2*g^2*(h+1)*2) (show d^2 ≤ (d+1)*d+μ by
    rw [sq,add_mul d,one_mul]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  linarith only [h1,h2,h3,h4]

lemma small_allowance (hk : 41 ≤ 2*k+1) (hn : 2352*(2*k+1) ≤ n) :
    allowance k n (n/(14*(2*k+1))+1) ((2*k+1)/24) := by
  let g := 2*k+1
  have room : 36*g + 100*(5+4*((g+15)/16)+4*(g/24)) ≤ 100*(2*k) := by
    unfold g
    omega
  change 2352*g ≤ n at hn
  unfold allowance
  change 5*g^2*(n/(14*g)+1) + (5+4*((g+15)/16)+4*(g/24))*n ≤ 2*k*n
  linarith only [Nat.mul_le_mul_right n room, Nat.mul_le_mul_left g hn,
    Nat.mul_le_mul_left g (Nat.mul_div_le n (14*g)), Nat.zero_le (g^2)]

lemma large_allowance (hk : 221 ≤ 2*k+1) (hn : 1000*(2*k+1) ≤ n) :
    allowance k n (n/(10*(2*k+1))+1) ((2*k+1)/20) := by
  let g := 2*k+1
  have room : 505*g + 1000*(5+4*((g+15)/16)+4*(g/20)) ≤ 1000*(2*k) := by
    unfold g
    omega
  change 1000*g ≤ n at hn
  unfold allowance
  change 5*g^2*(n/(10*g)+1) + (5+4*((g+15)/16)+4*(g/20))*n ≤ 2*k*n
  linarith only [Nat.mul_le_mul_right n room, Nat.mul_le_mul_left g hn,
    Nat.mul_le_mul_left g (Nat.mul_div_le n (10*g))]

theorem bounded_codegree (hk : 41 ≤ 2*k+1) (hg : OddGirthAtLeast G (2*k+1))
    (hm : 0 < μ) (hc : CodegreeBound G μ)
    (low : 2352*(2*k+1)*μ ≤ Fintype.card V ∨
      221 ≤ 2*k+1 ∧ 1000*(2*k+1)*μ ≤ Fintype.card V) : Sharp G k := by
  rcases low with hs|⟨hl,hs⟩
  · have hn := (Nat.le_mul_of_pos_right _ hm).trans hs
    apply codegree_bound hk hg hc (small_allowance hk hn)
    apply scale_order (by decide) (by decide) (by omega)
    linarith only [hs]
  · have hn := (Nat.le_mul_of_pos_right _ hm).trans hs
    apply codegree_bound hk hg hc (large_allowance hl hn)
    apply scale_order (by decide) (by decide) (by omega)
    linarith only [hs]

end MasterThesis.Layers.Bridge
