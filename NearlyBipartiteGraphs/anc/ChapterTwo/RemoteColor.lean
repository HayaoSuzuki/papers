module
public import ChapterTwo.ShortWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m j q K : ℕ} {C : ℤ → V}
  {S U : Finset V} {f : V → Fin m} {a : V → V}

/-- A vertex with a neighbor in S must use the prescribed neighbor. -/
def Contact (G : SimpleGraph V) (S : Finset V) (x : V) := ∃ y ∈ S, G.Adj x y

def Close (G : SimpleGraph V) (S : Finset V) (x : V) (j : ℕ) :=
  ∃ y ∈ S, ∃ d : ℕ, d ≤ j ∧ Reach G x y d

/-- The walk certificate is unnecessary when the trivial bound of m colors suffices. -/
def Route (G : SimpleGraph V) (S : Finset V) (f : V → Fin m)
    (j : ℕ) (x : V) (c : Fin m → Fin 2) :=
  j < m → ∃ y ∈ S, ∃ d : ℕ, d ≤ j ∧ Reach G x y d ∧ c = fun s => tint s (f y) d

def Plan (G : SimpleGraph V) (S : Finset V) (f : V → Fin m) (a : V → V)
    (j K : ℕ) (U : Finset V) :=
  ∃ (c : V → Fin m → Fin 2) (T : Fin m → Finset (V × V)),
    (∀ x ∈ U, Route G S f j x (c x)) ∧
    (∀ x ∈ U, Contact G S x → ∀ s, c x s = tint s (f (a x)) 1) ∧
    20*(∑ s, #(T s)) ≤ K*#U^2 ∧
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∀ s, c x s = c y s → (x,y) ∈ T s ∨ (y,x) ∈ T s

lemma Plan.mono {k : ℕ} (p : Plan G S f a j K U) (le : j ≤ k) : Plan G S f a k K U := by
  obtain ⟨c,T,r,rest⟩ := p
  refine ⟨c,T,?_,rest⟩
  intro x hx width
  obtain ⟨y,hy,d,hd,w,e⟩ := r x hx (by omega)
  exact ⟨y,hy,d,by omega,w,e⟩

/-- Short projected walks must not wrap around the cycle. -/
def Margin (m q : ℕ) := ∀ j : ℕ, 7*j^2 < 2*m → 4*(q+1)+8*j ≤ m

lemma margin_of_sq (le : 4*(q+1) ≤ m) (sq : 128*m ≤ 7*(m-4*(q+1))^2) :
    Margin m q := by
  intro i hi
  have lt : 7*(8*i)^2 < 7*(m-4*(q+1))^2 := by linarith only [hi,sq]
  have : 8*i < m-4*(q+1) := by
    by_contra! neg
    exact lt.not_ge (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left neg 2))
  omega

lemma Route.errors (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val) {x y : V} {c c' : Fin m → Fin 2}
    {k L : ℕ} (r : Route G S f j x c) (r' : Route G S f k y c') (e : G.Adj x y)
    (lim : L < m → j+1+k ≤ L ∧ 4*(q+1)+j+1+k < m) :
    #(univ.filter fun s => c s = c' s) ≤ L := by
  by_cases lt : L < m
  · obtain ⟨len,span⟩ := lim lt
    obtain ⟨u,hu,l,hl,p,rfl⟩ := r (by omega)
    obtain ⟨v,hv,t,ht,w,rfl⟩ := r' (by omega)
    exact short_cost ho (pins h hg ho (lab _ hu) (lab _ hv)
      ((p.rev.join (one e)).join w) (by omega)) (by omega)
  exact (card_le_univ _).trans ((Fintype.card_fin _).le.trans (by omega))

lemma initial [Fintype V] (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (space : Room m q K)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val)
    (use : ∀ x ∈ U, Contact G S x → a x ∈ S ∧ G.Adj x (a x))
    (near : ∀ x ∈ U, Close G S x 3) : Plan G S f a 3 K U := by
  have pick (x : V) : ∃ c : Fin m → Fin 2, x ∈ U → Route G S f 3 x c ∧
      (Contact G S x → ∀ s, c s = tint s (f (a x)) 1) := by
    by_cases hx : x ∈ U
    swap
    · exact ⟨fun _ => 0,fun h => (hx h).elim⟩
    by_cases c : Contact G S x
    · obtain ⟨hs,e⟩ := use x hx c
      exact ⟨_,fun _ => ⟨fun _ => ⟨a x,hs,1,by decide,one e,rfl⟩,fun _ _ => rfl⟩⟩
    obtain ⟨y,hy,d,le,r⟩ := near x hx
    exact ⟨_,fun _ => ⟨fun _ => ⟨y,hy,d,by omega,r,rfl⟩,fun he => (c he).elim⟩⟩
  choose c hc using pick
  let P (s : Fin m) (z : V × V) := c z.1 s = c z.2 s
  refine ⟨c,fun s => (internal G U).filter (P s),fun x hx => (hc x hx).1,
    fun x hx => (hc x hx).2,?_,?_⟩
  · have le : ∑ s, #((internal G U).filter (P s)) ≤ #(internal G U)*7 := by
      apply incidence
      intro z hz
      obtain ⟨both,e,_⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp both
      have := space.2.1
      exact Route.errors h hg ho lab (hc _ hx).1 (hc _ hy).1 e (by omega)
    linarith only [le,mantel hg (by omega) U,Nat.mul_le_mul_right (#U^2) space.1]
  intro x hx y hy e s eq
  rcases order_edge hx hy e with b|b
  · exact .inl (mem_filter.mpr ⟨b,eq⟩)
  exact .inr (mem_filter.mpr ⟨b,eq.symm⟩)

lemma fill_ball (hg : OddGirthAtLeast G m) (f : V → Fin m)
    {x : V} {d k i : ℕ} (far : ¬Close G S x (i+1)) (near : k < m → Close G S x d)
    {B : Finset V} (safe : i+1+i < m)
    (rad : ∀ y ∈ B, G.Reachable x y ∧ G.dist x y ≤ i) :
    ∃ c : V → Fin m → Fin 2,
      (∀ y ∈ B, ¬Contact G S y ∧ Route G S f (if k < m then d+i else m) y (c y)) ∧
      ∀ y ∈ B, ∀ z ∈ B, G.Adj y z → ∀ s, c y s ≠ c z s := by
  have pick : ∃ (b : Fin m) (l : ℕ), l ≤ d ∧
      (k < m → ∃ w ∈ S, b = f w ∧ Reach G x w l) := by
    by_cases ht : k < m
    · obtain ⟨w,hw,d,hd,p⟩ := near (by omega)
      exact ⟨f w,d,hd,fun _ => ⟨w,hw,rfl,p⟩⟩
    exact ⟨⟨0,by omega⟩,0,by omega,fun h => (ht h).elim⟩
  obtain ⟨b,d,le,cert⟩ := pick
  refine ⟨fun y s => tint s b (d+G.dist x y),?_,?_⟩
  · intro y hy
    obtain ⟨ry,dy⟩ := rad y hy
    have p : Reach G x y (G.dist x y) := ry.exists_walk_length_eq_dist
    constructor
    · rintro ⟨z,hz,e⟩
      exact far ⟨z,hz,_,by omega,p.join (one e)⟩
    intro width
    obtain ⟨w,hw,rfl,wk⟩ := cert (by split at width <;> omega)
    exact ⟨w,hw,G.dist x y+d,by split <;> split at width <;> omega,p.rev.join wk,by rw [Nat.add_comm]⟩
  intro y hy z hz e s eq
  obtain ⟨ry,dy⟩ := rad y hy
  obtain ⟨rz,dz⟩ := rad z hz
  have ne := parity e ry rz hg (by omega)
  have he := congrArg Fin.val eq
  simp only [tint] at he
  omega

lemma add_ball (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    {L k : ℕ} (leK : j ≤ k) (lim : L < m → j+1+k ≤ L ∧ 4*(q+1)+j+1+k < m)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val) {B : Finset V}
    (le : 20*L*#(links G B (U \ B)) + K*#(U \ B)^2 ≤ K*#U^2)
    {b : V → Fin m → Fin 2} (good : ∀ x ∈ B, ¬Contact G S x ∧ Route G S f j x (b x))
    (proper : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → ∀ s, b x s ≠ b y s)
    (rest : Plan G S f a k K (U \ B)) : Plan G S f a k K U := by
  obtain ⟨c,T,path,fix,cost,hit⟩ := rest
  let E := links G B (U \ B)
  let P (s : Fin m) (z : V × V) := b z.1 s = c z.2 s
  have panel : ∑ s, #(E.filter (P s)) ≤ #E*L := by
    apply incidence
    intro z hz
    obtain ⟨both,e⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp both
    exact Route.errors h hg ho lab (good _ hx).2 (path _ hy) e lim
  refine ⟨fun x => if x ∈ B then b x else c x,fun s => E.filter (P s) ∪ T s,?_,?_,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h =>
      intro width
      obtain ⟨y,hy,d,hd,w,rfl'⟩ := (good x h).2 (by omega)
      exact ⟨y,hy,d,by omega,w,rfl'⟩
    next h => exact path _ (mem_sdiff.mpr ⟨hx,h⟩)
  · intro x hx con
    have no : x ∉ B := fun h => (good x h).1 con
    simp only [ite_eq_right no]
    exact fix _ (mem_sdiff.mpr ⟨hx,no⟩) con
  · have bound := sum_le_sum (s:=univ) fun s _ => card_union_le (E.filter (P s)) (T s)
    rw [sum_add_distrib] at bound
    change 20*L*#E + _ ≤ _ at le
    linarith only [bound,panel,le,cost]
  intro x hx y hy e s eq
  dsimp only at eq
  split_ifs at eq with ax ay ay
  · exact (proper x ax y ay e s eq).elim
  · have l : (x,y) ∈ E := mem_filter.mpr
      ⟨mem_product.mpr ⟨ax,mem_sdiff.mpr ⟨hy,ay⟩⟩,e⟩
    exact .inl (mem_union_left _ (mem_filter.mpr ⟨l,eq⟩))
  · have l : (y,x) ∈ E := mem_filter.mpr
      ⟨mem_product.mpr ⟨ay,mem_sdiff.mpr ⟨hx,ax⟩⟩,e.symm⟩
    exact .inr (mem_union_left _ (mem_filter.mpr ⟨l,eq.symm⟩))
  exact (hit _ (mem_sdiff.mpr ⟨hx,ax⟩) _ (mem_sdiff.mpr ⟨hy,ay⟩) e s eq).imp
    (mem_union_right _) (mem_union_right _)

/-- All subsets at one distance scale, with a common bound k on witness lengths. -/
def Stage (G : SimpleGraph V) (S : Finset V) (f : V → Fin m) (a : V → V)
    (d k K : ℕ) :=
  ∀ U : Finset V, (∀ x ∈ U, Contact G S x → a x ∈ S ∧ G.Adj x (a x)) →
    (k < m → ∀ x ∈ U, Close G S x d) → Plan G S f a k K U

lemma advance (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val)
    {p l d k D : ℕ} (lower : Stage G S f a p l K) (pick : Choice m D (d+k) K)
    (hi : D+1 ≤ p) (safe : D+1+D < m) (more : l ≤ k) (size : d+D ≤ k)
    (width : k < m → 4*(q+1)+2*k+1 < m) : Stage G S f a d k K := by
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro use near
    by_cases all : ∀ x ∈ U, Close G S x p
    · exact (lower U use (fun _ => all)).mono more
    push Not at all
    obtain ⟨x,hx,far⟩ := all
    obtain ⟨i,L,le,short,long,B,sub,mem,rad,price⟩ := cheap_ball G hx pick
    have away : ¬Close G S x (i+1) := by
      rintro ⟨y,hy,t,ht,path⟩
      exact far ⟨y,hy,t,by omega,path⟩
    obtain ⟨b,good,proper⟩ := fill_ball hg f away (fun w => near w x hx) (by omega) rad
    have strict : U \ B ⊂ U := ⟨sdiff_subset,fun s => (mem_sdiff.mp (s hx)).2 mem⟩
    have rest := ih _ strict (fun y hy => use y (mem_sdiff.mp hy).1)
      (fun w y hy => near w y (mem_sdiff.mp hy).1)
    exact add_ball h hg ho (by split <;> omega) (by split <;> omega) lab price good proper rest

theorem remote_plan [Fintype V] (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (space : Room m q K)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val)
    (use : ∀ x ∈ U, Contact G S x → a x ∈ S ∧ G.Adj x (a x)) :
    Plan G S f a m K U := by
  have span := space.2.1
  have base : Stage G S f a 3 3 K := fun _ ha near =>
    initial h hg ho hm space lab ha (near (by omega))
  have four := advance h hg ho lab base (fourth hm space.1 : Choice m 2 (4+6) K)
    (by decide) (by omega) (by decide) (by decide) (by omega) (d:=4) (k:=6)
  have five := advance h hg ho lab four (fifth hm space.1 : Choice m 3 (5+8) K)
    (by decide) (by omega) (by decide) (by decide) (by omega) (d:=5) (k:=8)
  have stages (j : ℕ) (hj : 3 ≤ j) (safe : 4*j < m) :
      Stage G S f a (2*j+1) (lengthCap m q j) K := by
    induction j, hj using Nat.le_induction with
    | base =>
      exact advance h hg ho lab five (later space (by decide : 3 ≤ 3))
        (by decide) (by omega) (by unfold lengthCap; split <;> omega)
        (by unfold lengthCap; split <;> omega) (by unfold lengthCap; split <;> omega)
    | succ j hj ih =>
      exact advance h hg ho lab (ih (by omega)) (later space (by omega : 3 ≤ j+1))
        (by omega) (by omega) (by unfold lengthCap; split_ifs <;> omega)
        (by unfold lengthCap; split <;> omega) (by unfold lengthCap; split <;> omega)
  have finish := stages (m/8+1) (by omega) (by omega)
  rw [show lengthCap m q (m/8+1) = m by unfold lengthCap; split <;> omega] at finish
  exact finish U use (by omega)

end MasterThesis.Layers.Bridge.Rim
