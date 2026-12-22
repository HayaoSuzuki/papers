module
public import ChapterTwo.RemoteBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m j q : ℕ} {C : ℤ → V}
  {S U : Finset V} {f : V → Fin m} {a : V → V}

/-- A vertex with a neighbor in S must use the prescribed neighbor. -/
def Contact (G : SimpleGraph V) (S : Finset V) (x : V) := ∃ y ∈ S, G.Adj x y

def Close (G : SimpleGraph V) (S : Finset V) (x : V) (j : ℕ) :=
  ∃ y ∈ S, ∃ d : ℕ, d ≤ 2*j+1 ∧ Reach G x y d

/-- The walk certificate is unnecessary when the trivial bound of m colors suffices. -/
def Route (G : SimpleGraph V) (S : Finset V) (f : V → Fin m)
    (j : ℕ) (x : V) (c : Fin m → Fin 2) :=
  7*j^2 < 2*m → ∃ y ∈ S, ∃ d : ℕ, d < 4*j ∧ Reach G x y d ∧ c = fun s => tint s (f y) d

def Plan (G : SimpleGraph V) (S : Finset V) (f : V → Fin m) (a : V → V)
    (j : ℕ) (U : Finset V) :=
  ∃ (c : V → Fin m → Fin 2) (T : Fin m → Finset (V × V)),
    (∀ x ∈ U, Route G S f j x (c x)) ∧
    (∀ x ∈ U, Contact G S x → ∀ s, c x s = tint s (f (a x)) 1) ∧
    5*(∑ s, #(T s)) ≤ 11*#U^2 ∧
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∀ s, c x s = c y s → (x,y) ∈ T s ∨ (y,x) ∈ T s

lemma Route.mono {x : V} {c : Fin m → Fin 2} (r : Route G S f j x c) :
    Route G S f (j+1) x c := by
  intro width
  obtain ⟨y,hy,d,le,w,e⟩ := r
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ j) 2)) width)
  exact ⟨y,hy,d,by omega,w,e⟩

lemma Plan.mono (p : Plan G S f a j U) : Plan G S f a (j+1) U := by
  obtain ⟨c,T,r,rest⟩ := p
  exact ⟨c,T,fun x hx => (r x hx).mono,rest⟩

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
    (margin : Margin m q)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val) {x y : V} {c c' : Fin m → Fin 2}
    (r : Route G S f j x c) (r' : Route G S f j y c') (e : G.Adj x y) :
    #(univ.filter fun s => c s = c' s) ≤ toll m j := by
  unfold toll
  split
  next width =>
    obtain ⟨u,hu,l,hl,p,rfl⟩ := r width
    obtain ⟨v,hv,t,ht,w,rfl⟩ := r' width
    have := margin j width
    exact short_cost ho (pins h hg ho (lab _ hu) (lab _ hv)
      ((p.rev.join (one e)).join w) (by omega)) (by omega)
  next => exact (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma initial [Fintype V] (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (margin : Margin m q)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val)
    (use : ∀ x ∈ U, Contact G S x → a x ∈ S ∧ G.Adj x (a x))
    (near : ∀ x ∈ U, Close G S x 1) : Plan G S f a 1 U := by
  have pick (x : V) : ∃ c : Fin m → Fin 2, x ∈ U → Route G S f 1 x c ∧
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
      have err := Route.errors h hg ho margin lab (hc _ hx).1 (hc _ hy).1 e
      rwa [show toll m 1 = 7 by unfold toll; split <;> omega] at err
    linarith only [le,mantel hg (by omega) U,Nat.zero_le (#U^2)]
  intro x hx y hy e s eq
  rcases order_edge hx hy e with b|b
  · exact .inl (mem_filter.mpr ⟨b,eq⟩)
  exact .inr (mem_filter.mpr ⟨b,eq.symm⟩)

lemma fill_ball (hg : OddGirthAtLeast G m) (safe : 4*j < m) (f : V → Fin m)
    {x : V} (far : ¬Close G S x (j-1)) (near : 7*j^2 < 2*m → Close G S x j)
    {B : Finset V} {i : ℕ} (hi : i+2 ≤ 2*j)
    (rad : ∀ y ∈ B, G.Reachable x y ∧ G.dist x y ≤ i) :
    ∃ c : V → Fin m → Fin 2,
      (∀ y ∈ B, ¬Contact G S y ∧ Route G S f j y (c y)) ∧
      ∀ y ∈ B, ∀ z ∈ B, G.Adj y z → ∀ s, c y s ≠ c z s := by
  have pick : ∃ (b : Fin m) (d : ℕ), d ≤ 2*j+1 ∧
      (7*j^2 < 2*m → ∃ w ∈ S, b = f w ∧ Reach G x w d) := by
    by_cases ht : 7*j^2 < 2*m
    · obtain ⟨w,hw,d,hd,p⟩ := near ht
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
    obtain ⟨w,hw,rfl,wk⟩ := cert width
    exact ⟨w,hw,G.dist x y+d,by omega,p.rev.join wk,by rw [Nat.add_comm]⟩
  intro y hy z hz e s eq
  obtain ⟨ry,dy⟩ := rad y hy
  obtain ⟨rz,dz⟩ := rad z hz
  have ne := parity e ry rz hg (by omega)
  have he := congrArg Fin.val eq
  simp only [tint] at he
  omega

lemma add_ball (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (margin : Margin m q)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val) {B : Finset V}
    (le : 5*toll m j*#(links G B (U \ B)) + 11*#(U \ B)^2 ≤ 11*#U^2)
    {b : V → Fin m → Fin 2} (good : ∀ x ∈ B, ¬Contact G S x ∧ Route G S f j x (b x))
    (proper : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → ∀ s, b x s ≠ b y s)
    (rest : Plan G S f a j (U \ B)) : Plan G S f a j U := by
  obtain ⟨c,T,path,fix,cost,hit⟩ := rest
  let L := links G B (U \ B)
  let P (s : Fin m) (z : V × V) := b z.1 s = c z.2 s
  have panel : ∑ s, #(L.filter (P s)) ≤ #L*toll m j := by
    apply incidence
    intro z hz
    obtain ⟨both,e⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp both
    exact Route.errors h hg ho margin lab (good _ hx).2 (path _ hy) e
  refine ⟨fun x => if x ∈ B then b x else c x,fun s => L.filter (P s) ∪ T s,?_,?_,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact (good x h).2
    next h => exact path _ (mem_sdiff.mpr ⟨hx,h⟩)
  · intro x hx con
    have no : x ∉ B := fun h => (good x h).1 con
    simp only [ite_eq_right no]
    exact fix _ (mem_sdiff.mpr ⟨hx,no⟩) con
  · have bound := sum_le_sum (s:=univ) fun s _ => card_union_le (L.filter (P s)) (T s)
    rw [sum_add_distrib] at bound
    change 5*toll m j*#L + _ ≤ _ at le
    linarith only [bound,panel,le,cost]
  intro x hx y hy e s eq
  dsimp only at eq
  split_ifs at eq with ax ay ay
  · exact (proper x ax y ay e s eq).elim
  · have l : (x,y) ∈ L := mem_filter.mpr
      ⟨mem_product.mpr ⟨ax,mem_sdiff.mpr ⟨hy,ay⟩⟩,e⟩
    exact .inl (mem_union_left _ (mem_filter.mpr ⟨l,eq⟩))
  · have l : (y,x) ∈ L := mem_filter.mpr
      ⟨mem_product.mpr ⟨ay,mem_sdiff.mpr ⟨hx,ax⟩⟩,e.symm⟩
    exact .inr (mem_union_left _ (mem_filter.mpr ⟨l,eq.symm⟩))
  exact (hit _ (mem_sdiff.mpr ⟨hx,ax⟩) _ (mem_sdiff.mpr ⟨hy,ay⟩) e s eq).imp
    (mem_union_right _) (mem_union_right _)

theorem remote_plan [Fintype V] (h : Circuit G m C) (hg : OddGirthAtLeast G m) (ho : Odd m)
    (hm : 41 ≤ m) (margin : Margin m q)
    (lab : ∀ x ∈ S, Pin G C (q+1) x (f x).val)
    (use : ∀ x ∈ U, Contact G S x → a x ∈ S ∧ G.Adj x (a x))
    (pos : 1 ≤ j) (safe : 4*j < m) (near : 7*j^2 < 2*m → ∀ x ∈ U, Close G S x j) :
    Plan G S f a j U := by
  induction j, pos using Nat.le_induction generalizing U with
  | base => exact initial h hg ho hm margin lab use (near (by omega))
  | succ j hj lower =>
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases all : ∀ x ∈ U, Close G S x j
      · exact (lower use (by omega) (fun _ => all)).mono
      push Not at all
      obtain ⟨x,hx,hx'⟩ := all
      obtain ⟨i,hi,B,sub,mem,rad,le⟩ :=
        cheap_ball G hm (by omega : 2 ≤ j+1) hx
      obtain ⟨b,good,proper⟩ := fill_ball hg safe f hx' (fun w => near w x hx) hi rad
      have strict : U \ B ⊂ U := ⟨sdiff_subset,fun s => (mem_sdiff.mp (s hx)).2 mem⟩
      exact add_ball h hg ho margin lab le good proper (ih _ strict
        (fun y hy => use y (mem_sdiff.mp hy).1)
        (fun w y hy => near w y (mem_sdiff.mp hy).1))

end MasterThesis.Layers.Bridge.Rim
