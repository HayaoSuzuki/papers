module
public import ChapterOne.Simplex.Chains.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pack one copy of the chain construction for each allowed exponent
vector. Recover the vector and the copy from any one omitted point. -/

@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift
open Finset Density Across

variable {K M d n T : ℕ} {R : Fin K → Ratio} {V : Labels} {A : Set ℕ}

abbrev Index (K : ℕ) := Fin K × Label × ℕ
abbrev Entry (d : ℕ) (z : Index K) := Σ _ : Code d z.1, ℕ
abbrev Ticket (K d : ℕ) := Σ z : Index K, Entry d z

def copies (R : Fin K → Ratio) (d n : ℕ) (z : Index K) : Finset (Entry d z) :=
  univ.sigma fun x => Chains.starts R d (n / factor R z.1 x) z

def tickets (R : Fin K → Ratio) (V : Labels) (d n T : ℕ) : Finset (Ticket K d) :=
  (indexSet K V T).sigma (copies R d n)

def raw (R : Fin K → Ratio) (d : ℕ) (t : Ticket K d) (i : ℕ) :=
  point (R t.1.1) d ((d+1)*t.1.2.2) t.2.2 i

def base (R : Fin K → Ratio) (d : ℕ) (t : Ticket K d) (i : ℕ) :=
  factor R t.1.1 t.2.1 * raw R d t i

def value (R : Fin K → Ratio) (d : ℕ) (t : Ticket K d) (i : ℕ) :=
  base R d t i * t.1.2.1.1

variable {t u : Ticket K d} {i j : ℕ}

lemma label (ht : t ∈ tickets R V d n T) : t.1.2.1 ∈ V :=
  (mem_product.mp (mem_product.mp (mem_sigma.mp ht).1).2).1

lemma inside (ht : t ∈ tickets R V d n T) :
    t.2.2 ∈ group (R t.1.1) d (n / factor R t.1.1 t.2.1) t.1.2.1 t.1.2.2 :=
  (mem_sigma.mp (mem_sigma.mp ht).2).2

lemma facts (hs : Schedule M R) (hv : Points M d V)
    (ht : t ∈ tickets R V d n T) (hi : i ≤ d) :
    0 < base R d t i ∧ M.Coprime (base R d t i) ∧
      n < t.1.2.1.2 * base R d t i ∧ value R d t i ≤ n := by
  obtain ⟨_,hp,hc,lo,up⟩ := info hs hv (label ht) (inside ht) hi
  have hf := factor_pos hs t.2.1
  rw [Nat.div_lt_iff_lt_mul hf] at lo
  rw [Nat.le_div_iff_mul_le hf] at up
  refine ⟨mul_pos hf hp,(cop_factor hs _).mul_right (Nat.Coprime.of_dvd_left
    (hs.base _) hc),?_,?_⟩
  · unfold base raw
    rwa [mul_comm (factor _ _ _),← mul_assoc]
  · unfold value base raw
    rwa [mul_assoc,mul_comm (factor _ _ _)]

lemma clash (hs : Schedule M R) (hv : Points M d V)
    (hu : u ∈ tickets R V d n T) (hj : j ≤ d)
    (lt : t.1.1 < u.1.1) (e : base R d t i = base R d u j) : False := by
  have hc := (info hs hv (label hu) (inside hu) hj).2.2.1
  apply excludes hs lt u.2.1 hc i
  change _ ∣ base R d u j
  rw [← e]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private lemma same_pair (hs : Schedule M R) (hv : Points M d V)
    {f g : Fin K} {l m : Label} {u v b c : ℕ} {x : Code d f} {y : Code d g}
    (fg : f = g) (lm : l = m) (hl : l ∈ V)
    (hx : b ∈ group (R f) d (n / factor R f x) l u)
    (hy : c ∈ group (R g) d (n / factor R g y) m v)
    (hi : i ≤ d) (hj : j ≤ d)
    (e : factor R f x * point (R f) d ((d+1)*u) b i =
      factor R g y * point (R g) d ((d+1)*v) c j) :
    (⟨(f,l,u),x,b⟩ : Ticket K d) = ⟨(g,m,v),y,c⟩ := by
  subst g m
  have h₁ := (info hs hv hl hx hi).2.2.1
  have h₂ := (info hs hv hl hy hj).2.2.1
  obtain ⟨rfl,hpnt⟩ := recover (x := x) (y := y) hs h₁ h₂ e
  obtain ⟨hp,hq⟩ := pos (hs.sound f) hv hl
  obtain ⟨rfl,rfl⟩ := packing (hs.sound f) hp hq hx hy hi hj hpnt
  rfl

lemma unique (hs : Schedule M R) (hv : Points M d V)
    (ht : t ∈ tickets R V d n T) (hu : u ∈ tickets R V d n T) (hi : i ≤ d) (hj : j ≤ d)
    (eq : value R d t i = value R d u j) : t = u := by
  obtain ⟨hp,htc,_⟩ := facts hs hv ht hi
  obtain ⟨e,pt⟩ := parts hp htc (facts hs hv hu hj).2.1
    ⟨16,(hv.good _ (label ht)).2.2⟩ ⟨16,(hv.good _ (label hu)).2.2⟩ eq
  have fg : t.1.1 = u.1.1 := by
    rcases lt_trichotomy t.1.1 u.1.1 with h|h|h
    · exact (clash hs hv hu hj h e).elim
    · exact h
    · exact (clash hs hv ht hi h e.symm).elim
  have lm := hv.unique _ (label ht) _ (label hu) pt
  exact same_pair (x := t.2.1) (y := u.2.1) hs hv fg lm (label ht) (inside ht) (inside hu) hi hj e

theorem finite (hs : Schedule M R) (hv : Points M d V) (hf : GPFree A (d+1)) (n T : ℕ) :
    countA A n + (#(rest M V A n) + #(tickets R V d n T)) ≤ n := by
  classical
  let S := tickets R V d n T
  have pick (t : ↥S) : ∃ i ≤ d, value R d t.val i ∉ A := by
    have hr := hs.sound t.val.1.1
    have pb := (info hs hv (label t.property) (inside t.property) (Nat.zero_le d)).1
    have pf := factor_pos hs t.val.2.1
    have start := mul_pos (mul_pos pf (mul_pos (pow_pos hr.hp ((d+1)*t.val.1.2.2)) pb))
      (hv.good _ (label t.property)).1
    obtain ⟨i,hi,miss⟩ := missingRatio (d := d) hf start hr.hp hr.lt
    refine ⟨i,hi,?_⟩
    unfold value base raw point
    rw [mul_left_comm (factor _ _ _),mul_assoc]
    exact miss
  choose f hi hm using pick
  have out (t : ↥S) : value R d t.val (f t) ∈ holes A n \ rest M V A n := by
    obtain ⟨hp,hc,lo,up⟩ := facts hs hv t.property (hi t)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨mul_pos hp (hv.good _ (label t.property)).1,up⟩,hm t⟩,
      fun h => (mem_filter.mp h).2 ⟨_,_,label t.property,hp,hc,lo,rfl⟩⟩
  let g : ↥S → ↥(holes A n \ rest M V A n) := fun t => ⟨_,out t⟩
  have inj : Function.Injective g := fun x y e =>
    Subtype.ext (unique hs hv x.property y.property (hi x) (hi y) (congrArg Subtype.val e))
  have h : #(tickets R V d n T) ≤ #(holes A n \ rest M V A n) := by
    simpa [S] using Fintype.card_le_of_injective g inj
  have sub : rest M V A n ⊆ holes A n := filter_subset _ _
  rw [card_sdiff_of_subset sub] at h
  have := card_le_card sub
  have hc : countA A n + #(holes A n) = n := by
    unfold countA holes
    rw [card_filter_add_card_filter_not,Nat.card_Ioc,Nat.sub_zero]
  omega

end MasterThesis.Simplex.Chains.Lift
