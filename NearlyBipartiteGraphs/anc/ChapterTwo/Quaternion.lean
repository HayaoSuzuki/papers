module
public import ChapterTwo.CubicBounds
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic.Quaternion
open SimpleGraph Finset
open scoped Classical

/- Coordinates in the basis 1,u,v,uv, with u² = u-2, v² = -2 and vu = v+1-uv.
   The three labels are u, 1-u, v on one side and their conjugates on the other. -/
abbrev Q (R : Type) := R × R × R × R
abbrev Label := Fin 3

variable {R : Type} [CommRing R]

def scale (s : R) (x : Q R) : Q R :=
  (s*x.1,s*x.2.1,s*x.2.2.1,s*x.2.2.2)

def norm (q : Q R) : R :=
  let (x,y,z,w) := q
  x^2+2*y^2+2*z^2+4*w^2+x*y+x*w-y*z+2*z*w

def tr (q : Q R) := 2*q.1 + q.2.1 + q.2.2.2

def conj (q : Q R) : Q R :=
  let (x,y,z,w) := q
  (x+y+w,-y,-z,-w)

def U (q : Q R) : Q R :=
  let (x,y,z,w) := q
  (-2*y+z,x+y+w,z+2*w,-z)

def V (q : Q R) : Q R :=
  let (x,y,z,w) := q
  (-2*z,-2*w,x,y)

def mul (x y : Q R) : Q R :=
  scale y.1 x + scale y.2.1 (U x) + scale y.2.2.1 (V x) + scale y.2.2.2 (V (U x))

def step (b : Bool) (i : Label) (q : Q R) : Q R :=
  if i = 2 then (if b then -V q else V q)
  else if i = (if b then 1 else 0) then U q else q - U q

def cast (R : Type) [CommRing R] (q : Q ℤ) : Q R :=
  (q.1,q.2.1,q.2.2.1,q.2.2.2)

def one (R : Type) [CommRing R] : Q R := (1,0,0,0)

lemma scale_scale (r s : R) (x : Q R) :
    scale r (scale s x) = scale (r*s) x := by
  simp [scale,mul_assoc]

lemma norm_scale (s : R) (x : Q R) : norm (scale s x) = s^2 * norm x := by
  simp [norm,scale]; ring

lemma cancel (x y : Q R) :
    mul (conj x) (mul x y) = scale (norm x) y := by
  simp [mul,conj,U,V,scale,norm,Prod.ext_iff]
  constructor
  · ring
  · exact ⟨by ring,by ring,by ring⟩

lemma mul_one (x : Q R) : mul x (one R) = x := by
  simp [mul,scale,one,Prod.ext_iff]

lemma mul_scalar (x : Q R) (s : R) : mul x (s,0,0,0) = scale s x := by
  simp [mul,scale]

lemma norm_step (b : Bool) (i : Label) (q : Q R) :
    norm (step b i q) = 2 * norm q := by
  unfold step
  split_ifs <;> simp [U,V,norm] <;> ring

lemma step_step (b : Bool) (i : Label) (q : Q R) :
    step (!b) i (step b i q) = scale 2 q := by
  cases b <;> fin_cases i <;> simp [step,U,V,scale,Prod.ext_iff] <;>
    repeat' first | constructor | ring1

lemma step_scale (b : Bool) (i : Label) (s : R) (q : Q R) :
    step b i (scale s q) = scale s (step b i q) := by
  unfold step
  split_ifs <;> simp [U,V,scale,Prod.ext_iff] <;> repeat' first | constructor | ring1

lemma mul_step (b : Bool) (i : Label) (q x : Q R) :
    mul x (step b i q) = step b i (mul x q) := by
  unfold step
  split_ifs <;> simp [U,V,mul,scale,Prod.ext_iff] <;> repeat' first | constructor | ring1

lemma cast_step (b : Bool) (i : Label) (q : Q ℤ) :
    cast R (step b i q) = step b i (cast R q) := by
  unfold step
  split_ifs <;> simp [cast,U,V]

lemma cast_norm (q : Q ℤ) : ((norm q : ℤ) : R) = norm (cast R q) := by
  simp [cast,norm]

lemma preserve : ∀ (b : Bool) (i j : Label) (x : Q (ZMod 2)), j ≠ i →
    step b i x ≠ 0 → step (!b) j (step b i x) ≠ 0 := by
  decide +kernel

lemma initial : ∀ (b : Bool) (i : Label), step b i (one (ZMod 2)) ≠ 0 := by
  decide +kernel

lemma positive (q : Q ℤ) (hne : q ≠ 0) : 0 < norm q := by
  obtain ⟨x,y,z,w⟩ := q
  have h : 4*norm (x,y,z,w) = (2*x+y+w)^2 + 4*y^2 + 2*z^2 + 10*w^2 +
      2*(y-z)^2+(y-w)^2+4*(z+w)^2 := by simp [norm]; ring
  by_contra! hn
  have hy : y = 0 := by nlinarith [sq_nonneg (2*x+y+w),sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z+w)]
  have hz : z = 0 := by nlinarith [sq_nonneg (2*x+y+w),sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z+w)]
  have hw : w = 0 := by nlinarith [sq_nonneg (2*x+y+w),sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z+w)]
  subst y z w
  simp [norm] at hn
  have hx : x = 0 := by nlinarith
  subst x
  exact hne rfl

lemma shift (x : Q ℤ) (s : ℤ) :
    norm (x - (s,0,0,0)) = norm x + s^2 - s*tr x := by
  simp [tr,norm]; ring

lemma norm_dvd {p : ℕ} (q : Q ℤ) (h : cast (ZMod p) q = 0) :
    (p:ℤ)^2 ∣ norm q := by
  obtain ⟨x,y,z,w⟩ := q
  simp [cast,Prod.ext_iff,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,⟨w,rfl⟩⟩ := h
  exact ⟨norm (x,y,z,w),norm_scale (p:ℤ) (x,y,z,w)⟩


lemma comparison {p r : ℕ} (hp : Odd p) (hr : 0 < r)
    (q : Q ℤ) (hq : norm q = (2^r : ℤ)^2) (hn : cast (ZMod 2) q ≠ 0)
    (s : ℤ) (hs : s = 2^r ∨ s = -(2^r)) (hc : cast (ZMod p) q = ((s:ZMod p),0,0,0)) :
    (p:ℤ)^2 ≤ 4*2^r := by
  have he : (s : ZMod 2) = 0 := by
    rcases hs with h|h <;> rw [h] <;> simp [show (2:ZMod 2) = 0 by decide,zero_pow hr.ne']
  have hh (a : ℤ) (ha : (a:ZMod 2) = 0) : 0 < norm (q - (a,0,0,0)) := by
    apply positive
    intro h
    apply hn
    rw [sub_eq_zero.mp h]
    simp [cast,ha,Prod.ext_iff]
  have h1 := hh s he
  have h2 := hh (-s) (by simp [he])
  have hd : (p:ℤ)^2 ∣ norm (q - (s,0,0,0)) := by
    apply norm_dvd
    have : cast (ZMod p) (q - (s,0,0,0)) = cast (ZMod p) q - ((s:ZMod p),0,0,0) := by
      simp [cast]
    rw [this,hc,sub_self]
  obtain ⟨D,hD⟩ : ∃ D : ℤ, norm (q - (s,0,0,0)) = 2^r * D := by
    rcases hs with h|h
    · exact ⟨2*2^r-tr q,by rw [shift,hq,h]; ring⟩
    · exact ⟨2*2^r+tr q,by rw [shift,hq,h]; ring⟩
  rw [hD] at h1 hd
  have cop : IsCoprime ((p:ℤ)^2) ((2:ℤ)^r) := by
    have hh : IsCoprime (p:ℤ) 2 := by
      exact_mod_cast (Nat.coprime_two_right.mpr hp).isCoprime
    exact hh.pow_left.pow_right
  have hpos : 0 < (2:ℤ)^r := by positivity
  have hlo := Int.le_of_dvd (pos_of_mul_pos_right h1 hpos.le) (cop.dvd_of_dvd_mul_left hd)
  apply hlo.trans
  apply le_of_mul_le_mul_left _ hpos
  rw [shift,hq] at hD h2
  rcases hs with h|h <;> rw [h] at hD h2 <;> linarith

lemma length_bound {p j r : ℕ} [hp : Fact p.Prime] (hl : 2^(j+1) < p) (hr : 0 < r)
    (q : Q ℤ) (hq : norm q = 2^(2*r)) (hn : cast (ZMod 2) q ≠ 0)
    (s : ZMod p) (hc : cast (ZMod p) q = (s,0,0,0)) : 4*j ≤ 2*r := by
  have h2 : 2 < p := by
    rw [pow_succ] at hl
    have : 0 < 2^j := by positivity
    omega
  rw [mul_comm,pow_mul] at hq
  have hs : s^2 = ((2:ZMod p)^r)^2 := by
    have h := cast_norm (R:=ZMod p) q
    rw [hq,hc] at h
    simpa [norm] using h.symm
  have c := comparison (hp.out.odd_of_ne_two h2.ne') hr q hq hn
  have hh : (p:ℤ)^2 ≤ 4*2^r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact c _ (Or.inl rfl) (by simpa [h] using hc)
    · exact c _ (Or.inr rfl) (by simpa [h] using hc)
  have hl' : (2:ℤ)^(j+1) < p := by exact_mod_cast hl
  by_contra! bad
  have h := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show r ≤ j*2 by omega)
  rw [pow_mul] at h
  rw [pow_succ] at hl'
  nlinarith [show 0 < (2:ℤ)^j by positivity]

end MasterThesis.LowerBound.Cubic.Quaternion
