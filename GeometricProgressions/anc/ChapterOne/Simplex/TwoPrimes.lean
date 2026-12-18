module
public import ChapterOne.Simplex.PackingThreshold
public import ChapterOne.Simplex.PackingTransfer
public import ChapterOne.Simplex.Vectors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the grid with the smooth-product labels used in the general series. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex
open Finset
variable {d X : ℕ}

def value (z : ℕ × ℕ) := 2^z.1 * 3^z.2
def xy (w : ℕ) := (w.factorization 2, w.factorization 3)

lemma xy_value (z : ℕ × ℕ) : xy (value z) = z := by
  simp [value,xy,Nat.factorization_mul (by positivity : 2^z.1 ≠ 0)
    (by positivity : 3^z.2 ≠ 0),Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]

lemma value_xy {w : ℕ} (h : w ∈ PrimeSet.grid 6 X) : value (xy w) = w := by
  obtain ⟨⟨hp,_⟩,e,he⟩ := PrimeSet.grid_mem.mp h
  obtain ⟨u,x,y,_,hu,rfl⟩ := seed_decomp hp
  have hd : u ∣ 6^e := dvd_trans (dvd_mul_right _ _) he
  have eq := Nat.eq_one_of_dvd_coprimes (hu.symm.pow_right e) (dvd_refl u) hd
  rw [eq,one_mul]
  exact congrArg value (xy_value (x,y))

lemma value_mem {z : ℕ × ℕ} (hz : z ∈ grid X) : value z ∈ PrimeSet.grid 6 X := by
  refine PrimeSet.grid_mem.mpr ⟨⟨by unfold value; positivity,mem_grid.mp hz⟩,z.1+z.2,?_⟩
  rw [show 6^(z.1+z.2) = 2^(z.1+z.2)*3^(z.1+z.2) by rw [← mul_pow]; rfl]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

private lemma linear (a : ℕ → ℕ)
    (h : ∀ i < d, a (i+1)+a 0 = a 1+a i) (t : ℕ) (ht : t ≤ d) :
    (a t : ℤ) = a 0 + t*((a 1 : ℤ)-a 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := h t ht
    have := ih (by omega)
    push_cast
    rw [add_mul,one_mul]
    omega

lemma to_grid {f : ℕ → ℕ} (hd : 1 ≤ d) (h : PrimeSet.VectorAP 6 d X f) :
    IsGridAP d X (xy ∘ f) := by
  obtain ⟨hg,hl,hs⟩ := h
  refine ⟨fun i hi => mem_grid.mpr ?_, (xy (f 1)).1 - ((xy (f 0)).1 : ℤ),
    (xy (f 1)).2 - ((xy (f 0)).2 : ℤ),?_,?_⟩
  · change value (xy (f i)) ≤ X
    rw [value_xy (hg i hi)]
    exact (PrimeSet.grid_mem.mp (hg i hi)).1.2
  · by_contra! e
    have eq : xy (f 0) = xy (f 1) := by ext <;> omega
    have he := congrArg value eq
    rw [value_xy (hg 0 (by omega)),value_xy (hg 1 hd)] at he
    omega
  · intro t ht
    exact ⟨linear (fun i => (xy (f i)).1) (fun i hi => hs i hi 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩)) t ht,
      linear (fun i => (xy (f i)).2) (fun i hi => hs i hi 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,by decide,by decide⟩)) t ht⟩

variable {p : ℕ → ℕ × ℕ}

private lemma product_step (h : IsGridAP d X p) (t : ℕ) (ht : t < d) :
    value (p (t+1)) * value (p 0) = value (p 1) * value (p t) := by
  obtain ⟨_,v,w,_,hs⟩ := h
  have h1 := hs 1 (by omega)
  have hi := hs t ht.le
  have hn := hs (t+1) ht
  simp only [Nat.cast_one,one_mul,Nat.cast_add,add_mul] at h1 hn
  unfold value
  rw [mul_mul_mul_comm, mul_mul_mul_comm (2^(p 1).1) (3^(p 1).2)]
  simp only [← pow_add]
  congr 2 <;> omega

lemma of_grid (h : IsGridAP d X p) (lt : value (p 0) < value (p 1)) :
    PrimeSet.VectorAP 6 d X (value ∘ p) := by
  refine ⟨fun i hi => value_mem (h.1 i hi),lt,?_⟩
  intro i hi l _
  have hp (t) : value (p t) ≠ 0 := by unfold value; positivity
  have e := congrArg (fun m : ℕ => m.factorization l) (product_step h i hi)
  simpa only [Function.comp_apply,Nat.factorization_mul (hp _) (hp _),Finsupp.add_apply] using e

lemma orient (hd : 1 ≤ d) (h : IsGridAP d X p) :
    PrimeSet.VectorAP 6 d X (value ∘ p) ∨
    PrimeSet.VectorAP 6 d X (fun i => value (p (d-i))) := by
  rcases lt_trichotomy (value (p 0)) (value (p 1)) with lt|eq|gt
  · exact .inl (of_grid h lt)
  · have he := congrArg xy eq
    rw [xy_value,xy_value] at he
    obtain ⟨_,v,w,hv,hs⟩ := h
    have := hs 1 hd
    rw [he] at this
    simp only [Nat.cast_one,one_mul] at this
    omega
  · have hp : 0 < value (p (d-1)) := by unfold value; positivity
    have e := product_step h (d-1) (by omega)
    rw [Nat.sub_add_cancel hd] at e
    have hl : value (p d) < value (p (d-1)) :=
      Nat.lt_of_mul_lt_mul_right (e.trans_lt ((Nat.mul_lt_mul_of_pos_right gt hp).trans_eq
        (Nat.mul_comm _ _)))
    refine .inr (of_grid (p := fun i => p (d-i)) ?_ (by simpa))
    obtain ⟨hg,v,w,hv,hs⟩ := h
    refine ⟨fun i _ => hg _ (Nat.sub_le _ _),-v,-w,by omega,?_⟩
    intro i hi
    simp only [Nat.sub_zero, (hs (d-i) (Nat.sub_le _ _)).1, (hs (d-i) (Nat.sub_le _ _)).2,
      (hs d le_rfl).1,(hs d le_rfl).2,Nat.cast_sub hi]
    constructor <;> ring

theorem tau_six (hd : 1 ≤ d) (X : ℕ) : PrimeSet.tau 6 (d+1) X = gridTau d X := by
  suffices eq : ∀ i, i < PrimeSet.tau 6 (d+1) X ↔ i < gridTau d X by
    have := eq (PrimeSet.tau 6 (d+1) X)
    have := eq (gridTau d X)
    omega
  intro i
  rw [← PrimeSet.mixed_tau (by decide) hd, mixedForces_iff (fun _ h => h.1),
    ← mixed_grid_tau, mixed_grid_iff]
  constructor
  · intro h C hc
    apply lt_of_lt_of_le _ (card_image_le (s := C) (f := value))
    apply h
    intro f hf
    obtain ⟨t,ht,hm⟩ := hc _ (to_grid hd hf)
    exact ⟨t,ht,mem_image.mpr ⟨_,hm,value_xy (hf.1 t ht)⟩⟩
  · intro h C hc
    apply lt_of_lt_of_le _ (card_image_le (s := C) (f := xy))
    apply h
    intro p hp
    rcases orient hd hp with h1|h1
    · obtain ⟨t,ht,hm⟩ := hc _ h1
      exact ⟨t,ht,mem_image.mpr ⟨_,hm,xy_value _⟩⟩
    · obtain ⟨t,ht,hm⟩ := hc _ h1
      exact ⟨d-t,Nat.sub_le _ _,mem_image.mpr ⟨_,hm,xy_value _⟩⟩

end MasterThesis.Simplex
