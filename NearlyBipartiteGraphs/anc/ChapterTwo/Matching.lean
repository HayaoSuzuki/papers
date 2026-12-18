module
public import ChapterTwo.Signing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MasterThesis.LowerBound.Cubic
open SimpleGraph Finset Real Filter
open scoped Classical

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (σ : G.edgeFinset → Fin 2)

def toggle (x : V) (c : V → Fin 2) (v : V) :=
  if v = x then 1 - c v else c v

omit [Fintype V] in
lemma toggle_inj (x : V) : Function.Injective (toggle x) := by
  intro c d h
  funext v
  have he := congrFun h v
  by_cases hv : v = x <;> simpa [toggle,hv] using he

omit [Fintype V] in
lemma toggle_ne (x : V) (c : V → Fin 2) : toggle x c x ≠ c x := by
  simp only [toggle,ite_true]
  generalize c x = i
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> decide

lemma endpoints (e : G.edgeFinset) : e.val.out.1 ≠ e.val.out.2 := by
  intro eq
  apply proper G e
  conv => arg 1; rw [← Sym2.mk_fst_out_snd_out e.val]
  exact eq

lemma away {e : G.edgeFinset} {x : V} {c d : V → Fin 2}
    (h : ∀ y, y ≠ x → d y = c y) (hx : x ∉ e.val) :
    e ∈ faults G.edgeFinset σ d ↔ e ∈ faults G.edgeFinset σ c := by
  have h₁ : e.val.out.1 ≠ x := fun hh => hx (hh ▸ Sym2.out_fst_mem e.val)
  have h₂ : e.val.out.2 ≠ x := fun hh => hx (hh ▸ Sym2.out_snd_mem e.val)
  unfold faults
  rw [mem_filter,mem_filter]
  unfold label
  rw [h _ h₁,h _ h₂]

/-- The faults of an optimal assignment form a matching. -/
lemma matching (hg : Subcubic G) (c : V → Fin 2)
    (hc : ∀ d, #(faults G.edgeFinset σ c) ≤ #(faults G.edgeFinset σ d)) (x : V) :
    #((faults G.edgeFinset σ c).filter fun e => x ∈ e.val) ≤ 1 := by
  obtain ⟨d,h,h1⟩ := chooseColor (proper G) σ c x (incident hg x)
  have he : (faults G.edgeFinset σ d).filter (fun e => x ∉ e.val) =
      (faults G.edgeFinset σ c).filter (fun e => x ∉ e.val) := by
    ext e
    by_cases hx : x ∈ e.val
    · simp [hx]
    · simp [hx,away σ h hx]
  have eq (f : V → Fin 2) := card_filter_add_card_filter_not
    (s:=faults G.edgeFinset σ f) (fun e => x ∈ e.val)
  have hd := eq d
  change #(_ : Finset G.edgeFinset) + #((faults G.edgeFinset σ d).filter (fun e => x ∉ e.val)) = _ at hd
  rw [he] at hd
  have := eq c
  have := hc d
  omega

lemma toggle_cost (hg : Subcubic G) {c : V → Fin 2} {x : V} {e : G.edgeFinset}
    (he : e ∈ faults G.edgeFinset σ c) (hx : x ∈ e.val) :
    #(faults G.edgeFinset σ (toggle x c)) ≤ #(faults G.edgeFinset σ c) + 1 := by
  let I := univ.filter fun a : G.edgeFinset => x ∈ a.val
  have hi : e ∈ I := mem_filter.mpr ⟨mem_univ _,hx⟩
  have no : e ∉ faults G.edgeFinset σ (toggle x c) := by
    intro bad
    have h1 := (mem_filter.mp he).2
    have h2 := (mem_filter.mp bad).2
    have hne := endpoints e
    rw [← Sym2.mk_fst_out_snd_out e.val] at hx
    unfold label at h1 h2
    rcases Sym2.mem_iff'.mp hx with rfl|rfl
    · simp only [toggle,ite_true,ite_eq_right hne.symm] at h2
      generalize c e.val.out.1 = a, c e.val.out.2 = b, σ e = d at h1 h2
      revert h1 h2
      exact (show ∀ a b d : Fin 2, (if a=b then 0 else 1) ≠ d →
        (if 1-a=b then 0 else 1) ≠ d → False by decide) a b d
    · simp only [toggle,ite_true,ite_eq_right hne] at h2
      generalize c e.val.out.1 = a, c e.val.out.2 = b, σ e = d at h1 h2
      revert h1 h2
      exact (show ∀ a b d : Fin 2, (if a=b then 0 else 1) ≠ d →
        (if a=1-b then 0 else 1) ≠ d → False by decide) a b d
  have sub : faults G.edgeFinset σ (toggle x c) ⊆
      (faults G.edgeFinset σ c).erase e ∪ I.erase e := by
    intro a ha
    have ne : a ≠ e := by rintro rfl; contradiction
    by_cases h : x ∈ a.val
    · exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,
        (away σ (c:=c) (d:=toggle x c) (fun y hy => by simp [toggle,hy]) h).mp ha⟩)
  have hl := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem he,card_erase_of_mem hi] at hl
  have : #I ≤ 3 := incident hg x
  have := card_pos.mpr ⟨e,he⟩
  omega

def score (c : V → Fin 2) := (13:ℕ)^(#G.edgeFinset - #(faults G.edgeFinset σ c))

lemma shifted (hg : Subcubic G) (T : Finset (V → Fin 2)) {e : G.edgeFinset}
    (he : ∀ c ∈ T, e ∈ faults G.edgeFinset σ c) {x : V} (hx : x ∈ e.val) :
    ∑ c ∈ T, score σ c ≤ 13 * ∑ c ∈ T.image (toggle x), score σ c := by
  rw [sum_image (toggle_inj x).injOn,mul_sum]
  apply sum_le_sum
  intro c hc
  unfold score
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by have := toggle_cost σ hg (he c hc) hx; omega)

/-- Independently leave each fault alone or toggle one of its two endpoints. -/
lemma cluster (hg : Subcubic G) (c : V → Fin 2)
    (hc : ∀ d, #(faults G.edgeFinset σ c) ≤ #(faults G.edgeFinset σ d))
    (F : Finset G.edgeFinset) (hF : F ⊆ faults G.edgeFinset σ c) :
    ∃ T : Finset (V → Fin 2),
      (∀ d ∈ T, ∀ v, (∀ e ∈ F, v ∉ e.val) → d v = c v) ∧
      15^#F * score σ c ≤ 13^#F * ∑ d ∈ T, score σ d := by
  induction F using Finset.induction_on with
  | empty => exact ⟨{c},by simp,by simp⟩
  | @insert e F he ih =>
    obtain ⟨T,ht,hz⟩ := ih (fun _ h => hF (mem_insert_of_mem h))
    have h := hF (mem_insert_self e F)
    let x := e.val.out.1
    let y := e.val.out.2
    have hx : x ∈ e.val := Sym2.out_fst_mem _
    have hy : y ∈ e.val := Sym2.out_snd_mem _
    have ne : x ≠ y := endpoints e
    have fixed (v : V) (hv : v ∈ e.val) (d : V → Fin 2) (hd : d ∈ T) : d v = c v := by
      apply ht d hd v
      intro f hf hvf
      have eq : e = f := card_le_one.mp (matching σ hg c hc v) e
        (mem_filter.mpr ⟨h,hv⟩) f (mem_filter.mpr ⟨hF (mem_insert_of_mem hf),hvf⟩)
      exact he (eq.symm ▸ hf)
    have still (d : V → Fin 2) (hd : d ∈ T) : e ∈ faults G.edgeFinset σ d := by
      have hl : label d e.val = label c e.val := by
        unfold label
        rw [fixed x hx d hd,fixed y hy d hd]
      exact mem_filter.mpr ⟨mem_univ _,by rw [hl]; exact (mem_filter.mp h).2⟩
    have dx (v : V) (hv : v ∈ e.val) : Disjoint T (T.image (toggle v)) := by
      apply Finset.disjoint_left.mpr
      intro d hd hi
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hi
      exact toggle_ne v g ((fixed v hv _ hd).trans (fixed v hv g hg').symm)
    have dxy : Disjoint (T.image (toggle x)) (T.image (toggle y)) := by
      apply Finset.disjoint_left.mpr
      intro d hd hi
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hd
      obtain ⟨f,hf,hfg⟩ := mem_image.mp hi
      apply toggle_ne x g
      rw [← hfg]
      unfold toggle
      rw [ite_eq_right ne,fixed x hx _ hf,fixed x hx _ hg']
    refine ⟨T ∪ (T.image (toggle x) ∪ T.image (toggle y)),?_,?_⟩
    · intro d hd v hv
      have hf : ∀ e ∈ F, v ∉ e.val := fun _ h => hv _ (mem_insert_of_mem h)
      have hv' := hv e (mem_insert_self _ _)
      rcases mem_union.mp hd with hd|hd
      · exact ht d hd v hf
      rcases mem_union.mp hd with hd|hd
      · obtain ⟨g,hg',rfl⟩ := mem_image.mp hd
        exact (ite_eq_right (show v ≠ x by rintro rfl; contradiction)).trans (ht g hg' v hf)
      · obtain ⟨g,hg',rfl⟩ := mem_image.mp hd
        exact (ite_eq_right (show v ≠ y by rintro rfl; contradiction)).trans (ht g hg' v hf)
    · rw [sum_union (disjoint_union_right.mpr ⟨dx x hx,dx y hy⟩),sum_union dxy,
        card_insert_of_notMem he,pow_succ,pow_succ]
      have mx := shifted σ hg T still hx
      have my := shifted σ hg T still hy
      change _ ≤ 13 * ∑ d ∈ T.image (toggle x), score σ d at mx
      change _ ≤ 13 * ∑ d ∈ T.image (toggle y), score σ d at my
      nlinarith only [hz,Nat.mul_le_mul_left (13^#F) mx,Nat.mul_le_mul_left (13^#F) my]

end

lemma ratio {a b j k : ℕ} (h : a ≤ b) (hjk : j ≤ k) :
    b^j*a^k ≤ b^k*a^j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add,pow_add]
  nlinarith only [Nat.mul_le_mul_left (b^j*a^j) (Nat.pow_le_pow_left h r)]

set_option exponentiation.threshold 7500 in
lemma threshold {m M f : ℕ} (hp : 0 < m) (hM : M ≤ 7500*m) (hf : f+7014*m ≤ M) :
    13^f*(2^(5000*m)*7^M) < 15^f*13^(M-f) := by
  have num : 91^(486*m)*7^(7014*m)*2^(5000*m) < 15^(486*m)*13^(7014*m) := by
    rw [pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hp.ne'
  have h₁ := ratio (by decide : 15 ≤ 91) (show f ≤ 486*m by omega)
  have h₂ := ratio (by decide : 7 ≤ 13) (show 7014*m ≤ M-f by omega)
  have eq : 13^f*(2^(5000*m)*7^M) = 91^f*7^(M-f)*2^(5000*m) := by
    rw [show (91:ℕ) = 13*7 by decide,mul_pow]
    conv_lhs => arg 2; arg 2; rw [show M = f+(M-f) by omega,pow_add]
    ring
  rw [eq]
  apply Nat.lt_of_mul_lt_mul_right (a:=15^(486*m)*13^(7014*m))
  calc
    _ = (91^f*15^(486*m))*(13^(7014*m)*7^(M-f))*2^(5000*m) := by ring
    _ ≤ (91^(486*m)*15^f)*(13^(M-f)*7^(7014*m))*2^(5000*m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
    _ = (91^(486*m)*7^(7014*m)*2^(5000*m))*(15^f*13^(M-f)) := by ring
    _ < _ := by rw [mul_comm (15^f*13^(M-f))]; exact Nat.mul_lt_mul_of_pos_right num (by positivity)

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Counting a three-way choice at each fault improves the exponent
from 7039 to 7014 per block of 5000 vertices. -/
theorem matching_signing (hg : Subcubic G) {m : ℕ} (hm : 0 < m)
    (hv : Fintype.card V = 5000*m) (he : #G.edgeFinset ≤ 7500*m) :
    ∃ σ : G.edgeFinset → Fin 2, ∀ c : V → Fin 2,
      #G.edgeFinset ≤ #(faults G.edgeFinset σ c) + 7014*m := by
  let Z (σ : G.edgeFinset → Fin 2) := ∑ c : V → Fin 2, score σ c
  have sumZ : ∑ σ, Z σ = ∑ _ : G.edgeFinset → Fin 2, 2^(5000*m)*7^#G.edgeFinset := by
    unfold Z score
    rw [sum_comm]
    simp only [weight_base,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe,smul_eq_mul,hv]
    rw [show (13:ℕ)+1 = 2*7 by decide,mul_pow]
    ring
  obtain ⟨σ,_,hs⟩ := exists_le_of_sum_le univ_nonempty sumZ.le
  obtain ⟨c,_,hc⟩ := exists_min_image univ
    (fun c => #(faults G.edgeFinset σ c)) univ_nonempty
  have hmin := fun d => hc d (mem_univ _)
  obtain ⟨T,_,ht⟩ := cluster σ hg c hmin _ (Subset.refl _)
  refine ⟨σ,?_⟩
  intro d
  by_contra! bad
  have h := threshold hm he (show #(faults G.edgeFinset σ c)+7014*m ≤ #G.edgeFinset by
    have := hmin d
    omega)
  apply h.not_ge
  exact ht.trans (Nat.mul_le_mul_left _
    ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (by intros; exact Nat.zero_le _)).trans hs))

end MasterThesis.LowerBound.Cubic
