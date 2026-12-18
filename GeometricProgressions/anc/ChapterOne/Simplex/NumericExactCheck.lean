module

public import ChapterOne.Simplex.PackingGrid
public import ChapterOne.Simplex.NumericTransfer

/-!
Certificates for minimum covers in the three lattice directions. Vertices
are mapped to integer labels. Even a collision would only decrease the size
of the image, so injectivity is unnecessary for a lower bound.
-/
@[expose] public section
namespace MasterThesis.Simplex.Numeric
open Finset

def label (z : ℕ × ℕ) := 32*z.1 + z.2

def line (d x q i : ℕ) :=
  let a := x / 32
  let b := x % 32
  if q = 1 then label (a+i,b)
  else if q = 2 then label (a,b+i)
  else label (a+(d-i),b+i)

def fits (d X x q : ℕ) : Bool :=
  let a := x / 32
  let b := x % 32
  if q = 1 then decide (2^(d+a)*3^b ≤ X) else decide (2^a*3^(d+b) ≤ X)

def lineMask (d x q : ℕ) :=
  (List.range (d+1)).foldr (fun i mask => 2^(line d x q i) ||| mask) 0

/-- Same instruction layout as the numerical certificates. Here the tag
indicates branching (0), horizontal (1), vertical (2), or diagonal (3). -/
def run (d X : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, m, _ => m == 0
  | fuel+1, yes, used, m, code =>
    if m == 0 then true else
    let x := code % 4096
    let q := (code >>> 12) % 64
    let jump := (code >>> 18) % 16384
    let tail := code >>> 32
    if q == 0 then
      !used.testBit x &&
      run d X fuel (yes ||| 2^x) used m tail &&
      run d X fuel yes (used ||| 2^x) (m-1) (tail >>> (32*jump))
    else
      let mask := lineMask d x q
      fits d X x q && (used &&& mask &&& yes == used &&& mask) &&
      run d X fuel yes (used ||| mask) (m-1) tail

variable {d X Y m x q yes used : ℕ} {C : Finset (ℕ × ℕ)}

lemma hit (ha : Axes d X C) (hd : Diag d X C) (ok : fits d X x q = true) :
    ∃ v ∈ C.image label, (lineMask d x q).testBit v = true := by
  have h : ∃ i ≤ d, line d x q i ∈ C.image label := by
    simp only [fits] at ok
    split at ok
    · rename_i hq
      obtain ⟨i,hi,h⟩ := ha.1 _ _ (of_decide_eq_true ok)
      exact ⟨i,hi,by simpa [line,hq] using mem_image_of_mem label h⟩
    · rename_i hq
      by_cases h2 : q = 2
      · obtain ⟨i,hi,h⟩ := ha.2 _ _ (of_decide_eq_true ok)
        exact ⟨i,hi,by simpa [line,hq,h2] using mem_image_of_mem label h⟩
      · obtain ⟨i,hi,h⟩ := hd _ _ (of_decide_eq_true ok)
        exact ⟨i,hi,by simpa [line,hq,h2] using mem_image_of_mem label h⟩
  obtain ⟨i,hi,hv⟩ := h
  refine ⟨_,hv,?_⟩
  suffices ∀ l : List ℕ, i ∈ l →
      (l.foldr (fun j mask => 2^(line d x q j) ||| mask) 0 : ℕ).testBit
        (line d x q i) = true from this _ (List.mem_range.mpr (by omega))
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro h
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · left; simp
    · exact Or.inr (ih h)

def unused (C : Finset (ℕ × ℕ)) (used : ℕ) :=
  (C.image label).filter fun v => used.testBit v = false

lemma fewer {mask : ℕ} (hx : x ∈ C.image label) (hu : used.testBit x = false)
    (hm : mask.testBit x = true) : #(unused C (used ||| mask)) < #(unused C used) := by
  apply card_lt_card
  constructor
  · intro v hv
    simp only [unused, mem_filter, Nat.testBit_or, Bool.or_eq_false_iff] at hv
    exact mem_filter.mpr ⟨hv.1,hv.2.1⟩
  · intro h
    have he := (mem_filter.mp (h (mem_filter.mpr ⟨hx,hu⟩))).2
    simp [Nat.testBit_or, hm] at he

lemma run_sound (ha : Axes d X C) (hd : Diag d X C) {fuel code : ℕ}
    (hc : ∀ v ∈ C.image label, yes.testBit v = false)
    (h : run d X fuel yes used m code = true) : m ≤ #(unused C used) := by
  induction fuel generalizing yes used m code with
  | zero =>
    simp only [run, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    rw [run] at h
    split at h
    · rename_i h0; rw [beq_iff_eq.mp h0]; omega
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨⟨hu,hl⟩,hr⟩ := h
      by_cases hv : code % 4096 ∈ C.image label
      · exact le_trans (Nat.le_succ_of_pred_le (ih hc hr)) (fewer hv hu (by simp))
      · apply ih _ hl
        intro i hi
        have ne : code % 4096 ≠ i := fun e => hv (e ▸ hi)
        simp [Nat.testBit_or,hc i hi,ne]
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨hf,eq⟩,hr⟩ := h
      obtain ⟨v,hv,hm⟩ := hit ha hd hf
      have he := congrArg (fun z : ℕ => z.testBit v) eq
      simp [Nat.testBit_and,hm,hc v hv] at he
      exact le_trans (Nat.le_succ_of_pred_le (ih hc hr)) (fewer hv he hm)

/-- Minimum size for covering all three directions. The lower bound
allows the diagonal constraints to play an essential role. -/
def Exact (d X m : ℕ) : Prop :=
  (∀ C, Axes d X C → Diag d X C → m ≤ #C) ∧
    ∃ C, Axes d X C ∧ Diag d X C ∧ (∀ z ∈ C, 2^z.1*3^z.2 ≤ X) ∧ #C = m

/-- A certified minimum is the threshold for the mixed coloring problem. -/
theorem Exact.mixed_iff (h : Exact d X m) (hx : X < 4^d) (r : ℕ) :
    MixedForces (grid X) (IsGridAP d X) d r ↔ r < m := by
  rw [mixed_grid_iff]
  obtain ⟨lower,C,ha,hd,_,hc⟩ := h
  exact ⟨fun hf => (hf C ((gridCover_iff hx).mpr ⟨ha,hd⟩)).trans_le hc.le,
    fun hr S hs => hr.trans_le (lower S hs.axes_diag.1 hs.axes_diag.2)⟩

/-- Test every possible starting point. Under X < 4^d each coordinate of
a start is less than d, even for vertical and diagonal progressions. -/
def covers (d Y : ℕ) (L : List (ℕ × ℕ)) :=
  (List.range d).all fun i => (List.range d).all fun j =>
    (!decide (2^(d+i)*3^j ≤ Y) || (List.range (d+1)).any (fun t => L.contains (i+t,j))) &&
    (!decide (2^i*3^(d+j) ≤ Y) ||
      ((List.range (d+1)).any (fun t => L.contains (i,j+t)) &&
       (List.range (d+1)).any (fun t => L.contains (i+(d-t),j+t))))

private lemma small {i j : ℕ} (hx : X < 4^d)
    (h : 2^d * (2^i * 3^j) ≤ X) : i < d ∧ j < d := by
  have hi : 2^i * 3^j < 2^d := by
    have e : 4^d = 2^d * 2^d := by rw [← Nat.mul_pow]
    rw [e] at hx
    exact Nat.lt_of_mul_lt_mul_left (h.trans_lt hx)
  constructor
  · by_contra! he
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  · by_contra! he
    exact hi.not_ge (((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

def Segment (d m a b : ℕ) := ∀ X, a ≤ X → X < b → X < 4^d → Exact d X m

theorem segment {a b fuel code : ℕ} {L : List (ℕ × ℕ)}
    (lo : run d a fuel 0 0 m code = true)
    (hi : covers d (b-1) L = true) (size : L.length ≤ m) : Segment d m a b := by
  intro X ha hb hx
  have lower (C : Finset (ℕ × ℕ)) (hA : Axes d X C) (hD : Diag d X C) : m ≤ #C := by
    have aa : Axes d a C := ⟨fun i j h => hA.1 i j (h.trans ha),
      fun i j h => hA.2 i j (h.trans ha)⟩
    have dd : Diag d a C := fun i j h => hD i j (h.trans ha)
    exact (run_sound aa dd (by simp) lo).trans ((card_filter_le _ _).trans card_image_le)
  let C := L.toFinset.filter fun z => 2^z.1 * 3^z.2 ≤ X
  have fit {i j : ℕ} (h : (i,j) ∈ L) (he : 2^i*3^j ≤ X) : (i,j) ∈ C :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr h,he⟩
  simp only [covers, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, List.contains_iff_mem] at hi
  have h1 (i j : ℕ) (h : 2^(d+i)*3^j ≤ X) : ∃ t ≤ d, (i+t,j) ∈ C := by
    obtain ⟨hip,hjp⟩ := small hx (i:=i) (j:=j) (by rwa [← Nat.mul_assoc, ← Nat.pow_add])
    obtain ⟨t,ht,hm⟩ := (hi i hip j hjp).1.resolve_left (not_not.mpr (by omega))
    exact ⟨t,by omega,fit hm ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : i+t ≤ d+i))).trans h)⟩
  have h2 (i j : ℕ) (h : 2^i*3^(d+j) ≤ X) :
      (∃ t ≤ d, (i,j+t) ∈ C) ∧ (∃ t ≤ d, (i+(d-t),j+t) ∈ C) := by
    have base : 2^d * (2^i * 3^j) ≤ X := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d))
      rwa [Nat.mul_left_comm, ← Nat.pow_add]
    obtain ⟨hip,hjp⟩ := small hx base
    obtain ⟨⟨t,ht,hm⟩,⟨u,hu,hn⟩⟩ := (hi i hip j hjp).2.resolve_left (not_not.mpr (by omega))
    refine ⟨⟨t,by omega,fit hm ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega : j+t ≤ d+j))).trans h)⟩,
      ⟨u,by omega,fit hn ?_⟩⟩
    rw [Nat.pow_add, Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (d-u))))
    rwa [← Nat.pow_add,show d-u+(j+u) = d+j by omega]
  have aa : Axes d X C := ⟨h1, fun i j h => (h2 i j h).1⟩
  have dd : Diag d X C := fun i j h => (h2 i j h).2
  exact ⟨lower,C,aa,dd,fun _ hz => (mem_filter.mp hz).2,
    le_antisymm ((card_filter_le _ _).trans (L.toFinset_card_le.trans size)) (lower C aa dd)⟩

def Chain (d : ℕ) : ℕ → ℕ → List ℕ → Prop
  | m, a, [] => Segment d m a (4^d)
  | m, a, t::ts => a ≤ t ∧ Segment d m a t ∧ Chain d (m+1) t ts

private lemma Chain.before {a : ℕ} {l : List ℕ} (h : Chain d m a l) (hx : X < a) :
    count X l = 0 := by
  induction l generalizing m a with
  | nil => rfl
  | cons t ts ih =>
    rw [Chain] at h
    have ht := hx.trans_le h.1
    simp [count,ih h.2.2 ht,ht.not_ge]

lemma Chain.exact {a : ℕ} {l : List ℕ} (h : Chain d m a l) (ha : a ≤ X) (hx : X < 4^d) :
    Exact d X (m + count X l) := by
  induction l generalizing m a with
  | nil =>
    rw [Chain] at h
    exact h X ha hx hx
  | cons t ts ih =>
    rw [Chain] at h
    rw [count]
    by_cases ht : t ≤ X
    · rw [ite_eq_left ht, ← Nat.add_assoc]
      exact ih h.2.2 ht
    · rw [ite_eq_right ht, h.2.2.before (Nat.lt_of_not_ge ht)]
      exact h.2.1 X ha (Nat.lt_of_not_ge ht) hx

end MasterThesis.Simplex.Numeric
