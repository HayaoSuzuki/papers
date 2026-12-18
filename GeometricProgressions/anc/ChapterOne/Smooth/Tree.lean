module
public import ChapterOne.Smooth.Bits

/-! Each row represents a partial assignment. An internal row i has children
i+1 (include one vertex) and i+d (exclude it). The checker allows forgetting
constraints on either branch. It checks at most one new vertex across both. -/
@[expose] public section
namespace MasterThesis.SmoothProof

structure Vertex where
  x : ℕ
  yes : ℕ
  no : ℕ

structure Jump where
  dist : ℕ
  mask : ℕ

def jumps (ds : List Jump) := merge (ds.map Jump.mask)

def fetch (ds : List Jump) (m : ℕ) :=
  merge (ds.map fun d => d.mask &&& (m >>> d.dist))

def changeMask (ds : List Jump) (v : Vertex) :=
  removeBits (v.yes >>> 1) v.yes ||| removeBits (fetch ds v.no) v.no

def legal (ds : List Jump) (v : Vertex) :=
  !(v.yes ||| v.no).testBit 0 &&
  inside (jumps ds &&& (v.no >>> 1)) v.no &&
  inside (fetch ds v.yes) v.yes

def rows (n : ℕ) := 2^n - 1

def treeOK (n : ℕ) (ds : List Jump) (vs : List Vertex) :=
  decide (0 < n) &&
  ds.all (fun d => decide (0 < d.dist) &&
    inside d.mask ((rows n >>> 1) &&& (rows n >>> d.dist))) &&
  vs.all (legal ds) &&
  (uniqueMask (vs.map (changeMask ds)) &&& jumps ds == 0)

def Agrees (B : Set ℕ) (vs : List Vertex) (i : ℕ) :=
  ∀ v ∈ vs, (onBit v.yes i → v.x ∈ B) ∧ (onBit v.no i → v.x ∉ B)

@[simp] lemma on_rows (n i : ℕ) : onBit (rows n) i ↔ i < n := by
  simp [onBit, rows,Nat.testBit_two_pow_sub_one]

@[simp] lemma on_shift (x d i : ℕ) : onBit (x >>> d) i ↔ onBit x (d+i) := by
  simp [onBit, Nat.testBit_shiftRight]

lemma votes_two {α : Type} {l : List α} {f : α → ℕ} {i : ℕ} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) (px : onBit (f x) i) (py : onBit (f y) i) :
    2 ≤ votes i (l.map f) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons, votes_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · have h := votes_of_mem (List.mem_map_of_mem (f := f)
        ((List.mem_cons.mp hy).resolve_left (Ne.symm ne))) py
      rw [bit_iff.mpr px]; omega
    rcases List.mem_cons.mp hy with rfl | hn
    · have h := votes_of_mem (List.mem_map_of_mem (f := f) hm) px
      rw [bit_iff.mpr py]; omega
    · exact (ih hm hn).trans (Nat.le_add_left _ _)

variable {n i : ℕ} {ds : List Jump} {vs : List Vertex} {B : Set ℕ}

lemma fetched {d : Jump} {m : ℕ} (hd : d ∈ ds) (hm : onBit d.mask i)
    (hb : onBit m (d.dist+i)) : onBit (fetch ds m) i :=
  (on_merge _ _ _).mpr ⟨d,hd,(on_and _ _ _).mpr ⟨hm,(on_shift _ _ _).mpr hb⟩⟩

lemma branch (ok : treeOK n ds vs = true) {d : Jump} (hd : d ∈ ds)
    (hm : onBit d.mask i) (agree : Agrees B vs i) :
    Agrees B vs (1+i) ∨ Agrees B vs (d.dist+i) := by
  simp only [treeOK, Bool.and_eq_true, List.all_eq_true, legal, beq_iff_eq] at ok
  have js : onBit (jumps ds) i := (on_merge _ _ _).mpr ⟨d,hd,hm⟩
  have un : votes i (vs.map (changeMask ds)) ≤ 1 := by
    apply unique_sound
    intro hb
    have h := (on_and _ _ _).mpr ⟨hb,js⟩
    rw [ok.2] at h
    exact off_zero _ h
  by_cases hl : ∀ v ∈ vs, onBit v.yes (1+i) → v.x ∈ B
  · left
    intro v hv
    exact ⟨hl v hv, fun h => (agree v hv).2 (inside.elim (ok.1.2 v hv).1.2
      ((on_and _ _ _).mpr ⟨js,(on_shift _ _ _).mpr h⟩))⟩
  push Not at hl
  obtain ⟨v,hv,hp,hx⟩ := hl
  have cv : onBit (changeMask ds v) i := (on_or _ _ _).mpr (Or.inl
    ((on_remove _ _ _).mpr ⟨(on_shift _ _ _).mpr hp,mt (agree v hv).1 hx⟩))
  right
  intro w hw
  refine ⟨fun h => (agree w hw).1 (inside.elim (ok.1.2 w hw).2 (fetched hd hm h)),?_⟩
  intro h hwx
  have cw : onBit (changeMask ds w) i := (on_or _ _ _).mpr (Or.inr
    ((on_remove _ _ _).mpr ⟨fetched hd hm h,fun hh => (agree w hw).2 hh hwx⟩))
  have ne : v ≠ w := fun e => hx (e ▸ hwx)
  have := votes_two hv hw ne cv cw
  omega

theorem reach (ok : treeOK n ds vs = true) (B : Set ℕ) :
    ∃ i < n, ¬ onBit (jumps ds) i ∧ Agrees B vs i := by
  have checks := ok
  simp only [treeOK, legal, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at checks
  have root : Agrees B vs 0 := by
    intro v hv
    have h : ¬onBit (v.yes ||| v.no) 0 := by
      unfold onBit
      have := (checks.1.2 v hv).1.1
      simp [this]
    rw [on_or, not_or] at h
    exact ⟨fun hp => (h.1 hp).elim,fun hp => (h.2 hp).elim⟩
  suffices ∀ fuel i : ℕ, n ≤ i+fuel → i < n → Agrees B vs i →
      ∃ j < n, ¬onBit (jumps ds) j ∧ Agrees B vs j from
    this n 0 (by omega) checks.1.1.1 root
  intro fuel
  induction fuel with
  | zero => intro i h hi; omega
  | succ f ih =>
    intro i h hi ha
    by_cases stop : onBit (jumps ds) i
    · obtain ⟨d,hd,hm⟩ := (on_merge _ _ _).mp stop
      obtain ⟨pos,sub⟩ := checks.1.1.2 d hd
      have top := inside.elim sub hm
      rw [on_and, on_shift, on_shift, on_rows, on_rows] at top
      rcases branch ok hd hm ha with h1|h2
      · exact ih _ (by omega) top.1 h1
      · exact ih _ (by omega) top.2 h2
    · exact ⟨i,hi,stop,ha⟩

end MasterThesis.SmoothProof
