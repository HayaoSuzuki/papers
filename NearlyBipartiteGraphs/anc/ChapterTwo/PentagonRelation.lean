module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace MasterThesis.PentagonRelation

variable {V : Type*} (G : SimpleGraph V) (Y : Set V)

/-- Two draws can represent the same vertex. A link then records whether
that vertex has a neighbor in the retained set. -/
def Link (a b : V) : Prop :=
  a ∈ Y ∧ b ∈ Y ∧ ∃ w ∈ Y, G.Adj a w ∧ G.Adj b w

def Pentagon : Prop :=
  ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y, ∃ e ∈ Y,
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a ∧
    [a, b, c, d, e].Nodup

/-- The local conditions on an auxiliary relation. The last two only
involve triples. Links may use witnesses outside a given sample. -/
structure Admissible (T : V → V → Prop) : Prop where
  symm : ∀ ⦃a b⦄, T a b → T b a
  retained : ∀ ⦃a b⦄, T a b → a ∈ Y ∧ b ∈ Y
  separate : ∀ ⦃a b⦄, T a b → ¬ G.Adj a b
  force : ∀ ⦃a b w⦄, a ∈ Y → b ∈ Y → w ∈ Y → G.Adj a w → G.Adj b w → T a b
  avoid : ∀ ⦃a b w⦄, T a w → T b w → ¬ G.Adj a b

variable {G Y}

theorem Admissible.no_pentagon {T : V → V → Prop} (h : Admissible G Y T) :
    ¬ Pentagon G Y := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, ab, bc, cd, de, ea, -⟩
  exact h.avoid (h.force ha hd he ea.symm de) (h.force hb hd hc bc cd.symm) ab

variable (tf : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
include tf

theorem three_step {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) :
    a ≠ d := by
  rintro rfl
  exact tf ab bc cd.symm

theorem five_distinct {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) : [a,b,c,d,e].Nodup := by
  simp [ab.ne, bc.ne, cd.ne, de.ne, ea.symm.ne, three_step tf ab bc cd,
    three_step tf bc cd de, (three_step tf cd de ea).symm,
    (three_step tf de ea ab).symm, (three_step tf ea ab bc).symm]

theorem link_admissible (h : ¬ Pentagon G Y) : Admissible G Y (Link G Y) where
  symm := by
    rintro a b ⟨ha, hb, w, hw, aw, bw⟩
    exact ⟨hb, ha, w, hw, bw, aw⟩
  retained := fun _ _ p => ⟨p.1, p.2.1⟩
  separate := by
    rintro a b ⟨-, -, w, -, aw, bw⟩
    exact tf aw bw.symm
  force := fun _ _ w ha hb hw aw bw => ⟨ha, hb, w, hw, aw, bw⟩
  avoid := by
    rintro a b d ⟨ha, hd, e, he, ae, de⟩ ⟨hb, -, c, hc, bc, dc⟩ ab
    exact h ⟨a, ha, b, hb, c, hc, d, hd, e, he, ab, bc, dc.symm, de, ae.symm,
      five_distinct tf ab bc dc.symm de ae.symm⟩

theorem iff_admissible : ¬ Pentagon G Y ↔ ∃ T, Admissible G Y T :=
  ⟨fun h => ⟨_, link_admissible tf h⟩, fun ⟨_, h⟩ => h.no_pentagon⟩

omit tf in
/-- Sampling with replacement or taking a homomorphic preimage.
Distinct inputs may have the same image. -/
theorem Admissible.pullback {W : Type*} {H : SimpleGraph W} {T : V → V → Prop}
    (h : Admissible G Y T) {f : W → V}
    (map : ∀ ⦃u v⦄, H.Adj u v → G.Adj (f u) (f v)) :
    Admissible H (f ⁻¹' Y) (fun a b => T (f a) (f b)) where
  symm := fun _ _ p => h.symm p
  retained := fun _ _ p => h.retained p
  separate := fun _ _ p q => h.separate p (map q)
  force := fun _ _ _ a b c p q => h.force a b c (map p) (map q)
  avoid := fun _ _ _ p q r => h.avoid p q (map r)

theorem no_pentagon_preimage {W : Type*} {H : SimpleGraph W} {f : W → V}
    (map : ∀ ⦃u v⦄, H.Adj u v → G.Adj (f u) (f v)) (h : ¬ Pentagon G Y) :
    ¬ Pentagon H (f ⁻¹' Y) :=
  ((link_admissible tf h).pullback map).no_pentagon

end MasterThesis.PentagonRelation
