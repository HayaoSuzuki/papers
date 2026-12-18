module
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace MasterThesis
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

/-- A short odd closed walk contains an odd cycle of at most its length.
Remove a repeated-vertex segment or keep it, according to its parity. -/
theorem oddCycleOfClosedWalk {v : V} (w : G.Walk v v) (ho : Odd w.length) :
    ∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  generalize hw : w.length = k at ho ⊢
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
  subst k
  by_cases h : w.tail.IsPath
  · have hne : w.length ≠ 1 := fun e => (adj_of_length_eq_one e).ne rfl
    have h3 : 3 ≤ w.length := by rw [Nat.odd_iff] at ho; omega
    exact ⟨v,w,isCycle_iff_isPath_tail_and_le_length.mpr ⟨h,h3⟩,ho,le_rfl⟩
  cases w with
  | nil => simp at ho
  | cons e q =>
    have hn : ¬ q.IsPath := by simpa using h
    rw [isPath_iff_isSubwalk_imp_nil] at hn
    push Not at hn
    obtain ⟨u,r,⟨a,b,eq⟩,nr⟩ := hn
    have hr := not_nil_iff_lt_length.mp nr
    have len : (cons e q).length = a.length + r.length + b.length + 1 := by
      rw [eq, length_cons, length_append, length_append]
    by_cases odd : Odd r.length
    · obtain ⟨z,c,hc,hodd,le⟩ := ih r.length (by omega) r rfl odd
      exact ⟨z,c,hc,hodd,by omega⟩
    · have hshort : Odd (cons e (a.append b)).length := by
        rw [length_cons, length_append]
        rw [Nat.odd_iff] at ho odd ⊢
        omega
      obtain ⟨z,c,hc,hodd,le⟩ := ih (cons e (a.append b)).length
        (by rw [length_cons, length_append]; omega) (cons e (a.append b)) rfl hshort
      rw [length_cons, length_append] at le
      exact ⟨z,c,hc,hodd,by omega⟩

/-- Lemma 2.6. Color each component by the parity of distance from a root. -/
theorem lemma_2_6 (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ v : V, ∀ c : G.Walk v v, c.IsCycle → ¬ Odd c.length := by
  constructor
  · intro h v c _ ho
    have h3 := c.three_le_chromaticNumber_of_odd_loop ho
    have := h3.trans h.chromaticNumber_le
    norm_cast at this
  · intro h
    apply colorable_iff_forall_connectedComponent.mpr
    intro C
    obtain ⟨v,hv⟩ := C.nonempty_supp
    let root : C := ⟨v,hv⟩
    let f (a : C) := C.toSimpleGraph.dist root a
    refine ⟨Coloring.mk (fun a => ⟨f a % 2, by omega⟩) ?_⟩
    intro a b hab he
    have heq : f a % 2 = f b % 2 := congrArg Fin.val he
    obtain ⟨p,hp⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist root a
    obtain ⟨q,hq⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist root b
    let w := ((p.concat hab).append q.reverse).map C.toSimpleGraph_hom
    have odd : Odd w.length := by
      unfold w
      rw [length_map,length_append,length_concat,length_reverse,hp,hq,Nat.odd_iff]
      unfold f at heq
      omega
    obtain ⟨z,c,hc,ho,_⟩ := oddCycleOfClosedWalk w odd
    exact h z c hc ho

end MasterThesis
