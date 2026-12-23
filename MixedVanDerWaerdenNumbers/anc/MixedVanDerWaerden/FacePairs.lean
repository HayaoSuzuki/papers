module
public import MixedVanDerWaerden.Defect

/-! At the first dimension above the axis threshold, each coordinate
slice of a minimum face cover has exactly one point over each reflection
pair in the other coordinates. -/

@[expose] public section
namespace MixedVanDerWaerden
open Finset Function

variable {k d : ℕ} {A : Finset (Fin d → Fin k)}

/-- Two hits in a common binary subcube agreeing somewhere coincide. -/
theorem face_pair_rigid (hk : 0 < k) (hd : 2 ≤ d)
    (cover : FaceCover A) (size : #A = k^(d-1)) {j : Fin d}
    {x y : Fin d → Fin k} (hx : x ∈ A) (hy : y ∈ A) (same : x j = y j)
    (a : Fin k) (px : ∀ i, i ≠ j → x i = a ∨ x i = a.rev)
    (py : ∀ i, i ≠ j → y i = a ∨ y i = a.rev) : x = y := by
  let S := univ.filter fun l => x l ≠ y l
  let s := fun i => decide (x i = a.rev)
  by_contra bad
  obtain ⟨l,hl⟩ := Function.ne_iff.mp bad
  have hs : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  have fixed : j ∉ S := by simp [S,same]
  have start : cubeLine x S s a = x := by
    funext i
    by_cases hi : i ∈ S
    · have p := px i (fun e => fixed (e ▸ hi))
      by_cases u : x i = a.rev
      · simp [cubeLine,hi,s,u]
      · simpa [cubeLine,hi,s,u] using (p.resolve_right u).symm
    · simp [cubeLine,hi]
  have stop : cubeLine x S s a.rev = y := by
    funext i
    by_cases hi : i ∈ S
    · have ne := (mem_filter.mp hi).2
      have ij : i ≠ j := fun e => fixed (e ▸ hi)
      by_cases u : x i = a.rev
      · have e := (py i ij).resolve_right (fun v => ne (u.trans v.symm))
        simp [cubeLine,s,u,hi,e]
      · have v := (px i ij).resolve_right u
        have e := (py i ij).resolve_left (fun w => ne (v.trans w.symm))
        simp [cubeLine,s,u,hi,e]
    · have e : x i = y i := by simpa [S] using hi
      simp [cubeLine,hi,e]
  have eq := tight_face hk hd cover size _ _ _ hs j fixed (start.symm ▸ hx) (stop.symm ▸ hy)
  exact bad (start.symm.trans (by rwa [eq]))

/-- Above each of the k binary sign patterns off j there is exactly
one hit. Its j-coordinate runs through the whole alphabet. -/
theorem face_pair_slice (even : Even k) (hd : 2 ≤ d) (side : k = 2^(d-1))
    (cover : FaceCover A) (size : #A = k^(d-1)) (j : Fin d) (u a : Fin k) :
    ∃! x, x ∈ A ∧ x j = u ∧ ∀ i, i ≠ j → x i = a ∨ x i = a.rev := by
  have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset (Fin d)) < #(univ : Finset (Fin d)) by simp; omega)
  choose f hf using fun s => cover (diagonal s a) {j} (fun _ => false)
    (singleton_nonempty j) ⟨l,hl⟩
  let x (s) := update (diagonal s a) j (f s)
  have hit (s) : x s ∈ A := by simpa only [axis_line] using hf s
  have fix (s) : x s j = f s := by simp [x]
  have off (s i) (ij : i ≠ j) : x s i = a ∨ x s i = a.rev := by
    cases e : s i <;> simp [x,ij,diagonal,e]
  have inj : Injective (fun s => (s j, f s)) := by
    intro s w eq
    obtain ⟨b,c⟩ := Prod.mk.inj eq
    have e := face_pair_rigid hk hd cover size (j := j) (hit s) (hit w)
      (by rw [fix,fix,c]) a (off s) (off w)
    funext i
    by_cases ij : i = j
    · rwa [ij]
    · have v := congrFun e i
      cases p : s i <;> cases q : w i <;>
        simp [x,ij,diagonal,p,q,reflection_free even,(reflection_free even a).symm] at v ⊢
  have onto : Surjective (fun s => (s j, f s)) := by
    refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩).2
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod]
    rw [side,Nat.mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  obtain ⟨s,hs⟩ := onto (false,u)
  have val := (fix s).trans (Prod.mk.inj hs).2
  refine ⟨x s,⟨hit s,val,off s⟩,?_⟩
  rintro y ⟨hy,ey,py⟩
  exact face_pair_rigid hk hd cover size hy (hit s) (ey.trans val.symm) a py (off s)

/-- Every reflection pair contributes a main-diagonal point at each
of the two values of the distinguished coordinate. -/
theorem face_pair_hit (even : Even k) (hd : 2 ≤ d) (side : k = 2^(d-1))
    (cover : FaceCover A) (size : #A = k^(d-1)) (j : Fin d) (a : Fin k) :
    ∃ s, s j = false ∧ diagonal s a ∈ A := by
  obtain ⟨x,⟨hx,eq,off⟩,_⟩ := face_pair_slice even hd side cover size j a a
  let s := fun i => decide (x i ≠ a)
  have e : diagonal s a = x := by
    funext i
    by_cases u : x i = a
    · simp [diagonal,s,u]
    · have ij : i ≠ j := by rintro rfl; exact u eq
      simpa [diagonal,s,u] using ((off i ij).resolve_left u).symm
  exact ⟨s,by simp [s,eq],e.symm ▸ hx⟩

/-- In the first dimension above the threshold each reflection cube
contains precisely a point and its opposite. -/
theorem face_pair_opposites (even : Even k) (hd : 2 ≤ d) (side : k = 2^(d-1))
    (cover : FaceCover A) (size : #A = k^(d-1)) (a : Fin k) :
    ∃ s, diagonal s a ≠ diagonal s a.rev ∧
      ∀ x, (x ∈ A ∧ ∀ i, x i = a ∨ x i = a.rev) ↔
        x = diagonal s a ∨ x = diagonal s a.rev := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨s,hj,hit⟩ := face_pair_hit even hd side cover size j a
  obtain ⟨y,⟨hy,yj,py⟩,uniq⟩ := face_pair_slice even hd side cover size j a.rev a
  have first : diagonal s a j = a := by simp [diagonal,hj]
  have p (i) : diagonal s a i = a ∨ diagonal s a i = a.rev := by
    cases h : s i <;> simp [diagonal,h]
  have py' (i) : y i = a ∨ y i = a.rev := by
    by_cases e : i = j
    · exact Or.inr (e.symm ▸ yj)
    · exact py i e
  have diff (i) : y i ≠ diagonal s a i := by
    intro eq
    have same := face_pair_rigid (Nat.zero_lt_of_lt a.isLt) hd cover size hy hit eq a
      (fun l _ => py' l) (fun l _ => p l)
    exact reflection_free even a (yj.symm.trans ((congrFun same j).trans first))
  have second : y = diagonal s a.rev := by
    funext i
    have ne := diff i
    rcases py' i with e|e <;> cases b : s i <;> simp [diagonal,b,e] at ne ⊢
  refine ⟨s,fun e => diff j (congrFun (second.trans e.symm) j),?_⟩
  intro x
  constructor
  · rintro ⟨hx,px⟩
    rcases px j with e|e
    · exact Or.inl (face_pair_rigid (Nat.zero_lt_of_lt a.isLt) hd cover size hx hit
        (e.trans first.symm) a (fun i _ => px i) (fun i _ => p i))
    · exact Or.inr ((uniq x ⟨hx,e,fun i _ => px i⟩).trans second)
  · rintro (rfl|rfl)
    · exact ⟨hit,p⟩
    · rw [← second]
      exact ⟨hy,py'⟩

end MixedVanDerWaerden
