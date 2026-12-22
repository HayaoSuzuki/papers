module
public import ChapterTwo.RimBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MasterThesis.Layers.Bridge.Rim
open SimpleGraph Finset Real
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m j : ℕ}

def toll (m j : ℕ) := if 7*j^2 < 2*m then 8*j-1 else m

lemma rate (hm : 41 ≤ m) (hj : 2 ≤ j) :
    (toll m j:ℝ)*sin (π/(4*j))^2 ≤ 11/5 := by
  by_cases h : j = 2
  · subst j
    have eq : toll m 2 = 15 := by unfold toll; norm_num; omega
    rw [eq]
    norm_num
    rw [div_pow,Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hl : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
  have upper : 2*(toll m j:ℝ) ≤ 7*(j:ℝ)^2 := by
    have upper' : 2*toll m j ≤ 7*j^2 := by
      unfold toll
      split
      · have hj' : 3 ≤ j := by omega
        have : 3*j ≤ j^2 := by simpa [sq] using Nat.mul_le_mul_right j hj'
        omega
      · omega
    exact_mod_cast upper'
  have le : sin (π/(4*j))^2 ≤ (π/(4*j))^2 :=
    pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos]))) (sin_le (by positivity)) 2
  apply le_trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (toll m j)))
  field_simp
  have bound : π^2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) (toll m j)),
    upper,sq_nonneg (j:ℝ)]

lemma window (b : ℕ → ℝ) {n : ℝ} (hn : 0 < n) (hj : 0 < j)
    (mono : Monotone b) (h0 : b 0 = 0) (hmax : ∀ i, b i ≤ n) :
    ∃ i, i+2 ≤ 2*j ∧ (b (i+1)-b i)*(b (i+2)-b (i+1)) ≤
      (n^2-(n-b (i+1))^2) * sin (π/(4*j))^2 := by
  let θ (i : ℕ) := arccos ((n-b i)/n)
  have hp (i : ℕ) : 0 ≤ b i := h0 ▸ mono (Nat.zero_le i)
  have hm : Monotone θ := fun _ _ h => arccos_le_arccos
    (div_le_div_of_nonneg_right (sub_le_sub_left (mono h) _) hn.le)
  have hu (i : ℕ) : θ i ≤ π/2 :=
    arccos_le_pi_div_two.mpr (div_nonneg (sub_nonneg.mpr (hmax i)) hn.le)
  have hc (i : ℕ) : n*cos (θ i) = n-b i := by
    unfold θ
    rw [cos_arccos ((le_div_iff₀ hn).mpr (by linarith [hmax i]))
          ((div_le_iff₀ hn).mpr (by linarith [hp i]))]
    field_simp
  let f (l : ℕ) := θ (2*l)
  have small : ∑ l ∈ range j, (f (l+1)-f l) ≤ ∑ _ ∈ range j, 2*(π/(4*j)) := by
    rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul]
    have eq : (j:ℝ)*(2*(π/(4*j))) = π/2 := by field_simp; norm_num
    rw [eq]
    exact (sub_le_self _ (arccos_nonneg _)).trans (hu _)
  obtain ⟨l,hl,le⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hj.ne') small
  let i := 2*l
  have gap : θ (i+2)-θ i ≤ 2*(π/(4*j)) := by simpa only [f,i,Nat.mul_succ] using le
  refine ⟨i,by have := mem_range.mp hl; unfold i; omega,?_⟩
  let u := (θ (i+2)+θ i)/2
  let v := (θ (i+2)-θ i)/2
  have hv : v ≤ π/(4*j) := by unfold v; linarith
  have hv' : 0 ≤ v := div_nonneg (sub_nonneg.mpr (hm (by omega))) (by norm_num)
  have ha := angular_product n (n-b (i+1)) u v
  rw [show u-v = θ i by unfold u v; ring,show u+v = θ (i+2) by unfold u v; ring,
    hc,hc,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left] at ha
  have ub : π/(4*j) ≤ π/2 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith [show (1:ℝ) ≤ j by exact_mod_cast hj])
  refine ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hv' (by linarith [pi_pos]))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ub hv) 2) ?_)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (hmax _))
    (sub_le_self _ (hp _)) _)

def part (G : SimpleGraph V) (U : Finset V) (x : V) (i : ℕ) :=
  U.filter fun y => G.Reachable x y ∧ G.dist x y < i

lemma cheap_ball (G : SimpleGraph V) (hm : 41 ≤ m) (hj : 2 ≤ j)
    {U : Finset V} {x : V} (hx : x ∈ U) :
    ∃ i, i+2 ≤ 2*j ∧ ∃ B ⊆ U, x ∈ B ∧
      (∀ y ∈ B, G.Reachable x y ∧ G.dist x y ≤ i) ∧
      5*toll m j*#(links G B (U \ B)) + 11*#(U \ B)^2 ≤ 11*#U^2 := by
  let A := part G U x
  have mon : Monotone A := by
    intro u v huv y hy
    obtain ⟨hy,r,p⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,r,p.trans_le huv⟩
  have sub (i : ℕ) : A i ⊆ U := filter_subset _ _
  let b (i : ℕ) : ℝ := #(A i)
  have h0 : b 0 = 0 := by simp [b,A,part]
  have pos : (0:ℝ) < #U := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  obtain ⟨i,hi,le⟩ := window b pos (by omega : 0 < j)
    (fun _ _ h => Nat.cast_le.mpr (card_le_card (mon h))) h0
    (fun i => Nat.cast_le.mpr (card_le_card (sub i)))
  let B := A (i+1)
  refine ⟨i,hi,B,sub _,mem_filter.mpr ⟨hx,.rfl,by simp⟩,?_,?_⟩
  · intro y hy
    exact ⟨(mem_filter.mp hy).2.1,Nat.le_of_lt_succ (mem_filter.mp hy).2.2⟩
  have inc : links G B (U \ B) ⊆ (B \ A i) ×ˢ (A (i+2) \ B) := by
    rintro ⟨u,v⟩ p
    obtain ⟨pair,e⟩ := mem_filter.mp p
    obtain ⟨hu,hv⟩ := mem_product.mp pair
    obtain ⟨hv',no⟩ := mem_sdiff.mp hv
    obtain ⟨_,ru,du⟩ := mem_filter.mp hu
    change G.Adj u v at e
    change G.dist x u < i+1 at du
    have rv := ru.trans e.reachable
    have ll := e.reachable.dist_triangle_right x
    rw [dist_eq_one_iff_adj.mpr e] at ll
    have lower : i+1 ≤ G.dist x v := le_of_not_gt fun lt => no (mem_filter.mpr ⟨hv',rv,lt⟩)
    refine mem_product.mpr ⟨mem_sdiff.mpr ⟨hu,fun ha => ?_⟩,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv',rv,by change G.dist x v < i+2; omega⟩,no⟩⟩
    have : G.dist x u < i := (mem_filter.mp ha).2.2
    omega
  have step (k : ℕ) : (#(A (k+1) \ A k):ℝ) = b (k+1)-b k := by
    rw [card_sdiff_of_subset (mon (by omega)),Nat.cast_sub (card_le_card (mon (by omega)))]
  have edge : (#(links G B (U \ B)):ℝ) ≤ (b (i+1)-b i)*(b (i+2)-b (i+1)) := by
    rw [← step i,← step (i+1)]
    exact_mod_cast (card_le_card inc).trans_eq (card_product _ _)
  have eq : (#(U \ B):ℝ) = #U-b (i+1) := by
    rw [card_sdiff_of_subset (sub _),Nat.cast_sub (card_le_card (sub _))]
  have nz : 0 ≤ (#U:ℝ)^2-(#(U \ B):ℝ)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_card sdiff_subset)) 2)
  rw [← eq] at le
  have out : 5*(toll m j:ℝ)*#(links G B (U \ B)) + 11*(#(U \ B):ℝ)^2 ≤ 11*(#U:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (edge.trans le) (Nat.cast_nonneg (toll m j)),
      mul_le_mul_of_nonneg_left (rate hm hj) nz]
  exact_mod_cast out

def tint (s a : Fin m) (d : ℕ) : Fin 2 :=
  ⟨(a.val + d + (if a.val ≤ s.val then 1 else 0))%2,by omega⟩

lemma short_cost (ho : Odd m) {a b : Fin m} {u v l : ℕ} (h : Short a b (u+1+v))
    (cap : u+1+v ≤ l) :
    #(univ.filter fun s => tint s a u = tint s b v) ≤ l := by
  obtain ⟨z,hz,par,dist⟩ := h
  have odd := Nat.odd_iff.mp ho
  have small {i j : Fin m} {p q : ℕ} (hp : z%2 = (p+1+q)%2)
      (step : i.val+z = j.val ∨ i.val+z = j.val+m) :
      #(univ.filter fun s => tint s i p = tint s j q) ≤ z := by
    rcases step with direct|wrap
    · apply le_trans (b:=#(Ico i j))
      · apply card_le_card
        intro s hs
        have eq := congrArg Fin.val (mem_filter.mp hs).2
        simp only [tint] at eq
        rw [mem_Ico]
        simp only [Fin.le_def,Fin.lt_def]
        split_ifs at eq <;> omega
      rw [Fin.card_Ico]
      omega
    apply le_trans (b:=#(Ici i ∪ Iio j))
    · apply card_le_card
      intro s hs
      have eq := congrArg Fin.val (mem_filter.mp hs).2
      simp only [tint] at eq
      simp only [mem_union,mem_Ici,mem_Iio,Fin.le_def,Fin.lt_def]
      split_ifs at eq <;> omega
    apply le_trans (card_union_le _ _)
    rw [Fin.card_Ici,Fin.card_Iio]
    omega
  apply le_trans _ (hz.trans cap)
  rcases dist with e|e|e|e
  · exact small par (.inl e)
  · exact small par (.inr e)
  · simpa only [eq_comm] using small (i:=b) (j:=a) (p:=v) (q:=u) (by omega) (.inl e)
  simpa only [eq_comm] using small (i:=b) (j:=a) (p:=v) (q:=u) (by omega) (.inr e)

lemma tint_start [NeZero m] (s a : Fin m) : tint s a 1 = 1-paint s a := by
  unfold paint turn
  split <;> rename_i h
  · rw [sub_sub_cancel]
    ext
    simp only [tint,ite_eq_left h]
    omega
  have e : tint s a 1 ≠ (⟨a.val%2,by omega⟩ : Fin 2) := by
    simp only [ne_eq,Fin.ext_iff,tint,ite_eq_right h]
    omega
  generalize tint s a 1 = x at *
  generalize (⟨a.val%2,by omega⟩ : Fin 2) = y at *
  revert e
  fin_cases x <;> fin_cases y <;> decide

lemma parity {x y z : V} (e : G.Adj y z)
    (hy : G.Reachable x y) (hz : G.Reachable x z)
    (hg : OddGirthAtLeast G m)
    (len : G.dist x y + 1 + G.dist x z < m) :
    G.dist x y % 2 ≠ G.dist x z % 2 := by
  intro eq
  obtain ⟨p,hp⟩ := hy.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := hz.exists_walk_length_eq_dist
  have py : Reach G x y (G.dist x y) := ⟨p,hp⟩
  have pz : Reach G x z (G.dist x z) := ⟨q,hq⟩
  obtain ⟨w,hw⟩ := (py.join (one e)).join pz.rev
  obtain ⟨u,c,cyc,odd,le⟩ := oddCycleOfClosedWalk w (by rw [Nat.odd_iff]; omega)
  have := hg u c cyc odd
  omega

end MasterThesis.Layers.Bridge.Rim
