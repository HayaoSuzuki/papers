module
public import MixedVanDerWaerden.Rows

/-! Checking successive rows by tracking the last prime and the largest
least prime factor encountered since that prime. -/
@[expose] public section
noncomputable section
namespace MixedVanDerWaerden

/-- The parameter p is the largest prime at most k. -/
def Classified (k : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ≤ k ∧ (∀ u, p < u → u ≤ k → ¬u.Prime) ∧
    ∀ r, 2 ≤ r → r < k → w₂ k r = rowValue p k r

private def scan (p D n : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 =>
    if n.minFac = n then scan n 2 (n+1) t
    else
      let d := max D n.minFac
      decide (charge d * (n-p) + (2*(n-p)-3) < n) && scan p d (n+1) t

private theorem checked {p D n t : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (pn : p ≤ n)
    (bd : 2 ≤ D) (fac : ∀ u, p < u → u < n → u.minFac ≤ D)
    (no : ∀ u, p < u → u < n → ¬u.Prime)
    (ok : scan p D n t = true) : ∀ k, n ≤ k → k < n+t → Classified k := by
  induction t generalizing p D n with
  | zero => intros; omega
  | succ t ih =>
    rw [scan] at ok
    intro k kn kt
    split at ok
    · rename_i prime
      have np := Nat.prime_def_minFac.mpr ⟨by omega,prime⟩
      rcases kn.eq_or_lt with eq | lt
      · subst k
        refine ⟨n,np,le_rfl,fun _ _ _ => by omega,?_⟩
        intro r hr rn
        simp only [rowValue, ite_eq_left (show r < n.minFac by omega)]
        exact below_factor (by omega) hr (by omega)
      · exact ih np (by omega) (by omega) le_rfl (by intros; omega) (by intros; omega)
          ok k lt (by omega)
    · rename_i composite
      obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp ok
      have lt : p < n := by
        have := hp.minFac_eq
        by_contra! le
        rw [show n = p by omega] at composite
        contradiction
      have F : ∀ u, p < u → u < n+1 → u.minFac ≤ max D n.minFac := by
        intro u pu un
        rcases (show u ≤ n by omega).eq_or_lt with eq | less
        · subst u; exact le_max_right _ _
        · exact (fac u pu less).trans (le_max_left _ _)
      have N : ∀ u, p < u → u < n+1 → ¬u.Prime := by
        intro u pu un
        rcases (show u ≤ n by omega).eq_or_lt with eq | less
        · subst u; exact fun prime => composite prime.minFac_eq
        · exact no u pu less
      rcases kn.eq_or_lt with eq | more
      · subst k
        have run : Run p n (max D n.minFac) :=
          ⟨hp,by have := hp.eq_two_or_odd; omega,by omega,lt,by omega,fun u hu h => F u hu (by omega),
           of_decide_eq_true h⟩
        exact ⟨p,hp,pn,fun u hu h => N u hu (by omega),fun _ => run.evaluate⟩
      · exact ih hp lo (by omega) (bd.trans (le_max_left _ _)) F N rest k more (by omega)

private theorem from_prime {p t : ℕ} (lo : 5 ≤ p) (prime : p.minFac = p)
    (ok : scan p 2 p t = true) : ∀ k, p ≤ k → k < p+t → Classified k :=
  checked (Nat.prime_def_minFac.mpr ⟨by omega,prime⟩) lo le_rfl le_rfl
    (by intros; omega) (by intros; omega) ok

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rows_to_10000 (k : ℕ) (lo : 1693 ≤ k) (hi : k ≤ 10000) : Classified k :=
  from_prime (p := 1693) (t := 8308) (by decide) (by decide +kernel)
    (by decide +kernel) k lo (by omega)

set_option maxRecDepth 4096 in
theorem example_206 :
    w₂ 206 5 = 1027 ∧ w₂ 206 6 = 1224 ∧ w₂ 206 8 = 1606 := by
  have run : Run 199 206 7 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
    intro u hu uk
    have factors : ∀ i : Fin 7, (200+i.val).minFac ≤ 7 := by decide +kernel
    have h := factors ⟨u-200,by omega⟩
    change (200+(u-200)).minFac ≤ 7 at h
    rwa [show 200+(u-200) = u by omega] at h
  rw [run.evaluate (r := 5) (by decide) (by decide),
      run.evaluate (r := 6) (by decide) (by decide),
      run.evaluate (r := 8) (by decide) (by decide)]
  decide +kernel

end MixedVanDerWaerden
