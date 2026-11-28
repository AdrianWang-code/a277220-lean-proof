import Base
import Tail
import Conclusion

namespace A277220
open Ratio Conclusion

/-- The two adjacent-ratio inequalities at every index beyond the finite certificate. -/
private theorem infiniteTail (n : ℕ) (hn : 64 ≤ n) :
    scaled (Real.goldenRatio+4) (fun i ↦ (a i : ℝ)) (n-1) <
      scaled (Real.goldenRatio+4) (fun i ↦ (a i : ℝ)) n ∧
    scaled (Real.goldenRatio+4) (fun i ↦ (a i : ℝ)) n <
      (1+1/(n:ℝ))*scaled (Real.goldenRatio+4) (fun i ↦ (a i : ℝ)) (n-1) := by
  let p := Real.goldenRatio
  let q := Real.goldenConj
  let A := p+4
  let u := b p
  let v := b q
  let y := scaled A u
  let z := scaled A (fun i ↦ (a i : ℝ))
  let d := 1/(100*(n:ℝ)^2)
  have hp : 0 < p := Real.goldenRatio_pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hp2 : p^2 = p+1 := Real.goldenRatio_sq
  have hplo : 8/5 < p := Conclusion.golden_bounds.1
  have hphi : p ≤ 9/5 := Conclusion.golden_bounds.2.le
  have hqsum : p+q=1 := Real.goldenRatio_add_goldenConj
  have hqhi : q < -(3/8) := by linarith only [hqsum,hplo]
  have base := base_exact p hp2 u (b_zero p) (b_one p) (b_recur_succ p)
  have hb := base_band p hp2 hp u base.1 base.2
  have hs := band_induct p hp hphi (fun k ↦ y (k+19))
      (by simpa [y, scaled, A] using hb.1) (b_scaled_recur hp)
  have bands (i : ℕ) (hi : 19 ≤ i) :
      band 20 (i:ℝ) < y i ∧ y i < band 32 (i:ℝ) := by
    have e : i-19+19 = i := by omega
    have e' : ((i-19 : ℕ):ℝ)+19 = (i:ℝ) := by
      exact_mod_cast e
    simpa only [e,e'] using hs (i-19)
  have uLo (i : ℕ) (hi : 19 ≤ i) : (5:ℝ)^i/64 < u i :=
    Tail.alpha_lower p u hplo.le hb.2 (fun j hj ↦ (bands j hj).1) i hi
  have vHi (i : ℕ) : 0 < v i ∧ v i ≤ (7/2:ℝ)^i :=
    Tail.beta_bound q v Real.neg_one_lt_goldenConj hqhi Real.goldenConj_sq
      (b_zero q) (b_one q) (b_recur_succ q) i
  have hErr (i : ℕ) (hi : n-1 ≤ i) : 0 ≤ v i/u i ∧ v i/u i ≤ d :=
    Tail.error_bound n i hn hi (uLo i (by omega)) (vHi i)
  have hN : (64:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have eN : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hdelta : 0 ≤ d ∧ d ≤ 1/3 := Tail.delta_bounds n hn
  have hr (i : ℕ) (hi : n-1 ≤ i) : |z i-y i| ≤ 3*d := by
    have hqB : (19:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 19 ≤ i by omega)
    have hy0 : 0 ≤ y i := by
      dsimp [y, scaled]
      exact (div_pos (Conclusion.b_pos hp _) (mul_pos hA (Conclusion.b_pos hp _))).le
    have hy1 : y i ≤ 1 := ((bands i (by omega)).2.trans
      (Tail.upper_band_lt_one hqB)).le
    have hAi : (a i : ℝ) ≠ 0 := (show (0:ℝ) < (a i : ℝ) by
      exact_mod_cast (Conclusion.a_pos (n := i) (by omega))).ne'
    have hm := Tail.perturb_id (show Real.sqrt 5 ≠ 0 by positivity) hA.ne'
      (Conclusion.b_pos hp i).ne' (Conclusion.b_pos hp (i+1)).ne' hAi
      (binet_bridge i) (binet_bridge (i+1))
    change z i = y i*(1-v (i+1)/u (i+1))/(1-v i/u i) at hm
    rw [hm]
    exact Tail.perturb_le ⟨hy0,hy1⟩ hdelta (hErr i hi) (hErr (i+1) (by omega))
  have prev := bands (n-1) (by omega)
  rw [eN] at prev
  have curr := bands n (by omega)
  have hhalf : (1/2:ℝ) ≤ band 20 ((n:ℝ)-1) :=
    (by norm_num : (1/2:ℝ) ≤ 9/10).trans
      (Tail.lower_band_large (x := (n:ℝ)-1) (by linarith)).le
  exact robust hN prev.1 prev.2 curr.1 curr.2 hhalf rfl
    (hr (n-1) (by omega)) (hr n (by omega))

/-- Strong form of Kowitz–Zhao, Journal of Integer Sequences 29 (2026),
Article 26.5.8, Conjecture 26, in the literal Catalan–Fibonacci binomial convolution. -/
theorem kowitz_zhao_conjecture_26 :
    let s : ℕ → ℕ := fun n ↦ ∑ k ∈ Finset.range (n+1),
      n.choose k * catalan (n-k) * Nat.fib k
    (∀ n : ℕ, 1 ≤ n → 0 < s n) ∧
    ∀ n : ℕ, 2 ≤ n →
      (s n)^2 < s (n-1)*s (n+1) ∧
      n*(s (n-1)*s (n+1)) < (n+1)*(s n)^2 := by
  dsimp
  simp only [← a_eq_binomial_convolution]
  refine ⟨fun n hn ↦ Conclusion.a_pos (by omega), ?_⟩
  exact combine_finite_tail (A := Real.goldenRatio+4)
    (by linarith only [Real.goldenRatio_pos]) infiniteTail

#print axioms kowitz_zhao_conjecture_26
end A277220
