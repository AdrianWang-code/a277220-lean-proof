import Bridge
import Ratio

/-! Algebraic links between the recurrence, normalized ratios, and the OEIS statement. -/
namespace A277220.Conclusion

/-- The normalization used for both the dominant term and the integer sequence. -/
noncomputable def scaled (A : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  v (i+1) / (A * v i)

theorem b_pos {p : ℝ} (hp : 0 < p) (n : ℕ) : 0 < b p n := by
  rw [b_eq_sum]
  apply Finset.sum_pos' (fun i _ ↦ by positivity)
  refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
  simpa [catalan_zero] using pow_pos hp n

theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  rw [a_eq_binomial_convolution]
  apply Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
  refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
  simpa [catalan_zero] using Nat.fib_pos.mpr hn

theorem golden_bounds :
    (8:ℝ)/5 < Real.goldenRatio ∧ Real.goldenRatio < 9/5 := by
  have hl : (11:ℝ)/5 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : Real.sqrt 5 < (13:ℝ)/5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  change 8/5 < (1 + Real.sqrt 5)/2 ∧ (1 + Real.sqrt 5)/2 < 9/5
  constructor <;> linarith

/-- Upper comparison polynomial for the smaller characteristic root. -/
theorem golden_conj_characteristic :
    0 < (7/2:ℝ)^2 - (2*Real.goldenConj+4)*(7/2) +
      Real.goldenConj*(Real.goldenConj+4) := by
  have h := Real.goldenRatio_add_goldenConj
  nlinarith only [golden_bounds.1, h, Real.goldenConj_sq]

theorem normalized_algebra {p n u v w : ℝ} (hA : 0 < p+4)
    (hv : 0 < v) (hn : 0 < n+2)
    (h : (n+2)*w = ((2*p+4)*n+(2*p+2))*v - p*(p+4)*n*u) :
    w / ((p+4)*v) = Ratio.step p n (v / ((p+4)*u)) := by
  unfold Ratio.step
  apply (div_eq_div_iff (mul_pos hA hv).ne' (mul_pos hn hA).ne').mpr
  calc
    w * ((n+2)*(p+4)) = (p+4)*((n+2)*w) := by ring
    _ = (p+4)*(((2*p+4)*n+(2*p+2))*v - p*(p+4)*n*u) := by rw [h]
    _ = ((2*p+4)*n+2*p+2-p*n/(v/((p+4)*u))) * ((p+4)*v) := by
      rw [div_div_eq_mul_div]
      field_simp [hv.ne']; ring

theorem b_scaled_recur {p : ℝ} (hp : 0 < p) (k : ℕ) :
    scaled (p+4) (b p) (k+1+19) =
      Ratio.step p ((k:ℝ)+20) (scaled (p+4) (b p) (k+19)) := by
  have h := b_recur p (k+20) (by omega)
  rw [show k+20-1=k+19 by omega] at h
  push_cast at h
  change b p (k+20+1)/((p+4)*b p (k+20)) =
    Ratio.step p ((k:ℝ)+20) (b p (k+20)/((p+4)*b p (k+19)))
  exact normalized_algebra (by positivity) (b_pos hp _) (by positivity) h

/-- Clearing all positive factors translates the adjacent ratio tests back to the two
strict inequalities; the second coordinate uses the exact factor (n+1)/n. -/
theorem clear_scaled {A n x y z : ℝ} (hA : 0<A) (hn : 0<n)
    (hx : 0<x) (hy : 0<y)
    (hlo : y/(A*x) < z/(A*y)) (hhi : z/(A*y) < (1+1/n)*(y/(A*x))) :
    y^2 < x*z ∧ n*(x*z) < (n+1)*y^2 := by
  have hlo' := (div_lt_div_iff₀ (mul_pos hA hx) (mul_pos hA hy)).mp hlo
  have he : (1+1/n)*(y/(A*x)) = ((n+1)*y)/(n*(A*x)) := by
    field_simp [hn.ne', hA.ne', hx.ne']
  rw [he] at hhi
  have hhi' := (div_lt_div_iff₀ (mul_pos hA hy) (mul_pos hn (mul_pos hA hx))).mp hhi
  constructor
  · apply (mul_lt_mul_iff_left₀ hA).mp
    calc
      y^2 * A = y*(A*y) := by ring
      _ < z*(A*x) := hlo'
      _ = (x*z)*A := by ring
  · apply (mul_lt_mul_iff_left₀ hA).mp
    calc
      n*(x*z)*A = z*(n*(A*x)) := by ring
      _ < (n+1)*y*(A*y) := hhi'
      _ = (n+1)*y^2*A := by ring

theorem strictAt_of_scaled {A : ℝ} (hA : 0 < A) (n : ℕ) (hn : 2 ≤ n)
    (h : scaled A (fun j ↦ (a j : ℝ)) (n-1) < scaled A (fun j ↦ (a j : ℝ)) n ∧
      scaled A (fun j ↦ (a j : ℝ)) n <
        (1+1/(n:ℝ))*scaled A (fun j ↦ (a j : ℝ)) (n-1)) : strictAt n := by
  have hi : n-1+1=n := by omega
  simp only [scaled, hi] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : 0 < (a (n-1) : ℝ) := by exact_mod_cast (a_pos (n := n-1) (by omega))
  have hy : 0 < (a n : ℝ) := by exact_mod_cast (a_pos (n := n) (by omega))
  have hh := clear_scaled hA hn' hx hy h.1 h.2
  unfold strictAt
  exact_mod_cast hh

/-- The finite certificate and the analytic regime meet at 63/64 with no gap. -/
theorem combine_finite_tail {A : ℝ} (hA : 0 < A)
    (tail : ∀ n : ℕ, 64 ≤ n →
      scaled A (fun j ↦ (a j : ℝ)) (n-1) < scaled A (fun j ↦ (a j : ℝ)) n ∧
      scaled A (fun j ↦ (a j : ℝ)) n <
        (1+1/(n:ℝ))*scaled A (fun j ↦ (a j : ℝ)) (n-1)) :
    ∀ n : ℕ, 2 ≤ n → strictAt n := by
  intro n hn
  by_cases hlo : n ≤ 63
  · exact finite_check n hn hlo
  · exact strictAt_of_scaled hA n hn (tail n (by omega))

#print axioms b_scaled_recur
#print axioms combine_finite_tail
end A277220.Conclusion
