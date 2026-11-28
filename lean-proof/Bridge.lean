import Mathlib.Tactic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Finite

namespace A277220
open Polynomial
open scoped BigOperators
theorem chooseAux_eq_choose (n k : ℕ) : chooseAux n k = n.choose k := by
  induction k with
  | zero => simp [chooseAux]
  | succ k ih =>
    rw [chooseAux, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)
private theorem cat_eq_catalan (n : ℕ) : cat n = catalan n := by
  simp [cat, chooseAux_eq_choose, catalan_eq_centralBinom_div, Nat.centralBinom]
private theorem fibAux_eq (n k : ℕ) :
    fibAux n (Nat.fib k) (Nat.fib (k+1)) = Nat.fib (k+n) := by
  induction n generalizing k with
  | zero => simp [fibAux]
  | succ n ih =>
    have h : Nat.fib k + Nat.fib (k+1) = Nat.fib ((k+1)+1) := Nat.fib_add_two.symm
    rw [fibAux, h, ih]
    congr 1
    omega
theorem fibAux_zero_one_eq_fib (n : ℕ) : fibAux n 0 1 = Nat.fib n := by
  simpa using fibAux_eq n 0
private theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.sum_append_nat, List.sum_cons, List.sum_nil, add_zero, ih,
      Finset.sum_range_succ]
theorem a_eq_binomial_convolution (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n+1), n.choose k * catalan (n-k) * Nat.fib k := by
  simp [a, list_sum_range, chooseAux_eq_choose, cat_eq_catalan, fibAux_zero_one_eq_fib]
private noncomputable def L : ℝ[X] →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun i : ℕ => (catalan i : ℝ))).comp
    (Polynomial.toFinsuppIsoLinear ℝ).toLinearMap
@[simp] private theorem L_monomial (i : ℕ) (r : ℝ) :
    L (monomial i r) = r * catalan i := by
  change Finsupp.linearCombination ℝ (fun i : ℕ => (catalan i : ℝ)) (monomial i r).toFinsupp = _
  simp [smul_eq_mul]
private theorem L_X_pow_monomial (s i : ℕ) (r : ℝ) :
    L (X^s * monomial i r) = r * catalan (s+i) := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, L_monomial]
@[simp] private theorem L_C_mul_X_pow (r : ℝ) (i : ℕ) :
    L (C r * X ^ i) = r * catalan i := by
  rw [C_mul_X_pow_eq_monomial, L_monomial]
private theorem L_C_mul (r : ℝ) (p : ℝ[X]) : L (C r * p) = r * L p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
private theorem catalan_step (i : ℕ) :
    ((i:ℝ)+2) * (catalan (i+1) : ℝ) = (4*(i:ℝ)+2) * (catalan i : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ i
  rw [← succ_mul_catalan_eq_centralBinom (i+1), ← succ_mul_catalan_eq_centralBinom i] at h
  have h' : ((i:ℝ)+1)*(((i:ℝ)+2)*(catalan (i+1):ℝ)) =
      2*(2*(i:ℝ)+1)*(((i:ℝ)+1)*(catalan i:ℝ)) := by exact_mod_cast h
  apply mul_left_cancel₀ (show (i:ℝ)+1 ≠ 0 by positivity)
  linear_combination h'
private theorem moment_differential (p : ℝ[X]) :
    L (X^2 * p.derivative) - 4*L (X^1 * p.derivative) +
      2*L (X^1 * p) - 2*L p = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add]
    linear_combination hp + hq
  | monomial i r =>
    cases i with
    | zero =>
      simp only [derivative_monomial, L_X_pow_monomial, L_monomial]
      norm_num [catalan_zero, catalan_one]
    | succ i =>
      simp only [derivative_monomial_succ, L_X_pow_monomial, L_monomial]
      have e1 : 1+i = i+1 := by omega
      have e2 : 2+i = i+2 := by omega
      have e3 : 1+i.succ = i+2 := by omega
      rw [e3, e2, e1]
      push_cast
      have h := catalan_step (i+1)
      push_cast at h
      linear_combination r * h
noncomputable def b (t : ℝ) (n : ℕ) : ℝ := L ((X + C t)^n)
theorem b_eq_sum (t : ℝ) (n : ℕ) :
    b t n = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * catalan (n-k) * t^k := by
  rw [b, add_comm X (C t), add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : ((C t : ℝ[X])^k * X^(n-k) * (n.choose k : ℝ[X])) =
      C (t^k * (n.choose k : ℝ)) * X^(n-k) := by
    rw [map_mul, map_pow, C_eq_natCast]
    ring
  rw [h, L_C_mul_X_pow]
  ring
@[simp] theorem b_zero (t : ℝ) : b t 0 = 1 := by simp [b_eq_sum]
@[simp] theorem b_one (t : ℝ) : b t 1 = 1+t := by
  norm_num [b_eq_sum, Finset.sum_range_succ, catalan_zero, catalan_one]
theorem binet_bridge (n : ℕ) :
    Real.sqrt 5 * (a n : ℝ) = b Real.goldenRatio n - b Real.goldenConj n := by
  have h0 : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  rw [a_eq_binomial_convolution, b_eq_sum, b_eq_sum, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.coe_fib_eq]
  field_simp
theorem b_recur_succ (t : ℝ) (n : ℕ) :
    ((n:ℝ)+3) * b t (n+2) =
      ((2*t+4)*((n:ℝ)+1)+(2*t+2)) * b t (n+1) -
        t*(t+4)*((n:ℝ)+1) * b t n := by
  let Y : ℝ[X] := X + C t
  have hd : derivative (Y^(n+1)) = C ((n:ℝ)+1)*Y^n := by
    simpa [Y, Nat.cast_add, Nat.cast_one] using derivative_X_add_C_pow t (n+1)
  have h := moment_differential (Y^(n+1))
  rw [hd, pow_one] at h
  have he (k : ℕ) : X*Y^k = Y^(k+1) - C t*Y^k := by
    rw [pow_succ]
    dsimp [Y]
    ring
  have h2 : X^2*Y^n = Y^(n+2)-C (2*t)*Y^(n+1)+C (t^2)*Y^n := by
    rw [show n+2 = (n+1)+1 by omega, pow_succ Y (n+1), pow_succ Y n,
      map_mul, map_pow, show C (2:ℝ) = 2 from C_eq_natCast (R:=ℝ) 2]
    dsimp [Y]
    ring
  rw [show X^2*(C ((n:ℝ)+1)*Y^n) = C ((n:ℝ)+1)*(X^2*Y^n) by ring,
     show X*(C ((n:ℝ)+1)*Y^n) = C ((n:ℝ)+1)*(X*Y^n) by ring,
     h2, he n, he (n+1)] at h
  simp only [L_C_mul] at h
  simp only [map_add, map_sub, L_C_mul] at h
  change ((n:ℝ)+1)*(b t (n+2) - 2*t*b t (n+1) + t^2*b t n) -
    4*(((n:ℝ)+1)*(b t (n+1)-t*b t n)) +
    2*(b t (n+1+1)-t*b t (n+1)) - 2*b t (n+1) = 0 at h
  linear_combination h
theorem b_recur (t : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℝ)+2) * b t (n+1) =
      ((2*t+4)*(n:ℝ)+(2*t+2)) * b t n - t*(t+4)*(n:ℝ) * b t (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    convert b_recur_succ t n using 1 <;>
      simp only [Nat.cast_succ, Nat.succ_sub_one] <;> ring
theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  rw [a_eq_binomial_convolution]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  simpa [catalan_zero] using Nat.fib_pos.2 hn
theorem b_pos (t : ℝ) (ht : 0 < t) (n : ℕ) : 0 < b t n := by
  rw [b_eq_sum]
  apply Finset.sum_pos'
  · intro k hk; positivity
  · refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    simpa [catalan_zero] using pow_pos ht n

#print axioms b_recur
#print axioms binet_bridge
end A277220
