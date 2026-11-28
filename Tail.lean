import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Infinite-tail bounds for A277220. The sequence and recurrence hypotheses below are
    generic interfaces and are discharged by the bridge to the Catalan transform. -/
namespace A277220.Tail

/-- Uniform exponential majorant for the negative Binet root. -/
theorem beta_bound (q : ℝ) (v : ℕ → ℝ) (hlo : -1 < q) (hhi : q < -(3/8))
    (hq : q^2 = q+1) (h0 : v 0 = 1) (h1 : v 1 = 1+q)
    (hrec : ∀ n : ℕ, ((n:ℝ)+3) * v (n+2) =
      ((2*q+4)*((n:ℝ)+1)+(2*q+2))*v (n+1) - q*(q+4)*((n:ℝ)+1)*v n)
    (n : ℕ) : 0 < v n ∧ v n ≤ (7/2:ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [h0]; norm_num
  | one => rw [h1, pow_one]; constructor <;> linarith
  | more n ih0 ih1 =>
    let x : ℝ := (n:ℝ)+1
    let R : ℝ := 7/2
    let C : ℝ := (2*q+4)*x+(2*q+2)
    let D : ℝ := -(q*(q+4))*x
    have hx : 0 < x := by dsimp [x]; positivity
    have hR : 0 < R := by norm_num [R]
    have hC : 0 < C := by
      dsimp [C]
      exact add_pos (mul_pos (by linarith) hx) (by linarith)
    have hD : 0 < D := by
      dsimp [D]
      exact mul_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (by linarith) (by linarith))) hx
    have hr : (x+2)*v (n+2) = C*v (n+1)+D*v n := by
      dsimp [x,C,D]
      linarith only [hrec n]
    have hpos : 0 < v (n+2) := by
      have hrpos : 0 < (x+2)*v (n+2) := hr.symm ▸ add_pos (mul_pos hC ih1.1) (mul_pos hD ih0.1)
      exact pos_of_mul_pos_right hrpos (by linarith)
    have quad : 0 ≤ R^2-(2*q+4)*R+q*(q+4) := by
      dsimp [R]
      nlinarith only [hq, hhi]
    have constant : 0 ≤ 2*R^2 -(2*q+2)*R := by dsimp [R]; linarith only [hhi]
    have hmaj : C*R+D ≤ (x+2)*R^2 := by
      dsimp [C,D]
      nlinarith only [mul_nonneg hx.le quad, constant]
    have hu : (x+2)*v (n+2) ≤ (x+2)*R^(n+2) := by
      calc
        (x+2)*v (n+2) = C*v (n+1)+D*v n := hr
        _ ≤ C*R^(n+1)+D*R^n := add_le_add (mul_le_mul_of_nonneg_left ih1.2 hC.le)
                                              (mul_le_mul_of_nonneg_left ih0.2 hD.le)
        _ = (C*R+D)*R^n := by rw [pow_succ]; ring
        _ ≤ ((x+2)*R^2)*R^n := mul_le_mul_of_nonneg_right hmaj (pow_nonneg hR.le _)
        _ = (x+2)*R^(n+2) := by rw [pow_add]; ring
    exact ⟨hpos,(mul_le_mul_iff_right₀ (show 0 < x+2 by linarith)).mp hu⟩

theorem lower_band_large {x : ℝ} (hx : 19 ≤ x) :
    (9/10:ℝ) < (10*x^2-15*x+20)/(10*x^2) := by
  have hx0 : 0 < x := by linarith
  apply (lt_div_iff₀ (show 0 < 10*x^2 by positivity)).2
  nlinarith only [mul_nonneg (show 0 ≤ x-15 by linarith) hx0.le]

theorem upper_band_lt_one {x : ℝ} (hx : 19 ≤ x) :
    (10*x^2-15*x+32)/(10*x^2) < 1 := by
  have hx0 : 0 < x := by linarith
  apply (div_lt_iff₀ (show 0 < 10*x^2 by positivity)).2
  linarith

/-- Lower bound at the positive Binet root from the ratio band and the exact initial value. -/
theorem alpha_lower (p : ℝ) (u : ℕ → ℝ) (hp : 8/5 ≤ p) (h19 : (5:ℝ)^19/64 < u 19)
    (hband : ∀ i : ℕ, 19 ≤ i → (10*(i:ℝ)^2-15*(i:ℝ)+20)/(10*(i:ℝ)^2) <
      u (i+1) / ((p+4)*u i))
    (n : ℕ) (hn : 19 ≤ n) : (5:ℝ)^n/64 < u n := by
  induction n, hn using Nat.le_induction with
  | base => exact h19
  | succ n hn ih =>
    have hni : (19:ℝ) ≤ n := by exact_mod_cast hn
    have hu : 0 < u n := lt_trans (by positivity) ih
    have hA : 0 < p+4 := by linarith
    have hr := (lt_div_iff₀ (mul_pos hA hu)).1 ((lower_band_large hni).trans (hband n hn))
    have hstep : (5:ℝ) < (9/10)*(p+4) := by linarith
    calc
      (5:ℝ)^(n+1)/64 = 5*(5^n/64) := by rw [pow_succ]; ring
      _ < 5*u n := mul_lt_mul_of_pos_left ih (by norm_num)
      _ < ((9/10)*(p+4))*u n := mul_lt_mul_of_pos_right hstep hu
      _ = (9/10)*((p+4)*u n) := mul_assoc _ _ _
      _ < u (n+1) := hr

/-- Bound all exponentially small contributions at a common central index. -/
theorem geometric_weight (n : ℕ) (hn : 64 ≤ n) :
    6400*(n:ℝ)^2*(7/10:ℝ)^(n-1) ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hni : (64:ℝ) ≤ n := by exact_mod_cast hn
    have hstep : (7/10:ℝ)*((n:ℝ)+1)^2 ≤ (n:ℝ)^2 := by
      nlinarith only [hni, sq_nonneg ((n:ℝ)-64)]
    have hp : (7/10:ℝ)^n = (7/10:ℝ)^(n-1)*(7/10) := by
      calc
        _ = (7/10:ℝ)^(n-1+1) := congrArg (fun m : ℕ => (7/10:ℝ)^m) (by omega : n=n-1+1)
        _ = _ := pow_succ _ _
    have hweight := mul_nonneg (sub_nonneg.mpr hstep) (show 0 ≤ (7/10:ℝ)^(n-1) by positivity)
    simp only [Nat.cast_succ,Nat.succ_sub_one]
    rw [hp]
    nlinarith only [hweight, ih]

theorem geometric_bound (n j : ℕ) (hn : 64 ≤ n) (hj : n-1 ≤ j) :
    64*(7/10:ℝ)^j ≤ 1/(100*(n:ℝ)^2) := by
  have hni : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  apply (le_div_iff₀ (show 0 < 100*(n:ℝ)^2 by positivity)).2
  have hpow : (7/10:ℝ)^j ≤ (7/10:ℝ)^(n-1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  calc
    _ ≤ (64*(7/10:ℝ)^(n-1))*(100*(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ = _ := by ring
    _ ≤ 1 := geometric_weight n hn

theorem error_bound (n j : ℕ) (hn : 64 ≤ n) (hj : n-1 ≤ j)
    {u v : ℝ} (hu : (5:ℝ)^j/64 < u) (hv : 0 < v ∧ v ≤ (7/2:ℝ)^j) :
    0 ≤ v/u ∧ v/u ≤ 1/(100*(n:ℝ)^2) := by
  have hl : 0 < (5:ℝ)^j/64 := by positivity
  have hpos := hl.trans hu
  refine ⟨(div_pos hv.1 hpos).le, ?_⟩
  calc
    v/u ≤ (7/2:ℝ)^j/u := div_le_div_of_nonneg_right hv.2 hpos.le
    _ ≤ (7/2:ℝ)^j/(5^j/64) := div_le_div_of_nonneg_left (by positivity) hl hu.le
    _ = 64*((7/2:ℝ)^j/(5:ℝ)^j) := by field_simp
    _ = 64*(7/10:ℝ)^j := by rw [← div_pow]; norm_num
    _ ≤ _ := geometric_bound n j hn hj

theorem delta_bounds (n : ℕ) (hn : 64 ≤ n) :
    0 ≤ 1/(100*(n:ℝ)^2) ∧ 1/(100*(n:ℝ)^2) ≤ 1/3 := by
  have hni : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ (show 0 < 100*(n:ℝ)^2 by positivity)).2
    nlinarith only [hni,sq_nonneg ((n:ℝ)-64)]

/-- Stability of one ratio under two small relative errors. -/
theorem perturb_le {y e0 e1 d : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1/3)
    (h0 : 0 ≤ e0 ∧ e0 ≤ d) (h1 : 0 ≤ e1 ∧ e1 ≤ d) :
    |y*(1-e1)/(1-e0)-y| ≤ 3*d := by
  have den : 0 < 1-e0 := by linarith [h0.2,hd.2]
  have hdiff : |e0-e1| ≤ d := (abs_le).2 ⟨by linarith [h0.1,h1.2], by linarith [h0.2,h1.1]⟩
  have eqn : y*(1-e1)/(1-e0)-y = y*(e0-e1)/(1-e0) := by
    field_simp [ne_of_gt den]
    ring
  rw [eqn, abs_div, abs_mul, abs_of_nonneg hy.1, abs_of_pos den]
  apply (div_le_iff₀ den).2
  calc
    _ ≤ y*d := mul_le_mul_of_nonneg_left hdiff hy.1
    _ ≤ 1*d := mul_le_mul_of_nonneg_right hy.2 hd.1
    _ ≤ _ := by nlinarith only [mul_nonneg hd.1 (show 0 ≤ 2-3*e0 by linarith [hd.2,h0.2])]

/-- Transfer the relative-error factorization through a common nonzero Binet constant. -/
theorem perturb_id {u0 u1 v0 v1 a0 a1 A c : ℝ}
    (hc : c ≠ 0) (hA : A ≠ 0) (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (ha0 : a0 ≠ 0)
    (h0 : c*a0 = u0-v0) (h1 : c*a1 = u1-v1) :
    a1/(A*a0) = (u1/(A*u0))*(1-v1/u1)/(1-v0/u0) := by
  have f0 : 1-v0/u0 = c*a0/u0 := by rw [h0]; field_simp
  have f1 : 1-v1/u1 = c*a1/u1 := by rw [h1]; field_simp
  rw [f0,f1]
  field_simp [hc,hA,hu0,hu1,ha0]

end A277220.Tail
