import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace A277220.Ratio
def Q (c n : ℝ) : ℝ := 10*n^2 - 15*n+c
noncomputable def band (c n : ℝ) : ℝ := Q c n / (10*n^2)
noncomputable def step (p n y : ℝ) : ℝ := ((2*p+4)*n+2*p+2-p*n/y)/((n+2)*(p+4))

private theorem qpos (c n : ℝ) (hn : 2 ≤ n) (hc : 0 < c) : 0 < Q c n := by
  unfold Q
  nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ 10*n-15 by linarith)]

theorem lowerStep {p n : ℝ} (hp : 0 ≤ p) (hP : p ≤ 9/5) (hn : 20 ≤ n) :
    band 20 n < step p n (band 20 (n-1)) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n+2 := by linarith
  have pa : 0 < p+4 := by linarith
  have hq := qpos 20 (n-1) (by linarith) (by norm_num)
  let x := n-20
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx2 : 0 ≤ x^2 := sq_nonneg _
  have hx3 : 0 ≤ x^3 := pow_nonneg hx _
  have cert :
      0 < (2140800-594800*p)+(367400-91150*p)*x
        +(21000-4575*p)*x^2+(400-75*p)*x^3 := by
    have h0 : 0 < 2140800-594800*p := by linarith
    have h1 : 0 ≤ 367400-91150*p := by linarith
    have h2 : 0 ≤ 21000-4575*p := by linarith
    have h3 : 0 ≤ 400-75*p := by linarith
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 (mul_nonneg h1 hx))
        (mul_nonneg h2 hx2)) (mul_nonneg h3 hx3)
  let C := (2*p+4)*n+2*p+2
  let T := (n+2)*(p+4)
  have den : 0 < Q 20 (n-1) * T := mul_pos hq (mul_pos hn2 pa)
  have d : 0 < 10*n^2 := mul_pos (by norm_num) (pow_pos hn0 _)
  have he : step p n (band 20 (n-1)) =
      (C * Q 20 (n-1) - p*n*(10*(n-1)^2))/(Q 20 (n-1)*T) := by
    unfold step band
    dsimp [C,T]
    field_simp [ne_of_gt hq, ne_of_gt hn1, ne_of_gt hn2, ne_of_gt pa]
  rw [he, band, div_lt_div_iff₀ d den]
  apply sub_pos.mp
  calc
    _ = (2140800-594800*p)+(367400-91150*p)*x+
          (21000-4575*p)*x^2+(400-75*p)*x^3 := by
      dsimp [x,C,T]
      unfold Q
      ring
    _ > 0 := cert

theorem upperStep {p n : ℝ} (hp : 0 ≤ p) (hn : 20 ≤ n) :
    step p n (band 32 (n-1)) < band 32 n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n+2 := by linarith
  have pa : 0 < p+4 := by linarith
  have hq := qpos 32 (n-1) (by linarith) (by norm_num)
  let x := n-20
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx2 : 0 ≤ x^2 := sq_nonneg _
  have hx3 : 0 ≤ x^3 := pow_nonneg hx _
  have cert :
      0 < (1396512+447128*p)+(178696+76474*p)*x
        +(7080+4215*p)*x^2+(80+75*p)*x^3 := by
    have h0 : 0 < 1396512+447128*p := by linarith
    have h1 : 0 ≤ 178696+76474*p := by linarith
    have h2 : 0 ≤ 7080+4215*p := by linarith
    have h3 : 0 ≤ 80+75*p := by linarith
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 (mul_nonneg h1 hx))
        (mul_nonneg h2 hx2)) (mul_nonneg h3 hx3)
  let C := (2*p+4)*n+2*p+2
  let T := (n+2)*(p+4)
  have den : 0 < Q 32 (n-1) * T := mul_pos hq (mul_pos hn2 pa)
  have d : 0 < 10*n^2 := mul_pos (by norm_num) (pow_pos hn0 _)
  have he : step p n (band 32 (n-1)) =
      (C * Q 32 (n-1) - p*n*(10*(n-1)^2))/(Q 32 (n-1)*T) := by
    unfold step band
    dsimp [C,T]
    field_simp [ne_of_gt hq, ne_of_gt hn1, ne_of_gt hn2, ne_of_gt pa]
  rw [he, band, div_lt_div_iff₀ den d]
  apply sub_pos.mp
  calc
    _ = (1396512+447128*p)+(178696+76474*p)*x+
          (7080+4215*p)*x^2+(80+75*p)*x^3 := by
      dsimp [x,C,T]
      unfold Q
      ring
    _ > 0 := cert


theorem separatedLower {n : ℝ} (hn : 59 ≤ n) :
    band 32 (n-1) + 1/(10*n^2) < band 20 n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have d : 0 < 10*n^2 := mul_pos (by norm_num) (pow_pos hn0 _)
  have d1 : 0 < 10*(n-1)^2 := mul_pos (by norm_num) (pow_pos hn1 _)
  unfold band
  have e : Q 32 (n-1)/(10*(n-1)^2) + 1/(10*n^2) =
      (Q 32 (n-1)*(10*n^2) + 10*(n-1)^2)/((10*(n-1)^2)*(10*n^2)) := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
  rw [e, div_lt_div_iff₀ (mul_pos d1 d) d]
  apply sub_pos.mp
  have h : 0 < 3854 + 183*(n-59) + 2*(n-59)^2 := by
    nlinarith [sq_nonneg (n-59)]
  calc
    _ = (10*(10*n^2)) * (3854 + 183*(n-59) + 2*(n-59)^2) := by unfold Q; ring
    _ > 0 := mul_pos (mul_pos (by norm_num) d) h

theorem separatedUpper {n : ℝ} (hn : 59 ≤ n) :
    band 32 n < (1 + 1/(2*n))*band 20 (n-1) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have d : 0 < 10*n^2 := mul_pos (by norm_num) (pow_pos hn0 _)
  have d1 : 0 < (2*n)*(10*(n-1)^2) :=
    mul_pos (by positivity) (by positivity)
  unfold band
  have e : (1 + 1/(2*n)) * (Q 20 (n-1)/(10*(n-1)^2)) =
      ((2*n+1)*Q 20 (n-1))/((2*n)*(10*(n-1)^2)) := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
  rw [e, div_lt_div_iff₀ d d1]
  apply sub_pos.mp
  have hx : 0 ≤ n-59 := by linarith
  have h : 0 < 103597746+7309623*(n-59)+193310*(n-59)^2+
      2271*(n-59)^3+10*(n-59)^4 := by
    linarith [sq_nonneg (n-59), pow_nonneg hx 3, pow_nonneg hx 4]
  calc
    _ = 10 * (103597746+7309623*(n-59)+193310*(n-59)^2+
      2271*(n-59)^3+10*(n-59)^4) := by unfold Q; ring
    _ > 0 := mul_pos (by norm_num) h


theorem step_mono {p n a b : ℝ} (hp : 0 < p) (hn : 0 < n)
    (ha : 0 < a) (hab : a < b) :
    step p n a < step p n b := by
  have hb : 0 < b := ha.trans hab
  unfold step
  have h : p*n/b < p*n/a := by
    apply (div_lt_div_iff₀ hb ha).2
    exact mul_lt_mul_of_pos_left hab (mul_pos hp hn)
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem band_induct (p : ℝ) (hp : 0 < p) (hp9 : p ≤ 9/5) (y : ℕ → ℝ)
    (hy0 : band 20 19 < y 0 ∧ y 0 < band 32 19)
    (rec : ∀ k : ℕ, y (k+1) = step p ((k : ℝ)+20) (y k)) :
    ∀ k : ℕ, band 20 ((k : ℝ)+19) < y k ∧ y k < band 32 ((k : ℝ)+19) := by
  intro k
  induction k with
  | zero => simpa using hy0
  | succ k ih =>
    have h20 : 20 ≤ (k : ℝ)+20 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht : 0 < (k : ℝ)+20 := by positivity
    have h19 : (k : ℝ)+20-1 = (k : ℝ)+19 := by ring
    have hb : 0 < band 20 ((k : ℝ)+19) := by
      unfold band
      exact div_pos (qpos _ _ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num))
        (by positivity)
    have h1 := lowerStep hp.le hp9 h20
    have h2 := upperStep hp.le h20
    rw [h19] at h1 h2
    have hS : ((k+1 : ℕ) : ℝ)+19 = (k : ℝ)+20 := by push_cast; ring
    rw [hS, rec]
    exact ⟨h1.trans (step_mono hp ht hb ih.1),
      (step_mono hp ht (hb.trans ih.1) ih.2).trans h2⟩

theorem robust {n z0 z1 y0 y1 d : ℝ} (hn : 64 ≤ n)
    (hL : band 20 (n-1) < y0) (hU : y0 < band 32 (n-1))
    (hL1 : band 20 n < y1) (hU1 : y1 < band 32 n)
    (hb : 1/2 ≤ band 20 (n-1)) (hd : d = 1/(100*n^2))
    (h0 : |z0-y0| ≤ 3*d) (h1 : |z1-y1| ≤ 3*d) :
    z0 < z1 ∧ z1 < (1+1/n)*z0 := by
  have hn0 : 0 < n := by linarith
  have dpos : 0 < d := by rw [hd]; positivity
  have hgap := separatedLower (n := n) (by linarith)
  have hgap2 := separatedUpper (n := n) (by linarith)
  have hdelta : 1/(10*n^2) = 10*d := by rw [hd]; ring
  rw [hdelta] at hgap
  have hl0 := (abs_le.mp h0).1
  have hu0 := (abs_le.mp h0).2
  have hl1 := (abs_le.mp h1).1
  have hu1 := (abs_le.mp h1).2
  constructor
  · linarith
  · have hpos : 0 < 1 + 1/n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hl0 hpos.le
    have hmul' := mul_le_mul_of_nonneg_left (show band 20 (n-1) ≤ y0 from hL.le) hpos.le
    have hid : (1+1/n)*band 20 (n-1) =
        (1+1/(2*n))*band 20 (n-1) + band 20 (n-1)/(2*n) := by ring
    rw [hid] at hmul'
    have hb' := div_le_div_of_nonneg_right hb (show 0 ≤ 2*n by positivity)
    have herr : 3*d*(2+1/n) < (1/2)/(2*n) := by
      rw [hd]
      field_simp [ne_of_gt hn0]
      nlinarith [sq_nonneg (n-64)]
    nlinarith

end A277220.Ratio
