import Ratio

namespace A277220.Ratio

theorem base_exact (p : ℝ) (hp : p^2 = p+1) (v : ℕ → ℝ)
    (h0 : v 0 = 1) (h1 : v 1 = 1+p)
    (h : ∀ n : ℕ, ((n:ℝ)+3) * v (n+2) =
      ((2*p+4)*((n:ℝ)+1)+(2*p+2))*v (n+1) -
      p*(p+4)*((n:ℝ)+1)*v n) :
    v 19 = 525416825757+850051218980*p ∧
    v 20 = 2738394501261+4430529313065*p := by
  have hp3 : p^3 = 2*p+1 := by linear_combination (p+1)*hp
  have h2 : v 2 = 3+3*p := by
    have hi := h 0
    norm_num at hi
    rw [h1, h0] at hi
    nlinarith only [hi, hp, hp3]
  have h3 : v 3 = 9+11*p := by
    have hi := h 1
    norm_num at hi
    rw [h2, h1] at hi
    nlinarith only [hi, hp, hp3]
  have h4 : v 4 = 32+43*p := by
    have hi := h 2
    norm_num at hi
    rw [h3, h2] at hi
    nlinarith only [hi, hp, hp3]
  have h5 : v 5 = 125+180*p := by
    have hi := h 3
    norm_num at hi
    rw [h4, h3] at hi
    nlinarith only [hi, hp, hp3]
  have h6 : v 6 = 525+790*p := by
    have hi := h 4
    norm_num at hi
    rw [h5, h4] at hi
    nlinarith only [hi, hp, hp3]
  have h7 : v 7 = 2320+3590*p := by
    have hi := h 5
    norm_num at hi
    rw [h6, h5] at hi
    nlinarith only [hi, hp, hp3]
  have h8 : v 8 = 10635+16745*p := by
    have hi := h 6
    norm_num at hi
    rw [h7, h6] at hi
    nlinarith only [hi, hp, hp3]
  have h9 : v 9 = 50084+79705*p := by
    have hi := h 7
    norm_num at hi
    rw [h8, h7] at hi
    nlinarith only [hi, hp, hp3]
  have h10 : v 10 = 240732+385615*p := by
    have hi := h 8
    norm_num at hi
    rw [h9, h8] at hi
    nlinarith only [hi, hp, hp3]
  have h11 : v 11 = 1175682+1890747*p := by
    have hi := h 9
    norm_num at hi
    rw [h10, h9] at hi
    nlinarith only [hi, hp, hp3]
  have h12 : v 12 = 5815571+9375216*p := by
    have hi := h 10
    norm_num at hi
    rw [h11, h10] at hi
    nlinarith only [hi, hp, hp3]
  have h13 : v 13 = 29070083+46931897*p := by
    have hi := h 11
    norm_num at hi
    rw [h12, h11] at hi
    nlinarith only [hi, hp, hp3]
  have h14 : v 14 = 146592409+236873261*p := by
    have hi := h 12
    norm_num at hi
    rw [h13, h12] at hi
    nlinarith only [hi, hp, hp3]
  have h15 : v 15 = 744771475+1204089630*p := by
    have hi := h 13
    norm_num at hi
    rw [h14, h13] at hi
    nlinarith only [hi, hp, hp3]
  have h16 : v 16 = 3808371700+6159064015*p := by
    have hi := h 14
    norm_num at hi
    rw [h15, h14] at hi
    nlinarith only [hi, hp, hp3]
  have h17 : v 17 = 19584288595+31678706490*p := by
    have hi := h 15
    norm_num at hi
    rw [h16, h15] at hi
    nlinarith only [hi, hp, hp3]
  have h18 : v 18 = 101214256585+163739008070*p := by
    have hi := h 16
    norm_num at hi
    rw [h17, h16] at hi
    nlinarith only [hi, hp, hp3]
  have h19 : v 19 = 525416825757+850051218980*p := by
    have hi := h 17
    norm_num at hi
    rw [h18, h17] at hi
    nlinarith only [hi, hp, hp3]
  have h20 : v 20 = 2738394501261+4430529313065*p := by
    have hi := h 18
    norm_num at hi
    rw [h19, h18] at hi
    nlinarith only [hi, hp, hp3]
  exact ⟨h19,h20⟩

theorem base_band (p : ℝ) (hp : p^2 = p+1) (hp0 : 0 < p) (v : ℕ → ℝ)
    (h19 : v 19 = 525416825757+850051218980*p)
    (h20 : v 20 = 2738394501261+4430529313065*p) :
    (band 20 19 < v 20/((p+4)*v 19) ∧ v 20/((p+4)*v 19) < band 32 19) ∧
    (5:ℝ)^19/64 < v 19 := by
  have a : 0 < (p+4)*v 19 := by rw [h19]; positivity
  unfold band Q
  norm_num
  constructor
  · constructor
    · apply (lt_div_iff₀ a).2
      rw [h19,h20]
      nlinarith only [hp,hp0]
    · apply (div_lt_iff₀ a).2
      rw [h19,h20]
      nlinarith only [hp,hp0]
  · rw [h19]
    linarith only [hp0]

end A277220.Ratio
