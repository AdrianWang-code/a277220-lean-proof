import Lean

namespace A277220
def chooseAux (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseAux n k * (n-k) / (k+1)
def cat (n : Nat) : Nat := chooseAux (2*n) n / (n+1)
def fibAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n+1, a, b => fibAux n b (a+b)
def a (n : Nat) : Nat :=
  ((List.range (n+1)).map fun k => chooseAux n k * cat (n-k) * fibAux k 0 1).sum
def strictAt (n : Nat) : Prop :=
  (a n)^2 < a (n-1) * a (n+1) ∧
  n * (a (n-1) * a (n+1)) < (n+1) * (a n)^2
instance (n : Nat) : Decidable (strictAt n) := by unfold strictAt; infer_instance
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem finite_check (n : Nat) (h0 : 2 ≤ n) (h1 : n ≤ 63) : strictAt n := by
  have h : ∀ i : Fin 62, strictAt (i.val + 2) := by decide
  have hi : n - 2 < 62 := by omega
  have v := h ⟨n - 2, hi⟩
  change strictAt (n - 2 + 2) at v
  have e : n - 2 + 2 = n := by omega
  rw [e] at v
  exact v

theorem ratio_tail_initial : 6400 * 64^2 * 7^63 < (10 : Nat)^63 := by decide
theorem ratio_tail_step : 7 * 65^2 < (10 : Nat) * 64^2 := by decide
#print axioms finite_check
#print axioms ratio_tail_initial
end A277220
