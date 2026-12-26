import Cancellation

open Finset

/-- State the uniform estimate directly, without project-specific definitions. -/
theorem reciprocal_factorial_rectangle (p b a K R D : ℕ) [Fact p.Prime]
    (hp : a+R ≤ p) (hD : 0 < D) (hK : D^3 ≤ K) (hR : D^(3*D+7) ≤ R) :
    D * (∑ k ∈ range K, #((range R).filter fun r =>
      (∑ i ∈ range (a+r+1), ((i.factorial : ZMod p)⁻¹)^(b+k)) = 0)) ≤ 5*K*R :=
  E68.Cancellation.inverse_factorial_zeros b hp hD hK hR

#print axioms reciprocal_factorial_rectangle

/-- The extra cost of a varying target is at most the number of changes inside the rows. -/
theorem reciprocal_factorial_moving_targets (p b a K R D : ℕ) [Fact p.Prime]
    (c : ℕ → ℕ → ZMod p) (hp : a+R ≤ p)
    (hD : 0 < D) (hK : D^3 ≤ K) (hR : D^(3*D+7) ≤ R) :
    D * (∑ k ∈ range K, #((range R).filter fun r =>
      (∑ i ∈ range (a+r+1), ((i.factorial : ZMod p)⁻¹)^(b+k)) = c k r)) ≤
    D * (∑ k ∈ range K, #((range (R-1)).filter fun r => c k (r+1) ≠ c k r)) + 5*K*R :=
  E68.Cancellation.inverse_factorial_targets b c hp hD hK hR

#print axioms reciprocal_factorial_moving_targets
