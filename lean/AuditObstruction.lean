import Obstruction

open Finset Filter

noncomputable section
set_option exponentiation.threshold 2500

/-- Literal statement. All denominators on the left are interpreted in ℚ,
the infinite sum is in ℝ, and A.den is the reduced denominator. -/
theorem geometric_error_large (N m : ℕ) (hm : m^6 ≤ N) (hn : 3^2400 ≤ N) :
    let A : ℚ := ∑ n ∈ Icc 2 N,
      if n < m then 1 / ((n.factorial:ℚ) - 1)
      else ∑ j ∈ Icc 1 (Nat.log n.factorial N.factorial), 1 / ((n.factorial:ℚ)^j)
    Real.exp (Real.log N.factorial / 25) <
      (A.den:ℝ) * ((∑' t : ℕ, 1 / (((t+2).factorial:ℝ) - 1)) - (A:ℝ)) := by
  let A : ℚ := ∑ n ∈ Icc 2 N,
      if n < m then 1 / ((n.factorial:ℚ) - 1)
      else ∑ j ∈ Icc 1 (Nat.log n.factorial N.factorial), 1 / ((n.factorial:ℚ)^j)
  have he : A = E68.Obstruction.approx N m := by
    refine sum_congr rfl fun n _ => ?_
    simp only [E68.Obstruction.summand, E68.Obstruction.cutoff,
      Nat.cast_sub (Nat.factorial_pos n), Nat.cast_one, Nat.cast_pow, one_div]
  change _ < (A.den:ℝ) * (E68.S - (A:ℝ))
  rw [he]
  exact E68.Obstruction.scaled_sixth hm hn

/-- Every fixed split satisfies the stronger divergence conclusion. -/
theorem fixed_geometric_split (m k : ℕ) :
    Tendsto (fun N => E68.Obstruction.scaledError N m / (N.factorial:ℝ)^k) atTop atTop :=
  E68.Obstruction.divergence_subpolynomial (s := fun _ => m)
    (fun d => eventually_ge_atTop (m^d)) k

#print axioms geometric_error_large
#print axioms fixed_geometric_split
#print axioms E68.Obstruction.log_den_bound
#print axioms E68.Obstruction.prime_survives
#print axioms E68.Obstruction.error_bounds
