import Erdos68

/- State the claim from scratch, without abbreviations for the series or the bounds. -/
theorem erdos68_finite_exclusion (a : ℤ) (q : ℕ) (hq : 0 < q)
    (h : (∑' n : ℕ, (1 : ℝ) / (((n + 2).factorial : ℝ) - 1)) = (a : ℝ) / (q : ℝ)) :
    10 ^ 3000000 < q ∧ 10 ^ 220000 < q / Nat.gcd q (1000000 : ℕ).factorial :=
  E68.denominator_restrictions a q hq h

#print axioms E68.enclosureProof
#print axioms E68.numerical
#print axioms E68.numericalScaled
#print axioms E68.decimalCheck
#print axioms erdos68_finite_exclusion
