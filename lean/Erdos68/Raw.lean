/-
Integer formulas and certificates for the finite-denominator calculation.
No axioms about the real series enter this layer.
-/
module
@[expose] public section
namespace E68

abbrev Pair := Nat × Nat
abbrev Triple := Nat × Nat × Nat

def join (x y : Pair) : Pair :=
  (x.1 * y.2 + y.1, x.2 * y.2)

def segment : Nat → Nat → Nat → Nat → Pair
  | 0, k, i, _ => (1, (i+1)^k)
  | d+1, k, i, n =>
    if n ≤ 1 then (1, (i+1)^k)
    else let h := n/2
         join (segment d k i h) (segment d k (i+h) (n-h))

def hjoin (x y : Triple) : Triple :=
  (x.1 * y.2.1 + y.1 * x.2.1, x.2.1 * y.2.1, y.2.2)

def single (i f : Nat) : Triple := (1, (i+1)*f-1, (i+1)*f)

def head : Nat → Nat → Nat → Nat → Triple
  | 0, i, f, _ => single i f
  | d+1, i, f, n =>
    if n ≤ 1 then single i f
    else let h := n/2
         let x := head d i f h
         hjoin x (head d (i+h) x.2.2 (n-h))

def hval (D : Nat) (x : Triple) : Nat := D * x.1 / x.2.1

def cval (D f k : Nat) (x : Pair) : Nat := D * x.1 / (f ^ k * x.2)

/-- A block of n successive factors starting at i+1. -/
inductive Block (k : Nat) : Nat → Nat → Pair → Prop
  | leaf (d i n : Nat) (p : Pair)
      (h : 0 < n ∧ n ≤ 2^d ∧ segment d k i n = p) : Block k i n p
  | merge {i n r : Nat} {x y : Pair}
      (a : Block k i n x) (b : Block k (i+n) r y) : Block k i (n+r) (join x y)

/-- n successive original terms starting at i+1, f and g the two endpoint
factorials, with b rounded-down blocks totalling A at scale D. -/
inductive Direct (D : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | leaf (d i n f g A : Nat)
      (h : 0 < n ∧ n ≤ 2^d ∧ (head d i f n).2.2 = g ∧ hval D (head d i f n) = A) :
      Direct D i n f g 1 A
  | merge {i n r f g j b c A B : Nat}
      (a : Direct D i n f g b A) (a' : Direct D (i+n) r g j c B) :
      Direct D i (n+r) f j (b+c) (A+B)

/-- t columns with exponents k+1,...,k+t, starting after m. -/
inductive Cols (D m f : Nat) : Nat → Nat → Nat → Prop
  | leaf {k n : Nat} {x : Pair} (A : Nat) (a : Block (k+1) m n x)
      (h : D ≤ f^(k+1) * x.2 ∧ cval D f (k+1) x = A) : Cols D m f k 1 A
  | merge {k t u A B : Nat} (a : Cols D m f k t A) (b : Cols D m f (k+t) u B) :
      Cols D m f k (t+u) (A+B)

/-- A compact consequence of the integer calculation for use with real estimates. -/
inductive Enclosure (D : Nat) : Nat → Nat → Prop
  | intro {n f b t A B : Nat} (U W : Nat) (a : Direct D 1 n 1 f b A)
      (c : Cols D (1+n) f 0 t B)
      (h : 0 < D ∧ D ≤ ((1+n+1)*f)^(t+1) ∧ A+B = U ∧ b+2*t+4 ≤ W) :
      Enclosure D U W

/-- Two rational endpoints enclosing the scaled interval for F times the series. -/
inductive Witness (D U W F Z : Nat) : Prop
  | intro (a b c d : Nat)
      (h : 0 < b ∧ 0 < d ∧ b*c = a*d+1 ∧ a*D < F*U*b ∧
        F*(U+W)*d < c*D ∧ Z < b+d) : Witness D U W F Z

end E68
