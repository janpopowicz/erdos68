/-
A fast Euclidean algorithm proposes consecutive rational approximations.
The public theorems use only a kernel verification of the final integers.
-/
module
public import Erdos68.Settings
public meta import Erdos68.Settings
public meta import Lean
open Lean
public meta section
namespace E68.Find

structure Mat where
  a : Int := 1
  b : Int := 0
  c : Int := 0
  d : Int := 1
deriving Inhabited

def compose (y x : Mat) : Mat :=
  ⟨y.a*x.a+y.b*x.c, y.a*x.b+y.b*x.d, y.c*x.a+y.d*x.c, y.c*x.b+y.d*x.d⟩

partial def reduce (a b k : Nat) : Mat := Id.run do
  let shift := a.log2 + 1 - (2*k+128)
  let mut u := a >>> shift
  let mut v := b >>> shift
  if k ≤ 256 then
    let final := u.log2 - k
    let mut t : Mat := {}
    while u.log2 > final && v != 0 do
      let q := u/v
      let w := u-q*v
      u := v
      v := w
      t := ⟨t.c,t.d,t.a-q*t.c,t.b-q*t.d⟩
    return t
  let x := reduce u v (k/2)
  let a' := (x.a*u + x.b*v).natAbs
  let b' := (x.c*u + x.d*v).natAbs
  let k' := a'.log2 + k - u.log2
  if k' >= k || k' == 0 then return x
  return compose (reduce a' b' k') x

def guess (lo D digits : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let n := lo / D - 1
  let t := reduce (D+lo%D) D ((10^digits).log2+49)
  let b := t.a.natAbs
  let d := t.c.natAbs
  let a := t.b.natAbs + n*b
  let c := t.d.natAbs + n*d
  if a*D < lo*b then return (a,b,c,d)
  else return (c,d,a,b)

def lookup (name : Name) : CoreM Nat := do
  let info ← getConstInfo name
  let some v := info.value? | throwError "expected definition {name}"
  let some x := v.rawNatLit? | throwError "expected numeral {name}"
  return x

elab "witness% " digits:num mul:num values:ident+ : term => do
  let mut a := 0
  for x in values do
    a := a + (← lookup (Name.str `E68 x.getId.toString))
  let f ← if mul.getNat == 1 then pure 1 else lookup `E68.bigFact
  let (p,b,q,d) := guess (f*a) scale digits.getNat
  if !(0 < b && 0 < d && b*q == p*d+1 && p*scale < f*a*b &&
       f*(a+353)*d < q*scale && 10^digits.getNat < b+d) then
    throwError "candidate endpoints failed the preliminary arithmetic check"
  logInfo m!"denominator bit lengths {b.log2+1}, {d.log2+1}"
  return toExpr (p,b,q,d)
end E68.Find
