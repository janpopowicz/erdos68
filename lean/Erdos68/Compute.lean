/-
Elaboration helpers. They propose numeral witnesses. Every equality and
inequality about the proposed values must be checked by the kernel.
-/
module
public import Erdos68.Settings
public meta import Erdos68.Settings
public meta import Lean
open Lean
public meta section
namespace E68

def pairLiteral (u : Pair) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkRawNatLit u.1) (mkRawNatLit u.2)

def fAt (n : Nat) : Nat := if n ≤ 1 then 1 else (segment 22 1 0 n).2

elab "factor% " n:num : term => return mkRawNatLit (fAt n.getNat)

elab "part% " k:num i:num n:num : term =>
  return pairLiteral (segment 22 k.getNat i.getNat n.getNat)

elab "direct% " i:num ns:num+ : term => do
  let mut j := i.getNat
  let mut f := fAt j
  let mut v := 0
  for x in ns do
    let s := head 14 j f x.getNat
    f := s.2.2
    v := v + hval scale s
    j := j+x.getNat
  return mkRawNatLit v

elab "columns% " k:num ns:num+ : term => do
  let mut j := k.getNat
  let f := fAt cutoff
  let mut v := 0
  for x in ns do
    v := v + cval scale f j (segment 22 j cutoff x.getNat)
    j := j+1
  return mkRawNatLit v

end E68
