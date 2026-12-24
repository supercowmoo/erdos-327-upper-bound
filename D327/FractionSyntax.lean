module

public import Lean
public import D327.FractionCore

meta section

/- Syntax sugar only. It produces a literal balanced tree of constructors.
   The kernel normalizes the checker on those constructors. -/
open Lean Elab Term
namespace Strong327.Fraction

private def nats (xs : List Nat) : Expr :=
  xs.foldr (fun x tail => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit x) tail)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))

private partial def catTree (ts : Array Expr) (l r : Nat) : Expr :=
  if r ≤ l+1 then ts[l]! else
    let m := (l+r)/2
    mkApp2 (mkConst ``W.cat) (catTree ts l m) (catTree ts m r)

elab "weighted% " t:str : term => do
  let mut gs := mkApp (mkConst ``List.nil [0]) (mkConst ``Group)
  for group in (t.getString.splitOn "|").reverse do
    let [indices, cliqueList] := group.splitOn ":" | throwError "bad group"
    let some vs := (indices.splitOn ",").mapM String.toNat? | throwError "bad vertices"
    let mut cs := #[]
    for col in cliqueList.splitOn ";" do
      let some (w::xs) := (col.splitOn ",").mapM String.toNat? | throwError "bad column"
      cs := cs.push (mkApp2 (mkConst ``W.cl) (mkRawNatLit w) (nats xs))
    let g := mkApp2 (mkConst ``Group.mk) (nats vs) (catTree cs 0 cs.size)
    gs := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Group) g gs
  return gs

end Strong327.Fraction
