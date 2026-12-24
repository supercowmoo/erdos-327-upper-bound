module

public import Lean
public import D327.RowCore

meta section

open Lean Elab Term
namespace Strong327.Row

private def buildList (xs : List Nat) : Expr :=
  xs.foldr (fun x tail => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit x) tail)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))

private partial def buildTree (v : Array Expr) (l r : Nat) : Expr :=
  if r ≤ l + 1 then v[l]! else
    let m := (l+r)/2
    mkApp2 (mkConst ``Cert.cat) (buildTree v l m) (buildTree v m r)

elab "cliques% " t:str : term => do
  let mut v := #[]
  for c in t.getString.splitOn ";" do
    let some xs := (c.splitOn ",").mapM String.toNat? | throwError "invalid pack"
    v := v.push (mkApp (mkConst ``Cert.cl) (buildList xs))
  return buildTree v 0 v.size

end Strong327.Row
