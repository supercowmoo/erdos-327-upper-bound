module

public import Lean
public import D327.UCore

meta section

open Lean Elab Term
namespace Strong327.URow

private def buildList (xs : List Nat) : Expr :=
  xs.foldr (fun x tail => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit x) tail)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))

private partial def buildTree (v : Array Expr) (l r : Nat) : Expr :=
  if r ≤ l + 1 then v[l]! else
    let m := (l+r)/2
    mkApp2 (mkConst ``Tree.cat) (buildTree v l m) (buildTree v m r)

elab "ulist% " t:str : term => do
  let some xs := (t.getString.splitOn ",").mapM String.toNat? | throwError "invalid list"
  return buildList xs

elab "upack% " t:str : term => do
  let mut v := #[]
  for c in t.getString.splitOn ";" do
    let some xs := (c.splitOn ",").mapM String.toNat? | throwError "invalid pack"
    if xs.any (· ≥ 2097152) then throwError "oversize vertex"
    let item := match xs with
      | [x,y] => mkApp (mkConst ``Tree.two) (mkRawNatLit (x + (y <<< 21)))
      | [x,y,z] => mkApp (mkConst ``Tree.three) (mkRawNatLit (x + (y <<< 21) + (z <<< 42)))
      | _ => mkApp (mkConst ``Tree.multi) (buildList xs)
    v := v.push item
  return buildTree v 0 v.size
end Strong327.URow
