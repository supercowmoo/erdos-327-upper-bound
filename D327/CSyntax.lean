module

public import Lean
public import D327.CProof

meta section

open Lean Elab Term
namespace Strong327.Compact
private def lit := mkRawNatLit
private def truth := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
private def list (xs : List Nat) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (lit x) t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
private partial def tree (v : Array Expr) (l r : Nat) : Expr :=
  if r ≤ l + 1 then v[l]! else
    let m := (l+r)/2
    mkApp2 (mkConst ``T.j) (tree v l m) (tree v m r)
private def xsOf (s : String) : TermElabM (List Nat) := do
  let some xs := (s.splitOn ",").mapM String.toNat? | throwError "bad input"
  return xs
elab "clist% " t:str : term => do return list (← xsOf t.getString)
elab "csave% " q:num l:num d:num t:str : term => do
  let mut v := #[]
  for c in t.getString.splitOn ";" do
    let xs ← xsOf c
    let term := match xs with
      | [x,y] => mkApp2 (mkConst ``T.p) (lit x) (lit y)
      | [x,y,z] => mkApp3 (mkConst ``T.t) (lit x) (lit y) (lit z)
      | _ => mkApp (mkConst ``T.more) (list xs)
    v := v.push term
  return mkAppN (mkConst ``save) #[lit q.getNat,lit l.getNat,lit d.getNat,tree v 0 v.size,truth]
end Strong327.Compact
