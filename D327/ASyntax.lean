module

public import Lean
public import D327.AIndex

meta section

open Lean Elab Term
namespace Strong327.Aggregate

private def lit := mkRawNatLit
private def boolRefl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
private def asList (xs : List Nat) :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (lit x) t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))

-- Construct the proposition and, in the witness module, its proof.
private partial def node (v : Array (Expr × Expr)) (l r : Nat) : Expr × Expr :=
  if r ≤ l+1 then v[l]! else
    let m := (l+r)/2
    let (a,x) := node v l m
    let (b,y) := node v m r
    (mkApp2 (mkConst ``And) a b, mkApp4 (mkConst ``And.intro) a b x y)

private def entries (input : String) : TermElabM (Expr × Expr) := do
  let mut v := #[]
  for entry in input.splitOn ";" do
    let name::q::base::rest := entry.splitOn "," | throwError "bad row"
    let some q := q.toNat? | throwError "bad q"
    let some base := base.toNat? | throwError "bad base"
    let some xs := rest.mapM String.toNat? | throwError "bad deadline"
    let code := xs.reverse.foldl (fun t b => (t <<< 21) + b) 0
    let head := #[lit q,lit base,lit xs.length,lit code]
    let t := mkAppN (mkConst ``Packed) head
    let h := mkAppN (mkConst ``fromRow) (head ++ #[asList xs,Lean.mkConst name.toName,boolRefl])
    v := v.push (t,h)
  return node v 0 v.size

elab "aspec% " t:str : term => do return (← entries t.getString).1
elab "arows% " t:str : term => do return (← entries t.getString).2

private def walk (x : Expr) (path : String) : Expr :=
  path.toList.foldl (fun e c => mkProj ``And (if c == '0' then 0 else 1) e) x

elab "abatch% " h:ident x:ident r:num t:str : term => do
  let pool ← elabTerm h none
  let init ← elabTerm x none
  let lv := (t.getString.splitOn ";").toArray
  let mut words := #[]
  let mut cursor := init
  for _ in lv do
    words := words.push cursor
    cursor := mkApp (mkConst ``shift) cursor
  let mut proof := mkApp2 (mkConst ``stop) (lit (r.getNat+lv.size)) cursor
  for i in [0:lv.size] do
    let k := lv.size-i-1
    let head := words[k]!
    let rr := lit (r.getNat+k)
    let members := (lv[k]!.splitOn ",").toArray
    let mut codes := #[]
    let mut c := mkApp (mkConst ``payload) head
    for _ in members do
      codes := codes.push c
      c := mkApp (mkConst ``rest) c
    let mut cl := mkApp2 (mkConst ``nilClaim) rr c
    for j in [0:members.size] do
      let z := members.size-j-1
      let [path,idx,n] := members[z]!.splitOn ":" | throwError "wrong reference"
      let some a := idx.toNat? | throwError "bad index"
      let some b := n.toNat? | throwError "bad count"
      if a ≥ b then throwError "overflow"
      let valid := mkApp2 (mkConst ``Nat.le_add_right) (lit (a+1)) (lit (b-(a+1)))
      let grant := mkApp2 (walk pool path) (lit a) valid
      cl := mkAppN (mkConst ``consClaim) #[rr,lit j,codes[z]!,grant,cl]
    proof := mkAppN (mkConst ``push) #[rr,lit i,head,cl,proof]
  return proof
end Strong327.Aggregate
