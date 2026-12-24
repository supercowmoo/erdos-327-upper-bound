module

public import D327.Sparse
public import D327.Classes

@[expose] public section

namespace Strong327.URow
open Row Pieces

-- Membership above b is exact, unlike the hash used for disjointness.
def tailMask (b : Nat) (bs : List Nat) := mask (bs.map (fun y => y - b))
def guardSlot (s : Nat → Nat) (b t x : Nat) : Nat :=
  if x ≤ b then s x + 1 else if t.testBit (x - b) then s x + 1 else 0

theorem slot_eq (s : Nat → Nat) (bs : List Nat) (b t : Nat)
    (hb : bs.headD 0 = b) (ht : tailMask b bs = t) :
    guardSlot s b t = protect bs s := by
  subst b; subst t
  funext x
  by_cases h : x ≤ bs.headD 0
  · simp only [guardSlot,protect,h,true_or,ite_true]
  have he : (tailMask (bs.headD 0) bs).testBit (x - bs.headD 0) = true ↔ x ∈ bs := by
    rw [tailMask,mem_mask,List.mem_map]
    constructor
    · rintro ⟨y,hy,hsub⟩
      have : y = x := by omega
      exact this ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  simp only [guardSlot,protect,h,false_or,ite_false,he]

def finishOK (b t m d base : Nat) (bs : List Nat) : Bool :=
  bs.headD 0 == b && tailMask b bs == t &&
    (!m.testBit 0 && order bs && decide (base + bs.length ≤ d))

theorem row {b t m d base N : Nat} {bs : List Nat} {A : Nat → Bool}
    (s : Nat → Nat) (a : Piece (guardSlot s b t) P 1 m d) (ha : Free A)
    (h : finishOK b t m d base bs = true) :
    ValidRow A P N 1 base bs := by
  unfold finishOK at h
  obtain ⟨he,h⟩ := Bool.and_eq_true_iff.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  rw [slot_eq s bs b t he.1 he.2] at a
  exact Pieces.close (by decide) a ha h

inductive Tree
  | two (x : Nat)
  | three (x : Nat)
  | multi (xs : List Nat)
  | cat (a b : Tree)

def a (w : Nat) := w % 2097152
def b (w : Nat) := (w >>> 21) % 2097152
def c (w : Nat) := w >>> 42

def twoOK (x y : Nat) : Bool :=
  x != 0 && x < y && P^21 % x == 0 && P^21 % y == 0 && (2*x*y)%(x+y) == 0

def threeOK (x y z : Nat) : Bool :=
  twoOK x y && y < z && P^21 % z == 0 && (2*x*z)%(x+z) == 0 && (2*y*z)%(y+z) == 0

def mark (s : Nat → Nat) : Tree → Nat
  | .two w => (1 <<< s (a w)) ||| (1 <<< s (b w))
  | .three w => (1 <<< s (a w)) ||| (1 <<< s (b w)) ||| (1 <<< s (c w))
  | .multi xs => mask (xs.map s)
  | .cat l r => mark s l ||| mark s r

def delta : Tree → Nat
  | .two _ => 1
  | .three _ => 2
  | .multi xs => xs.length-1
  | .cat l r => delta l + delta r

def valid (s : Nat → Nat) : Tree → Bool
  | .two w => twoOK (a w) (b w)
  | .three w => threeOK (a w) (b w) (c w)
  | .multi xs => leaf s P 1 xs (mask (xs.map s)) (xs.length-1)
  | .cat l r => valid s l && valid s r && mark s l &&& mark s r == 0

theorem valid2 (s : Nat → Nat) {x y : Nat} (h : twoOK x y = true) :
    Piece s P 1 ((1 <<< s x) ||| (1 <<< s y)) 1 := by
  apply checked [x,y]
  simp [twoOK] at h
  simp [leaf,edges,mask]
  grind

theorem valid3 (s : Nat → Nat) {x y z : Nat} (h : threeOK x y z = true) :
    Piece s P 1 ((1 <<< s x) ||| (1 <<< s y) ||| (1 <<< s z)) 2 := by
  apply checked [x,y,z]
  simp [threeOK,twoOK] at h
  simp [leaf,edges,mask,Nat.or_assoc]
  grind

theorem checkedTree {s : Nat → Nat} {r : Tree} (h : valid s r = true) :
    Piece s P 1 (mark s r) (delta r) := by
  induction r with
  | two w => exact valid2 s h
  | three w => exact valid3 s h
  | multi xs => exact checked xs h
  | cat l r hl hr =>
    simp only [valid,Bool.and_eq_true] at h
    exact join (hl h.1.1) (hr h.1.2)
      (by simp only [mark,delta,h.2,beq_self_eq_true,Bool.and_self])

theorem chunk {s : Nat → Nat} {m d : Nat} (r : Tree)
    (h : (valid s r && mark s r == m && delta r == d) = true) :
    Piece s P 1 m d := by
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨h,rfl⟩,rfl⟩ := h
  exact checkedTree h

end Strong327.URow
