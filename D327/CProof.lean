module

public import D327.Pieces
public import D327.Classes

@[expose] public section

namespace Strong327.Compact
open Pieces
def bit (x : Nat) := Nat.shiftLeft 1 x
def edge (q x y : Nat) :=
  Nat.beq (Nat.mod (Nat.mul (Nat.mul (Nat.mul 2 q) x) y) (Nat.add x y)) 0
def vert (x : Nat) :=
  !Nat.beq x 0 && Nat.beq (Nat.mod (P^21) x) 0

inductive T
| p (a b : Nat)
| t (a b c : Nat)
| more (xs : List Nat)
| j (x y : T)

def mask : T → Nat
| .p x y => Nat.lor (bit x) (bit y)
| .t x y z => Nat.lor (bit x) (Nat.lor (bit y) (bit z))
| .more xs => Row.mask xs
| .j a b => Nat.lor (mask a) (mask b)

def lost : T → Nat
| .p .. => 1
| .t .. => 2
| .more xs => xs.length-1
| .j a b => Nat.add (lost a) (lost b)

def test (q : Nat) : T → Bool
| .p x y => vert x && vert y && !Nat.beq x y && edge q x y
| .t x y z => vert x && vert y && vert z &&
    !Nat.beq x y && !Nat.beq x z && !Nat.beq y z && edge q x y && edge q x z && edge q y z
| .more xs => leaf id P q xs (Row.mask xs) (xs.length-1)
| .j a b => test q a && test q b && Nat.beq (Nat.land (mask a) (mask b)) 0

theorem neq {a b : Nat} (h : a.beq b = false) : a ≠ b := by
  intro e
  have ht := Nat.beq_eq.mpr e
  simp [h] at ht

theorem ok {q : Nat} {c : T} (h : test q c = true) :
    Piece id P q (mask c) (lost c) := by
  induction c with
  | p x y =>
    apply checked [x,y]
    change (vert x && vert y && !Nat.beq x y && edge q x y) = true at h
    simp only [vert,edge,Bool.and_eq_true, Bool.not_eq_true',Nat.beq_eq] at h
    simp [leaf,Row.edges,Row.mask,mask,bit,List.Nodup]
    obtain ⟨⟨⟨⟨a,b⟩,c,d⟩,e⟩,f⟩ := h
    exact ⟨⟨⟨f,⟨neq a,b⟩,neq c,d⟩,rfl⟩,neq e⟩
  | t x y z =>
    apply checked [x,y,z]
    simp only [test,vert,edge,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
    simp [leaf,Row.edges,Row.mask,mask,bit,List.Nodup]
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c,d⟩,e,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩ := h
    exact ⟨⟨⟨⟨⟨k,l⟩,m⟩,⟨neq a,b⟩,⟨neq c,d⟩,neq e,f⟩,rfl⟩,⟨neq g,neq i⟩,neq j⟩
  | more xs => exact checked xs h
  | j a b ha hb =>
    simp only [test,Bool.and_eq_true,Nat.beq_eq] at h
    apply join (ha h.1.1) (hb h.1.2)
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h.2,rfl⟩,rfl⟩

theorem save (q l d : Nat) (c : T) (h : (test q c && Nat.beq (mask c) l && Nat.beq (lost c) d) = true) :
    Piece id P q l d := by
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨h,rfl⟩,rfl⟩ := h
  exact ok h

theorem endRow (q l d base : Nat) (bs : List Nat)
    (a : Piece id P q l d)
    (h : (decide (0 < q) && finishCheck l d base bs) = true) :
    ∀ A N, Free A → ValidRow A P N q base bs := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun _ _ ha => finish h.1 a ha h.2
end Strong327.Compact
