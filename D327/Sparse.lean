module

public import D327.Pieces

@[expose] public section

namespace Strong327.Pieces
open Row

def marks (s : Nat → Nat) : Cert → Nat
  | .cl xs => mask (xs.map s)
  | .cat a b => marks s a ||| marks s b

def credit : Cert → Nat
  | .cl xs => xs.length-1
  | .cat a b => credit a + credit b

def scan (s : Nat → Nat) (p q : Nat) : Cert → Bool
  | .cl xs => leaf s p q xs (mask (xs.map s)) (xs.length-1)
  | .cat a b => scan s p q a && scan s p q b && marks s a &&& marks s b == 0

theorem scan_ok {s : Nat → Nat} {p q : Nat} {c : Cert}
    (h : scan s p q c = true) : Piece s p q (marks s c) (credit c) := by
  induction c with
  | cl xs => exact checked xs h
  | cat a b ha hb =>
    simp only [scan,Bool.and_eq_true] at h
    exact join (ha h.1.1) (hb h.1.2) (by simp only [marks,credit,h.2,beq_self_eq_true,Bool.and_self])

theorem checkpoint {s : Nat → Nat} {p q l d : Nat} (c : Cert)
    (h : (scan s p q c && marks s c == l && credit c == d) = true) :
    Piece s p q l d := by
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨h,rfl⟩,rfl⟩ := h
  exact scan_ok h

def protect (bs : List Nat) (s : Nat → Nat) (x : Nat) :=
  if x ≤ bs.headD 0 ∨ x ∈ bs then s x + 1 else 0

theorem close {p q l d N base : Nat} {bs : List Nat} {s : Nat → Nat} {A : Nat → Bool}
    (hqpos : 0 < q) (a : Piece (protect bs s) p q l d) (ha : Free A)
    (h : (!l.testBit 0 && order bs && decide (base + bs.length ≤ d)) = true) :
    ValidRow A p N q base bs := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨hz,ho⟩,hle⟩ := h
  obtain ⟨V,hV,mV,cV⟩ := a
  apply fromBound (cap := V.length - d) (V:=V)
  · exact ⟨hV,fun s hs => ⟨(mV s hs).1,(mV s hs).2.1⟩⟩
  · have hq := cV A ha q hqpos (Nat.dvd_refl q)
    omega
  · exact ho
  · intro x hx
    apply Classical.byContradiction
    intro hn
    have hi := (mV x hx).2.2
    rw [protect,ite_eq_right hn,hz] at hi
    contradiction
  · intro m hm hq
    specialize cV A ha m hm hq
    omega

end Strong327.Pieces
