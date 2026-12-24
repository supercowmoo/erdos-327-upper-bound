module

public import D327.Row
public import D327.FractionCore

@[expose] public section

namespace Strong327.Fraction

def check (gs : List Group) (p q base : Nat) (bs : List Nat) : Bool :=
  good (p^21) q gs && decide (cap gs + base + bs.length ≤ (verts gs).length) &&
  Row.order bs && fits (bs.headD 0) (Row.mask bs) gs

theorem certified {A : Nat → Bool} {p N q base : Nat} {bs : List Nat}
    (gs : List Group) (ha : Free A) (hc : check gs p q base bs = true) :
    ValidRow A p N q base bs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hg,hl⟩,ho⟩,hf⟩ := hc
  obtain ⟨hd,hs,hb⟩ := good_ok hg
  exact Row.fromBound ⟨hd,hs⟩ hl ho (fits_ok hf) (hb A ha)

end Strong327.Fraction
