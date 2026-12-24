module

public import D327.Row

@[expose] public section

namespace Strong327.Pieces
open Row

/-- Slots need not be injective. Collisions can only make the test fail. -/
def Piece (slot : Nat → Nat) (p q mask d : Nat) : Prop :=
  ∃ V : List Nat, V.Nodup ∧ (∀ s ∈ V, 0 < s ∧ s ∣ p^21 ∧ mask.testBit (slot s) = true) ∧
    ∀ A : Nat → Bool, Free A → ∀ m, 0 < m → q ∣ m →
      V.countP (fun s => A (m*s)) + d ≤ V.length

theorem join {slot : Nat → Nat} {p q l d r e t f : Nat}
    (a : Piece slot p q l d) (b : Piece slot p q r e)
    (h : (l &&& r == 0 && l ||| r == t && d+e == f) = true) :
    Piece slot p q t f := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h,rfl⟩,rfl⟩ := h
  obtain ⟨V,hV,mV,cV⟩ := a
  obtain ⟨W,hW,mW,cW⟩ := b
  refine ⟨V++W,List.nodup_append.mpr ⟨hV,hW,?_⟩,?_,?_⟩
  · intro x hx y hy he
    subst y
    exact diff_bit h (mV x hx).2.2 (mW x hy).2.2
  · intro s hs
    rcases List.mem_append.mp hs with hv|hw
    · obtain ⟨a,b,c⟩ := mV s hv
      exact ⟨a,b,by simp [Nat.testBit_or,c]⟩
    · obtain ⟨a,b,c⟩ := mW s hw
      exact ⟨a,b,by simp [Nat.testBit_or,c]⟩
  · intro A ha m hm hq
    rw [List.countP_append,List.length_append]
    specialize cV A ha m hm hq
    specialize cW A ha m hm hq
    omega

theorem raise {slot : Nat → Nat} {p l d : Nat} (q : Nat)
    (a : Piece slot p 1 l d) : Piece slot p q l d := by
  obtain ⟨V,hV,mV,cV⟩ := a
  exact ⟨V,hV,mV,fun A ha m hm _ => cV A ha m hm (Nat.one_dvd _)⟩

def leaf (slot : Nat → Nat) (p q : Nat) (xs : List Nat) (l d : Nat) : Bool :=
  edges q xs && xs.all (fun x => x != 0 && p^21%x == 0) &&
  (xs.map slot).length == d+1 && (mask (xs.map slot) == l) &&
  decide xs.Nodup

theorem checked {slot : Nat → Nat} {p q l d : Nat} (xs : List Nat)
    (h : leaf slot p q xs l d = true) : Piece slot p q l d := by
  simp only [leaf,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,beq_iff_eq,
    List.length_map,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hs⟩,hl⟩,rfl⟩,hd⟩ := h
  refine ⟨xs,hd,?_,?_⟩
  · intro x hx
    exact ⟨Nat.pos_of_ne_zero (hs x hx).1, Nat.dvd_of_mod_eq_zero (hs x hx).2,
      (mem_mask _ _).mpr (List.mem_map_of_mem hx)⟩
  · intro A ha m hm hq
    have hc := clique_ok ha hm hq hd he
    omega

def finishCheck (l d base : Nat) (bs : List Nat) : Bool :=
  decide (base+bs.length ≤ d) && order bs &&
    ((l ||| mask bs) >>> (bs.headD 0 + 1) == mask bs >>> (bs.headD 0 + 1))

theorem finish {p q l d N base : Nat} {bs : List Nat} {A : Nat → Bool}
    (hqpos : 0 < q) (a : Piece id p q l d) (ha : Free A) (h : finishCheck l d base bs = true) :
    ValidRow A p N q base bs := by
  simp only [finishCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hle,ho⟩,hb⟩ := h
  obtain ⟨V,hV,mV,cV⟩ := a
  apply fromBound (cap := V.length - d) (V:=V)
  · exact ⟨hV,fun s hs => ⟨(mV s hs).1,(mV s hs).2.1⟩⟩
  · have hq := cV A ha q hqpos (Nat.dvd_refl q)
    omega
  · exact ho
  · intro x hx
    by_cases h : x ≤ bs.headD 0
    · exact .inl h
    right
    have hc := congrArg (fun t : Nat => t.testBit (x - (bs.headD 0 + 1))) hb
    have he : bs.headD 0 + 1 + (x - (bs.headD 0 + 1)) = x := by omega
    have hi : l.testBit x = true := (mV x hx).2.2
    simp only [Nat.testBit_shiftRight,he,Nat.testBit_or,hi,Bool.true_or] at hc
    exact (mem_mask bs x).mp hc.symm
  · intro m hm hq
    specialize cV A ha m hm hq
    omega
end Strong327.Pieces
