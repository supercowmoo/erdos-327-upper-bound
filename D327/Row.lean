module

public import D327.RowCore
public import D327.Partition

@[expose] public section

namespace Strong327

/-- Each entry in bs is an upper threshold for a consecutive omission count. -/
def ValidRow (A : Nat → Bool) (p N q base : Nat) (bs : List Nat) : Prop :=
  ∀ i b : Nat, bs[i]? = some b → ∀ m : Nat, 0 < m → q ∣ m →
    b*m ≤ N → base+i+1 ≤ missing A p 21 N m

namespace Row

theorem tail_mem {bs : List Nat} {i b x : Nat} (hs : order bs = true)
    (hx : x ≤ bs.headD 0 ∨ x ∈ bs) (hb : bs[i]? = some b)
    (hlt : b < x) : x ∈ bs.drop (i+1) := by
  induction i generalizing bs with
  | zero =>
    cases bs with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hb
      subst b
      simp only [List.headD_cons,List.mem_cons] at hx
      simp only [List.drop_succ_cons,List.drop_zero]
      grind
  | succ i ih =>
    cases bs with
    | nil => simp at hb
    | cons y ys =>
      rw [List.getElem?_cons_succ] at hb
      cases ys with
      | nil => simp at hb
      | cons z zs =>
        simp only [order, Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [List.drop_succ_cons]
        apply ih hs.2 _ hb
        simp only [List.headD_cons,List.mem_cons] at hx ⊢
        grind

theorem split_count (V : List Nat) (A : Nat → Bool) (m N : Nat) :
    V.length = V.countP (fun s => !A (m*s) && decide (m*s ≤ N)) +
      V.countP (fun s => A (m*s)) +
      V.countP (fun s => !A (m*s) && decide (N < m*s)) := by
  induction V with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.countP_cons,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq]
    cases A (m*x) <;> by_cases h : m*x ≤ N <;> simp [h,Nat.not_lt_of_ge,Nat.lt_of_not_ge] <;> omega

theorem fromBound {p q N base cap : Nat} {bs V : List Nat} {A : Nat → Bool}
    (hV : V.Nodup ∧ ∀ s ∈ V, 0 < s ∧ s ∣ p^21)
    (hlen : cap + base + bs.length ≤ V.length) (hs : order bs = true)
    (hf : ∀ x ∈ V, x ≤ bs.headD 0 ∨ x ∈ bs)
    (hb : ∀ m, 0<m → q∣m → V.countP (fun s => A (m*s)) ≤ cap) :
    ValidRow A p N q base bs := by
  intro i b hi m hm hq hn
  have hc := subcharge A p 21 N m V hm hV.1 hV.2
  have tail : V.countP (fun s => !A (m*s) && decide (N < m*s)) ≤ (bs.drop (i+1)).length := by
    rw [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (hV.1.filter _)
    intro x hx
    obtain ⟨hv,hmx⟩ := List.mem_filter.mp hx
    have hN : N < m*x := of_decide_eq_true (Bool.and_eq_true_iff.mp hmx).2
    apply tail_mem hs (hf x hv) hi
    rw [Nat.mul_comm] at hn
    exact Nat.lt_of_not_ge (fun hxb => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left m hxb) hn) hN)
  rw [List.length_drop] at tail
  have hidx := (List.getElem?_eq_some_iff.mp hi).choose
  specialize hb m hm hq
  have h := split_count V A m N
  omega

def check (c : Cert) (p q base : Nat) (bs : List Nat) : Bool :=
  good (p^21) q c && decide (cap c + base + bs.length ≤ size c) &&
  order bs && fits (bs.headD 0) (mask bs) c

theorem certified {A : Nat → Bool} {p N q base : Nat} {bs : List Nat}
    (c : Cert) (ha : Free A) (hc : check c p q base bs = true) :
    ValidRow A p N q base bs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,size_eq] at hc
  obtain ⟨⟨⟨hg,hl⟩,ho⟩,hf⟩ := hc
  obtain ⟨hd,hs,hb⟩ := good_ok hg
  exact fromBound ⟨hd,hs⟩ hl ho (fits_ok hf) (hb A ha)

end Row
end Strong327
