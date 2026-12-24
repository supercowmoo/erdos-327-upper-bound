module

public import D327.Bridge

@[expose] public section

namespace Strong327.Aggregate

def unit : Nat := 2^21

def atIndex (x i : Nat) := (x >>> (21*i)) % unit

def enc : List Nat → Nat → Bool
  | [], _ => true
  | b::bs, x => b == x % unit && enc bs (x/unit)

theorem index_ok {x i : Nat} {bs : List Nat} (he : enc bs x = true)
    (hi : i < bs.length) : bs[i]? = some (atIndex x i) := by
  induction i generalizing bs x with
  | zero =>
    cases bs with
    | nil => simp at hi
    | cons b bs =>
      simp only [enc,Bool.and_eq_true,beq_iff_eq] at he
      simp [atIndex,he.1]
  | succ i ih =>
    cases bs with
    | nil => simp at hi
    | cons b bs =>
      simp only [enc,Bool.and_eq_true,beq_iff_eq] at he
      rw [List.getElem?_cons_succ]
      rw [ih he.2 (by simpa using hi)]
      simp only [atIndex, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, unit, Nat.pow_mul, Nat.pow_succ']

def Packed (q base len code : Nat) : Prop :=
    ∀ i : Nat, i < len → Grant P (base+i+1) q (atIndex code i)

theorem fromRow (q base len code : Nat) (bs : List Nat)
    (row : ∀ A N, Free A → ValidRow A P N q base bs)
    (h : (enc bs code && bs.length == len) = true) : Packed q base len code := by
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  intro i hi
  exact extract row i _ (index_ok h.1 (h.2.symm ▸ hi))

def payload (x : Nat) := x / 256
end Strong327.Aggregate

namespace Strong327.Aggregate
theorem push {r l x : Nat} (a : Claims P r (x%256) (x/256))
    (b : Required (r+1) l (shift x)) : Required r (l+1) x := by
  rw [Required]
  exact ⟨a,b⟩
theorem stop {r x : Nat} : Required r 0 x := by rw [Required]; trivial
end Strong327.Aggregate
