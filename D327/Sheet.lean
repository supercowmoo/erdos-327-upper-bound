module

public import D327.Classes
public import D327.Finish

@[expose] public section

namespace Strong327

/-- Packed sequence: one byte of class count, followed by that many 32-bit entries. -/
def shift (x : Nat) := (x/256) >>> (32*(x%256))
def Required (r : Nat) : Nat → Nat → Prop
  | 0,_ => True
  | l+1,x => Claims P r (x%256) (x/256) ∧ Required (r+1) l (shift x)
def weight : Nat → Nat → Nat
  | 0,_ => 0
  | l+1,x => score P (Period.phi primes) (x%256) (x/256) + weight l (shift x)

theorem checked (r l x : Nat) (ok : Required r l x) : Band P r l (weight l x) := by
  induction l generalizing r x with
  | zero => exact zeroRate
  | succ l ih =>
    rw [Required] at ok
    rw [weight, Nat.add_comm l 1]
    exact Band.join (Band.single (certify primesGood Ppos _ _ ok.1)) (ih _ _ ok.2)

theorem receipt (r l x w : Nat) (e : weight l x = w) (ok : Required r l x) :
    Band P r l w := e ▸ checked r l x ok
end Strong327
