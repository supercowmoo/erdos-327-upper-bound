module

public import D327.Costs

@[expose] public section

namespace Strong327
open Period

/-- One 32-bit field per class, low ten bits q, then the smooth threshold b.
    Any unrecognized entry drops the remaining credit. -/
def qOf (c : Nat) := c%1024
def bOf (c : Nat) := c%4294967296/1024
def rest (c : Nat) := c/4294967296
def points (h v q b : Nat) := scale*v/(b*q*h)

def score (h v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,c =>
    let q := qOf c
    let b := bOf c
    if b==0 then 0
    else if q==1 then points h v q b
    else if primeTest q && Nat.gcd q h == 1 then
      points h v q b + score (q*h) ((q-1)*v) n (rest c)
    else 0

def Claims (p r : Nat) : Nat → Nat → Prop
  | 0,_ => True
  | n+1,c => Grant p r (qOf c) (bOf c) ∧ Claims p r n (rest c)

theorem zeroRate {F : Event} : Rate F 0 :=
  ⟨0,fun _ _ _ => by simp⟩

theorem certify {p r : Nat} {ps : List Nat} (ok : Good ps)
    (hp : 0 < ps.prod) (n c : Nat) (a : Claims p r n c) :
    Rate (hits p r ps.prod) (score ps.prod (phi ps) n c) := by
  induction n generalizing ps c with
  | zero => exact zeroRate
  | succ n ih =>
    rw [Claims] at a
    rw [score]
    dsimp only
    split
    · exact zeroRate
    next hb =>
      have pb : 0 < bOf c := Nat.pos_of_ne_zero (by simpa using hb)
      split
      next he =>
        have eq : qOf c = 1 := by simpa using he
        have hc : Nat.Coprime (qOf c) ps.prod := by rw [eq]; apply Nat.coprime_one_left
        have t := classRate ok hp (by omega) pb hc a.1
        have e : inc p r ps.prod (qOf c) = hits p r ps.prod := by
          funext A N
          simp [inc,hits,eq]
        rwa [e] at t
      split
      next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hq := primeTest_sound h.1
        have pos : 0 < qOf c := Nat.lt_trans (by decide) hq.1
        have hs : Good (qOf c :: ps) := ⟨hq,h.2,ok⟩
        exact addRate (classRate ok hp pos pb h.2 a.1)
          (ih hs (Nat.mul_pos pos hp) (rest c) a.2) (split hq.1)
      · exact zeroRate

def primes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
abbrev P := primes.prod
theorem primesGood : Good primes := goodB_sound (by decide +kernel)
theorem Ppos : 0 < P := by decide +kernel

end Strong327
