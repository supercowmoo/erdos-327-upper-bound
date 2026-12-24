module

public import D327.Sheet
public import D327.Row

@[expose] public section

namespace Strong327
theorem extract {p q base : Nat} {bs : List Nat}
    (row : ∀ A N, Free A → ValidRow A p N q base bs)
    (i b : Nat) (hb : bs[i]? = some b) :
    Grant p (base+i+1) q b := fun A N ha => row A N ha i b hb

theorem consClaim {r n c : Nat} (h : Grant P r (qOf c) (bOf c))
    (t : Claims P r n (rest c)) : Claims P r (n+1) c :=
  by rw [Claims]; exact ⟨h,t⟩

theorem nilClaim {r c : Nat} : Claims P r 0 c := by rw [Claims]; trivial

theorem level (r n c w : Nat) (e : score P (Period.phi primes) n c = w)
    (ok : Claims P r n c) : Band P r 1 w :=
  e ▸ Band.single (certify primesGood Ppos n c ok)
end Strong327
