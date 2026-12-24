module

public import D327.AJoin
public import D327.Extremal

@[expose] public section

namespace Doubled327

/-- Uniform bound for actual duplicate-free enumerations of subsets of [1,N]. -/
theorem finiteSets :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → ∀ S : List Nat,
      S.Nodup →
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (a+b ∣ 2*(a*b))) →
      1000000000000 * S.length < 714953479244 * N := by
  obtain ⟨N₀, bound⟩ := Strong327.Aggregate.density
  refine ⟨N₀, ?_⟩
  intro N hn S nd inside free
  have valid : ∀ a b, Audit327.indicator S a = true → Audit327.indicator S b = true → a ≠ b →
      ¬ (a+b ∣ 2*a*b) := by
    intro a b ha hb ne
    rw [Nat.mul_assoc]
    exact free a (of_decide_eq_true ha) b (of_decide_eq_true hb) ne
  have h := bound N hn (Audit327.indicator S) valid
  rwa [Audit327.exactCount N S nd inside] at h

theorem eventual : ∃ N₀ : Nat, ∀ N ≥ N₀, 1000000000000 * f₂ N < 714953479244 * N := by
  obtain ⟨N₀,bound⟩ := finiteSets
  refine ⟨N₀, ?_⟩
  intro N h
  obtain ⟨S,hS,e⟩ := (maximum N).1
  rw [← e]
  exact bound N h S hS.1 hS.2.1 hS.2.2

theorem asymptotic : upperLimitLE f₂ 714953479244 1000000000000 :=
  from_eventual eventual

/-- Single export root. The second conjunct gives the meaning of the extremal function. -/
theorem result :
    (∃ N₀ : Nat, ∀ N ≥ N₀, ∀ S : List Nat,
      S.Nodup →
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (a+b ∣ 2*(a*b))) →
      1000000000000 * S.length < 714953479244 * N) ∧
    (∀ N, (∃ S, Admissible N S ∧ S.length = f₂ N) ∧
          (∀ S, Admissible N S → S.length ≤ f₂ N)) ∧
    (∃ N₀ : Nat, ∀ N ≥ N₀, 1000000000000 * f₂ N < 714953479244 * N) ∧
    (∀ a b : Nat, 0 < b → 714953479244*b < a*1000000000000 →
      ∃ n0 : Nat, ∀ n ≥ n0, 0 < n ∧ f₂ n*b < a*n) :=
  ⟨finiteSets, maximum, eventual, asymptotic⟩
end Doubled327
