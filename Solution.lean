module

public import D327.Final

public section

/-- The eventual finite-set bound and the resulting upper bound on limsup f(N)/N. -/
theorem Doubled327.upperBound :
    let valid := fun (N : Nat) (S : List Nat) =>
      S.Nodup ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (a + b ∣ 2 * (a * b)))
    (∃ N₀ : Nat, ∀ N ≥ N₀, ∀ S : List Nat, valid N S →
      1000000000000 * S.length < 714953479244 * N) ∧
    (∃ f : Nat → Nat,
      (∀ N, (∃ S, valid N S ∧ S.length = f N) ∧
            (∀ S, valid N S → S.length ≤ f N)) ∧
      (∃ N₀ : Nat, ∀ N ≥ N₀, 1000000000000 * f N < 714953479244 * N) ∧
      (∀ a b : Nat, 0 < b → 714953479244 * b < a * 1000000000000 →
        ∃ n₀ : Nat, ∀ n ≥ n₀, 0 < n ∧ f n * b < a * n)) := by
  obtain ⟨⟨N₀, h⟩, rest⟩ := Doubled327.result
  exact ⟨⟨N₀, fun N hN S hs => h N hN S hs.1 hs.2.1 hs.2.2⟩, Doubled327.f₂, rest⟩
