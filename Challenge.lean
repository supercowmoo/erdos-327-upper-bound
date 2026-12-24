module

public section

/-!
# An upper bound for the doubled condition in Erdős problem 327

A list without repetitions represents a finite set, with cardinality its length.
We forbid only distinct pairs. The first conjunct is uniform over all such sets.
The second exhibits the extremal function, specifies both attainment and maximality
for every N, and gives its eventual strict bound. The last clause expresses an
upper limit of at most 714953479244 / 10^12 by testing every larger rational a/b.
No existence of a limiting density or optimality of this bound is asserted.
-/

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
  sorry
