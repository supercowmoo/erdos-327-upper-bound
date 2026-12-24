module

public import D327.FiniteSet

@[expose] public section

namespace Doubled327
/-- Any listing without repetitions represents a finite subset. -/
def Admissible (N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (a+b ∣ 2*(a*b))

theorem le_N {N : Nat} {S : List Nat} (h : Admissible N S) : S.length ≤ N := by
  rw [← Audit327.exactCount N S h.1 h.2.1]
  simpa using List.countP_le_length (l := List.range N) (p := fun i => Audit327.indicator S (i+1))

open Classical in
noncomputable def sizes (N : Nat) : List Nat :=
  (List.range (N+1)).filter (fun k => decide (∃ S, Admissible N S ∧ S.length = k))

theorem sizes_iff (N k : Nat) : k ∈ sizes N ↔ ∃ S, Admissible N S ∧ S.length = k := by
  simp only [sizes,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by obtain ⟨S,a,rfl⟩ := h; exact Nat.lt_succ_of_le (le_N a),h⟩⟩

theorem nonempty (N : Nat) : sizes N ≠ [] := by
  have h := (sizes_iff N 0).mpr ⟨[], by simp [Admissible], rfl⟩
  exact List.ne_nil_of_mem h

noncomputable def f₂ (N : Nat) := (sizes N).max (nonempty N)

theorem maximum (N : Nat) :
    (∃ S, Admissible N S ∧ S.length = f₂ N) ∧
    (∀ S, Admissible N S → S.length ≤ f₂ N) := by
  exact ⟨(sizes_iff N _).mp (List.max_mem (nonempty N)),
    fun S h => List.le_max_of_mem ((sizes_iff N _).mpr ⟨S,h,rfl⟩)⟩

/-- Upper limit at most num/den, tested against every strictly larger positive rational. -/
def upperLimitLE (f : Nat → Nat) (num den : Nat) : Prop :=
  ∀ a b : Nat, 0 < b → num*b < a*den →
    ∃ n0 : Nat, ∀ n ≥ n0, 0 < n ∧ f n * b < a*n

theorem from_eventual {num den : Nat} {f : Nat → Nat}
    (h : ∃ n0, ∀ n ≥ n0, den * f n < num*n) : upperLimitLE f num den := by
  obtain ⟨n0,h⟩ := h
  intro a b pos gt
  refine ⟨n0+1, ?_⟩
  intro n hn
  have p : 0 < n := by omega
  have t := Nat.mul_lt_mul_of_pos_right (h n (by omega)) pos
  have u := Nat.mul_lt_mul_of_pos_right gt p
  rw [Nat.mul_right_comm num n b] at t
  refine ⟨p, Nat.lt_of_mul_lt_mul_left (a:=den) ?_⟩
  rw [← Nat.mul_assoc, ← Nat.mul_assoc den a n, Nat.mul_comm den a]
  exact Nat.lt_trans t u
end Doubled327
