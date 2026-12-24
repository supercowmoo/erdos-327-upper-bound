module

public import Std

@[expose] public section

namespace Audit327
/-- A duplicate-free list enumerates a finite set. Only membership matters. -/
def indicator (S : List Nat) (x : Nat) : Bool := decide (x ∈ S)

theorem exactCount (N : Nat) (S : List Nat) (nd : S.Nodup)
    (inside : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N) :
    (List.range N).countP (fun i => indicator S (i+1)) = S.length := by
  let U := (List.range N).filter (fun i => indicator S (i+1))
  let V := U.map Nat.succ
  have un : U.Nodup := List.nodup_range.filter _
  have vn : V.Nodup := un.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e))
  have mem : ∀ x, x ∈ V ↔ x ∈ S := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    · intro hx
      obtain ⟨lo,hi⟩ := inside x hx
      cases x with
      | zero => omega
      | succ i =>
        exact List.mem_map.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_range.mpr (by omega), decide_eq_true hx⟩, rfl⟩
  have eq : V.length = S.length := Nat.le_antisymm
    (vn.length_le_of_subset (fun {x} h => (mem x).mp h))
    (nd.length_le_of_subset (fun {x} h => (mem x).mpr h))
  rw [List.countP_eq_length_filter]
  rw [← eq,List.length_map]
end Audit327
