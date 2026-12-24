module

public import Std

@[expose] public section

/- Double-counting lemmas for a finite interval, indexed by 0,...,N−1.
   The positive integer at index i is i+1. -/
namespace Strong327

theorem countP_inject {α β : Type} (L : List α) (R : List β)
    (p : α → Bool) (q : β → Bool) (f : α → β)
    (hd : L.Nodup)
    (inj : ∀ x ∈ L, p x = true → ∀ y ∈ L, p y = true → f x = f y → x = y)
    (valid : ∀ x ∈ L, p x = true → f x ∈ R ∧ q (f x) = true) :
    L.countP p ≤ R.countP q := by
  have nodup : ((L.filter p).map f).Nodup := by
    clear valid
    induction L with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
      specialize ih ht (fun a ha h b hb =>
        inj a (List.mem_cons_of_mem _ ha) h b (List.mem_cons_of_mem _ hb))
      rw [List.filter_cons]
      split
      next hpx =>
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro h
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
        obtain ⟨mem,hpy⟩ := List.mem_filter.mp hy
        have he := inj x (by simp) hpx y (List.mem_cons_of_mem _ mem) hpy eq.symm
        exact hx (he.symm ▸ mem)
      next => exact ih
  have incl : (L.filter p).map f ⊆ R.filter q := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr (valid x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2)
  simpa only [List.length_map, List.countP_eq_length_filter] using
    nodup.length_le_of_subset incl

def missing (A : Nat → Bool) (p e N m : Nat) : Nat :=
  (List.range N).countP (fun i => !A (i+1) && decide (m ∣ i+1 ∧ (i+1)/m ∣ p^e))

/-- Any distinct list of certified smooth parts can charge omissions to this block. -/
theorem subcharge (A : Nat → Bool) (p e N m : Nat) (S : List Nat) (hm : 0 < m)
    (hd : S.Nodup) (hs : ∀ s ∈ S, 0 < s ∧ s ∣ p^e) :
    S.countP (fun s => !A (m*s) && decide (m*s ≤ N)) ≤ missing A p e N m := by
  unfold missing
  apply countP_inject _ _ _ _ (fun s => m*s-1) hd
  · intro x hx _ y hy _ hxy
    have px := Nat.mul_pos hm (hs x hx).1
    have py := Nat.mul_pos hm (hs y hy).1
    apply Nat.eq_of_mul_eq_mul_left hm
    change m*x-1=m*y-1 at hxy
    omega
  · intro x hx h
    have px := Nat.mul_pos hm (hs x hx).1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h ⊢
    have cancel : m*x-1+1=m*x := by omega
    rw [cancel,Nat.mul_div_cancel_left x hm]
    exact ⟨by omega,h.1,Nat.dvd_mul_right m x,(hs x hx).2⟩

/-- Every charged x has at most one eligible multiplier. No assertion that the
    certificate's smooth list exhausts the positive integers is needed. -/
theorem multiplier_unique {p e x m n : Nat} (hm : Nat.Coprime m p) (hn : Nat.Coprime n p)
    (am : m ∣ x ∧ x/m ∣ p^e) (an : n ∣ x ∧ x/n ∣ p^e) : m = n := by
  apply Nat.dvd_antisymm
  · have h := Nat.Coprime.coprime_dvd_right an.2 (hm.pow_right e)
    exact h.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' an.1]; exact am.1)
  · have h := Nat.Coprime.coprime_dvd_right am.2 (hn.pow_right e)
    exact h.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' am.1]; exact an.1)

end Strong327

namespace Strong327

/-- If distinct indices have disjoint sets of slots, their total use cannot
    exceed the number of allowed slots. The list of slots may itself repeat. -/
theorem disjoint_charge {α β : Type} (L : List α) (R : List β)
    (slot : α → β → Bool) (admissible : β → Bool) (f : α → Nat)
    (hd : L.Nodup)
    (sub : ∀ a ∈ L, ∀ b ∈ R, slot a b = true → admissible b = true)
    (uniq : ∀ a ∈ L, ∀ a' ∈ L, ∀ b ∈ R, slot a b = true → slot a' b = true → a = a')
    (cost : ∀ a ∈ L, f a ≤ R.countP (slot a)) :
    (L.map f).sum ≤ R.countP admissible := by
  induction L generalizing admissible with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    let residual (b : β) := admissible b && !slot a b
    have cut : R.countP (slot a) + R.countP residual = R.countP admissible := by
      have ha' : ∀ b ∈ R, slot a b = true → admissible b = true := sub a (by simp)
      clear sub uniq cost ih
      induction R with
      | nil => simp
      | cons b bs hr =>
        specialize hr (fun y hy => ha' y (List.mem_cons_of_mem _ hy))
        simp only [residual] at hr
        simp only [List.countP_cons]
        by_cases h : slot a b = true
        · simp only [residual, h, ha' b (by simp) h, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ite_false, ite_true]
          omega
        · have h' : slot a b = false := by simpa using h
          simp only [residual, h', Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
          omega
    have rest : (t.map f).sum ≤ R.countP residual := by
      apply ih residual ht
      · intro y hy b hb sy
        have hy' := List.mem_cons_of_mem a hy
        have no : slot a b ≠ true := fun s =>
          ha ((uniq a (by simp) y hy' b hb s sy).symm ▸ hy)
        simp [residual, sub y hy' b hb sy, no]
      · exact fun x hx y hy => uniq x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      · exact fun y hy => cost y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.sum_cons, ← cut]
    exact Nat.add_le_add (cost a (by simp)) rest

/-- The sum of certified per-multiplier omissions fits in the complement of A. -/
theorem charge (A : Nat → Bool) (p e N : Nat) (f : Nat → Nat)
    (cost : ∀ m, 0 < m → m ≤ N → Nat.Coprime m p → f m ≤ missing A p e N m) :
    (List.range N).countP (fun i => A (i+1)) +
      ((List.range N).map (fun i => if Nat.Coprime (i+1) p then f (i+1) else 0)).sum ≤ N := by
  let avail (i : Nat) := !A (i+1)
  let dem (i : Nat) := if Nat.Coprime (i+1) p then f (i+1) else 0
  let slot (i j : Nat) :=
    if Nat.Coprime (i+1) p then
      avail j && decide (i+1 ∣ j+1 ∧ (j+1)/(i+1) ∣ p^e)
    else false
  have used : ((List.range N).map dem).sum ≤ (List.range N).countP avail := by
    apply disjoint_charge _ _ slot _ _ List.nodup_range
    · intro i _ j _ h
      simp only [slot] at h
      split at h
      · exact (Bool.and_eq_true _ _).mp h |>.1
      · contradiction
    · intro i _ j _ b _ h1 h2
      simp only [slot] at h1 h2
      split at h1
      next hi =>
        split at h2
        next hj =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          exact Nat.succ.inj (multiplier_unique hi hj h1.2 h2.2)
        next => contradiction
      next => contradiction
    · intro i hi
      by_cases h : Nat.Coprime (i+1) p
      · have upper := List.mem_range.mp hi
        simpa only [slot, avail, dem, ite_eq_left h, missing] using
          cost (i+1) (by omega) (by omega) h
      · simp [dem, h]
  have total (L : List Nat) :
      L.countP (fun i => A (i+1)) + L.countP avail = L.length := by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.countP_cons]
      cases h : A (a+1) <;> simp [avail, h] at * <;> omega
  have full := total (List.range N)
  rw [List.length_range] at full
  exact Nat.le_trans (Nat.add_le_add_left used _) (Nat.le_of_eq full)

end Strong327
