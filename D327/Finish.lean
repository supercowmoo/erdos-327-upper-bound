module

public import D327.Costs

@[expose] public section

/-! Joining disjoint bands of positive omission numbers, and converting an
    aggregate rate of certified omissions into a strict eventual upper bound. -/
namespace Strong327

def Band (p start len w : Nat) : Prop :=
  Rate (fun A N => ((List.range' start len).map (fun r => hits p r p A N)).sum) w

theorem Band.single {p r w : Nat} (rate : Rate (hits p r p) w) :
    Band p r 1 w := by
  simpa [Band, List.range'_succ] using rate

theorem Band.join {p start a b x y : Nat} (left : Band p start a x)
    (right : Band p (start+a) b y) : Band p start (a+b) (x+y) := by
  unfold Band at *
  apply addRate left right
  intro A N
  rw [← List.range'_append_1, List.map_append, List.sum_append]
  exact Nat.le_refl _

/-- Count the pairs (level, multiplier) in either order. -/
private theorem levels_swap (L M : List Nat) (g : Nat → Nat → Bool) :
    (L.map (fun r => M.countP (g r))).sum =
      (M.map (fun i => L.countP (fun r => g r i))).sum := by
  induction L with
  | nil =>
    induction M with
    | nil => simp
    | cons i m ih =>
      simp only [List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
        List.countP_nil, Nat.zero_add] at ih ⊢
      exact ih
  | cons r l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction M with
    | nil => simp
    | cons i m ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      omega

private theorem levels_bound (len : Nat) (p N : Nat) (A : Nat → Bool) (i : Nat) :
    (List.range' 1 len).countP (fun r => hit p r p A N i) ≤
      if Nat.Coprime (i+1) p then missing A p 21 N (i+1) else 0 := by
  by_cases h : Nat.Coprime (i+1) p
  · rw [ite_eq_left h, List.countP_eq_length_filter]
    have incl : (List.range' 1 len).filter (fun r => hit p r p A N i)
        ⊆ List.range' 1 (missing A p 21 N (i+1)) := by
      intro r hr
      obtain ⟨hl,hh⟩ := List.mem_filter.mp hr
      obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hl
      simp only [hit, decide_eq_true_eq] at hh
      exact List.mem_range'.mpr ⟨j,by omega,eq⟩
    have nodup := (List.nodup_range' (s:=1) (n:=len)).sublist
      (List.filter_sublist (p:=fun r => hit p r p A N i))
    simpa only [List.length_range'] using nodup.length_le_of_subset incl
  · simp [hit, h]

theorem levels_charge (p len N : Nat) (A : Nat → Bool) :
    (List.range N).countP (fun i => A (i+1)) +
      ((List.range' 1 len).map (fun r => hits p r p A N)).sum ≤ N := by
  apply Nat.le_trans _ (charge A p 21 N (missing A p 21 N) (fun _ _ _ _ => Nat.le_refl _))
  apply Nat.add_le_add_left
  unfold hits
  rw [levels_swap _ _ (fun r => hit p r p A N)]
  generalize List.range N = l
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    exact levels_bound len p N A i

/-- Each integer unit of strict margin absorbs one unit of error per integer N. -/
theorem Band.finish {p len w : Nat} (num den : Nat)
    (margin : scale*den < scale*num + w*den) (hd : 0 < den)
    (proof : Band p 1 len w) :
    ∃ N0, ∀ N ≥ N0, ∀ A, Free A →
      den * (List.range N).countP (fun i => A (i+1)) < num*N := by
  obtain ⟨e, h⟩ := proof
  refine ⟨e*den+den, fun N hn A free => ?_⟩
  have err : e*den < N := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hd) hn
  have gain := Nat.mul_le_mul_right den (h A N free)
  simp only [] at gain
  have cap := Nat.mul_le_mul_left (scale*den) (levels_charge p len N A)
  have gap := Nat.mul_le_mul_right N (show (scale*den).succ ≤ scale*num + w*den from margin)
  rw [Nat.mul_right_comm w N den, Nat.add_mul, Nat.mul_right_comm scale] at gain
  rw [Nat.mul_add] at cap
  rw [Nat.succ_mul, Nat.add_mul] at gap
  apply Nat.lt_of_mul_lt_mul_left (a:=scale)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

end Strong327
