module

public import D327.Period
public import D327.Partition
public import D327.RowCore

@[expose] public section

namespace Strong327
open Period

def scale : Nat := 10^22
abbrev Event := (Nat → Bool) → Nat → Nat
def Rate (F : Event) (w : Nat) : Prop :=
  ∃ E : Nat, ∀ A N, Free A → w*N ≤ scale * F A N + E

theorem addRate {F G H : Event} {x y : Nat} (f : Rate F x) (g : Rate G y)
    (le : ∀ A N, F A N + G A N ≤ H A N) : Rate H (x+y) := by
  obtain ⟨e,a⟩ := f
  obtain ⟨d,b⟩ := g
  refine ⟨e+d, fun A N ok => ?_⟩
  have h := Nat.mul_le_mul_left scale (le A N)
  rw [Nat.mul_add] at h
  rw [Nat.add_mul]
  specialize a A N ok
  specialize b A N ok
  omega

def Grant (p r q b : Nat) : Prop :=
  ∀ A N, Free A → ∀ m, 0 < m → q ∣ m → b*m ≤ N → r ≤ missing A p 21 N m

def hit (p r h : Nat) (A : Nat → Bool) (N i : Nat) : Bool :=
  decide (Nat.Coprime (i+1) h ∧ r ≤ missing A p 21 N (i+1))
def hits (p r h : Nat) : Event :=
  fun A N => (List.range N).countP (hit p r h A N)
def inc (p r h q : Nat) : Event :=
  fun A N => (List.range N).countP (fun i => hit p r h A N i && decide (q ∣ i+1))

theorem oneClass {p r h q b N : Nat} {A : Nat → Bool} (hq : 0 < q)
    (hb : 0 < b) (hc : Nat.Coprime q h) (a : Grant p r q b) (good : Free A) :
    C h (N/(b*q)) ≤ inc p r h q A N := by
  unfold C inc
  apply countP_inject _ _ _ _ (fun i => q*(i+1)-1) List.nodup_range
  · intro i _ _ j _ _ e
    have hi := Nat.mul_pos hq (show 0 < i+1 by omega)
    have hj := Nat.mul_pos hq (show 0 < j+1 by omega)
    change q*(i+1)-1 = q*(j+1)-1 at e
    have := Nat.eq_of_mul_eq_mul_left hq (show q*(i+1)=q*(j+1) by omega)
    omega
  · intro i hi ho
    have hp := Nat.mul_pos hq (show 0 < i+1 by omega)
    have hn : b*(q*(i+1)) ≤ N := by
      rw [← Nat.mul_assoc, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hb hq)).mp (List.mem_range.mp hi)
    have hd := Nat.dvd_mul_right q (i+1)
    have hm := Nat.le_trans (Nat.le_mul_of_pos_left _ hb) hn
    simp only [List.mem_range, Bool.and_eq_true, hit, decide_eq_true_eq] at ho ⊢
    rw [Nat.sub_add_cancel hp]
    exact ⟨by omega, ⟨Nat.coprime_mul_iff_left.mpr ⟨hc,ho⟩, a A N good _ hp hd hn⟩, hd⟩

theorem classRate {ps : List Nat} {p r q b : Nat} (ok : Good ps)
    (hp : 0 < ps.prod) (hq : 0 < q) (hb : 0 < b) (hc : Nat.Coprime q ps.prod)
    (a : Grant p r q b) :
    Rate (inc p r ps.prod q) (scale * phi ps / (b*q*ps.prod)) := by
  let d := b*q*ps.prod
  let w := scale * phi ps / d
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hb hq) hp
  refine ⟨w*d, fun A N free => ?_⟩
  have h := Nat.le_trans (lower ok (N/(b*q))) (oneClass hq hb hc a free)
  rw [Nat.div_div_eq_div_mul] at h
  calc
    w*N ≤ w*(N/d*d+d) := Nat.mul_le_mul_left w (Nat.le_of_lt (Nat.lt_div_mul_add hd))
    _ = (N/d)*(w*d)+w*d := by rw [Nat.mul_add, ← Nat.mul_assoc w, Nat.mul_comm w (N/d), Nat.mul_assoc]
    _ ≤ (N/d)*(scale * phi ps)+w*d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) (Nat.le_refl _)
    _ = scale * (N/d * phi ps) + w*d := by rw [Nat.mul_left_comm]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left scale h) (Nat.le_refl _)

theorem split {p r h q : Nat} (hq : 1 < q) (A : Nat → Bool) (N : Nat) :
    inc p r h q A N + hits p r (q*h) A N ≤ hits p r h A N := by
  unfold inc hits
  generalize List.range N = l
  induction l with
  | nil => simp
  | cons i t ih =>
    simp only [List.countP_cons]
    have sub : hit p r (q*h) A N i = true → hit p r h A N i = true ∧ ¬ q ∣ i+1 := by
      simp only [hit, decide_eq_true_eq, Nat.coprime_mul_iff_right]
      exact fun a => ⟨⟨a.1.2,a.2⟩, fun d => (by have := a.1.1.symm.eq_one_of_dvd d; omega)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split <;> split <;> split <;> first | omega | grind

end Strong327
