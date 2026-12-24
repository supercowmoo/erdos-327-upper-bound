module

public import D327.RowCore

@[expose] public section

namespace Strong327.Fraction
/-- Each digit uses forty bits. Before extracting a digit we bound the total
    weight of *all* incidences strictly below the radix. -/
def R : Nat := 2^40
def D : Nat := 10000000

inductive W
  | cl (w : Nat) (v : List Nat)
  | cat (a b : W)

def encode (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (w <<< (40*x)) + encode w xs

def packed : W → Nat
  | .cl w v => encode w v
  | .cat a b => packed a + packed b

def mass : W → Nat
  | .cl w v => w*v.length
  | .cat a b => mass a + mass b

def cost : W → Nat
  | .cl w _ => w
  | .cat a b => cost a + cost b

def valid (p q : Nat) : W → Bool
  | .cl w v => 0 < w && Row.pass p v && Row.edges q v
  | .cat a b => valid p q a && valid p q b

def credit (x : Nat) : W → Nat
  | .cl w v => if x ∈ v then w else 0
  | .cat a b => credit x a + credit x b

def digit (z x : Nat) : Nat := (z >>> (40*x)) % R

private theorem add_bound (x a b c d e f : Nat)
    (l : a % R^(x+1) ≤ c*R^x + e*R^(x-1))
    (r : b % R^(x+1) ≤ d*R^x + f*R^(x-1)) :
    (a+b) % R^(x+1) ≤ (c+d)*R^x + (e+f)*R^(x-1) := by
  rw [Nat.add_mod, Nat.add_mul, Nat.add_mul]
  apply Nat.le_trans (Nat.mod_le _ _)
  omega

private theorem encode_bound (v : List Nat) (w x : Nat) (hd : v.Nodup) :
    encode w v % R^(x+1) ≤ (if x ∈ v then w else 0)*R^x + w*v.length*R^(x-1) := by
  induction v with
  | nil => simp [encode]
  | cons a ys ih =>
    obtain ⟨notIn,ht⟩ := List.nodup_cons.mp hd
    have single : (w <<< (40*a)) % R^(x+1) ≤
        (if x=a then w else 0)*R^x + w*R^(x-1) := by
      rw [Nat.shiftLeft_eq, Nat.pow_mul]
      change (w*R^a) % R^(x+1) ≤ _
      rcases Nat.lt_trichotomy a x with h | h | h
      · have small : a ≤ x-1 := by omega
        have le := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide : R>0) small)
        exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans le (Nat.le_add_left _ _))
      · subst a
        simp only [ite_true]
        exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
      · have dv : R^(x+1) ∣ w*R^a :=
          Nat.dvd_trans (Nat.pow_dvd_pow R h) (Nat.dvd_mul_left _ _)
        rw [Nat.mod_eq_zero_of_dvd dv]
        exact Nat.zero_le _
    have inc : (if x ∈ a::ys then w else 0) =
        (if x=a then w else 0) + (if x ∈ ys then w else 0) := by
      by_cases eq : x=a
      · subst x
        simp [notIn]
      · simp [eq]
    rw [encode, inc, List.length_cons, Nat.mul_succ, Nat.add_comm (w*ys.length)]
    exact add_bound _ _ _ _ _ _ _ single (ih ht)

theorem safe_digit (T : W) (x : Nat) (hx : 0 < x)
    (bound : packed T % R^(x+1) ≤ credit x T*R^x + mass T*R^(x-1))
    (small : mass T < R) :
    digit (packed T) x ≤ credit x T := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  change packed T / R^x % R ≤ _
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_succ]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<R))).mpr
  rw [Nat.succ_mul]
  apply Nat.lt_of_le_of_lt bound
  apply Nat.add_lt_add_left
  have lt := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (n:=x-1) (by decide : 0<R))
  rwa [Nat.mul_comm R, ← Nat.pow_succ, show (x-1).succ=x by omega] at lt


theorem digit_bound {p q : Nat} {T : W} (ok : valid p q T = true)
    (small : mass T < R) {x : Nat} (hx : 0 < x) :
    digit (packed T) x ≤ credit x T := by
  apply safe_digit T x hx _ small
  clear small
  induction T with
  | cl w v =>
    simp only [valid, Bool.and_eq_true] at ok
    exact encode_bound v w x (Row.pass_ok ok.1.2).1
  | cat a b hl hr =>
    simp only [valid, Bool.and_eq_true] at ok
    exact add_bound _ _ _ _ _ _ _ (hl ok.1) (hr ok.2)

structure Group where
  V : List Nat
  T : W

def checkCover (p q : Nat) (g : Group) : Bool :=
  valid p q g.T && mass g.T < R && g.V.all (fun x => D ≤ digit (packed g.T) x)

def cap (gs : List Group) := (gs.map fun g => cost g.T / D).sum
def verts (gs : List Group) := (gs.map Group.V).flatten

def good (w q : Nat) (gs : List Group) : Bool :=
  Row.pass w (verts gs) && gs.all (checkCover w q)

def fits (b tail : Nat) (gs : List Group) : Bool :=
  (verts gs).all fun x => x ≤ b || tail.testBit x

private theorem upper {A : Nat → Bool} (ha : Free A) {m q p : Nat} (hm : 0<m) (hq : q ∣ m)
    (T : W) (ok : valid p q T = true) (I : List Nat) (hd : I.Nodup)
    (sel : ∀ x ∈ I, A (m*x) = true) : (I.map (fun x => credit x T)).sum ≤ cost T := by
  induction T with
  | cl w v =>
    simp only [valid, Bool.and_eq_true] at ok
    have bound := Row.clique_ok ha hm hq (Row.pass_ok ok.1.2).1 ok.2
    have one : (I.filter (fun x => decide (x ∈ v))).length ≤ 1 := by
      have hmemb : I.filter (fun x => decide (x ∈ v)) ⊆ v.filter (fun x => A (m*x)) := by
        intro x hx
        obtain ⟨hi,hv⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨of_decide_eq_true hv, sel x hi⟩
      rw [List.countP_eq_length_filter] at bound
      exact Nat.le_trans (List.Sublist.nodup (List.filter_sublist) hd |>.length_le_of_subset hmemb) bound
    have equation (J : List Nat) : (J.map (fun x => credit x (.cl w v))).sum =
          (J.filter (fun x => decide (x ∈ v))).length * w := by
      induction J with
      | nil => simp
      | cons x xs ih =>
        by_cases h : x ∈ v
        · simp [h, Nat.add_mul, Nat.add_comm, ih, credit] at *
        · simp [h, ih, credit] at *
    rw [equation, cost]
    exact Nat.le_trans (Nat.mul_le_mul_right w one) (by simp)
  | cat a b hl hr =>
    simp only [valid, Bool.and_eq_true] at ok
    have equation (J : List Nat) : (J.map (fun x => credit x (.cat a b))).sum =
        (J.map (fun x => credit x a)).sum + (J.map (fun x => credit x b)).sum := by
      induction J with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, credit, ih, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons]
        omega
    rw [equation,cost]
    exact Nat.add_le_add (hl ok.1) (hr ok.2)

private theorem group_cap {A : Nat → Bool} (ha : Free A) {m q p : Nat}
    (hm : 0<m) (hq : q ∣ m) (g : Group) (ok : checkCover p q g = true)
    (hd : g.V.Nodup) (pos : ∀ x ∈ g.V, 0<x) :
    g.V.countP (fun x => A (m*x)) ≤ cost g.T / D := by
  simp only [checkCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  rw [List.countP_eq_length_filter]
  apply (Nat.le_div_iff_mul_le (by decide : D>0)).mpr
  have low (I : List Nat) (sub : I ⊆ g.V) :
      I.length*D ≤ (I.map (fun x => credit x g.T)).sum := by
    induction I with
    | nil => simp
    | cons x xs ih =>
      have h : x ∈ g.V := sub (by simp)
      have hx := Nat.le_trans (ok.2 x h) (digit_bound ok.1.1 ok.1.2 (pos x h))
      specialize ih (fun _ hy => sub (List.mem_cons_of_mem _ hy))
      rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
      omega
  exact Nat.le_trans (low _ (fun _ h => (List.mem_filter.mp h).1))
    (upper ha hm hq g.T ok.1.1 _ (List.Sublist.nodup List.filter_sublist hd)
      (fun _ hx => (List.mem_filter.mp hx).2))

theorem good_ok {p q : Nat} {gs : List Group} (hg : good p q gs = true) :
    (verts gs).Nodup ∧ (∀ s ∈ verts gs, 0 < s ∧ s ∣ p) ∧
    ∀ A : Nat → Bool, Free A → ∀ m, 0 < m → q ∣ m →
      (verts gs).countP (fun s => A (m*s)) ≤ cap gs := by
  obtain ⟨chk,all⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hd,hs⟩ := Row.pass_ok chk
  refine ⟨hd,hs,?_⟩
  clear chk hg
  intro A ha m hm hq
  induction gs with
  | nil => simp [verts,cap]
  | cons g gs ih =>
    have eq : verts (g::gs) = g.V ++ verts gs := by simp [verts]
    rw [eq, List.nodup_append] at hd
    rw [eq] at hs
    simp only [List.all_cons, Bool.and_eq_true] at all
    have hc := group_cap ha hm hq g all.1 hd.1 (fun x hx => (hs x (List.mem_append_left _ hx)).1)
    have hr := ih all.2 hd.2.1 (fun x hx => hs x (List.mem_append_right _ hx))
    rw [eq,List.countP_append]
    exact Nat.add_le_add hc hr

theorem fits_ok {b : Nat} {bs : List Nat} {gs : List Group}
    (hf : fits b (Row.mask bs) gs = true) :
    ∀ x ∈ verts gs, x ≤ b ∨ x ∈ bs := by
  simpa [fits,List.all_eq_true,Row.mem_mask] using hf
end Strong327.Fraction
