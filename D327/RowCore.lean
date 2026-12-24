module

public import Std

@[expose] public section

namespace Strong327

def Free (A : Nat → Bool) := ∀ a b, A a = true → A b = true → a ≠ b → ¬ (a+b ∣ 2*a*b)

namespace Row

def edges (q : Nat) : List Nat → Bool
  | [] => true
  | a::xs => xs.all (fun b => (2*q*a*b)%(a+b)==0) && edges q xs

def mask : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| mask xs

def pass (w : Nat) : List Nat → Bool
  | [] => true
  | x::xs => (x != 0 && w%x == 0 && ((1 <<< x) &&& mask xs)==0) && pass w xs

inductive Cert
  | cl (xs : List Nat)
  | cat (x y : Cert)

def bits : Cert → Nat
  | .cl xs => mask xs
  | .cat l r => bits l ||| bits r

def good (w q : Nat) : Cert → Bool
  | .cl xs => pass w xs && edges q xs
  | .cat l r => good w q l && good w q r && (bits l &&& bits r == 0)

def cap : Cert → Nat
  | .cl _ => 1
  | .cat l r => cap l + cap r

def size : Cert → Nat
  | .cl xs => xs.length
  | .cat l r => size l + size r

def fits (b tail : Nat) : Cert → Bool
  | .cl xs => xs.all fun x => x ≤ b || tail.testBit x
  | .cat l r => fits b tail l && fits b tail r

theorem mem_mask (xs : List Nat) (i : Nat) : (mask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    simp [eq_comm]

theorem diff_bit {a b x : Nat} (h : a &&& b = 0) (ha : a.testBit x = true)
    (hb : b.testBit x = true) : False := by
  have hx := congrArg (fun u : Nat => u.testBit x) h
  simp [Nat.testBit_and,ha,hb] at hx

theorem pass_ok {w : Nat} {V : List Nat} (h : pass w V = true) :
    V.Nodup ∧ ∀ s ∈ V, 0 < s ∧ s ∣ w := by
  induction V with
  | nil => simp
  | cons x xs ih =>
    simp only [pass, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨hx,hxw⟩,hbit⟩,hs⟩ := h
    obtain ⟨hd,hs⟩ := ih hs
    have hnot : x ∉ xs := by
      intro hm
      exact diff_bit hbit (by simp [Nat.one_shiftLeft]) ((mem_mask xs x).mpr hm)
    refine ⟨List.nodup_cons.mpr ⟨hnot,hd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact ⟨Nat.pos_of_ne_zero hx, Nat.dvd_of_mod_eq_zero hxw⟩
    · exact hs y h'

theorem transfer {a b q m : Nat} (h : a+b ∣ 2*q*a*b) (hq : q ∣ m) :
    m*a + m*b ∣ 2*(m*a)*(m*b) := by
  have first : a+b ∣ 2*m*a*b := by
    obtain ⟨t, ht⟩ := hq
    rw [ht]
    apply Nat.dvd_trans h
    exact ⟨t, by ac_rfl⟩
  rw [← Nat.left_distrib]
  apply Nat.dvd_trans (Nat.mul_dvd_mul_left m first)
  exact ⟨1, by rw [Nat.mul_one]; ac_rfl⟩

theorem clique_ok {A : Nat → Bool} {m q : Nat} {V : List Nat}
    (ha : Free A) (hm : 0 < m) (hq : q ∣ m) (hd : V.Nodup) (hc : edges q V = true) :
    V.countP (fun s => A (m*s)) ≤ 1 := by
  induction V with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    simp only [edges, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    by_cases hx : A (m*x) = true
    · have hz : xs.countP (fun s => A (m*s)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy hay
        have hne : m*x ≠ m*y := fun e => hn (Nat.eq_of_mul_eq_mul_left hm e ▸ hy)
        exact ha (m*x) (m*y) hx hay hne (transfer (Nat.dvd_of_mod_eq_zero (hc.1 y hy)) hq)
      simp [hx,hz]
    · simpa [hx] using ih hd hc.2

def vals : Cert → List Nat
  | .cl xs => xs
  | .cat l r => vals l ++ vals r

theorem mem_bits (r : Cert) (i : Nat) : (bits r).testBit i = true ↔ i ∈ vals r := by
  induction r with
  | cl xs => exact mem_mask xs i
  | cat l r ih1 ih2 => simp [bits,vals,Nat.testBit_or,ih1,ih2]

theorem size_eq (r : Cert) : size r = (vals r).length := by
  induction r with
  | cl xs => rfl
  | cat l r ih1 ih2 => simp [size,vals,ih1,ih2]

theorem good_ok {w q : Nat} {r : Cert} (hg : good w q r = true) :
    (vals r).Nodup ∧ (∀ s ∈ vals r, 0 < s ∧ s ∣ w) ∧
    ∀ A : Nat → Bool, Free A → ∀ m, 0 < m → q ∣ m →
      (vals r).countP (fun s => A (m*s)) ≤ cap r := by
  induction r with
  | cl xs =>
    obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hd,hs⟩ := pass_ok hp
    exact ⟨hd,hs,fun A ha _ hm hq => clique_ok ha hm hq hd he⟩
  | cat l r ih1 ih2 =>
    simp only [good, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨hl,hr⟩,hd⟩ := hg
    obtain ⟨dl,sl,cl⟩ := ih1 hl
    obtain ⟨dr,sr,cr⟩ := ih2 hr
    simp only [vals,List.nodup_append,List.mem_append,List.countP_append,cap]
    refine ⟨⟨dl,dr,?_⟩,?_,fun A ha m hm hq => Nat.add_le_add (cl A ha m hm hq) (cr A ha m hm hq)⟩
    · intro a ha b hb h
      subst b
      exact diff_bit hd ((mem_bits l a).mpr ha) ((mem_bits r a).mpr hb)
    · intro s hs
      exact hs.elim (sl s) (sr s)

theorem fits_ok {b : Nat} {bs : List Nat} {r : Cert} (hf : fits b (mask bs) r = true) :
    ∀ x ∈ vals r, x ≤ b ∨ x ∈ bs := by
  induction r with
  | cl xs =>
    simpa [fits,List.all_eq_true,vals,mem_mask] using hf
  | cat l r ih1 ih2 =>
    simp only [fits,Bool.and_eq_true] at hf
    intro x hx
    exact (List.mem_append.mp hx).elim (ih1 hf.1 x) (ih2 hf.2 x)

def order : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::rest => (x ≤ y) && order (y::rest)

end Row
end Strong327
