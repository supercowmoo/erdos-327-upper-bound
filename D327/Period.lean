module

public import Std

@[expose] public section

/-! The rough multiplier count. Taking complete periods suffices.
    The only primality test used here is trial division. -/
namespace Period

def C (m T : Nat) : Nat :=
  (List.range T).countP fun i => decide (Nat.Coprime (i+1) m)

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ x, ¬ p ∣ x → Nat.Coprime x p

def Good : List Nat → Prop
  | [] => True
  | p::ps => Prime p ∧ Nat.Coprime p ps.prod ∧ Good ps

def phi (ps : List Nat) := (ps.map (·-1)).prod

theorem C_step (m T : Nat) :
    C m (T+1) = C m T + if Nat.Coprime (T+1) m then 1 else 0 := by
  simp [C, List.range_succ, List.countP_append]

theorem C_mono {x y : Nat} (m : Nat) (h : x ≤ y) : C m x ≤ C m y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [C_step]
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem C_one (T : Nat) : C 1 T = T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [C_step, ih]

/-- A prime sieve step. Of the old survivors ending at T, the ones deleted
    are precisely p times the survivors ending at floor(T/p). -/
theorem sieve {p m : Nat} (hp : Prime p) (hpm : Nat.Coprime p m) (T : Nat) :
    C (p*m) T + C m (T/p) = C m T := by
  induction T with
  | zero => simp [C]
  | succ T ih =>
    rw [C_step (p*m) T, C_step m T]
    by_cases h : p ∣ T+1
    · have notcop := Nat.not_coprime_of_dvd_of_dvd hp.1 h (Nat.dvd_mul_right p m)
      have eq : Nat.Coprime (T+1) m ↔ Nat.Coprime (T/p+1) m := by
        have fac : (T/p+1)*p = T+1 := by
          rw [← Nat.succ_div_of_dvd h]
          exact Nat.div_mul_cancel h
        conv => lhs; rw [← fac]
        exact ⟨fun hh => hh.coprime_mul_right, fun hh => hh.mul_left hpm⟩
      rw [ite_eq_right notcop, Nat.succ_div_of_dvd h, C_step]
      simp only [eq]
      omega
    · have eq : Nat.Coprime (T+1) (p*m) ↔ Nat.Coprime (T+1) m := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨And.right, fun hm => ⟨hp.2 (T+1) h, hm⟩⟩
      rw [Nat.succ_div_of_not_dvd h]
      simp only [eq]
      omega

theorem «exact» {ps : List Nat} (ok : Good ps) (k : Nat) :
    C ps.prod (k * ps.prod) = k * phi ps := by
  induction ps generalizing k with
  | nil => simp [phi, C_one]
  | cons p ps ih =>
    obtain ⟨hp,hpm,hok⟩ := (show Prime p ∧ Nat.Coprime p ps.prod ∧ Good ps from ok)
    have hpos : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
    have h := sieve hp hpm (k*(p*ps.prod))
    have div : k*(p*ps.prod)/p = k*ps.prod := by
      rw [Nat.mul_comm p ps.prod, ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
    rw [div, ih hok k, ← Nat.mul_assoc, ih hok (k*p)] at h
    have phi_cons : phi (p::ps) = (p-1)*phi ps := by simp [phi]
    rw [List.prod_cons, phi_cons, ← Nat.mul_assoc k p]
    apply Nat.add_right_cancel (m:= k*phi ps)
    rw [h]
    rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.succ_mul, (show (p-1).succ = p by omega)]

theorem lower {ps : List Nat} (ok : Good ps) (T : Nat) :
    (T / ps.prod) * phi ps ≤ C ps.prod T := by
  rw [← Period.exact ok]
  exact C_mono _ (Nat.div_mul_le_self ..)

/-- Trial division of p by all integers from 2 to floor(√p). -/
def primeB (p : Nat) : Bool :=
  decide (1 < p) && (List.range (p.sqrt - 1)).all fun i => p % (i+2) != 0

theorem primeB_sound {p : Nat} (h : primeB p = true) : Prime p := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne] at h
  have hp : 0 < p := by omega
  have large : ∀ d : Nat, d ∣ p → 1 < d → p.sqrt < d := by
    intro d hd hd1
    apply Nat.lt_of_not_le
    intro hle
    have hneq := h.2 (d-2) (by omega)
    rw [Nat.sub_add_cancel (show 2 ≤ d by omega)] at hneq
    exact hneq (Nat.mod_eq_zero_of_dvd hd)
  refine ⟨h.1, ?_⟩
  intro x hx
  let d := Nat.gcd x p
  change d = 1
  have dpos : 0 < d := Nat.gcd_pos_of_pos_right x hp
  have hdp : d ∣ p := Nat.gcd_dvd_right x p
  have hdx : d ∣ x := Nat.gcd_dvd_left x p
  by_cases he : d = 1
  · exact he
  have hlarge := large d hdp (by omega)
  obtain ⟨v,hv⟩ := hdp
  have hvp : v ∣ p := hv.symm ▸ Nat.dvd_mul_left v d
  have vpos : 1 < v := by
    by_cases hz : v = 0
    · rw [hz,Nat.mul_zero] at hv
      omega
    by_cases ho : v = 1
    · rw [ho,Nat.mul_one] at hv
      exact False.elim (hx (hv.symm ▸ hdx))
    omega
  have hl := Nat.mul_le_mul hlarge (large v hvp vpos)
  have lt := Nat.lt_succ_sqrt p
  omega

def mask : Nat := 1360396709629698212581594767974700056400491703929229463506337903156318350359851358603629722219335255553890917179062524696240929870330986382455983385020642768587347051845355496420307685719391598740463239251581515774735157478399074962378414221254602604809196179277244169127525629985231081713895503177900

def primeTest (p : Nat) : Bool :=
  decide (p ≤ 997) && mask.testBit p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem validated :
    (List.range 998).all (fun p => !mask.testBit p || primeB p) = true := by
  decide +kernel

theorem primeTest_sound {p : Nat} (h : primeTest p = true) : Prime p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have v := List.all_eq_true.mp validated p (List.mem_range.mpr (by omega))
  apply primeB_sound
  simpa [h.2] using v

def goodB : List Nat → Bool
  | [] => true
  | p::ps => primeTest p && (Nat.gcd p ps.prod == 1) && goodB ps

theorem goodB_sound {ps : List Nat} (h : goodB ps = true) : Good ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    simp only [goodB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨primeTest_sound h.1.1, h.1.2, ih h.2⟩

end Period
