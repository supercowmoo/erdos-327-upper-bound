module

public import D327.Bridge
public import D327.Target

@[expose] public section

namespace Strong327
theorem nextLevel {r l x : Nat} (a : Claims P r (x%256) (x/256))
    (b : Required (r+1) l (shift x)) : Required r (l+1) x := by
  rw [Required]
  exact ⟨a,b⟩
theorem stopLevel {r x : Nat} : Required r 0 x := by rw [Required]; trivial
end Strong327
