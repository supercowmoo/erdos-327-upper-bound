module

public import D327.Sheet

@[expose] public section

namespace Strong327
theorem merge {p start a b x y r : Nat} (left : Band p start a x)
    (right : Band p r b y) {len w : Nat} (e : start+a=r) (f : a+b=len) (g : x+y=w) :
    Band p start len w := by
  subst r len w
  exact Band.join left right
end Strong327
