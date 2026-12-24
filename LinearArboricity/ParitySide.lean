import LinearArboricity.Basic

/-! No surplus of tags need be removed from a hub. Adding at most one
extra end suffices. For the total absolute difference, the cost of
this end vanishes by parity. -/

namespace LinearArboricity.Fragments

theorem side_identity (a b : ℤ) :
    |a| + |b| = max |a+b| |a-b| := by
  simp only [abs_eq_max_neg]
  omega

theorem side_budget {a b d : ℤ} (hd : 0 ≤ d) (he : |a-b| ≤ 2*d+1) :
    |a| + |b| ≤ |a+b| + 2*d ∧ |a| ≤ |a+b|+d ∧ |b| ≤ |a+b|+d := by
  simp only [abs_eq_max_neg] at he ⊢
  omega

theorem odd_pad {a b x y d : ℤ} (hd : 0 ≤ d)
    (hx : |x|+|y| ≤ 1) (he : |(a+x)-(b+y)| ≤ 2*d) :
    |a| + |b| ≤ |a+b| + 2*d ∧ |a| ≤ |a+b|+d ∧ |b| ≤ |a+b|+d := by
  apply side_budget hd
  simp only [abs_eq_max_neg] at he hx ⊢
  omega

end LinearArboricity.Fragments
