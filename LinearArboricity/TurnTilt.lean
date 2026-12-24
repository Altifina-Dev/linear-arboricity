import LinearArboricity.TurnRow

/-! Side differences of the two children from the signed sum
at a padded hub. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l H R o k)
variable (i : I) (j : J) (w : U → Bool)

noncomputable def sign (z : U) : ℤ := value (l.side (l.col z) (l.vtx z))

noncomputable def tilt (j : J) (i : I) : ℤ := ∑ z ∈ cols l i j, sign l z

omit [Fintype I] [Fintype V] [Fintype J] in
theorem tilt_child (a : Bool) :
    tilt (l.branch w) j (i,a) = ∑ z ∈ cols l i j, if w z = a then sign l z else 0 := by
  have he : cols (l.branch w) (i,a) j = (cols l i j).filter (fun z => w z = a) := by
    ext z
    simp [cols,Labels.branch]
    tauto
  rw [tilt,he,sum_filter]
  rfl

omit [Fintype I] [Fintype V] [Fintype J] in
theorem tilt_sum :
    tilt (l.branch w) j (i,true) + tilt (l.branch w) j (i,false) = tilt l j i := by
  rw [tilt_child,tilt_child,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by cases w z <;> simp

omit [Fintype I] [Fintype V] [Fintype J] in
theorem tilt_diff :
    tilt (l.branch w) j (i,true) - tilt (l.branch w) j (i,false) =
      ∑ z ∈ cols l i j, sign l z * value (w z) := by
  rw [tilt_child,tilt_child,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by cases w z <;> simp [value]

theorem hub_error (f : Dart I V U J k → Bool) :
    let w := fun z => f (.inl z)
    |tilt (l.branch w) j (i,true) - tilt (l.branch w) j (i,false)| ≤
      |∑ a ∈ wires l H k, contribution (ends l R k) (coeff l o k) (port i j) a (f a)| + 1 := by
  dsimp only
  rw [tilt_diff,sum_at,hub_empty,sum_empty,zero_add,at_port]
  have hh : (extra k i j : Dart I V U J k) ∉ (cols l i j).image Sum.inl := by
    simp [extra]
  split
  · rw [sum_union (disjoint_singleton_right.mpr hh),sum_image Sum.inl_injective.injOn,
      sum_singleton]
    change |∑ z ∈ cols l i j, sign l z * value (f (.inl z))| ≤
      |(∑ z ∈ cols l i j, sign l z * value (f (.inl z))) + 1*value (f (extra k i j))| + 1
    cases he : f (extra k i j) <;> simp only [value,Bool.false_eq_true,↓reduceIte,
      abs_eq_max_neg] <;> omega
  · rw [union_empty,sum_image Sum.inl_injective.injOn]
    exact le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 1)

end LinearArboricity.Channel.Turn
