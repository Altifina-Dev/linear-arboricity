import LinearArboricity.FullBindEven

/-! Read back the old equations and the extra equation at each
socket pair. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets.Bind
open Signs Fragments Separation Splitting
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {g : Wiring I V k} {S : Finset (Dart I V U J k)}
    {i : I} {x y : V} {j : J} {X : Finset V} {e : Sym2 V}

variable {M : Bag V} {f : Dart I V U J k → Bool}

def Fixed (g : Wiring I V k) (l : Labels U J I V) (H : I → SimpleGraph V)
    (R : I → V → Finset V) (o : I → V → V → Bool) (M : Bag V)
    (f : Dart I V U J k → Bool) :=
  ∀ (v : Point I V J), flagHub v = none → (∀ i e, v = center i e → e ∉ M) →
    ∑ a ∈ wires l H k, contribution (tether g l R) (coeff l o k) v a (f a) = 0

theorem Fixed.exact (h : Fixed g l H R o M f) (a : Bonds g l H) : Exact l H R o k M f := by
  rintro ⟨i,_|(⟨x,b⟩|e|j)⟩ hv hm
  · contradiction
  · have hh := h (base i x b) hv hm
    rw [same_sum _ _ (by simp [base,idle]) (by simp [base,center])] at hh
    exact hh
  · have hh := h (center i e) hv hm
    rw [sum_at,left_at,center_at] at hh
    rcases (tied g l H i e).eq_empty_or_nonempty with ht|ht
    · rw [ht,union_empty,← sum_at] at hh
      exact hh
    · change ∑ z ∈ wires l H k, contribution (Turn.ends l R k)
        (coeff l o k) (center i e) z (f z) = 0
      rw [sum_at,right_empty,empty_old (unused a i e ht i),sum_empty,sum_empty,add_zero]
  · contradiction

theorem Fixed.sum (h : Fixed g l H R o M f) (a : Bonds g l H)
    (hm : ∀ e ∈ M, ∃ i, e ∈ (H i).edgeSet) (i : I) (e : Sym2 V) :
    ∑ z ∈ tied g l H i e, value (f z) = 0 := by
  rcases (tied g l H i e).eq_empty_or_nonempty with ht|ht
  · rw [ht,sum_empty]
  have hn : e ∉ M := by
    intro he
    obtain ⟨j,hj⟩ := hm e he
    exact unused a i e ht j hj
  have hh := h (center i e) rfl (by
    intro j e' he
    simp [center] at he
    rwa [← he.2])
  rw [sum_at,left_at,right_empty,sum_empty,zero_add,center_at,
    empty_old (unused a i e ht i),empty_union] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro z hz
  obtain ⟨⟨x,t⟩,_,rfl⟩ := mem_image.mp hz
  exact (one_mul _).symm

end LinearArboricity.Sockets.Bind
