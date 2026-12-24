import LinearArboricity.FullBind

/-! The new midpoint equations preserve evenness. At every ordinary
base, edge midpoint and expander port the old equations still hold. -/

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

omit [Fintype I] [Fintype J] in
theorem unused (a : Bonds g l H) (i : I) (e : Sym2 V)
    (h : (tied g l H i e).Nonempty) (j : I) : e ∉ (H j).edgeSet := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨⟨x,t⟩,hp,_⟩ := mem_image.mp hb
  obtain ⟨ht,hg⟩ := (mem_filter.mp hp).2
  exact a.clear i j x t e ht hg

theorem empty_old (h : e ∉ (H i).edgeSet) :
    atEnd (Turn.ends l R k) (wires l H k) (center i e) true = ∅ := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  rw [at_center,if_neg (show ¬(H i).Adj x y from h)]

theorem even (a : Bonds g l H) (s : Suitable l H R o k) :
    EvenAt (tether g l R) (wires l H k) := by
  apply free_even _ _ (fun a _ => same_group a)
  rintro i (⟨x,b⟩|e|j)
  · change ∃ n, Signs.degree _ _ (base i x b) = 2*n
    rw [deg_at,left_at,unchanged _ _ (by simp [base,idle]) (by simp [base,center]),← deg_at]
    exact s.even _
  · change ∃ n, Signs.degree _ _ (center i e) = 2*n
    rw [deg_at,left_at,center_at]
    rcases (tied g l H i e).eq_empty_or_nonempty with h|h
    · rw [h,union_empty,← deg_at]
      exact s.even _
    · rw [empty_old (unused a i e h i),empty_union,right_empty,card_empty,zero_add]
      exact a.pair i e
  · change ∃ n, Signs.degree _ _ (Turn.port i j) = 2*n
    rw [deg_at,left_at,unchanged _ _ (by simp [Turn.port,idle]) (by simp [Turn.port,center]),← deg_at]
    exact s.even _

theorem same_sum (g : Wiring I V k) (v : Point I V J)
    (hi : ∀ i, v ≠ idle i) (hc : ∀ i e, v ≠ center i e)
    (f : Dart I V U J k → Bool) :
    ∑ a ∈ wires l H k, contribution (tether g l R) (coeff l o k) v a (f a) =
      ∑ a ∈ wires l H k, contribution (Turn.ends l R k) (coeff l o k) v a (f a) := by
  rw [sum_at,left_at,unchanged _ _ hi hc,sum_at]

end LinearArboricity.Sockets.Bind
