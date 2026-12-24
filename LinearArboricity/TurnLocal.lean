import LinearArboricity.Turn

/-! Local formulas for degrees and signed sums in a prescribed round. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {E Y A : Type*}

noncomputable def atEnd (g : Ends E Y) (S : Finset E) (x : Y) (b : Bool) :=
  S.filter (fun e => g e b = x)

theorem deg_at (g : Ends E Y) (S : Finset E) (x : Y) :
    Signs.degree g S x = (atEnd g S x false).card + (atEnd g S x true).card := by
  simp only [Signs.degree,inc,sum_add_distrib,atEnd,card_filter]

theorem sum_at (g : Ends E Y) (S : Finset E) (c : Ends E Bool) (x : Y) (w : E → Bool) :
    ∑ e ∈ S, contribution g c x e (w e) =
      (∑ e ∈ atEnd g S x false, value (c e false) * value (w e)) +
      ∑ e ∈ atEnd g S x true, value (c e true) * value (w e) := by
  simp only [contribution,atEnd,sum_add_distrib,sum_filter]

variable (l H R o k)
variable (i : I) (x : V) (b : Bool) (j : J) (e : Sym2 V)

theorem left_empty :
    atEnd (ends l R k) (wires l H k) (base i x b) true = ∅ := by
  ext a
  rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨j,d⟩
  all_goals simp [atEnd,ends,base,port,idle,center]

theorem right_empty :
    atEnd (ends l R k) (wires l H k) (center i e) false = ∅ := by
  ext a
  rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨j,d⟩
  all_goals simp [atEnd,ends,base,idle,center]

theorem hub_empty :
    atEnd (ends l R k) (wires l H k) (port i j) false = ∅ := by
  ext a
  rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨j,d⟩
  all_goals simp [atEnd,ends,base,idle,port]

end LinearArboricity.Channel.Turn
