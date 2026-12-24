import LinearArboricity.TurnHalf

/-! Edges with a transferred midpoint are absent in both children.
All other edges are assigned once. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {f : Dart I V U J k → Bool} {M : Finset (Sym2 V)}
variable {T : I → Finset (Sym2 V)}
variable (T M f)

noncomputable def vote (i : I) (e : Sym2 V) := f (actual k i e.out.1 e.out.2)
noncomputable def child (T : I → Finset (Sym2 V)) (M : Finset (Sym2 V))
    (f : Dart I V U J k → Bool) (p : I × Bool) :=
  Balance.piece (T p.1 \ M) (vote f p.1) p.2

omit [Fintype V] [Fintype J] [Fintype I] [Fintype U] in
theorem child_divide (i : I) :
    Balance.Divide (T i \ M) (fun b => child T M f (i,b)) :=
  Balance.piece_divide (T i \ M) (vote f i)

variable {T M f} {G : SimpleGraph V} {i : I} {x y : V} {b : Bool}

theorem Exact.vote (h : Exact l H R o k M f) (s : Suitable l H R o k)
    (ha : (H i).Adj x y) (hm : s(x,y) ∉ M) :
    Turn.vote f i s(x,y) = f (actual k i x y) := by
  unfold Turn.vote
  have hh : s(s(x,y).out.1,s(x,y).out.2) = s(x,y) := s(x,y).out_eq
  rcases Sym2.eq_iff.mp hh with he|he
  · rw [he.1,he.2]
  · rw [he.1,he.2,h.same s i x y ha hm]

theorem Exact.sub (h : Exact l (fun i => portion G (T i)) R o k M f)
    (s : Suitable l (fun i => portion G (T i)) R o k)
    (ha : (portion G (child T M f (i,b))).Adj x y) :
    (portion G (T i)).Adj x y ∧ f (actual k i x y) = b := by
  obtain ⟨he,hc⟩ := mem_filter.mp ha.2
  obtain ⟨he,hm⟩ := mem_sdiff.mp he
  have ht : (portion G (T i)).Adj x y := ⟨ha.1,he⟩
  exact ⟨ht,(h.vote s (i := i) ht hm).symm.trans hc⟩

theorem Exact.deals (h : Exact l (fun i => portion G (T i)) R o k M f)
    (s : Suitable l (fun i => portion G (T i)) R o k)
    (i : I) (b : Bool) (x : V) :
    ((portion G (child T M f (i,b))).neighborFinset x ∩ R i x).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (h.pair s i x b)
  intro y hy
  obtain ⟨hy,hr⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨hr,(h.sub s ((mem_neighborFinset _ _ _).mp hy)).2⟩

end LinearArboricity.Channel.Turn
