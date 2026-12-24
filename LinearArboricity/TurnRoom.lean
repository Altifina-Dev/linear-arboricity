import LinearArboricity.TurnVote

/-! Child degrees after suppression of the transferred edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {f : Dart I V U J k → Bool} {M : Finset (Sym2 V)}
variable {T : I → Finset (Sym2 V)} {G : SimpleGraph V}

theorem Exact.room (h : Exact l (fun i => portion G (T i)) R o k M f)
    (s : Suitable l (fun i => portion G (T i)) R o k)
    (p : I × Bool) (x : V) :
    (portion G (child T M f p)).degree x +
      (rows (l.branch (fun z => f (.inl z))) p x).card ≤ k := by
  obtain ⟨i,b⟩ := p
  let Y := (portion G (child T M f (i,b))).neighborFinset x
  let Z := rows (l.branch (fun z => f (.inl z))) (i,b) x
  have he := split_count (J := J) k i x Y Z ∅
  rw [card_empty,add_zero] at he
  refine le_trans he.symm.le ((card_le_card ?_).trans (h.half s i x b).le)
  rw [image_empty,union_empty]
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hf⟩ := h.sub s ((mem_neighborFinset _ _ _).mp hy)
    exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨y,(mem_neighborFinset _ _ _).mpr hu,rfl⟩)),hf⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    have hh : z ∈ rows l i x ∧ f (.inl z) = b := by
      simp only [Z,rows,Labels.branch,mem_filter,Prod.mk.injEq] at hz ⊢
      tauto
    exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨z,hh.1,rfl⟩)),hh.2⟩

end LinearArboricity.Channel.Turn
