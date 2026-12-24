import LinearArboricity.FullBindExact
import LinearArboricity.TurnRoom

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

variable {f : Dart I V U J k → Bool} {M : Finset (Sym2 V)}
variable {T : I → Finset (Sym2 V)} {G : SimpleGraph V}

theorem room (h : Exact l (fun i => portion G (T i)) R o k M f)
    (s : Suitable l (fun i => portion G (T i)) R o k)
    (p : I × Bool) (x : V) :
    (portion G (Turn.child T M f p)).degree x +
      (Turn.rows (l.branch (fun z => f (.inl z))) p x).card +
      ((holes l (fun i => portion G (T i)) k p.1 x).filter (fun t => f (vacancy k p.1 x t) = p.2)).card ≤ k := by
  obtain ⟨i,b⟩ := p
  let Y := (portion G (Turn.child T M f (i,b))).neighborFinset x
  let Z := Turn.rows (l.branch (fun z => f (.inl z))) (i,b) x
  have he := split_count (J := J) k i x Y Z
    ((holes l (fun i => portion G (T i)) k i x).filter (fun t => f (vacancy k i x t) = b))
  refine le_trans he.symm.le ((card_le_card ?_).trans (h.half s i x b).le)
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · rcases mem_union.mp ha with ha|ha
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨hu,hf⟩ := h.sub s ((mem_neighborFinset _ _ _).mp hy)
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨y,(mem_neighborFinset _ _ _).mpr hu,rfl⟩)),hf⟩
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have hh : z ∈ Turn.rows l i x ∧ f (.inl z) = b := by
        simp only [Z,Turn.rows,Labels.branch,mem_filter,Prod.mk.injEq] at hz ⊢
        tauto
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨z,hh.1,rfl⟩)),hh.2⟩
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_filter.mp ht).1),
      (mem_filter.mp ht).2⟩


end LinearArboricity.Sockets.Bind
