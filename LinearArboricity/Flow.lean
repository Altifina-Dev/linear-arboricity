import LinearArboricity.BinPieces
import LinearArboricity.Occupied

/-! The fractional equation at every ordinary copy includes a stub
for each newly removed kernel edge. Copies outside the kernel give
the equation with both sides zero. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P}

noncomputable def fill (E : Finset (Sym2 V)) (α : ℝ) (f : Sym2 V → ℝ) (e : Sym2 V) :=
  if e ∈ E then f e else α

structure Flow (E M : Finset (Sym2 V)) (o : V → V → Bool) (α : ℝ)
    (f : Sym2 V → ℝ) : Prop where
  range : ∀ e, 0 ≤ f e ∧ f e ≤ 1
  other : ∀ e ∉ E, f e = α
  totals : ∀ x i, ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
    (∑ e ∈ occupied E o x i \ M, f e) +
      (((occupied E o x i).card : ℝ)-(occupied E o x i \ M).card)*t =
        α*(occupied E o x i).card

theorem flow_of_values (hs : E ⊆ kernelSet H U) (ho : DirectedSet E o)
    (ha : 0 ≤ α ∧ α ≤ 1) {t : Copy U → ℝ}
    (hv : Values (lifted U o H E) original B
      (fun p => (lifted U o H E).degree p) α f t) :
    Flow E (B.image Subtype.val) o α (fill E α f) := by
  refine ⟨fun e => ?_,fun e he => if_neg he,fun x i => ?_⟩
  · unfold fill
    split
    · exact hv.range e
    · exact ha
  · by_cases hx : x ∈ U
    · let p : Copy U := (⟨x,hx⟩,i)
      refine ⟨t p,hv.stub p,?_⟩
      have hh := hv.exact_sum p
      have he := (lift_projection o hs).card p
      have ho' : atCopy (lifted U o H E) original p = occupied E o x i :=
        at_occupied hs ho p
      unfold live at hh
      rw [← he,ho'] at hh
      rw [show (∑ e ∈ occupied E o x i \ B.image Subtype.val, fill E α f e) =
          ∑ e ∈ occupied E o x i \ B.image Subtype.val, f e from
        sum_congr rfl fun e he' => if_pos (mem_occupied.mp (mem_sdiff.mp he').1).1]
      exact hh
    · exact ⟨0,by norm_num,by simp [occupied_empty hs hx]⟩

omit [Fintype V] in
theorem takes_of_decides (h : Balance.Decides (T \ B.image Subtype.val) (fill E α f) b)
    (j : Bool) : Takes E (Balance.piece (T \ B.image Subtype.val) b j ∩ E) B f j := by
  refine ⟨inter_subset_right,?_,?_⟩
  · intro e he
    exact (mem_sdiff.mp (mem_filter.mp (mem_inter.mp he).1).1).2
  · intro e he
    obtain ⟨hh,hE⟩ := mem_inter.mp he
    obtain ⟨hm,hb⟩ := mem_filter.mp hh
    have hc := h _ hm
    rw [fill,if_pos hE] at hc
    cases j
    · exact fun hz => by have := hc.2 hz; simp [this] at hb
    · exact fun hz => by have := hc.1 hz; simp [this] at hb

end LinearArboricity.Splitting
