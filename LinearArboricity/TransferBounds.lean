import LinearArboricity.FirstSplit
import LinearArboricity.WaitingLocal

/-! A transfer removes at most one occupied position at a copy
and creates at most four new blocked neighbors. -/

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

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable (h : Division G H L N X U T E o a d k u l m c μ w P B Z)

include h in
omit [Fintype C] [Fintype J] in
theorem Division.round : Round G N P (fun _ : Empty => fun _ => 0) ∅ d B :=
  ⟨h.separated,fun i => i.elim,by simp⟩

include h in
omit [Fintype C] [Fintype J] in
theorem Division.loss (x : V) (i : Bool) :
    (occupied E o x i).card ≤ (occupied E o x i \ B.image Subtype.val).card + 1 := by
  let W := occupied E o x i
  have he : W ∩ B.image Subtype.val ⊆
      (B.filter (fun e => x ∈ e.val)).image Subtype.val := by
    intro e hh
    obtain ⟨hw,hm⟩ := mem_inter.mp hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    have hc : x ∈ z.val := by
      have hh := (mem_occupied.mp hw).2
      have hv : x ∈ s(extremity o i z.val,extremity o (!i) z.val) :=
        Sym2.mem_iff.mpr (Or.inl hh.symm)
      rwa [extremity_edge] at hv
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hc⟩,rfl⟩
  have hl := (card_le_card he).trans (card_image_le.trans (h.round.incident x))
  have heq := card_sdiff_add_card_inter W (B.image Subtype.val)
  change W.card ≤ (W \ B.image Subtype.val).card + 1
  omega

omit [Fintype V] in
theorem obstacles_lift (hy : Y ⊆ E) (i : Copy U)
    (X W : Finset V) :
    obstructed (lifted U o H Y) original (X ∪ W) i ⊆
      (obstructed (lifted U o H E) original X i ∩ Y) ∪
      obstructed (lifted U o H Y) original W i := by
  intro e hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hx⟩ := mem_filter.mp hj
  have hh := (mem_neighborFinset _ _ _).mp ha
  rcases mem_union.mp hx with hx | hx
  · have hb : (lifted U o H E).Adj i j := ⟨hh.1,hy hh.2.1,hh.2.2⟩
    exact mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr
      ⟨j,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hb,hx⟩,rfl⟩,hh.2.1⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨ha,hx⟩,rfl⟩)

include h in
omit [Fintype C] [Fintype J] in
theorem Division.obstacle_step (he : E ⊆ kernelSet H U)
    (hs : H ≤ G) (hn : N ≤ G) (j : Bool) (i : Copy U) :
    ((obstructed (lifted U o H (Z j ∩ E)) original (X ∪ Transfer.blocked N B) i).card : ℝ) ≤
      share ((u : ℝ)/k) j * (obstructed (lifted U o H E) original X i).card +
        kernelDegree U o H E i / Real.log d ^ 2 + 4 := by
  have ha := obstacles_lift (o := o) (H := H) (show Z j ∩ E ⊆ E from inter_subset_right)
    i X (Transfer.blocked N B)
  have he' := (lift_projection o (show Z j ∩ E ⊆ kernelSet H U from
    inter_subset_right.trans he)).obstacles hs (Transfer.blocked N B) i
  have hh := he'.trans (h.round.neighbors h.eligible hn le_rfl _)
  have ht := (card_le_card ha).trans (card_union_le _ _)
  apply le_trans (Nat.cast_le.mpr ht)
  rw [Nat.cast_add]
  exact add_le_add ((h.bounds j).blocked i) (by exact_mod_cast hh)

theorem kernel_card (he : E ⊆ kernelSet H U) (ho : DirectedSet E o) (p : Copy U) :
    ((occupied E o (original p) p.2).card : ℝ) = kernelDegree U o H E p := by
  rw [← at_occupied he ho p,(lift_projection o he).card]
  rfl

include h in
omit [Fintype C] [Fintype J] in
theorem Division.kernel_step (he : E ⊆ kernelSet H U)
    (ho : DirectedSet E o) (j : Bool) (i : Copy U) :
    |kernelDegree U o H (Z j ∩ E) i - share ((u : ℝ)/k) j * kernelDegree U o H E i| ≤ 2 := by
  have hh := (h.counts j).inner (original i) i.2
  have hz : Z j ∩ E ⊆ E := inter_subset_right
  rw [← kernel_card (hz.trans he) (ho.sub hz) i,← kernel_card he ho i]
  apply le_trans hh.le
  let W := occupied E o (original i) i.2
  have hu : (W.card : ℝ) ≤ (W \ B.image Subtype.val).card + 1 := by
    exact_mod_cast h.loss (original i) i.2
  change 1 + ((W.card : ℝ) - (W \ B.image Subtype.val).card) ≤ 2
  linarith only [hu]

end LinearArboricity.Splitting
