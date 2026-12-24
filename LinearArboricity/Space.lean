import LinearArboricity.ProjectBall
import LinearArboricity.ProjectCount

/-! The numerical bounds in §9.2.3 suffice for the simultaneous
fractional split. All ordinary tests use the same fixed orientations. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

structure Space (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ) :
    Prop where
  projection : Projection H E F ι
  large : ∀ i, log D ^ 1100 ≤ n i
  real : ∀ i, (F.degree i : ℝ) ≤ n i
  upper : ∀ i, n i ≤ D
  few : ∀ i, ((obstructed F ι X i).card : ℝ) ≤ n i / 64
  outward : ∀ x i, ((rows G H D a E (x,ι i)).card : ℝ) ≤ n i * exp (-(base D)^2/2)

noncomputable def pack (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ) :
    Group V C (V × V) :=
  ⟨E,n,atCopy F ι,obstructed F ι X,rows G H D a E,F,edge ι,barred ι X⟩

theorem Space.copies (h : Space G H D a E F ι X n) (r : Ranks G H D a)
    (d : Transfer.Large K D) (hw : LargeWalk D) :
    Copies D n (atCopy F ι) (obstructed F ι X) (rows G H D a E) F (edge ι) (barred ι X) := by
  have hd (i) : F.degree i ≤ D := Nat.cast_le.mp ((h.real i).trans (h.upper i))
  refine ⟨⟨h.large,fun i => ?_,h.projection.count hd,obstructed_sub F ι X,r.rows d⟩,
    h.projection.names,h.projection.sparse r hw h.outward,h.upper,h.few,?_⟩
  · rw [h.projection.card]
    exact h.real i
  · intro i j hj he
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,
      (mem_filter.mp hj).2⟩,rfl⟩

theorem Space.ready (h : Space G H D a E F ι X n) (r : Ranks G H D a)
    (d : Transfer.Large K D) (hw : LargeWalk D) (p : Pool.Large D)
    {g l : ℕ} (hg : g ≤ girth D) {m k α : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4) (hp : Allowed H E D g l m k)
    {M : SimpleGraph V} (he : ∀ e ∈ E, e ∉ M.edgeSet) :
    Ready H G M X D (excess D) g α (beta D l) (sigma D l m k)
      (fun i => sigma D (l+1) m (share α i * k)) (pack G H D a E F ι X n) := by
  refine ⟨make_parent p d hg hm hk hl hu hp,h.copies r d hw,h.projection.realizes,?_⟩
  intro e hmem
  obtain ⟨i,j,hij,rfl⟩ := h.projection.covers e hmem
  exact ⟨r.sub (h.projection.graph i j hij),he _ hmem⟩

end LinearArboricity.Splitting
