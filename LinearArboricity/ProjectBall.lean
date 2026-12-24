import LinearArboricity.Projection
import LinearArboricity.RankCounts

/-! Any walk of the prescribed length in the graph of copies
stays inside one of the oriented balls after projection. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

theorem walk_radius (h : LargeWalk D) : time D ≤ Body.radius D := by
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    (time D : ℝ) ≤ time D * base D := le_mul_of_one_le_right (Nat.cast_nonneg _) h.base_one
    _ ≤ log D := (time_bound h).2.2
    _ ≤ log D ^ 32 := by simpa using pow_le_pow_right₀ h.log_degree.le (show 1 ≤ 32 by decide)
    _ ≤ _ := Nat.le_ceil _

theorem Projection.ball (h : Projection H E F ι) (r : Ranks G H D a)
    (hw : LargeWalk D) (hj : j ∈ Body.ball F i (time D)) :
    ι j ∈ Body.ball G (ι i) (Body.radius D) := by
  let f : F →g G := ⟨ι,fun {x y} he => r.sub (h.graph x y he)⟩
  obtain ⟨_,p,hp⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,p.map f,by rw [Walk.length_map]; exact hp.trans (walk_radius hw)⟩

attribute [local instance 2500] rankDec

omit [Fintype C] in
private theorem unpack {q : C → Prop} {U : Finset C}
    (hy : j ∈ U.filter q) : j ∈ U ∧ q j := mem_filter.mp hy

theorem Projection.sparse (h : Projection H E F ι) (r : Ranks G H D a)
    (hw : LargeWalk D)
    (hb : ∀ x i, ((rows G H D a E (x,ι i)).card : ℝ) ≤ n i * exp (-(base D)^2/2)) :
    SparseCopies F n D := by
  intro x
  have hm := fun {y : C} (hy : y ∈ Body.ball F x (time D)) => h.ball r hw hy
  refine ⟨fun i j => a (ι x) (ι i) < a (ι x) (ι j),?_,?_⟩
  · intro i hi j hj he
    have hh : a (ι x) (ι i) ≠ a (ι x) (ι j) :=
      fun h' => (h.graph _ _ he).ne (r.distinct _ _ (hm hi) _ (hm hj) h')
    omega
  · intro i hi
    apply le_trans _ (hb (ι x) i)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (edge ι i)
    · intro j hj
      obtain ⟨hl,he⟩ := mem_inter.mp hj
      obtain ⟨hh,hlt⟩ := unpack hl
      have ha := (mem_neighborFinset _ _ _).mp he
      exact mem_inter.mpr ⟨mem_out.mpr ⟨hm hi,ι j,hm hh,h.graph i j ha,hlt,rfl⟩,
        h.belongs i j ha⟩
    · intro j hj k hk he
      exact h.inj ((mem_neighborFinset _ _ _).mp (mem_inter.mp hj).2)
        ((mem_neighborFinset _ _ _).mp (mem_inter.mp hk).2) he

end LinearArboricity.Splitting
