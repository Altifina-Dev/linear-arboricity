import LinearArboricity.PaymentInitial
import LinearArboricity.PaymentCommit

/-! Initial neighborhood estimates can be taken in the regular
ambient graph. The subsequent splits use the graph after deletion. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {B : Finset ↥S} {F : Bool → Finset (Sym2 V)}
    {s : ℕ} {ks : List ℕ} {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    {L' M' : SimpleGraph V} {X' : Finset V}

omit [Fintype A]

variable {θ ρ : ℝ} {D : Finset (Finset V)} {q : ℕ}

theorem ambient_guards (h : ReadyGroups G L M H D P U X q d ks s a rank o L' M' X' R J)
    (hb : Body.Prepared G L M H P d ρ θ)
    (hd : Pool.Large d) (hr : Transfer.Large r d)
    {W₀ : SimpleGraph V} (hsub : G ≤ W₀)
    (hg : W₀.IsRegularOfDegree d) (hi : Cover.Initial W₀ D d L M X)
    (he : d = 2*q+1) (hs : Stage.Schedule (Stage.minimum d) q ks s) :
    Guard H U X' d s R ∧ ∀ j, Guard H U X' d (ks.get j) (J j) := by
  have hh : H ≤ G \ (L ⊔ M) := by
    rw [hb.bundle.cover]
    exact le_sup_left
  have hw : H ≤ G := fun _ _ he => (hh he).1
  refine guards h.history hb.bundle hw hd hr (Subset.refl _) ?_ ?_ ?_
  · symm
    refine inter_eq_right.mpr ?_
    intro e he
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp he).1))
  · intro x
    exact (Waiting.initial_neighbors hd hg hi ((portion_sub _ _).trans (hw.trans hsub))
      (Waiting.root_cost hd he) x).trans (le_add_of_nonneg_right (by norm_num))
  · rw [Nat.cast_zero,zero_add]
    refine hs.length.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num))
    · have hp := hr.cover.degree
      exact_mod_cast (show 0 < q by omega)
    · exact_mod_cast (show q ≤ d by omega)

end LinearArboricity.Payment.Coarse

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {d q r n t i : ℕ} {w K D θ ρ : ℝ} {M G J H L M₀ : SimpleGraph V}
    {X Y S Z : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {L' M' : SimpleGraph V} {a : V → V → ℕ} {rank : V → ℕ} {o : V → V → Bool}
    {R : Finset (Sym2 V)} {E : Fin ks.length → Finset (Sym2 V)}

theorem ambient_groups (h : ReadyGroups G L M₀ H U P S Z q d ks n a rank o L' M' X R E)
    (hb : Body.Prepared G L M₀ H P d ρ θ)
    (hd : Pool.Large d) (hr : Transfer.Large r d)
    {W₀ : SimpleGraph V} (hsub : G ≤ W₀)
    (hg : W₀.IsRegularOfDegree d) (hi : Cover.Initial W₀ U d L M₀ Z)
    (he : d = 2*q+1) (hs : Stage.Schedule (Stage.minimum d) q ks n) :
    Groups H S X d n R E := by
  have hh := Coarse.ambient_guards h hb hd hr hsub hg hi he hs
  refine ⟨?_⟩
  rintro (_|j)
  · exact hh.1
  · exact hh.2 j

end LinearArboricity.Payment

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r i t : ℕ} {w K D : ℝ}
    {M G J H : SimpleGraph V} {X Y S : Finset V} {U : Finset (Finset V)}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {P : Finset (SimpleGraph V)} {F B : I → SimpleGraph V} {c : I → ℕ}
    {L M₀ : SimpleGraph V} {Z : Finset V}
    {q n : ℕ} {ks : List ℕ} {L' M' : SimpleGraph V}
    {a : V → V → ℕ} {rank : V → ℕ} {o : V → V → Bool}
    {R : Finset (Sym2 V)} {E : Fin ks.length → Finset (Sym2 V)}
    {θ ρ : ℝ}

namespace History

variable (h : History d w K (watch U P F B) (allowance U P B d c) X Y i t)
    (b : Limits d w K D i t)
    (hg : Splitting.ReadyGroups G L M₀ H U P S Z q d ks n a rank o L' M' X R E)
    (hd : Transfer.Large r d)
include h b hg hd
omit [Fintype I]

theorem ambient_tags (hp : Pool.Large d) {W₀ : SimpleGraph V} (hsub : G ≤ W₀)
    (hG : W₀.IsRegularOfDegree d) (hi : Cover.Initial W₀ U d L M₀ Z) (hb : Body.Prepared G L M₀ H P d ρ θ)
    (hs : Stage.Schedule (Stage.minimum d) q ks n) (hj : J ∈ P) :
    (∑ v ∈ Y, ((Splitting.portion J R).degree v:ℝ)) ≤ iota w * n * weight d J ∧
      ∀ l, ∑ v ∈ Y, ((Splitting.portion J (E l)).degree v:ℝ) ≤
        iota w * ks.get l * weight d J := by
  have he := hb.bundle.family.expander J hj
  have hl := initially_light hp hG hi ((hb.bundle.family.sub J hj).trans
    (show G \ (L ⊔ M₀) ≤ W₀ from fun _ _ h => hsub h.1)) he
  have hn : Light J (X \ Z) (8 / log d ^ 2) := by
    intro v
    by_cases hv : v ∈ verts J
    · have hh := hg.neighbors J hj v
      rw [Protect.limit, max_eq_right ((log_floor hp).trans (he.degree _ hv))] at hh
      exact hh
    · have hh : degIn J (X \ Z) v ≤ J.degree v := card_le_card inter_subset_left
      rw [degree_out hv, Nat.cast_zero, mul_zero]
      exact_mod_cast hh.trans (degree_out hv).le
  have hx := hl.union hn
  rw [union_sdiff_of_subset hg.history.final.2.1] at hx
  refine h.tags b hp hj he hs (hg.tagged J hj) (fun v => (hx v).trans ?_)
  exact mul_le_mul_of_nonneg_right (b.scales.coarse hd) (Nat.cast_nonneg _)

end History
end LinearArboricity.Payment
