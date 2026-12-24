import LinearArboricity.Dense
import LinearArboricity.Assembly

/-! Uniform quantifiers for the derivation of Theorem 2.2 from Lemma 5.1. -/

namespace LinearArboricity.Dense

universe u

/-- Uniform version of the layout assertion in Lemma 5.1. -/
def Layouts : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V],
    LayoutLemma V N η₀

theorem extension_of_layouts (h : Layouts.{u}) : DenseExtension.{u} := by
  obtain ⟨η₀, hpos, N, hl⟩ := h
  let η := min (η₀ / 20) (1 / 20)
  have he : 0 < η := lt_min (by positivity) (by positivity)
  have hsmall : η < 1 / 10 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hscale : 20 * η ≤ η₀ := by
    linarith only [show η ≤ η₀ / 20 from min_le_left _ _]
  obtain ⟨M, hm⟩ := exists_nat_gt (4 / η)
  refine ⟨η, he, hsmall, max (2 * N) M, ?_⟩
  intro k hk V fV nV
  refine single_cluster_of_layout (hl V) (by omega) (by omega) he hsmall hscale ?_
  rw [mul_comm, ← div_le_iff₀ he]
  exact hm.le.trans (by exact_mod_cast (max_le_iff.mp hk).2)

end LinearArboricity.Dense
