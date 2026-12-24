import LinearArboricity.PaymentCost

/-! Deriving the numerical inputs of the payment selection from
the tests along the branches and the signed split accounting. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {T : Task V k}
  {v u : V} {c c' : Fin k} {q t ε K ι : ℝ} {X Y S : Finset V} {C s : ℝ} {i : ℕ}

namespace Task

noncomputable def initial (T : Task V k) (v : V) := (∑ c, (T.tag c v : ℝ)) / (2 * k)
noncomputable def initialScore (T : Task V k) (u v : V) :=
  TagTest.score k (∑ c, (T.tag c u : ℝ)) (∑ c, (T.tag c v : ℝ))

structure Tested (T : Task V k) (d : ℕ) (q t s C ι : ℝ) (X : Finset V) : Prop where
  charges : T.Charges d s C
  tags : ∀ c v, T.tag c v ≤ 2
  blocked : ∀ c, ∑ v ∈ X, (T.tag c v : ℝ) ≤ 2 * ι * weight d T.J
  scalar : ∀ c Y y, T.Region q t Y y → ∀ g, T.Coefficient d g →
    ∃ n : ℕ, (n:ℝ) ≤ L2 d ^ 2 ∧
      TagTest.Along (TagTest.restrict Y g) y (L2 d ^ 12) (L4 d)
        T.initial n (fun v => (T.tag c v : ℝ)/2)
  pairs : ∃ (l : ℕ) (b : Fin l → ℝ) (D A : Fin l → V → V → ℝ),
    (l : ℝ) ≤ L2 d ^ 2 ∧ (∑ i, b i) ≤ 2 * k ∧
    (∀ i u, ∑ v, |D i u v| ≤ b i * (L2 d ^ 600 / 2)) ∧
    (∀ i u v, u ≠ v → |A i u v - D i u v| ≤ k / L4 d) ∧
    ∀ u v, u ≠ v → T.joint u v = T.initialScore u v + ∑ i, A i u v

lemma region_size (h : T.Shape d) (hg : ∀ a v, ((T.links a).degree v : ℝ) ≤ 2 * scale q t a)
    {z : ℝ} (hy : T.Region q t Y z) : Y ⊆ verts T.J ∧ (Y.card : ℝ) ≤ 2*z := by
  rcases hy with ⟨hl, rfl⟩ | ⟨v, _, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
  · have hh : Y ⊆ verts T.J := by rcases hl with rfl | rfl; exact h.left_sub; exact h.right_sub
    exact ⟨hh,(Nat.cast_le.mpr (card_le_card hh)).trans (by
      linarith only [Nat.cast_nonneg (α := ℝ) (verts T.J).card])⟩
  · exact ⟨fun u hu => mem_verts.mpr ⟨v,(h.pool ((mem_neighborFinset _ _ _).mp hu)).symm⟩,
      hg true v⟩
  · exact ⟨fun u hu => mem_verts.mpr ⟨v,(h.free ((mem_neighborFinset _ _ _).mp hu)).symm⟩,
      hg false v⟩

namespace Tested

variable (h : T.Tested d q t s C ι X) (hc : Costs d i k s C)
    (hs : T.Shape d) (hk : Stage.minimum d ≤ k)
include h hc hs hk

lemma scalar_bound (hg : ∀ a v, ((T.links a).degree v : ℝ) ≤ 2 * scale q t a)
    (c : Fin k) (Y : Finset V) (z : ℝ) (hy : T.Region q t Y z)
    (g : V → ℝ) (hw : T.Coefficient d g) :
    |∑ v ∈ Y, g v * T.center d c v| ≤ L4 d ^ (-(3:ℝ)/4) * z := by
  obtain ⟨n,hn,hh⟩ := h.scalar c Y z hy g hw
  obtain ⟨hsub,hsize⟩ := region_size hs hg hy
  have he := TagTest.vector_expander hc.large.regular hs.expander hsub hsize
  have hv : TagTest.Vector Y (TagTest.restrict Y g) z (L2 d ^ 12) := by
    rcases hw with rfl | rfl
    · exact he.1
    · exact he.2
  unfold initial at hh
  simp_rw [← Nat.cast_sum] at hh
  have ht := TagTest.scalar hc.large hs.total hk hn hv hh
  have hsum : ∑ v, TagTest.restrict Y g v * T.center d c v =
      ∑ v ∈ Y, g v * T.center d c v := by
    have hu : Y = univ.filter (· ∈ Y) := by ext; simp
    conv_rhs => rw [hu, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ Y <;> simp [TagTest.restrict, h]
  rw [← hsum]
  exact ht

lemma pair_bound :
    ∃ δ : V → V → ℝ, (∀ u v, 0 ≤ δ u v) ∧
      (∀ u, ∑ v, δ u v ≤ (k : ℝ) * L2 d ^ 600) ∧
      ∀ u v, u ≠ v → |T.joint u v - k * share d T.J u * share d T.J v| ≤
        8 + L2 d ^ 2 * ((k:ℝ) / L4 d) + δ u v := by
  obtain ⟨l,b,D,A,hl,hb,hm,ha,he⟩ := h.pairs
  have hd := hc.large
  have h₁ := hd.regular.pos
  have h₂ := hd.pos
  have hp := h₂.trans_le (minimum_four hd hk)
  refine ⟨TagTest.error D, fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, ?_, ?_⟩
  · intro u
    refine (TagTest.drift_total hm (by positivity) hb u).trans ?_
    exact le_of_eq (by ring)
  intro u v huv
  have hh : |T.initialScore u v - k * share d T.J u * share d T.J v| ≤ 8 := by
    unfold initialScore
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    refine TagTest.score_first hs.total hp ?_ ?_ u v
    · intro w
      refine (sum_le_sum (s := univ) (fun c _ => h.tags c w)).trans ?_
      simp [mul_comm]
    · intro w
      rw [abs_of_nonneg (share_nonneg hd.regular _ _)]
      exact hs.share_upper hd w
  refine (TagTest.pair_total u v hh (fun i => ha i u v huv) (he u v huv)).trans ?_
  rw [Fintype.card_fin]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (by positivity))) le_rfl

theorem data (hsize : k ≤ d) (ht : 0 < t)
    (hp : ∀ v ∈ verts T.J, t * (share d T.J v - 1 / L4 d) ≤ T.Q.degree v ∧
      (T.Q.degree v : ℝ) ≤ t * (share d T.J v + 1 / L4 d))
    (hg : ∀ a v, ((T.links a).degree v : ℝ) ≤ 2 * scale q t a) :
    T.Data d q t (rate d i s) (10*C) ι X :=
  ⟨hs,ht,hk,hsize,hp,h.scalar_bound hc hs hk hg,h.pair_bound hc hs hk,h.blocked,
    fun h' => (hc.small hs h.charges h').1,fun h' => (hc.small hs h.charges h').2,
    hc.big hs hsize h.charges⟩

end Tested
end Task

end LinearArboricity.Payment
