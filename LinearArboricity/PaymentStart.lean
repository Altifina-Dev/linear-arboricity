import LinearArboricity.PaymentPreserved

/-! Initial and accumulated margins on the actual expander tags
and exterior sets of the coarse decomposition. -/

open Finset SimpleGraph Real
open scoped Classical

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

lemma Scales.log_bound (h : Scales d w K) :
    10 ^ 9 * K ≤ log d ^ ((1:ℝ)/4) :=
  h.threshold.trans (Real.rpow_le_rpow h.logpos.le
    (by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans h.positive), h.degree])
    (by norm_num))

lemma Scales.coarse (h : Scales d w K) (hd : Transfer.Large r d) :
    1 / log d + 8 / log d ^ 2 ≤ iota w / 12 := by
  have hp := hd.pos
  have hh : 8 / log d ^ 2 ≤ 1 / log d := by
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith only [hd.log]
  have hc : 24 ≤ log d ^ ((1:ℝ)/4) := by linarith only [h.constant,h.log_bound]
  have he := ((h.base 0).bound hc).trans (h.base 0).weak
  rw [show 24 / log d = 24 * (1/log d) by ring] at he
  linarith only [hh,he]

namespace History

variable (h : History d w K (watch U P F B) (allowance U P B d c) X Y i t)
    (b : Limits d w K D i t)
    (hg : Splitting.ReadyGroups G L M₀ H U P S Z q d ks n a rank o L' M' X R E)
    (hd : Transfer.Large r d)
include h b hg hd
omit [Fintype I]

lemma kept (he : d = 2*q+1) (hs : Stage.Schedule (Stage.minimum d) q ks n)
    (hi : Cover.Initial G U d L M₀ Z)
    {A : SimpleGraph V} (hr : Transfer.Receiver G A M Y) (hm : L' ⊔ M' ≤ A ⊔ M) :
    Cycles.Preserved L M₀ (A ⊔ M) Z Y U := by
  refine h.preserves b hd hr (hg.history.final.2.2.2.trans hm) hi
    hg.history.final.2.1 ?_
  intro W hw
  have hl := hg.history.increment hd he hs (Sum.inl ⟨W,hw⟩)
  change ∑ v ∈ X \ Z, Protect.indicator W v ≤ 8 / log d ^ 2 * W.card at hl
  rw [Protect.indicator_sum] at hl
  exact hl

theorem waiting_tags (hp : Pool.Large d) (hG : G.IsRegularOfDegree d)
    (hi : Cover.Initial G U d L M₀ Z) (hb : Body.Prepared G L M₀ H P d ρ θ)
    (hs : Stage.Schedule (Stage.minimum d) q ks n) (hj : J ∈ P) :
    (∑ v ∈ Y, ((Splitting.portion J R).degree v:ℝ)) ≤ iota w * n * weight d J ∧
      ∀ l, ∑ v ∈ Y, ((Splitting.portion J (E l)).degree v:ℝ) ≤
        iota w * ks.get l * weight d J := by
  have he := hb.bundle.family.expander J hj
  have hl := initially_light hp hG hi ((hb.bundle.family.sub J hj).trans
    (show G \ (L ⊔ M₀) ≤ G from fun _ _ h => h.1)) he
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
