import LinearArboricity.WalkTests

/-! Claim on loss of walk mass in §9.2.2. A single round suffices for
all starting copies and for all protected measures. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {F H : SimpleGraph V} {h z d u : V → ℝ}
    {α : ℝ} {m n : ℕ}

variable {W : Type*} [Fintype W] {P : Finset (Sym2 W)}
    {U : Finset V} {K D : ℕ} {L : V → V → Option ↥P}

open Transfer Protect Real

def after (F : SimpleGraph V) (L : V → V → Option ↥P) (B : Finset ↥P) :
    SimpleGraph V where
  Adj x y := F.Adj x y ∧ ¬ moved B (L x y) ∧ ¬ moved B (L y x)
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless _ h := h.1.ne rfl

omit [Fintype W] [Fintype V] in
theorem after_sub (F : SimpleGraph V) (L : V → V → Option ↥P) (B : Finset ↥P) :
    after F L B ≤ F := fun _ _ h => h.1

variable {G M S : SimpleGraph W} {X : Finset W} {J : Type*} [Fintype J]
    {μ : J → W → ℝ} {R : J → ℝ}

theorem Before.transfer (a : Before F h D U L) (g : Large K D)
    (r : Transfer.Receiver G S M X) (p : Eligible G M P D) (hm : Measures μ R K D) :
    ∃ T B, Intervals μ D K T ∧ Round G M P (tests F h D L) T D B ∧
      Transfer.Receiver G (enlarge S M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * R j) ∧
      Flexible (after F L B) h ∧
      ∀ x, ∑ y, steps (walk (after F L B) h) (time D+1) x y ≤
        1-1/Transfer.scale D^3 := by
  obtain ⟨T,B,ht,hb,hr,hd,hh,_⟩ := exists_transfer g r p (a.valid g) hm
  obtain ⟨f,hs⟩ := a.flex.reduce (after_sub F L B)
  refine ⟨T,B,ht,hb,hr,hd,hh,f,fun x => ?_⟩
  apply loss (B := B) (L := L) a.flex.chain f.chain hs
  · intro z y hm
    rw [walk,if_neg (fun ha => ha.2.1 hm)]
  · have h2 := g.two.trans g.d_le
    have he : 2 ≤ Transfer.scale D^3 := h2.trans (by
      simpa using pow_le_pow_right₀ (g.one.trans g.d_le) (show 1 ≤ 3 by decide))
    exact one_div_le_one_div_of_le (by norm_num) he
  · intro hx
    exact hb.lower ⟨x,hx⟩

end LinearArboricity.Diffusion
