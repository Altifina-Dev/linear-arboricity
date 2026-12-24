import LinearArboricity.FullPrimeContextOrder
import LinearArboricity.FullPrimeContextThreshold
import LinearArboricity.FullPrimeContextRefine

/-! Propositions 9.3 and 9.12. The graph G is the primed ambient real
graph and H is the group being split. The numerical degree, local
orientation, socket, clean-window and girth bounds all use p = dʹ.
Transfers use G together with the whole receiver. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked
open Sockets Terminal Splitting

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I]

def AtTwo (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (σ : Spec V) (S : Bag V) (p k : ℕ) :=
  ∃ (J : Type u) (_ : Fintype J) (T U : SimpleGraph V) (Y : Finset V) (s : ℝ)
      (F : J → SimpleGraph V) (P : J → Bag V),
    Books G H L M X A μ N s T U Y F ∧ Fintype.card J * 2 = k ∧ s ≤ 1/log p ∧
    Distribution S P ∧ Reserve σ P F 2 ∧
    (∀ j, Directions.Girth (F j) (Free.girth p)) ∧
    (∀ j, Sequence.Windows (F j) (clean F Y) (Free.window p) 5) ∧
    Refined G H L M X A μ N s T U Y F σ P p

def Primed (G H L M : SimpleGraph V) (X : Finset V) (σ : Spec V) (S : Bag V) (p k : ℕ) :=
  AtTwo G H L M X ∅ (fun (_ : ULift.{u} Empty) (_ : V) => 0) (fun _ => 0) σ S p k ∧
  ∃ c : Output G H L M X ∅ (fun (_ : ULift.{u} Empty) (_ : V) => 0) (fun _ => 0) p k 1,
    ∃ R, Sockets.Painted σ S c.F R

theorem primed (K : ℝ) :
    ∃ (D : ℕ) (W : ℝ), 1 < W ∧
      ∀ {V : Type u} [Fintype V] {G H L M : SimpleGraph V} {X : Finset V}
        {σ : Spec V} {S : Bag V} {p k : ℕ} {ω : ℝ},
      D ≤ p → W ≤ ω →
      (∀ v, G.degree v ≤ p) → (∀ u v, G.Adj u v → ¬ (L ⊔ M).Adj u v) →
      Transfer.Receiver (G ⊔ (L ⊔ M)) L M X → H ≤ G →
      Stage.Dyadic k → p ≤ 8*k → k ≤ p →
      (∀ v, H.degree v + (row σ S v).card ≤ 2*k) →
      LocalOrientations G M p →
      (∀ v, (degIn H X v:ℝ) ≤ Waiting.iota ω^((3:ℝ)/4)*p) →
      Small σ S (K*((p:ℝ)/ω+1)) →
      Primed (G ⊔ (L ⊔ M)) H L M X σ S p k := by
  obtain ⟨d₀,η,he,hg⟩ := final_groups.{u}
  obtain ⟨d₁,W,hW,h₁⟩ := context_scales K he
  obtain ⟨d₂,h₂⟩ := Transfer.eventually_large 6
  obtain ⟨d₃,h₃⟩ := Transfer.eventually_large (Transfer.r0*12+1)
  obtain ⟨d₄,h₄⟩ := Scale.eventually_growth (40*(20*Transfer.r0+1000))
  refine ⟨max d₀ (max d₁ (max d₂ (max d₃ d₄))),W,hW,?_⟩
  intro V _ G H L M X σ S p k ω hD hw hdeg hfree hrec hsub hpower hlo hhi room ho hblock hs
  have hp := h₂ p (by omega)
  have ht := h₂ (p+2) (by omega)
  have hr := h₃ (p+2) (by omega)
  obtain ⟨a,ha⟩ := order_on_balls hp (h₄ (p+2) (by omega)) hdeg hsub hrec ho
  obtain ⟨hl,hm,hu⟩ := h₁ p (by omega) ω hw
  have h : Context (G ⊔ (L ⊔ M)) H L M X ∅ (fun (_ : ULift.{u} Empty) (_ : V) => 0)
      (fun _ => 0) (p+2) (p+2) k η a := by
    refine ⟨le_rfl,hpower,by have := hp.cover.degree; omega,by omega,hl,
      hrec,ha,fun u v hv => hfree u v (hsub hv),fun v => (Nat.le_add_right _ _).trans (room v),
      fun v => (hblock v).trans hm,⟨by simp,by simp⟩,?_⟩
    exact ⟨fun i => i.down.elim,fun i => i.down.elim,fun i => i.down.elim,by simp⟩
  have groups := hg (by omega : d₀ ≤ p+2) le_rfl h room
    (show Small σ S (η^4*(↑(p+2:ℕ):ℝ)+100) from
      ⟨fun v => (hs.site v).trans hu,fun c => (hs.cls c).trans hu⟩)
  refine ⟨?_,final_split h ht hp hr le_rfl groups⟩
  obtain ⟨J,inst,T,U,Y,s,F,P,b,hc,hcost,hP,hR,hgir,hwin,hgir',hwin'⟩ := groups
  rw [Nat.add_sub_cancel] at hgir hwin
  have hh : s ≤ 1/log p :=
    (le_add_of_nonneg_right (by have := ht.pos; positivity)).trans
      (hcost.trans (one_div_le_one_div_of_le hp.pos (log_shift hp).1))
  exact ⟨J,inst,T,U,Y,s,F,P,b,hc,hh,hP,hR,hgir,hwin,
    refine_groups h ht hp hr le_rfl b hR hwin hgir' hwin'⟩

end LinearArboricity.Payment.Prime.Marked
