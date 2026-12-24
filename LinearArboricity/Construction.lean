import LinearArboricity.Reduction
import LinearArboricity.CoverVizing
import LinearArboricity.StageScale
import LinearArboricity.DeriveTable

/-! Composition of the regular case of Theorem 4.2 for empty E₁. The
stages themselves are still a hypothesis, isolated in `BuildStages`. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Scale Stage

universe u

variable {V : Type u} [Fintype V] {d q r : ℕ} {ks : List ℕ}
    {G B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {θ : ℝ}

/-- The clean lengths and incidence bounds required from the stages.
The cycles may be indexed by their actual edge sets. -/
def StageOutput (G : SimpleGraph V) (A : Finset (Finset V)) (q d : ℕ) (θ : ℝ)
    (B N : SimpleGraph V) (X : Finset V) (ks : List ℕ) (r : ℕ) : Prop :=
  ∃ (F : Fin (q + 1) → SimpleGraph V) (i : Fin (q + 1)) (Z : Finset V),
    Coloring G F i ∧ Preserved B N (F i) X Z A ∧
    ∀ (n : ℕ) (C : Fin n → SimpleGraph V), Index F i C →
      ∃ (L : Fin n → SimpleGraph V) (k : Fin n → Kind)
        (phase : Fin n → Fin ks.length) (H : SimpleGraph V),
        (∀ j, L j ≤ C j) ∧ (∀ j ∈ family k Kind.rest, L j ≤ H) ∧
        (∀ x, H.degree x ≤ 2 * r) ∧
        (∀ t x, ∑ j ∈ (family k Kind.large).filter (fun j => phase j = t),
          ((L j).degree x : ℝ) ≤ (1 + 2 / log d) * tau d * (2 * ks.get t)) ∧
        (∀ t x, (((family k Kind.small).filter
          (fun j => phase j = t ∧ x ∈ (L j).support)).card : ℝ) ≤
          4 * tau d ^ 2 * ks.get t) ∧
        Lengths L k Z d θ (tau d) (L2 d) ((2 * r + 1 : ℕ) : ℝ)

theorem StageOutput.host (h : StageOutput G A q d θ B N X ks r)
    (ht : 0 < θ) (ht' : θ < 1 / 10) (hd : Scale.Ready d θ)
    (hd' : 40 * log d ^ 8 ≤ (d : ℝ) ^ (0.04 : ℝ)) (he : d = 2 * q + 1)
    (hg : G.IsRegularOfDegree d) (ha : ExteriorFamily A d)
    (hs : Schedule (Stage.minimum d) q ks r) (hi : Cover.Initial G A d B N X) :
    ∃ (F : Fin (q + 1) → SimpleGraph V) (i : Fin (q + 1)) (B' M : SimpleGraph V)
      (n : ℕ) (T : Fin n → SimpleGraph V),
      Host G A d θ (Function.Embedding.refl V) G F i B' M T := by
  obtain ⟨F, i, Z, color, hp, hx⟩ := h
  obtain ⟨n,C,a⟩ := enumerate F i
  obtain ⟨L,k,phase,H,sub,hr,hr',ports,windows,lengths⟩ := hx n C a
  have hc : StageCounts L k d (tau d) ks.length ks.get phase :=
    ⟨hs.total.trans_eq he.symm, ports, windows⟩
  have hh (x : V) : (H.degree x : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hr' x).trans (Nat.le_succ _)
  have rows := derive_table ht ht' hg a color sub hr hh (hs.sizes he hd ht) hc lengths
  obtain ⟨T,host⟩ := finalize ht ht' hd.growth.degree.le hd' ha hi hp color a sub rows
  exact ⟨F, i, _, _, n, T, host⟩

/-- Remaining construction in §§8.2–12.2, after the initial receiver and
schedule have been selected. -/
def BuildStages : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D : ℕ, ∀ q d : ℕ, D ≤ d → d = 2 * q + 1 →
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (A : Finset (Finset V)),
      G.IsRegularOfDegree d →
      (∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d (ρ / 2) Y) →
      ExteriorFamily A d →
      ∀ B N X, Cover.Initial G A d B N X → ∀ ks r, ks ≠ [] →
      Schedule (Stage.minimum d) q ks r → StageOutput G A q d θ B N X ks r

theorem regular_of_stages (hh : BuildStages.{u}) : RegularConstruction.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨D, hD⟩ := hh θ ρ ht ht' hp hp'
  obtain ⟨I, hI⟩ := Cover.eventually_ready
  obtain ⟨J, hJ⟩ := Scale.ready_eventually ht
  obtain ⟨S, hS⟩ := Sampling.large_eventually ht
  refine ⟨max (max D I) (max J S), ?_⟩
  intro q hq V fV nV G A hg hy ha
  obtain ⟨⟨hd, hi⟩, hj, hs⟩ := (max_le_iff.mp hq).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨B,N,X,initial⟩ := Cover.initial (hI _ hi).1 hg ha
  have large := hJ _ hj
  obtain ⟨ks,r,hk,plan⟩ := Stage.start large.growth rfl
  have out := hD q _ hd rfl G A hg hy ha B N X initial ks r hk plan
  refine out.host ht ht' large (le_trans ?_ (hS _ hs).tests) rfl hg ha plan initial
  have hl := large.large
  have hl' := large.growth.log_degree
  refine le_trans ?_ (pow_le_pow_right₀ hl'.le (by decide : 9 ≤ 201))
  conv_rhs => rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity)

end LinearArboricity.Cycles
