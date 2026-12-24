import LinearArboricity.StarMove
import LinearArboricity.ClusterStepTwo

/-! Step 4 of §2.4 in v44. Treat the remaining clusters one at a time.
An earlier repair may change the colors available at a center. Its total
degree is unchanged, so the local argument still applies. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} {q d : ℕ} {B F H : Fin q → SimpleGraph V} {U : Finset V}

def FixedAt (B F : Fin q → SimpleGraph V) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ i y, (B i).Adj x y ↔ (F i).Adj x y

theorem FixedAt.refl (F : Fin q → SimpleGraph V) (U : Finset V) : FixedAt F F U :=
  fun _ _ _ _ ↦ Iff.rfl

theorem FixedAt.trans (h : FixedAt B F U) (h' : FixedAt F H U) : FixedAt B H U :=
  fun x hx i y ↦ (h x hx i y).trans (h' x hx i y)

variable [Fintype V] {G : SimpleGraph V} {θ γ ρ : ℝ} {S R T : Finset (Pair V)}
  {D : Pair V → Finset V} {s : Pair V → ℕ} {M : Pair V → V → Finset V}
  {P : Pair V} {r : Fin q}

theorem FixedAt.degree_eq (h : FixedAt B F U) {x : V} (hx : x ∈ U) (i : Fin q) :
    (B i).degree x = (F i).degree x := by
  apply congrArg Finset.card
  ext y
  simp [h x hx i y]

theorem FixedAt.cut_eq (h : FixedAt B F U) (i : Fin q) :
    cutSize (B i) U = cutSize (F i) U :=
  cutSize_congr fun x hx y _ ↦ h x hx i y

theorem FixedAt.cross {J : SimpleGraph V} {t : ℝ} (h : FixedAt B F U)
    (hc : CrossProgress G J F U d t) : CrossProgress G J B U d t := by
  simpa only [CrossProgress, oddCount, h.cut_eq] using hc

theorem Colored.finish_one (c : Colored G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hreg : G.IsRegularOfDegree d) (hq : d + 1 = 2 * q)
    (hp : P ∈ S) (hr : P ∉ R) (hb : Partitions (exterior G S) B) (hf : FixedAt B F P.1) :
    ∃ B', Partitions (exterior G S) B' ∧ CrossProgress G (exterior G S) B' P.1 d (γ * d) ∧
      ∀ Q ∈ S, Q ≠ P → FixedAt B' B Q.1 := by
  let g := need G S d P
  have hcut (i : Fin q) : (cutSize (B i) P.1 : ℝ) + g ≤ γ * d := by
    rw [hf.cut_eq]
    exact c.cut_bound h hs hp i
  by_cases hg : g = 0
  · refine ⟨B, hb, ⟨fun i ↦ ?_, show g ≤ oddCount B P.1 by omega⟩,
      fun _ _ _ ↦ .refl _ _⟩
    linarith only [hcut i, Nat.cast_nonneg (α := ℝ) g]
  have hg' : 0 < need G S d P := Nat.pos_of_ne_zero hg
  let W := stars G (free S) (D P) (threshold d γ (s P))
  have hfree (w : V) (hw : w ∈ W) : w ∈ free S := (mem_filter.mp hw).1
  have hde (w : V) (hw : w ∈ W) : (exterior G S).degree w < 2 * q := by
    have he : (exterior G S).neighborFinset w = G.neighborFinset w := by
      ext x
      simp [exterior_adj, hfree w hw]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, SimpleGraph.card_neighborFinset_eq_degree,
      hreg w]
    omega
  have hdis : Disjoint P.1 W :=
    disjoint_right.mpr fun w hw ↦ mem_free.mp (hfree w hw) _ hp
  have hD := c.toPlan.subset hs hp
  obtain ⟨B', hb', hc, hdone⟩ := finish_stars hb hD hdis (c.stars _ hp hr) hde (by
    intro w hw i
    have he : ∑ x ∈ D P, (B i).degree x = ∑ x ∈ D P, (F i).degree x :=
      sum_congr rfl fun _ hx ↦ hf.degree_eq (hD hx) i
    rw [he]
    have := c.star_bound h hs hp hg' hw i
    omega)
  refine ⟨B', hb', ⟨fun i ↦ ?_, hdone⟩, fun Q hQ hne z hz ↦ ?_⟩
  · have hle : cutSize (B' i) P.1 ≤ cutSize (B i) P.1 + g + 1 := by
      have := hc.cuts i
      unfold g
      omega
    have hle' : (cutSize (B' i) P.1 : ℝ) ≤ cutSize (B i) P.1 + (g : ℝ) + 1 := by
      exact_mod_cast hle
    linarith only [hle', hcut i]
  · exact hc.fixed z (disjoint_left.mp (hs.disjoint hQ hp hne) hz)
      (fun hw ↦ mem_free.mp (hfree z hw) _ hQ hz)

theorem Colored.finish_many (c : Colored G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hreg : G.IsRegularOfDegree d) (hq : d + 1 = 2 * q)
    (hb : Partitions (exterior G S) B)
    (hf : ∀ P ∈ S, P ∉ R → FixedAt B F P.1) (ht : T ⊆ S \ R) :
    ∃ B', Partitions (exterior G S) B' ∧
      (∀ P ∈ T, CrossProgress G (exterior G S) B' P.1 d (γ * d)) ∧
      ∀ Q ∈ S, Q ∉ T → FixedAt B' B Q.1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨B, hb, by simp, fun _ _ _ ↦ .refl _ _⟩
  | @insert P T hn ih =>
    obtain ⟨hp, hr⟩ := mem_sdiff.mp (ht (mem_insert_self _ _))
    have ht' := (Finset.subset_insert P T).trans ht
    obtain ⟨B₀, hb₀, hc₀, hf₀⟩ := ih ht'
    obtain ⟨B', hb', hc', hf'⟩ := c.finish_one h hs hreg hq hp hr hb₀
      ((hf₀ P hp hn).trans (hf P hp hr))
    refine ⟨B', hb', fun Q hQ ↦ ?_, fun Q hQ hnQ ↦ ?_⟩
    · rcases mem_insert.mp hQ with rfl | hQ'
      · exact hc'
      · have he := hf' Q (mem_sdiff.mp (ht' hQ')).1 (fun e ↦ hn (e ▸ hQ'))
        exact he.cross (hc₀ Q hQ')
    · obtain ⟨hne, hn'⟩ := not_or.mp (mt mem_insert.mpr hnQ)
      exact (hf' Q hQ hne).trans (hf₀ Q hQ hn')

/-- Step 3 has supplied the required odd colors at R and has not changed
colors at any other cluster. Step 4 now reaches the input to Step 5. -/
theorem finish_step4 (c : Colored G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S)
    (hreg : G.IsRegularOfDegree d) (hq : d + 1 = 2 * q)
    (hb : Partitions (exterior G S) B)
    (hr : ∀ P ∈ R, CrossProgress G (exterior G S) B P.1 d (γ * d))
    (hf : ∀ P ∈ S, P ∉ R → FixedAt B F P.1) :
    ExteriorReady G S d q γ := by
  obtain ⟨B', hb', hc', hf'⟩ := c.finish_many h hs hreg hq hb hf (Subset.refl (S \ R))
  refine ⟨B', hb', fun U hu ↦ ?_⟩
  obtain ⟨P, hp, rfl⟩ := mem_image.mp hu
  by_cases hR : P ∈ R
  · exact (hf' P hp (fun hn ↦ (mem_sdiff.mp hn).2 hR)).cross (hr P hR)
  · exact hc' P (mem_sdiff.mpr ⟨hp, hR⟩)

end LinearArboricity.Cluster
