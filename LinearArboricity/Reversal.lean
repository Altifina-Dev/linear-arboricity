import LinearArboricity.CompressionBound
import LinearArboricity.SwitchPairs

/-!
# Reversing compression, Lemmas 2.4 and 2.5 of v44

For each color pair, draw an arrow from the neighbor at v to the neighbor
at u. Every vertex has at most one outgoing arrow because its edge to v
has only one color. Single incidences have no outgoing arrow. Switch exactly
those vertices from which a single incidence originally at v can be reached.
This rule is constant across every pair and makes all forced decisions.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u}

/-- Extend prescribed decisions at sinks of a partial function to a decision
constant across every arrow. -/
theorem propagate_switches (R : V → V → Prop)
    (hfun : ∀ b a a', R b a → R b a' → a = a')
    (target : V → Prop) (hsink : ∀ b a, R b a → ¬ target b) :
    ∃ P : V → Prop, (∀ b a, R b a → (P b ↔ P a)) ∧
      ∀ b, (∀ a, ¬ R b a) → (P b ↔ target b) := by
  let P (b : V) := ∃ z, Relation.ReflTransGen R b z ∧ target z
  refine ⟨P, fun b a hba ↦ ⟨?_, ?_⟩, fun b hb ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, ht⟩
    rcases hz.cases_head with rfl | ⟨a', ha', hz⟩
    · exact False.elim (hsink _ _ hba ht)
    · exact ⟨z, hfun _ _ _ hba ha' ▸ hz, ht⟩
  · rintro ⟨z, hz, ht⟩
    exact ⟨z, hz.head hba, ht⟩
  · rintro ⟨z, hz, ht⟩
    rcases hz.cases_head with rfl | ⟨a, ha, _⟩
    · exact ht
    · exact False.elim (hb a ha)
  · exact fun ht ↦ ⟨b, .refl, ht⟩

/-- Lemma 2.4, with all color classes transferred simultaneously. -/
theorem reversal [Fintype V] : Reversal V := by
  intro G u v hne hn q F hF
  have hn' : ¬ (compress G u v).Adj u v := by
    rw [compress_adj_left hn]
    exact fun h ↦ (h.resolve_left hn).ne rfl
  have hpairs (i) := exists_color_pairs (hF.1 i) hne (fun h ↦ hn' (hF.2.1 i h))
  choose pair hp using hpairs
  let R (b a : V) := ∃ i, pair i a b
  have hcommon : ∀ b a, R b a → G.Adj u b ∧ G.Adj v b := by
    rintro b a ⟨i, hi⟩
    exact (compress_adj_right _ _ _ _).mp (hF.2.1 i ((hp i).edges hi).2)
  have hfun : ∀ b a a', R b a → R b a' → a = a' := by
    rintro b a a' ⟨i, hi⟩ ⟨j, hj⟩
    have hi' := ((hp i).edges hi).2
    have hj' := ((hp j).edges hj).2
    have he := ((hF.2.2 v b).mp (hF.2.1 i hi')).unique hi' hj'
    subst j
    exact (hp i).left hi hj
  let target (b : V) := G.Adj v b ∧ ¬ G.Adj u b
  obtain ⟨P, hP, hstop⟩ := propagate_switches R hfun target
    (fun b a h ht ↦ ht.2 (hcommon b a h).1)
  have hu : ¬ P u := fun h ↦
    hn ((hstop _ (fun a h' ↦ (hcommon _ a h').1.ne rfl)).mp h).1.symm
  have hv : ¬ P v := fun h ↦
    ((hstop _ (fun a h' ↦ (hcommon _ a h').2.ne rfl)).mp h).1.ne rfl
  have heq : switched (compress G u v) u v P = G := by
    apply switched_compress hn hu hv
    · exact fun w hwu hwv h ↦ hwv
        ((hstop w (fun a h' ↦ hwv (hcommon w a h').2)).mp h).1
    · exact fun w hwv hwu ↦
        (hstop w (fun a h' ↦ hwu (hcommon w a h').1)).mpr ⟨hwv, hwu⟩
  have hlin : ∀ i, IsLinearForest (switched (F i) u v P) :=
    fun i ↦ (hp i).preserve P hu hv (fun a b hab ↦ (hP b a ⟨i, hab⟩).symm)
  have hnew := hF.switched u v P hlin
  rw [heq] at hnew
  exact ⟨_, hnew, fun i ↦ switched_agrees _ _ _ _⟩

/-- Lemma 2.5. Take r equal to the ceiling of the square root of the total
incidence count for the stated bound in v44. -/
theorem compress_independent [Fintype V] {G : SimpleGraph V} {I : Finset V} {a : ℕ}
    (h : IndependentBound G I a) (ha : 0 < a) :
    ∃ H, CompressionResult G H I a ∧
      ∀ r : ℕ, (∑ x ∈ I, G.degree x) ≤ r * r →
        ∀ L ≤ H, IsLinearForest L →
          (∑ x ∈ I, L.degree x) ≤ 4 * (∑ x ∈ I, G.degree x) / a + 4 * r :=
  compress_independent_of_reversal reversal h ha

end LinearArboricity
