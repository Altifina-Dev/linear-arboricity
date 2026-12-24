import LinearArboricity.ClusterColoring
import LinearArboricity.CompressionBound

/-! Apply compression successively to disjoint pieces of an independent set.
At a reversal, bounds on the other pieces follow from agreement outside the
current piece. Its own bound follows from the estimate for all linear forests. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {I A : Finset V}
  {B R : Finset (Finset V)} {a q : ℕ} {θ : ℝ}

lemma extend_independent (h : IndependentBound G A a) (hi : I ⊆ A)
    (hc : CompressionResult G H I a) : IndependentBound H A a := by
  have hn : ∀ x ∈ A, x ∉ I → ∀ y ∈ I, ¬ H.Adj x y := by
    intro x hx hx' y hy hadj
    have he : G.neighborFinset x ∩ I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hg, hz'⟩ := mem_inter.mp hz
      exact h.indep x hx z (hi hz') ((G.mem_neighborFinset x z).mp hg)
    have hpos : 0 < degIn H I x :=
      card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hadj, hy⟩⟩
    rw [hc.agree.degIn_eq hx', degIn, he, card_empty] at hpos
    exact (lt_irrefl _ hpos)
  constructor
  · intro x hx y hy hadj
    by_cases hxi : x ∈ I
    · by_cases hyi : y ∈ I
      · exact hc.indep x hxi y hyi hadj
      · exact hn y hy hyi x hxi hadj.symm
    · by_cases hyi : y ∈ I
      · exact hn x hx hxi y hyi hadj
      · exact h.indep x hx y hy ((hc.agree.adj x hxi y hyi).mp hadj)
  · intro x hx
    by_cases hxi : x ∈ I
    · exact hc.bound x hxi
    · rw [hc.agree.degree x hxi]
      exact h.bound x hx

def Limited (G L : SimpleGraph V) (I : Finset V) (a : ℕ) : Prop :=
  ∀ r : ℕ, (∑ x ∈ I, G.degree x) ≤ r * r →
    ∑ x ∈ I, L.degree x ≤ 4 * (∑ x ∈ I, G.degree x) / a + 4 * r

lemma transfer_receiver {F F' : SimpleGraph V} (hr : Receiver F R θ)
    (hR : ∀ U ∈ R, Disjoint A U) (ha : AgreesOutside A F' F) : Receiver F' R θ := by
  intro U hu
  have he : (U.filter fun x => F'.degree x ≤ 1) = U.filter fun x => F.degree x ≤ 1 := by
    refine filter_congr fun x hx => ?_
    rw [ha.degree x (disjoint_right.mp (hR U hu) hx)]
  rw [he]
  exact hr U hu

/-- Compress, color, and reverse all disjoint pieces. -/
theorem compress_family (hrev : Reversal V) (ha : 0 < a) (h : IndependentBound G A a)
    (hB : ∀ I ∈ B, I ⊆ A) (hd : (B : Set (Finset V)).PairwiseDisjoint id)
    (hR : ∀ U ∈ R, Disjoint A U)
    (solve : ∀ H, IndependentBound H A a → AgreesOutside A H G →
      ∃ (F : Fin q → SimpleGraph V) (r : Fin q), Partitions H F ∧ Receiver (F r) R θ) :
    ∃ (F : Fin q → SimpleGraph V) (r : Fin q), Partitions G F ∧ Receiver (F r) R θ ∧
      ∀ I ∈ B, ∀ i, Limited G (F i) I a := by
  induction B using Finset.induction_on generalizing G with
  | empty =>
    obtain ⟨F, r, hp, hr⟩ := solve G h (.refl _ _)
    exact ⟨F, r, hp, hr, by simp⟩
  | @insert I B hn ih =>
    have hi := hB I (mem_insert_self _ _)
    have hI : IndependentBound G I a := ⟨fun x hx y hy => h.indep _ (hi hx) _ (hi hy),
      fun x hx => h.bound _ (hi hx)⟩
    obtain ⟨H, hc, hlim⟩ := compress_independent_of_reversal hrev hI ha
    have hH := extend_independent h hi hc
    have hsub : B ⊆ insert I B := subset_insert _ _
    have hd' : (B : Set (Finset V)).PairwiseDisjoint id :=
      fun _ hx _ hy hne => hd (hsub hx) (hsub hy) hne
    obtain ⟨F, r, hp, hr, hrest⟩ := ih hH (fun J hj => hB J (hsub hj)) hd'
      (fun K hk hk' => solve K hk (hk'.trans (hc.agree.mono hi)))
    obtain ⟨F', hp', hag⟩ := hc.reverse F hp
    refine ⟨F', r, hp', transfer_receiver hr hR ((hag r).mono hi), ?_⟩
    intro J hj i
    rcases mem_insert.mp hj with rfl | hj'
    · intro n hn'
      have hsum := (hag i).incidence_eq
        (fun x hx y hy he => hI.indep x hx y hy (hp'.2.1 i he))
        (fun x hx y hy he => hc.indep x hx y hy (hp.2.1 i he))
      rw [hsum]
      exact hlim n hn' (F i) (hp.2.1 i) (hp.1 i)
    · have hdis : Disjoint I J := hd (mem_insert_self _ _) (hsub hj')
        (fun e => hn (e.symm ▸ hj'))
      have he : ∑ x ∈ J, (F' i).degree x = ∑ x ∈ J, (F i).degree x :=
        sum_congr rfl fun x hx => (hag i).degree _ (disjoint_right.mp hdis hx)
      have he' : ∑ x ∈ J, H.degree x = ∑ x ∈ J, G.degree x :=
        sum_congr rfl fun x hx => hc.agree.degree _ (disjoint_right.mp hdis hx)
      unfold Limited
      rw [he, ← he']
      exact hrest J hj' i

end LinearArboricity.Cluster
