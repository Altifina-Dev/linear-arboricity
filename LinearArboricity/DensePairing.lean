import LinearArboricity.DenseAssignment

/-! Pairing terminals without alternating cycles, v44 §5, lines 1343–1351.
The existing connections define a partial matching R. Pair one free
terminal with the end of an R-pair whenever possible. Its partner becomes
free in the recursive problem. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u}

/-- The restriction to T is a fixed-point-free involution. -/
def PairsOn (T : Finset V) (p : V → V) : Prop :=
  ∀ x ∈ T, p x ∈ T ∧ p x ≠ x ∧ p (p x) = x

/-- No nonempty union of prescribed pairs can be fully matched by R. -/
def Safe (T : Finset V) (R : V → V → Prop) (p : V → V) : Prop :=
  ∀ A ⊆ T, A.Nonempty → (∀ x ∈ A, p x ∈ A) →
    ∃ x ∈ A, ∀ y ∈ A, ¬ R x y

theorem pair_safely (T : Finset V) (R : V → V → Prop)
    (he : T.card % 2 = 0)
    (hirr : ∀ x ∈ T, ¬ R x x)
    (hs : ∀ x ∈ T, ∀ y ∈ T, R x y → R y x)
    (huniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, R x y → R x z → y = z)
    (hfree : T.Nonempty → ∃ u ∈ T, ∀ y ∈ T, ¬ R u y) :
    ∃ p, PairsOn T p ∧ Safe T R p := by
  by_cases hn : T.Nonempty
  · obtain ⟨u, hu, huf⟩ := hfree hn
    have hchoice : ∃ v ∈ T, v ≠ u ∧
        (((T.erase u).erase v).Nonempty →
          ∃ w ∈ (T.erase u).erase v, ∀ z ∈ (T.erase u).erase v, ¬ R w z) := by
      by_cases hm : ∃ v ∈ T, ∃ w ∈ T, R v w
      · obtain ⟨v, hv, w, hw, hvw⟩ := hm
        have hnu : v ≠ u := fun h => huf w hw (h ▸ hvw)
        have hwu : w ≠ u := fun h => huf v hv (h ▸ hs v hv w hw hvw)
        have hwv : w ≠ v := fun h => hirr v hv (h ▸ hvw)
        refine ⟨v, hv, hnu, fun _ => ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hw⟩⟩, ?_⟩⟩
        intro z hz hwz
        exact (mem_erase.mp hz).1 (huniq w hw z (mem_of_mem_erase (mem_of_mem_erase hz))
          v hv hwz (hs v hv w hw hvw))
      · have hv' : (T.erase u).Nonempty := by
          have ht := card_pos.mpr hn
          apply card_pos.mp
          rw [card_erase_of_mem hu]
          omega
        obtain ⟨v, hv⟩ := hv'
        refine ⟨v, mem_of_mem_erase hv, (mem_erase.mp hv).1, ?_⟩
        rintro ⟨w, hw⟩
        exact ⟨w, hw, fun z hz hwz => hm ⟨w, mem_of_mem_erase (mem_of_mem_erase hw),
          z, mem_of_mem_erase (mem_of_mem_erase hz), hwz⟩⟩
    obtain ⟨v, hv, hvu, hfree'⟩ := hchoice
    let B := (T.erase u).erase v
    have hsub : B ⊆ T := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
    have hcard : B.card = T.card - 2 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨hvu, hv⟩),
        card_erase_of_mem hu]
      omega
    have he' : B.card % 2 = 0 := by omega
    obtain ⟨p, hp, hsafe⟩ := pair_safely B R he'
      (fun x hx => hirr x (hsub hx))
      (fun x hx y hy => hs x (hsub hx) y (hsub hy))
      (fun x hx y hy z hz => huniq x (hsub hx) y (hsub hy) z (hsub hz)) hfree'
    let f := fun x => if x = u then v else if x = v then u else p x
    have fu : f u = v := by simp [f]
    have fv : f v = u := by simp [f, hvu]
    have fb : ∀ x ∈ B, f x = p x := by
      intro x hx
      simp [f, (mem_erase.mp hx).1, (mem_erase.mp (mem_of_mem_erase hx)).1]
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      by_cases hxu : x = u
      · rw [hxu, fu, fv]
        exact ⟨hv, hvu, rfl⟩
      by_cases hxv : x = v
      · rw [hxv, fv, fu]
        exact ⟨hu, hvu.symm, rfl⟩
      have hxb : x ∈ B := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩
      obtain ⟨hpx, hne, hpp⟩ := hp x hxb
      rw [fb x hxb, fb _ hpx]
      exact ⟨hsub hpx, hne, hpp⟩
    · intro A ha hne hclosed
      by_cases hua : u ∈ A
      · exact ⟨u, hua, fun y hy => huf y (ha hy)⟩
      have hva : v ∉ A := fun h => hua (fv ▸ hclosed v h)
      have hab : A ⊆ B := fun x hx => mem_erase.mpr ⟨fun h => hva (h ▸ hx),
        mem_erase.mpr ⟨fun h => hua (h ▸ hx), ha hx⟩⟩
      exact hsafe A hab hne (fun x hx => fb x (hab hx) ▸ hclosed x hx)
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨id, by simp [PairsOn], by simp [Safe]⟩
termination_by T.card
decreasing_by
  change B.card < T.card
  have := card_pos.mpr hn
  omega

end LinearArboricity.Dense
