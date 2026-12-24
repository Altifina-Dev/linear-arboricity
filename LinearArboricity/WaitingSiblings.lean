import LinearArboricity.WaitingForest
import LinearArboricity.WaitingTrails

/-! Pairing sibling edges so that both sides of any retained tree edge
can contain an allowed defect. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal
open Signs

variable {V E : Type*} {g : Ends E V} {A U : Finset V} {S F : Finset E}

structure Pairing (F : Finset E) (p : E → V) (m : E → E) : Prop where
  inside : ∀ i ∈ F, m i ∈ F
  partner : ∀ i ∈ F, p (m i) = p i
  twice : ∀ i ∈ F, m (m i) = i
  outside : ∀ i ∉ F, m i = i
  single : ∀ i ∈ F, ∀ j ∈ F, m i = i → m j = j → p i = p j → i = j

theorem pair_children (F : Finset E) (p : E → V) : ∃ m, Pairing F p m := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ p i = p j
    · obtain ⟨i,hi,j,hj,hij,hp⟩ := h
      let S := (F.erase i).erase j
      obtain ⟨m,a⟩ := ih S ((erase_ssubset (mem_erase.mpr ⟨hij.symm,hj⟩)).trans
        (erase_ssubset hi))
      let f x := if x = i then j else if x = j then i else m x
      have fi : f i = j := by simp [f]
      have fj : f j = i := by simp [f,hij.symm]
      have fe (x) (hx : x ∈ S) : f x = m x := by
        simp [S] at hx
        simp [f,hx.1,hx.2.1]
      have split (x) (hx : x ∈ F) : x = i ∨ x = j ∨ x ∈ S := by
        by_cases he : x = i
        · exact .inl he
        by_cases he' : x = j
        · exact .inr (.inl he')
        · exact .inr (.inr (mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hx⟩⟩))
      have hs (x) (hx : x ∈ F) (he : f x = x) : x ∈ S := by
        rcases split x hx with rfl | rfl | hx
        · exact False.elim (hij (he.symm.trans fi))
        · exact False.elim (hij (fj.symm.trans he))
        · exact hx
      refine ⟨f,?_,?_,?_,?_,?_⟩
      · intro x hx
        rcases split x hx with rfl | rfl | hx
        · rwa [fi]
        · rwa [fj]
        · rw [fe _ hx]
          exact (mem_erase.mp (mem_erase.mp (a.inside _ hx)).2).2
      · intro x hx
        rcases split x hx with rfl | rfl | hx
        · rw [fi, hp]
        · rw [fj, hp]
        · rw [fe _ hx]
          exact a.partner _ hx
      · intro x hx
        rcases split x hx with rfl | rfl | hx
        · rw [fi, fj]
        · rw [fj, fi]
        · rw [fe _ hx, fe _ (a.inside _ hx)]
          exact a.twice _ hx
      · intro x hx
        have h1 : x ≠ i := by rintro rfl; contradiction
        have h2 : x ≠ j := by rintro rfl; contradiction
        simp [f,h1,h2,a.outside x (by simp [S,hx])]
      · intro x hx y hy hx' hy' he
        have hsx := hs _ hx hx'
        have hsy := hs _ hy hy'
        exact a.single _ hsx _ hsy ((fe _ hsx).symm.trans hx') ((fe _ hsy).symm.trans hy') he
    · refine ⟨id, fun _ hi => hi, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      intro i hi j hj _ _ he
      exact of_not_not fun hn => h ⟨i,hi,j,hj,hn,he⟩

end LinearArboricity.Terminal
