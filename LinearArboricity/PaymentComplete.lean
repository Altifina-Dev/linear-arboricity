import LinearArboricity.PaymentSites

/-! Complete a partial pairing on an even number of ports.
The extra pairs represent the temporary connections. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {k : ℕ}

namespace Ports

variable {U : Type u} [Fintype U] {G : SimpleGraph U}

omit [Fintype U] in
lemma complete (h : ∀ x y z, G.Adj x y → G.Adj x z → y = z) (T : Finset U)
    (he : T.card % 2 = 0) : ∃ p, Dense.PairsOn T p ∧
      ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → p x = y := by
  by_cases hn : ∃ x ∈ T, ∃ y ∈ T, G.Adj x y
  · obtain ⟨x,hx,y,hy,hd⟩ := hn
    let B := (T.erase x).erase y
    have hc : B.card = T.card - 2 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨hd.ne.symm,hy⟩),card_erase_of_mem hx]
      omega
    obtain ⟨p,hp,ha⟩ := complete h B (by omega)
    let f := fun u => if u = x then y else if u = y then x else p u
    have fx : f x = y := by simp [f]
    have fy : f y = x := by simp [f,hd.ne.symm]
    have fb (u : U) (hu : u ∈ B) : f u = p u := by
      simp [f,(mem_erase.mp hu).1,(mem_erase.mp (mem_of_mem_erase hu)).1]
    have hs : B ⊆ T := fun _ hu => mem_of_mem_erase (mem_of_mem_erase hu)
    refine ⟨f,fun u hu => ?_,fun u hu v hv huv => ?_⟩
    · by_cases h₁ : u = x
      · rw [h₁,fx,fy]
        exact ⟨hy,hd.ne.symm,rfl⟩
      by_cases h₂ : u = y
      · rw [h₂,fy,fx]
        exact ⟨hx,hd.ne,rfl⟩
      have hb : u ∈ B := mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hu⟩⟩
      obtain ⟨hpu,hne,hpp⟩ := hp u hb
      rw [fb u hb,fb _ hpu]
      exact ⟨hs hpu,hne,hpp⟩
    · by_cases h₁ : u = x
      · subst u
        exact fx.trans (h _ _ _ hd huv)
      by_cases h₂ : u = y
      · subst u
        exact fy.trans (h _ _ _ hd.symm huv)
      have hb : u ∈ B := mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hu⟩⟩
      rw [fb u hb]
      refine ha u hb v (mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hv⟩⟩) huv
      · rintro rfl
        exact h₁ (h _ _ _ huv.symm hd.symm)
      · rintro rfl
        exact h₂ (h _ _ _ huv.symm hd)
  · obtain ⟨p,hp,_⟩ := Dense.pair_safely T (fun _ _ => False) he
      (by simp) (by simp) (by simp) (fun ⟨x,hx⟩ => ⟨x,hx,by simp⟩)
    exact ⟨p,hp,fun x hx y hy hd => (hn ⟨x,hx,y,hy,hd⟩).elim⟩
termination_by T.card
decreasing_by
  change B.card < T.card
  have := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
  omega

lemma extend (h : ∀ x y z, G.Adj x y → G.Adj x z → y = z)
    {p : U → U} (hp : Pairing p) :
    ∃ q, Pairing q ∧ ∀ x y, G.Adj x y → q x = y := by
  obtain ⟨q,hq,hw⟩ := complete h univ (hp.even (fun _ _ => mem_univ _))
  exact ⟨q,⟨fun x => (hq x (mem_univ _)).2.2,fun x => (hq x (mem_univ _)).2.1⟩,
    fun x y => hw x (mem_univ _) y (mem_univ _)⟩

end Ports
end LinearArboricity.Payment
