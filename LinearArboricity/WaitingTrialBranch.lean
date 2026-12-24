import LinearArboricity.WaitingSheetIndex

/-! A real-only trial component has many eligible edges. Follow
a branch with the fewest reachable clean vertices. Each time the
walk has a choice this number is at least halved. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Free.Slots

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s t l n d K : ℕ}
    {x y z : V} {T A : Finset V} {S : Finset (Sym2 V)}

def Branches (H : SimpleGraph V) (T : Finset V) :=
  ∀ x y, H.Adj x y → y ∉ T → 3 ≤ H.degree y

lemma advance (h : Core H) (hg : Girth H l) (hd : Branches H T)
    (hn : 2*n+2 ≤ l) (hx : H.Adj x y) (A : Finset V) :
    ∃ z, H.Adj y z ∧ x ≠ z ∧
      (if y ∈ T then 1 else 2) * (labels H A n y z).card ≤ (labels H A (n+1) x y).card := by
  obtain ⟨z,hz,hz'⟩ := h.next hx
  by_cases hy : y ∈ T
  · exact ⟨z,hz,hz',by rw [if_pos hy,one_mul]; exact card_le_card (hg.forward (by omega) hx.symm hz hz')⟩
  have hc : ¬ H.neighborFinset y ⊆ {x,z} := fun hh =>
    not_lt_of_ge ((card_le_card hh).trans card_le_two) (hd _ _ hx hy)
  obtain ⟨u,hu,hu'⟩ := not_subset.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hu'
  have hu := (mem_neighborFinset _ _ _).mp hu
  have hh : (labels H A n y z).card + (labels H A n y u).card ≤
      (labels H A (n+1) x y).card := by
    rw [← card_union_of_disjoint (hg.disjoint hn hz hu (Ne.symm hu'.2))]
    exact card_le_card (union_subset (hg.forward (by omega) hx.symm hz hz')
      (hg.forward (by omega) hx.symm hu (Ne.symm hu'.1)))
  rcases le_total (labels H A n y z).card (labels H A n y u).card with he|he
  · exact ⟨z,hz,hz',by rw [if_neg hy]; omega⟩
  · exact ⟨u,hu,Ne.symm hu'.1,by rw [if_neg hy]; omega⟩

lemma grow (h : Core H) (hg : Girth H l) (hd : Branches H T)
    (ha : Near H H A s) (hn : 2*n+2 ≤ l) (ht : 2*s+t ≤ n) (hx : H.Adj x y) :
    ∃ z, ∃ p : H.Walk y z, p.IsPath ∧ p.length = t ∧ x ∉ p.support ∧
      2^((p.support.toFinset \ T).card - 1) ≤ (labels H A n x y).card := by
  induction t generalizing n x y with
  | zero =>
    have hu := h.nonempty le_rfl hg (by omega) ha hx (by omega : 2*s ≤ n)
    refine ⟨y,.nil,by simp,rfl,by simp [hx.ne],?_⟩
    have hh : (([y].toFinset \ T).card) ≤ 1 := (card_le_card sdiff_subset).trans (by simp)
    rw [show (Walk.nil (u := y) : H.Walk y y).support = [y] by rfl,Nat.sub_eq_zero_of_le hh,pow_zero]
    exact card_pos.mpr hu
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,hu,hu',hb⟩ := advance h hg hd (by omega : 2*n+2 ≤ l) hx A
      obtain ⟨z,p,hp,hp',hp'',hc⟩ := ih (by omega : 2*n+2 ≤ l) (by omega) hu
      refine ⟨z,.cons hu p,hp.cons hp'',by simp [hp'],?_,?_⟩
      · rw [Walk.support_cons,List.mem_cons]
        rintro (he|he)
        · exact hx.ne he
        · have hh := hg.fork hu hx.symm hu'.symm (p.takeUntil x he)
            (fun h => hp'' (p.support_takeUntil_subset he h))
          have := p.length_takeUntil_le he
          omega
      · rw [Walk.support_cons,List.toFinset_cons]
        let U := p.support.toFinset \ T
        by_cases hy : y ∈ T
        · have he : insert y p.support.toFinset \ T = U := by
            ext v
            by_cases hv : v = y
            · subst v
              simp [U,hy]
            · simp [U,hv]
          rw [he]
          rw [if_pos hy,one_mul] at hb
          exact hc.trans hb
        · have he : insert y p.support.toFinset \ T = insert y U := by
            ext v
            by_cases hv : v = y
            · subst v
              simp [U,hy]
            · simp [U,hv]
          have h' := card_insert_le y U
          rw [he]
          rw [if_neg hy] at hb
          have hv : 2^(U.card-1+1) ≤ 2*(labels H A n y u).card := by
            rw [pow_succ']
            exact Nat.mul_le_mul_left _ hc
          exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (hv.trans hb)

end LinearArboricity.Terminal.Project
