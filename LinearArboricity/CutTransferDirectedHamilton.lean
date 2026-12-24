import LinearArboricity.CutTransferKitEnds
import LinearArboricity.CutTransferKitRoute
import LinearArboricity.CutTransferBackward

/-! The directed Hamilton cycle lemma in §11.1. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

open Zones Quad

variable {U : Type*} {E : U → U → Prop} {ζ t : ℝ} {T : Zone ζ → Finset U} {k : ℕ}

theorem shift_surjective {n : ℕ} (hn : 2 ≤ n) (s : Bool) (j : Fin n) :
    ∃ i : Fin n, wrap hn (shift s i.val) = j := by
  let w : ℕ := if s then 1 else 2
  have hw : w ≤ n := by unfold w; split <;> omega
  have he (m : ℕ) : shift s m = m+w := by cases s <;> rfl
  refine ⟨wrap hn (j.val + n - w), Fin.ext ?_⟩
  rw [he]
  change ((j.val+n-w)%n + w)%n = j.val
  rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

namespace Kit

variable (d : Kit E T k) (s : Fin k → Bool)

noncomputable def matching : Finset (U × U) :=
  univ.image fun p : Σ i, Fin (d.dim i) ↦ (d.input p.1 p.2,d.mate s p.1 p.2)

theorem mate_mem (i : Fin k) (j : Fin (d.dim i)) :
    (d.input i j, d.mate s i j) ∈ d.matching s :=
  mem_image.mpr ⟨⟨i,j⟩,mem_univ _,rfl⟩

theorem mate_in (i : Fin k) (j : Fin (d.dim i)) :
    ∃ v, (v, d.output i j) ∈ d.matching s := by
  obtain ⟨u,hu⟩ := shift_surjective (d.two i) (s i) j
  have hh := d.mate_mem s i u
  rw [mate,hu] at hh
  exact ⟨_,hh⟩

theorem match_edges : Respects (d.matching s) E := by
  intro u v huv
  obtain ⟨⟨i,j⟩,_,hh⟩ := mem_image.mp huv
  rw [← (Prod.mk.inj hh).1,← (Prod.mk.inj hh).2]
  exact d.chosen s i j

theorem match_bound :
    Fintype.card (Fin (k+1)) + (d.matching s).card ≤ Fintype.card d.Idx := by
  rw [show Fintype.card d.Idx =
    Fintype.card (Fin (k+1)) + Fintype.card (Σ i, Fin (d.dim i)) from by simp [Idx, Index]]
  exact Nat.add_le_add_left (card_image_le.trans card_univ.le) _

theorem returned {S : Finset U} {r : ℕ} {Y : Fin r → Finset U}
    (R : ∀ j, exit T ≃ rowAt (exit T) (entry T) Y j)
    (hp : PartitionRows S (exit T) (entry T) Y)
    (hx : ∀ u : exit T, (R 0 u : U) = u)
    (he : ∀ i ≤ r, ∀ u : exit T, E (R i u) (R (i+1) u))
    (hs : ∀ u : U, u ∈ S ∪ exit T ∪ entry T ↔
      ∃ b : exit T, ∃ i : Fin (r+2), (R i b : U) = u) :
    ∃ (p : Perm (Fin (k+1))) (B : Finset (U × U)), Passage E S (fun i ↦ d.stop i) (fun i ↦ d.start (p i)) B ∧
      B.card ≤ S.card + Fintype.card (Fin (k+1)) := by
  have hr : rowAt (exit T) (entry T) Y (r+1) = entry T := by simp [rowAt]
  let e : rowAt (exit T) (entry T) Y (r+1) ≃ entry T :=
    { toFun := fun x ↦ ⟨x,hr.le x.property⟩
      invFun := fun y ↦ ⟨y,hr.ge y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let p := ((d.stop.trans (R (r+1))).trans e).trans d.start.symm
  have hf i : (R (r+1) (d.stop i) : U) = d.start (p i) := by
    exact congrArg Subtype.val (d.start.apply_symm_apply (e (R (r+1) (d.stop i)))).symm
  refine ⟨p, backward (k := r) (fun i j ↦ (R j (d.stop i) : U)) (fun _ ↦ hx _) hf
    (fun i j hj ↦ he _ hj _) ?_ ?_⟩
  · intro u hu
    obtain ⟨b,i,hi⟩ := (hs u).mp (by simp [hu])
    obtain ⟨j,rfl⟩ := d.stop.surjective b
    exact ⟨j,i.val,Nat.le_of_lt_succ i.isLt,hi⟩
  · have hc (i : Fin r) : (Y i).card = Fintype.card (Fin (k+1)) := by
      have hh := Fintype.card_congr (d.stop.trans (R (i.val+1)))
      simpa [rowAt,i.isLt] using hh.symm
    have hu : S = univ.biUnion Y := by
      ext u
      rw [mem_biUnion]
      exact ⟨fun h ↦ let ⟨i,hi,_⟩ := hp.cover u h; ⟨i,mem_univ _,hi⟩,
        fun ⟨i,_,hi⟩ ↦ hp.inside i hi⟩
    rw [hu,card_biUnion]
    · simp [hc]
    intro i _ j _ hij
    exact disjoint_left.mpr fun u hi hj ↦ hij ((hp.cover u (hp.inside i hi)).unique hi hj)

theorem passages [Fintype U] [Nonempty U] (a : Zones E ζ t T) (h : ArcHypotheses E ζ t)
    (hm : Mixing ζ) :
    ∃ (S : Finset U) (A B : Finset (U × U)) (p : Perm (Fin (k+1))),
      Passage E S d.source d.dest A ∧ A.card + Fintype.card d.Idx ≤ S.card ∧
      Passage E Sᶜ (fun i ↦ d.stop i) (fun i ↦ d.start (p i)) B ∧
      B.card ≤ Sᶜ.card + Fintype.card (Fin (k+1)) := by
  obtain ⟨L,P,hp,_,r,Y,R,hr,hx,he,_,hs⟩ :=
    a.fill h hm (d.endpoints a) d.starting d.finishing
  obtain ⟨A,ha,hA⟩ := forward hp
  obtain ⟨p,B,hB⟩ := d.returned R hr hx he hs
  exact ⟨_,A,B,p,ha,hA,hB⟩

section Joining

variable [Fintype U] {A B : Finset (U × U)} {S : Finset U}
    {p : Perm (Fin (k+1))}

theorem join (ha : Passage E S d.source d.dest A)
    (hA : A.card + Fintype.card d.Idx ≤ S.card)
    (hb : Passage E Sᶜ (fun i ↦ d.stop i) (fun i ↦ d.start (p i)) B)
    (hB : B.card ≤ Sᶜ.card + Fintype.card (Fin (k+1))) : Hamilton E := by
  obtain ⟨s,hs⟩ := d.route p
  let M := A ∪ B ∪ d.matching s
  have h₁ : A ⊆ M := subset_union_left.trans subset_union_left
  have h₂ : B ⊆ M := subset_union_right.trans subset_union_left
  have h₃ : d.matching s ⊆ M := subset_union_right
  have ho (j : d.Idx) : ∃ v, (d.dest j,v) ∈ M := by
    unfold dest
    rcases wire d.two j with i | ⟨i,u⟩
    · obtain ⟨v,hv⟩ := hb.start i
      exact ⟨v,h₂ hv⟩
    · exact ⟨_,h₃ (d.mate_mem s i u)⟩
  have hi (j : d.Idx) : ∃ v, (v,d.source j) ∈ M := by
    rcases j with i | ⟨i,u⟩
    · obtain ⟨j,rfl⟩ := p.surjective i
      obtain ⟨v,hv⟩ := hb.finish j
      exact ⟨v,h₂ hv⟩
    · obtain ⟨v,hv⟩ := d.mate_in s i u
      exact ⟨v,h₃ hv⟩
  refine hamilton_of_arcs (A := M) ?_ ?_ ?_ ?_ ?_
  · have hh := d.match_bound s
    have hc := card_union_le A B
    have hm : M.card ≤ (A ∪ B).card + (d.matching s).card := card_union_le _ _
    have hs' := card_le_univ S
    rw [card_compl] at hB
    omega
  · intro x y hxy
    rcases mem_union.mp hxy with hh | hh
    · exact (mem_union.mp hh).elim (ha.respects x y) (hb.respects x y)
    · exact d.match_edges s x y hh
  · intro x
    by_cases hx : x ∈ S
    · rcases ha.out x hx with ⟨i,rfl⟩ | ⟨v,hv⟩
      · exact ho i
      · exact ⟨v,h₁ hv⟩
    · rcases hb.out x (mem_compl.mpr hx) with ⟨i,rfl⟩ | ⟨v,hv⟩
      · obtain ⟨v,hv⟩ := ha.start (.inl (p i))
        exact ⟨v,h₁ hv⟩
      · exact ⟨v,h₂ hv⟩
  · intro x
    by_cases hx : x ∈ S
    · rcases ha.into x hx with ⟨i,rfl⟩ | ⟨v,hv⟩
      · exact hi i
      · exact ⟨v,h₁ hv⟩
    · rcases hb.into x (mem_compl.mpr hx) with ⟨i,rfl⟩ | ⟨v,hv⟩
      · obtain ⟨j,hj⟩ := wire_onto d.two (.inl i)
        obtain ⟨v,hv⟩ := ha.finish j
        rw [dest,hj] at hv
        exact ⟨v,h₁ hv⟩
      · exact ⟨v,h₂ hv⟩
  · intro f hf
    have hfa : Constant A f := fun _ _ he ↦ hf _ _ (h₁ he)
    have hfb : Constant B f := fun _ _ he ↦ hf _ _ (h₂ he)
    have hc := hs f (ha.equal f hfa) (fun i j ↦ hf _ _ (h₃ (d.mate_mem s i j)))
      (hb.equal f hfb)
    have hh (u : U) : f u = f (d.start 0) := by
      by_cases hu : u ∈ S
      · obtain ⟨i,hi⟩ := ha.cover f hfa u hu
        exact hi.trans (hc i)
      · obtain ⟨i,hi⟩ := hb.cover f hfb u (mem_compl.mpr hu)
        exact hi.trans ((hb.equal f hfb i).trans (hc (.inl (p i))))
    exact fun x y ↦ (hh x).trans (hh y).symm

end Joining
end Kit
end LinearArboricity.Cut.Router

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} [Fintype U] {E : U → U → Prop} {ζ t : ℝ}

theorem ArcHypotheses.hamilton [Nonempty U] (h : ArcHypotheses E ζ t) (hm : Mixing ζ) :
    Router.Hamilton E := by
  obtain ⟨T, a⟩ := h.zones hm
  obtain ⟨k, ⟨d⟩⟩ := Router.kit a h hm
  obtain ⟨S, A, B, p, ha, hA, hb, hB⟩ := d.passages a h hm
  exact d.join (p := p) ha hA hb hB

theorem directed_hamilton (hn : exp 1000000 ≤ (Fintype.card U : ℝ))
    (hz : log (Fintype.card U) ≤ ζ) (ht : ζ^6000 ≤ t)
    (hi : Incoming E univ t (1/ζ^4)) (ho : Incoming (fun v u ↦ E u v) univ t (1/ζ^4))
    (hc : Expands (arcs E) (unitSide U) (unitSide U) (target ζ * t)) :
    ∃ p : Perm U, (∀ x, E x (p x)) ∧ ∀ x y, ∃ n : ℕ, (p^n) x = y := by
  have hp := (exp_pos _).trans_le hn
  letI : Nonempty U := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp)
  have hm : Mixing ζ := ⟨((Real.le_log_iff_exp_le hp).mpr hn).trans hz⟩
  exact ArcHypotheses.hamilton ⟨hm.base,hz,ht,hi,ho,hc⟩ hm

end LinearArboricity.Cut
