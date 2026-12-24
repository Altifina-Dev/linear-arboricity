import LinearArboricity.PaymentRoute

/-! All old ends at a saturated vertex are assigned. In particular
a permanent end cannot occur on a cycle of the finished color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

namespace Ends

noncomputable def tips {k : ℕ} (F : Fin k → SimpleGraph V) (j : Fin k) (v : V) :=
  univ.image (fun a : Fin (2 - (F j).degree v) => (⟨j,v,a⟩ : Tip F))

lemma tips_card {k : ℕ} (F : Fin k → SimpleGraph V) (j : Fin k) (v : V) :
    (tips F j v).card = 2 - (F j).degree v := by
  simp [tips,card_image_of_injective _ (show Function.Injective
    (fun a : Fin (2 - (F j).degree v) => (⟨j,v,a⟩ : Tip F)) from fun _ _ h => by simpa using h)]

lemma mem_tips {k : ℕ} {F : Fin k → SimpleGraph V} {j : Fin k} {v : V} {x : Tip F} :
    x ∈ tips F j v ↔ x.1 = j ∧ x.2.1 = v := by
  constructor
  · intro hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact mem_image.mpr ⟨x.2.2,mem_univ _,rfl⟩

end Ends

attribute [local instance 2500] Nibble.pointDec

namespace Route

variable (r : Route z R) {k : b.Ink i}
include r

lemma assigned_at (v : V) (hv : (r.after k).degree v = 2) :
    (univ.biUnion fun j => R j k v) = Ends.tips c.F k v := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact Ends.mem_tips.mpr (r.assigned.place _ _ _ _ hj)
  · have hd : ((univ : Finset b.BodyID) : Set b.BodyID).PairwiseDisjoint (fun j => R j k v) :=
      fun j _ l _ hn => disjoint_left.mpr fun x h₁ h₂ =>
        hn (r.assigned.sites.unique _ _ _ _ _ _ _ h₁ h₂).1
    rw [Ends.tips_card,card_biUnion hd]
    have he := degree_batch c.F r.J k v
    change (filled c.F r.J k).degree v = 2 at hv
    simp_rw [r.joins.counts] at he
    simp_rw [r.assigned.card]
    omega

lemma saturated_tip {x : Ends.Tip c.F} (hk : x.1 = k) (hv : (r.after k).degree x.2.1 = 2) :
    ∃ j, x ∈ R j k x.2.1 := by
  have hh : x ∈ Ends.tips c.F k x.2.1 := Ends.mem_tips.mpr ⟨hk,rfl⟩
  rw [← r.assigned_at _ hv] at hh
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
  exact ⟨j,hj⟩

lemma old_le (k : b.Ink i) : c.F k ≤ r.after k := fun _ _ h => Or.inl h

lemma follows {x y : Ends.Tip c.F} (hk : x.1 = k)
    (hx : (r.after k).degree x.2.1 = 2)
    (he : (Ends.mates c.F ⊔ StageRanks.links r.P).Adj x y) :
    y.1 = k ∧ (r.after k).Reachable x.2.1 y.2.1 := by
  rcases he with he | he
  · have hh : (c.F k).Reachable x.2.1 y.2.1 :=
      (congrArg (fun j => (c.F j).Reachable x.2.1 y.2.1) hk).mp he.2.2
    exact ⟨he.2.1.symm.trans hk,hh.mono (r.old_le k)⟩
  obtain ⟨j,hj⟩ := r.saturated_tip hk hx
  obtain ⟨v,hv,hadj⟩ := r.stage.link_site r.post hj he
  obtain ⟨hy,hv'⟩ := r.assigned.place _ _ _ _ hv
  subst v
  have hh : (first r.P R j k).Adj x.2.1 y.2.1 := ⟨hadj.ne,x,hj,y,hv,he⟩
  exact ⟨hy,(show (r.after k).Adj x.2.1 y.2.1 from
    Or.inr ⟨j,mem_univ _,Or.inl hh⟩).reachable⟩

lemma leaf {x : Ends.Tip c.F} (hx : (Ends.mates c.F ⊔ StageRanks.links r.P).degree x < 2) :
    ¬ Sum.inr x ∈ r.P.biUnion Nibble.vertices := by
  intro hh
  obtain ⟨y,hy⟩ := r.stage.link_used.mp hh
  obtain ⟨j,hj⟩ := (StageRanks.links_mem r.stage.subset s(x,y)).mp hy
  have he : ¬(Ends.mates c.F).Adj x y :=
    (Nibble.mem_triples.mp (r.stage.subset hj)).1.2.1
  obtain ⟨w,hw⟩ := (card_pos.mp (show 0 < ((Ends.mates c.F).neighborFinset x).card by
    rw [card_neighborFinset_eq_degree,Ends.degree c.split.degree]; decide))
  have hs : ({w,y} : Finset (Ends.Tip c.F)) ⊆
      (Ends.mates c.F ⊔ StageRanks.links r.P).neighborFinset x := by
    intro v hv
    rw [mem_neighborFinset]
    have h₁ := (mem_neighborFinset _ _ _).mp hw
    rcases mem_insert.mp hv with rfl | hv
    · exact Or.inl h₁
    · rw [mem_singleton.mp hv]
      exact Or.inr hy
  have hw' : w ≠ y := by rintro rfl; exact he ((mem_neighborFinset _ _ _).mp hw)
  have := card_le_card hs
  rw [card_pair hw',card_neighborFinset_eq_degree] at this
  omega

end Route
end LinearArboricity.Payment
