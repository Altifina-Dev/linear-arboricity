import LinearArboricity.PaymentEnds

/-! Assign each unpaid tag to an end of an actual path of the split.
End capacity and the disjointness of all token copies are simultaneous. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {k : ℕ}

namespace Ends

variable {F : Fin k → SimpleGraph V} {I : Type u} [Fintype I]

lemma assign (t : I → Fin k → V → ℕ) (h : ∀ j v, (F j).degree v + ∑ i, t i j v ≤ 2) :
    ∃ R : I → Fin k → V → Finset (Tip F),
      Sites (mates F) R ∧ (∀ i j v, (R i j v).card = t i j v) ∧
      (∀ i j v, ∀ x ∈ R i j v, x.1 = j ∧ x.2.1 = v) := by
  let L (j : Fin k) (v : V) := Σ i, Fin (t i j v)
  have he (j : Fin k) (v : V) : Nonempty (L j v ↪ Fin (2 - (F j).degree v)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [L,Fintype.card_sigma,Fintype.card_fin]
    have := h j v
    omega
  let e (j : Fin k) (v : V) := Classical.choice (he j v)
  let a (i : I) (j : Fin k) (v : V) (w : Fin (t i j v)) : Tip F := ⟨j,v,e j v ⟨i,w⟩⟩
  let R (i : I) (j : Fin k) (v : V) := univ.image (a i j v)
  have hc (i : I) (j : Fin k) (v : V) : (R i j v).card = t i j v := by
    have hh : Function.Injective (a i j v) := by
      intro x y heq
      have hh : e j v ⟨i,x⟩ = e j v ⟨i,y⟩ := by simpa [a] using heq
      exact eq_of_heq (Sigma.mk.inj ((e j v).injective hh)).2
    exact (card_image_of_injective _ hh).trans (by simp)
  have hd (j : Fin k) (v : V) : (F j).degree v ≤ 2 :=
    (Nat.le_add_right _ _).trans (h j v)
  have hl (i : I) (j : Fin k) (v : V) (x : Tip F) (hx : x ∈ R i j v) :
      x.1 = j ∧ x.2.1 = v := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨rfl,rfl⟩
  refine ⟨R,⟨fun x => (degree hd x).le,fun i j v x _ =>
    ((mates F).degree_pos_iff_mem_support _).mp (by rw [degree hd]; decide),
    fun i j v => ?_,fun i j v l m u x hx hy => ?_⟩,hc,hl⟩
  · rw [hc]
    exact (single_le_sum (f := fun a => t a j v) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans ((Nat.le_add_left _ _).trans (h j v))
  · obtain ⟨rfl,rfl⟩ : j = m ∧ v = u :=
      ⟨(hl i j v x hx).1.symm.trans (hl l m u x hy).1,
       (hl i j v x hx).2.symm.trans (hl l m u x hy).2⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,heq⟩ := mem_image.mp hy
    have hh : e j v ⟨l,z⟩ = e j v ⟨i,y⟩ := by simpa [a] using heq
    exact ⟨(congrArg Sigma.fst ((e j v).injective hh)).symm,rfl,rfl⟩

end Ends

variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}

namespace Moves

variable (z : Moves c W)

abbrev Places (c : ColorsAt b i s A) := b.BodyID → b.Ink i → V → Finset (Ends.Tip c.F)

structure Assigned (R : Places c) : Prop where
  sites : Sites (Ends.mates c.F) R
  card : ∀ j k v, (R j k v).card = Job.tokens z.p z.x j k v
  place : ∀ j k v, ∀ x ∈ R j k v, x.1 = k ∧ x.2.1 = v

lemma assign : ∃ R : Places c, z.Assigned R := by
  obtain ⟨R,hr,hc,hp⟩ := Ends.assign (F := c.F) (Job.tokens z.p z.x)
    (fun k v => (Nat.add_le_add_left (sum_le_sum
      (fun j _ => (z.paid.toChosen.available j k v).1)) _).trans (c.split.capacity k v))
  exact ⟨R,hr,hc,hp⟩

end Moves
end LinearArboricity.Payment
