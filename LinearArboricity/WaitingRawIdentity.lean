import LinearArboricity.WaitingClasses

/-! Give each real edge the identity of its maximal passage. The
raw identity is constant on paired positions. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Trace

variable {V A F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {m l : ℕ} {e f : Sym2 V}
    {B : Board G F}

def rawClass (G : SimpleGraph V) (π : Continuation V A) (x : V → A)
    (e : Sym2 V) := fun f => f ∈ G.edgeSet ∧ Together G π x e f

noncomputable def pick (e : Sym2 V) (P : Sym2 V → Prop) : Sym2 V :=
  if h : ∃ f, P f then h.choose else e

noncomputable def rawId (G : SimpleGraph V) (π : Continuation V A) (x : V → A)
    (e : Sym2 V) := pick e (rawClass G π x e)

lemma id_mem (he : e ∈ G.edgeSet) : rawClass G π x e (rawId G π x e) := by
  have hh : ∃ f, rawClass G π x e f := ⟨e,he,fun _ _ => Iff.rfl⟩
  rw [rawId,pick,dif_pos hh]
  exact hh.choose_spec

lemma id_eq (hf : f ∈ G.edgeSet) (h : Together G π x e f) :
    rawId G π x e = rawId G π x f := by
  have heq : rawClass G π x e = rawClass G π x f := by
    funext j
    apply propext
    exact and_congr_right fun _ =>
      ⟨fun h' S hs => (h S hs).symm.trans (h' S hs),
       fun h' S hs => (h S hs).trans (h' S hs)⟩
  have hh : ∃ j, rawClass G π x f j := ⟨f,hf,fun _ _ => Iff.rfl⟩
  unfold rawId
  rw [heq,pick,pick,dif_pos hh,dif_pos hh]

lemma one_id {u v w : V} (hu : G.Adj u v) (hw : G.Adj v w)
    (h : π.link v (x v) u w) : rawId G π x s(u,v) = rawId G π x s(v,w) := by
  refine id_eq hw ?_
  intro S hs
  refine ⟨hs u v w hu hw h,?_⟩
  rw [Sym2.eq_swap,Sym2.eq_swap (a := u)]
  exact hs w v u hw.symm hu.symm (π.sym _ _ _ _ h)

def blank (v : V) : Sequence G :=
  ⟨0,fun _ => v,fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Clear.raw (h : Clear G π x l m) (hm : 0 < m)
    (hb : ∀ R : Sequence G, R.len = m → ¬ R.passage π x)
    (hs : ∀ u v w, π.link v (x v) u w → ∀ (z : F → Bool) d,
      z (B.sign s(u,v)) = B.need d s(u,v) → z (B.sign s(v,w)) ≠ B.need d s(v,w)) :
    ∃ R : Raw B (Sym2 V) A l m, R.id = rawId G π x ∧ R.rule = π ∧ R.choice = x := by
  have hp (e : Sym2 V) : ∃ P : Sequence G, P.len ≤ m ∧ P.passage π x ∧
      (e ∈ G.edgeSet → Longest P π x m e) := by
    by_cases he : e ∈ G.edgeSet
    · obtain ⟨P,hP⟩ := longest π x hm he
      exact ⟨P,hP.short,hP.fits,fun _ => hP⟩
    · induction e using Sym2.inductionOn with
      | _ u v =>
        exact ⟨blank u,Nat.zero_le _,fun _ _ hv => False.elim (Nat.not_lt_zero _ hv),
          fun h => False.elim (he h)⟩
  choose route hr using hp
  refine ⟨⟨π,x,rawId G π x,route,fun e => (hr e).1,fun e => (hr e).2.1,?_,
    h.avoids,hs⟩,rfl,rfl,rfl⟩
  intro e he
  obtain ⟨hu,hv⟩ := id_mem (π := π) (x := x) he
  exact (((hr _).2.2 hu).class_iff h hb).mpr (fun S hs => (hv S hs).symm)

end LinearArboricity.Terminal.Sequence
