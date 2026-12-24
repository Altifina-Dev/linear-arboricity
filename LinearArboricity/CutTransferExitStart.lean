import LinearArboricity.PaymentExits
import LinearArboricity.WaitingWitness

/-!
From a vertex with a single tag and no returning direction to an
actual exit. If the two ends of a path have the same location, the
two copies are distinct and only one can carry a tag of this family.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Outlet
open Payment Payment.Ends Cycles.StageRanks Directions Scale

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {d k : ℕ} {F : Fin k → SimpleGraph V}
    {R : I → Fin k → V → Finset (Tip F)} {t : I → Fin k → V → ℕ} {j : Fin k}
    {A : Finset I} {v u : V} {x y : Tip F} {l : I}

noncomputable def occupied (t : I → Fin k → V → ℕ) (j : Fin k) (A : Finset I) :=
  univ.filter fun v ↦ 0 < ∑ i ∈ A, t i j v

noncomputable def starts (F : Fin k → SimpleGraph V) (t : I → Fin k → V → ℕ)
    (j : Fin k) (A : Finset I) (d : ℕ) :=
  univ.filter fun v ↦ (∑ i ∈ A, t i j v) = 1 ∧
    ∀ u, (F j).Adj v u → ¬ Returning (F j) (occupied t j A) (window d) v u

structure Marking (F : Fin k → SimpleGraph V) (R : I → Fin k → V → Finset (Tip F))
    (t : I → Fin k → V → ℕ) : Prop where
  sites : Sites (mates F) R
  place : ∀ i j v, ∀ x ∈ R i j v, x.1 = j ∧ x.2.1 = v
  sub : ∀ i j v, (R i j v).card ≤ t i j v

omit [Fintype I] in
lemma Marking.located (m : Marking F R t) (h : inside R j A y) :
    y.2.1 ∈ occupied t j A := by
  obtain ⟨i,hi,v,hv⟩ := h
  obtain rfl : v = y.2.1 := (m.place _ _ _ _ hv).2.symm
  exact mem_filter.mpr ⟨mem_univ _,(card_pos.mpr ⟨y,hv⟩).trans_le
    ((m.sub i j _).trans (single_le_sum (f := fun i ↦ t i j y.2.1) (fun _ _ ↦ Nat.zero_le _) hi))⟩

omit [Fintype I] in
lemma Marking.one (m : Marking F R t) (hx : inside R j A x) (hy : inside R j A y)
    (hs : x.2.1 ∈ starts F t j A d) (he : x.2.1 = y.2.1) : x = y := by
  let L := A.biUnion fun i ↦ R i j x.2.1
  have hc : L.card ≤ 1 :=
    card_biUnion_le.trans ((sum_le_sum (fun i _ ↦ m.sub i j _)).trans (mem_filter.mp hs).2.1.le)
  obtain ⟨i,hi,w,hw⟩ := hx
  obtain ⟨a,ha,u,hu⟩ := hy
  obtain rfl : w = x.2.1 := (m.place _ _ _ _ hw).2.symm
  obtain rfl : u = x.2.1 := (m.place _ _ _ _ hu).2.symm.trans he.symm
  exact card_le_one.mp hc _ (mem_biUnion.mpr ⟨i,hi,hw⟩) _ (mem_biUnion.mpr ⟨a,ha,hu⟩)

lemma short_return {Y : Type*} {G : SimpleGraph Y} {a b : Y} {S : Finset Y} {m : ℕ}
    (hn : a ≠ b) (hb : b ∈ S) (p : G.Walk a b) (hp : p.IsPath) (hl : p.length ≤ m) :
    ∃ c, G.Adj a c ∧ Returning G S m a c := by
  cases p with
  | nil => exact (hn rfl).elim
  | cons h q => exact ⟨_,h,b,hb,h,q,hp,hl⟩

lemma path_member {Y : Type*} {e : Sym2 Y} {B : Finset (Sym2 Y)} {y : Y}
    (he : e ∈ B) (hy : y ∈ e) : y ∈ pathEnds B :=
  mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hy⟩

omit [Fintype I] in
lemma Marking.long (m : Marking F R t) (hx : inside R j A x) (hy : inside R j A y)
    (hs : x.2.1 ∈ starts F t j A d) (he : (mates F).Adj x y) :
    Long F d s(x,y) := by
  have hx' : x.1 = j := by
    obtain ⟨_,_,_,hv⟩ := hx
    exact (m.place _ _ _ _ hv).1
  have hr : (F j).Reachable x.2.1 y.2.1 :=
    (congrArg (fun l ↦ (F l).Reachable x.2.1 y.2.1) hx').mp he.2.2
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hn : x.2.1 ≠ y.2.1 := fun hh ↦ he.ne (m.one hx hy hs hh)
  have hl : window d ≤ p.length := by
    by_contra! h
    obtain ⟨w,hw,h'⟩ := short_return hn (m.located hy) p hp h.le
    exact (mem_filter.mp hs).2.2 w hw h'
  refine ⟨_,x,by simp,j,hx',_,_,p.take (window d),Reachable.rfl,?_,?_,rfl⟩
  · rw [Walk.isPath_def,Walk.take_support_eq_support_take_succ]
    exact (p.isPath_def.mp hp).take
  · rw [Walk.take_length,inf_eq_left.mpr hl]

omit [Fintype V] [Fintype I] in
lemma exit_of_pair {Y B : Type*} [Fintype Y] [Fintype B] {G : SimpleGraph Y}
    {U : I → Fin k → B → Finset Y} {L : Sym2 Y → Prop} {a b : Y}
    (he : G.Adj a b) (ha : inside U j A a) (hh : inside U j A b → L s(a,b)) :
    a ∈ pathEnds (Cycles.StageRanks.exits G U L j A) := by
  refine path_member (e := s(a,b)) ?_ (by simp)
  refine mem_filter.mpr ⟨mem_edgeFinset.mpr he,⟨a,by simp,ha⟩,?_⟩
  by_cases hu : inside U j A b
  · exact Or.inl (hh hu)
  · exact Or.inr ⟨b,by simp,hu⟩

omit [Fintype I] in
lemma Marking.exits (m : Marking F R t) (hx : inside R j A x)
    (hs : x.2.1 ∈ starts F t j A d) :
    x ∈ pathEnds (Cycles.StageRanks.exits (mates F) R (Long F d) j A) := by
  have hh : x ∈ (mates F).support := by
    obtain ⟨i,_,v,hv⟩ := hx
    exact m.sites.support i j v x hv
  obtain ⟨y,hy⟩ := hh
  exact exit_of_pair hy hx (fun hu ↦ m.long hx hu hs hy)

end LinearArboricity.Terminal.Outlet
