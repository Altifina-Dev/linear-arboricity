import LinearArboricity.WaitingExtend

/-! A longest passage containing an edge cannot be continued in
either direction once the long-passage tests have succeeded. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j m l : ℕ} {e : Sym2 V}

def reverse (P : Sequence G) : Sequence G where
  len := P.len
  atV := P.turn true
  adj := P.adjacent true
  simple := fun _ _ hi hi' hj he => P.distinct hi hi' hj he

lemma reverse_pass (hp : P.passage π x) : P.reverse.passage π x :=
  fun _ hi hi' => paired_at hp hi hi' true

lemma reverse_hit (hp : P.hit e) : P.reverse.hit e := by
  obtain ⟨i,hi,rfl⟩ := hp
  refine ⟨P.len-(i+1),show _ < P.len by omega,?_⟩
  change s(P.atV (P.len-(P.len-(i+1))),P.atV (P.len-(P.len-(i+1)+1))) =
    s(P.atV i,P.atV (i+1))
  rw [show P.len-(P.len-(i+1))=i+1 by omega,show P.len-(P.len-(i+1)+1)=i by omega,
    Sym2.eq_swap]

def Stops (P : Sequence G) (π : Continuation V A) (x : V → A) :=
  ∀ v, G.Adj (P.atV P.len) v →
    ¬ π.link (P.atV P.len) (x (P.atV P.len)) (P.atV (P.len-1)) v

structure Longest (P : Sequence G) (π : Continuation V A) (x : V → A)
    (m : ℕ) (e : Sym2 V) : Prop where
  meets : P.hit e
  short : P.len ≤ m
  fits : P.passage π x
  maximal : ∀ Q : Sequence G, Q.hit e → Q.len ≤ m → Q.passage π x → Q.len ≤ P.len

lemma Longest.reverse (h : Longest P π x m e) : Longest P.reverse π x m e :=
  ⟨reverse_hit h.meets,h.short,reverse_pass h.fits,h.maximal⟩

lemma Longest.stops (h : Longest P π x m e) (hc : Clear G π x l m)
    (hb : ∀ R : Sequence G, R.len = m → ¬ R.passage π x) : P.Stops π x := by
  obtain ⟨i,hi,he⟩ := h.meets
  have hm : P.len < m := lt_of_le_of_ne h.short (fun h' => hb P h' h.fits)
  intro v hv hu
  obtain ⟨Q,hq,hq',_,hh⟩ := hc.extend h.fits (by omega) hm hv hu
  have hx : Q.hit e := by
    refine ⟨i,by omega,?_⟩
    rw [edge,hh _ hi.le,hh _ hi]
    exact he
  have := h.maximal Q hx (by omega) hq'
  omega

lemma longest (π : Continuation V A) (x : V → A) (hm : 0 < m)
    (he : e ∈ G.edgeSet) : ∃ P : Sequence G, Longest P π x m e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    let T := (range (m+1)).filter fun k =>
      ∃ P : Sequence G, P.hit s(u,v) ∧ P.len = k ∧ P.passage π x
    let P : Sequence G := ⟨1,fun i => if i=0 then u else v,by
      intro i hi
      have hh : G.Adj u v := he
      simp [show i=0 by omega,hh],by intro i j hi hi' _ _; omega⟩
    have hu : T.Nonempty := by
      refine ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),P,⟨0,show 0 < 1 by decide,rfl⟩,rfl,?_⟩⟩
      intro i hi hi'
      change i < 1 at hi'
      omega
    obtain ⟨hv,P,hp,hl,hh⟩ := mem_filter.mp (max'_mem T hu)
    refine ⟨P,hp,hl.trans_le (Nat.le_of_lt_succ (mem_range.mp hv)),hh,?_⟩
    intro Q hq hl' ht
    rw [hl]
    exact le_max' T _ (mem_filter.mpr ⟨mem_range.mpr (by omega),Q,hq,rfl,ht⟩)

end LinearArboricity.Terminal.Sequence
