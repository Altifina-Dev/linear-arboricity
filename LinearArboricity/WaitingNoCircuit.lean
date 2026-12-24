import LinearArboricity.WaitingSeeds

/-! Ordinary passages need only the cycle part of the avoidance
estimate. No extra condition on a near return is needed here. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Directions

variable {V A I : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j m h : ℕ} {v : V} {e : Sym2 V}
    {B : Finset (Sym2 V)} {large : V → Prop} {R : I → Finset (Sym2 V)}

def NoCircuit (G : SimpleGraph V) (π : Continuation V A) (x : V → A) (m : ℕ) :=
  ∀ P : Sequence G, P.passage π x → 0 < P.len → P.len ≤ m → P.atV 0 ≠ P.atV P.len

lemma NoCircuit.extend (h : NoCircuit G π x m) (hp : P.passage π x)
    (hn : 0 < P.len) (hm : P.len < m) (ha : G.Adj (P.atV P.len) v)
    (hu : π.link (P.atV P.len) (x (P.atV P.len)) (P.atV (P.len-1)) v) :
    ∃ Q : Sequence G, Q.len = P.len+1 ∧ Q.passage π x ∧ Q.atV Q.len = v ∧
      ∀ i, i ≤ P.len → Q.atV i = P.atV i := by
  refine extend_closed hp hn (h _ hp hn hm.le) ha hu ?_
  intro i hi hi' he
  have hh : i < P.len := lt_of_le_of_ne hi' (fun h => ha.ne (h ▸ he))
  let S := P.segment i P.len le_rfl
  have hl : S.len = P.len-i := rfl
  have ht : S.passage π x := segment_pass hp _
  have hx : S.atV S.len = P.atV P.len := by
    change P.atV (i+(P.len-i)) = P.atV P.len
    rw [show i+(P.len-i)=P.len by omega]
  have hy : S.atV (S.len-1) = P.atV (P.len-1) := by
    change P.atV (i+(P.len-i-1)) = P.atV (P.len-1)
    rw [show i+(P.len-i-1)=P.len-1 by omega]
  have hz (j) (hj : 0 < j) (hj' : j ≤ S.len) : S.atV j ≠ v := by
    intro he'
    have hh := P.simple i (i+j) hi hh (by omega) (he.trans he'.symm)
    omega
  obtain ⟨Q,hq,hq',hv,he'⟩ := extend_closed ht (by omega)
    (h _ ht (by omega) (by omega)) (v := v) (by rwa [hx]) (by rwa [hx,hy]) hz
  exact h _ hq' (by omega) (by omega) ((he' 0 (Nat.zero_le _)).trans (he.trans hv.symm))

lemma Longest.terminal (h : Longest P π x m e) (hc : NoCircuit G π x m)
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


def through (π : Continuation V A) (large : V → Prop) (B : Finset (Sym2 V)) :
    Continuation V A where
  link v a u w := π.link v a u w ∧ large v ∧ s(u,v) ∈ B ∧ s(v,w) ∈ B
  sym := by
    rintro v a u w ⟨h,hv,hu,hw⟩
    exact ⟨π.sym v a u w h,hv,by rwa [Sym2.eq_swap],by rwa [Sym2.eq_swap]⟩
  unique := fun v a u w z h h' => π.unique v a u w z h.1 h'.1

lemma no_circuit (hg : Girth G (10*h)) (hπ : ∀ u v, ¬π.link v (x v) u u)
    (hx : ∀ Q : Sequence G, Danger large R h m Q → ¬ Q.passage π x) (B) :
    NoCircuit G (through π large B) x m := by
  intro P hp hn hm he
  have hh : 2 < P.len := by
    by_contra! h'
    rcases (show P.len = 1 ∨ P.len = 2 by omega) with h1|h2
    · rw [h1] at he
      exact (P.adj 0 hn).ne he
    · rw [h2] at he
      have hh : π.link (P.atV 1) (x (P.atV 1)) (P.atV 0) (P.atV 2) :=
        (hp 1 (by omega) (by omega)).1
      rw [← he] at hh
      exact hπ _ _ hh
  exact hx _ ⟨(loop_long hg hh he).le,hm,fun i hi hi' => (hp i hi hi').2.1,.inl he⟩
    (fun i hi hi' => (hp i hi hi').1)

lemma through_length (hp : P.passage (through π large B) x) (h : 2 < P.len) :
    P.len ≤ B.card := by
  rw [← card_range P.len]
  apply card_le_card_of_injOn P.edge
  · intro i hi
    have hi := mem_range.mp hi
    by_cases h0 : i = 0
    · subst i
      exact (hp 1 (by omega) (by omega)).2.2.1
    · exact (hp i (by omega) hi).2.2.2
  · intro i hi j hj he
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rcases lt_trichotomy i j with hu | hu | hu
    · exact False.elim (Trace.edge_ne h hu hj he)
    · exact hu
    · exact False.elim (Trace.edge_ne h hu hi he.symm)

end LinearArboricity.Terminal.Sequence
