import LinearArboricity.WaitingOpen

/-! Extend a real passage by a prescribed edge. A repetition of an
earlier vertex would close a suffix of the passage. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Directions

variable {V A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j m l : ℕ} {v : V}

def more (P : Sequence G) (v : V) (i : ℕ) :=
  if i ≤ P.len then P.atV i else v

lemma extend_closed (hp : P.passage π x) (_hn : 0 < P.len)
    (he : P.atV 0 ≠ P.atV P.len) (ha : G.Adj (P.atV P.len) v)
    (hu : π.link (P.atV P.len) (x (P.atV P.len)) (P.atV (P.len-1)) v)
    (hv : ∀ i, 0 < i → i ≤ P.len → P.atV i ≠ v) :
    ∃ Q : Sequence G, Q.len = P.len+1 ∧ Q.passage π x ∧ Q.atV Q.len = v ∧
      ∀ i, i ≤ P.len → Q.atV i = P.atV i := by
  have hold (i) (hi : i ≤ P.len) : P.more v i = P.atV i := if_pos hi
  have hlast : P.more v (P.len+1) = v := if_neg (by omega)
  have hadj (i) (hi : i < P.len+1) : G.Adj (P.more v i) (P.more v (i+1)) := by
    rcases (show i ≤ P.len by omega).eq_or_lt with h|h
    · rwa [h,hlast,hold _ le_rfl]
    · rw [hold _ h.le,hold _ h]
      exact P.adj i h
  have hs (i j) (hi : 0 < i) (hi' : i < P.len+1) (hj : j ≤ P.len+1)
      (hh : P.more v i = P.more v j) : i = j := by
    rw [hold _ (by omega)] at hh
    by_cases hj' : j ≤ P.len
    · rw [hold _ hj'] at hh
      by_cases h : i < P.len
      · exact P.simple _ _ hi h hj' hh
      rw [show i=P.len by omega] at hh
      by_cases h' : j = 0
      · rw [h'] at hh
        exact False.elim (he hh.symm)
      by_cases h' : j < P.len
      · have := P.simple _ _ (by omega) h' le_rfl hh.symm
        omega
      omega
    · rw [show j=P.len+1 by omega,hlast] at hh
      exact False.elim (hv i hi (by omega) hh)
  refine ⟨⟨P.len+1,P.more v,hadj,hs⟩,rfl,?_,hlast,hold⟩
  intro i hi hi'
  change i < P.len+1 at hi'
  change π.link (P.more v i) (x (P.more v i)) (P.more v (i-1)) (P.more v (i+1))
  rw [hold _ (by omega),hold _ (by omega)]
  rcases (show i ≤ P.len by omega).eq_or_lt with h|h
  · rwa [h,hlast]
  · rw [hold _ h]
    exact hp i hi h

lemma Clear.extend (h : Clear G π x l m) (hp : P.passage π x)
    (hn : 0 < P.len) (hm : P.len < m) (ha : G.Adj (P.atV P.len) v)
    (hu : π.link (P.atV P.len) (x (P.atV P.len)) (P.atV (P.len-1)) v) :
    ∃ Q : Sequence G, Q.len = P.len+1 ∧ Q.passage π x ∧ Q.atV Q.len = v ∧
      ∀ i, i ≤ P.len → Q.atV i = P.atV i := by
  refine extend_closed hp hn (h.open_ends hp hn hm.le) ha hu ?_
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
    (h.open_ends ht (by omega) (by omega)) (v := v) (by rwa [hx]) (by rwa [hx,hy]) hz
  exact h.open_ends hq' (by omega) (by omega) ((he' 0 (Nat.zero_le _)).trans (he.trans hv.symm))

end LinearArboricity.Terminal.Sequence
