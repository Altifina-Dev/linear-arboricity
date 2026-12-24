import LinearArboricity.WaitingSegment

/-! Claim on distinct raw edges. Two occurrences on the same passage
would force the next edge of that passage to lie on the eligible path. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Directions

variable {V A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j l m : ℕ}

def Eligible (P : Sequence G) (π : Continuation V A) (x : V → A) :=
  ∀ u v w, P.hit s(u,v) → P.hit s(v,w) → ¬ π.link v (x v) u w

lemma short_jump (hg : Girth G (17*l)) (hp : P.len ≤ l)
    (hi : 0 < i) (hij : i < j) (hj : j ≤ Q.len)
    (hv : P.contains (Q.atV i)) (hw : P.contains (Q.atV j))
    (hl : j-i ≤ 16*l) : P.hit (Q.edge i) := by
  have hn : Q.atV i ≠ Q.atV j := fun he =>
    hij.ne (Q.simple i j hi (by omega) hj he)
  obtain ⟨b,a,c,ha,hc,he,he'⟩ := oriented hv hw hn
  obtain ⟨p,hp',ht⟩ := leave (P := P) ha hc b (by rw [he,he']; exact hn)
  obtain ⟨q,hq',hu⟩ := leave (P := Q) hij hj false hn
  change G.Walk (Q.atV (i+1)) (Q.atV j) at q
  change Q.atV i ∉ q.support at hu
  rw [he] at ht
  have hv := P.adjacent b a (by omega)
  rw [he] at hv
  have hh : P.turn b (a+1) = Q.atV (i+1) := by
    by_contra hne
    have hw : ∃ t : G.Walk (P.turn b (a+1)) (Q.atV j),
        t.length + 1 = c-a ∧ Q.atV i ∉ t.support := by
      rw [← he']
      exact ⟨p,hp',ht⟩
    obtain ⟨t,ht',ht⟩ := hw
    have hh := hg.fork hv (Q.adj i (by omega)) hne (t.append q.reverse)
      (by simp [Walk.mem_support_append_iff,ht,hu])
    rw [Walk.length_append,Walk.length_reverse] at hh
    omega
  have ha := P.follows b (i := a) (by omega)
  rw [he,hh] at ha
  exact ha

lemma jump (hg : Girth G (17*l)) (hp : P.len ≤ l)
    (hq : Q.passage π x) (hm : Q.len ≤ m)
    (hex : ∀ R : Sequence G, close l m R → ¬ R.passage π x)
    (hi : 0 < i) (hij : i < j) (hj : j ≤ Q.len)
    (hv : P.contains (Q.atV i)) (hw : P.contains (Q.atV j)) :
    P.hit (Q.edge i) := by
  by_cases h : j-i ≤ 16*l
  · exact short_jump hg hp hi hij hj hv hw h
  have hn : Q.atV i ≠ Q.atV j := fun he =>
    hij.ne (Q.simple i j hi (by omega) hj he)
  obtain ⟨b,a,c,ha,hc,he,he'⟩ := oriented hv hw hn
  obtain ⟨p,ht⟩ := reach (P := P) ha hc b
  refine False.elim (hex (Q.segment i j hj) ?_ (segment_pass hq hj))
  change 16*l ≤ j-i ∧ j-i ≤ m ∧ ∃ q : G.Walk (Q.atV i) (Q.atV (i+(j-i))), q.length ≤ l
  rw [show i+(j-i)=j by omega,← he,← he']
  exact ⟨by omega,by omega,p,by omega⟩

theorem distinct_raw (hg : Girth G (17*l)) (hp : P.len ≤ l) (hel : P.Eligible π x)
    (hq : Q.passage π x) (hm : Q.len ≤ m)
    (hex : ∀ R : Sequence G, close l m R → ¬ R.passage π x)
    (hi : i < j) (hj : j < Q.len)
    (hu : P.hit (Q.edge i)) (hv : P.hit (Q.edge j)) : False := by
  have hh : P.hit (Q.edge (i+1)) := by
    rcases (show i+1 ≤ j from hi).eq_or_lt with he|he
    · rwa [he]
    · exact jump hg hp hq hm hex (by omega) he hj.le (incident hu).2 (incident hv).1
  exact hel _ _ _ hu hh (hq (i+1) (by omega) (by omega))

end LinearArboricity.Terminal.Sequence
