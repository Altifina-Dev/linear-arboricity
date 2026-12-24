import LinearArboricity.WaitingTraceScale

/-! Passage edges on a colour segment all have distinct raw edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sequence Directions Board

variable {V F E A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {B : Board G F} {l m i j : ℕ} {x : F → Bool} {c : Bool}

lemma edge_ne (hn : 2 < P.len) (hi : i < j) (hj : j < P.len) : P.edge i ≠ P.edge j := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h,h'⟩
  · have := P.simple (i+1) (j+1) (by omega) (by omega) hj h
    omega
  · have := P.simple (i+1) j (by omega) (by omega) hj.le h'
    exact forward hn (by omega) hj (by
      rw [show j-1=i by omega]
      exact h.symm)

structure Raw (B : Board G F) (E A : Type*) (l m : ℕ) where
  rule : Continuation V A
  choice : V → A
  id : Sym2 V → E
  route : E → Sequence G
  short : ∀ e, (route e).len ≤ m
  fits : ∀ e, (route e).passage rule choice
  holds : ∀ e ∈ G.edgeSet, (route (id e)).hit e
  avoids : ∀ R : Sequence G, close l m R → ¬ R.passage rule choice
  separate : ∀ u v w, rule.link v (choice v) u w →
    ∀ (x : F → Bool) c, x (B.sign s(u,v)) = B.need c s(u,v) → x (B.sign s(v,w)) ≠ B.need c s(v,w)

namespace Raw

variable (R : Raw B E A l m)

lemma eligible (hx : B.runs x c P P.len) : P.Eligible R.rule R.choice := by
  intro u v w h1 h2 hh
  obtain ⟨i,hi,he⟩ := h1
  obtain ⟨j,hj,hf⟩ := h2
  have ha := hx i hi
  have hb := hx j hj
  rw [label,he] at ha
  rw [label,hf] at hb
  exact R.separate u v w hh x c ha hb

lemma unique (hg : Girth G (17*l)) (hp : P.len ≤ l) (hx : B.runs x c P P.len)
    (hu : P.hit (Q.edge i)) (hv : P.hit (Q.edge j)) (hl : j < Q.len)
    (hq : Q.passage R.rule R.choice) (hm : Q.len ≤ m) : ¬ i < j :=
  fun hi => distinct_raw hg hp (R.eligible hx) hq hm R.avoids hi hl hu hv

lemma injective (hg : Girth G (17*l)) (hp : P.len ≤ l) (hn : 2 < P.len)
    (hx : B.runs x c P P.len) (hi : i < P.len) (hj : j < P.len)
    (he : R.id (P.edge i) = R.id (P.edge j)) : i = j := by
  have hu := R.holds (P.edge i) (P.adj i hi)
  have hv := R.holds (P.edge j) (P.adj j hj)
  rw [← he] at hv
  obtain ⟨a,ha,ha'⟩ := hu
  obtain ⟨b,hb,hb'⟩ := hv
  have h1 : P.hit ((R.route (R.id (P.edge i))).edge a) := ⟨i,hi,ha'.symm⟩
  have h2 : P.hit ((R.route (R.id (P.edge i))).edge b) := ⟨j,hj,hb'.symm⟩
  have h3 := R.unique hg hp hx h1 h2 hb (R.fits _) (R.short _)
  have h4 := R.unique hg hp hx h2 h1 ha (R.fits _) (R.short _)
  have hh : P.edge i = P.edge j := ha'.symm.trans ((congrArg
    (R.route (R.id (P.edge i))).edge (show a = b by omega)).trans hb')
  exact le_antisymm (le_of_not_gt (fun h => edge_ne hn h hi hh.symm))
    (le_of_not_gt (fun h => edge_ne hn h hj hh))

end Raw
end LinearArboricity.Terminal.Trace
