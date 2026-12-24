import LinearArboricity.WaitingNoCircuit

/-! Every component of the ordinary links through large hubs can
be covered by a passage to which the short-return estimates apply. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence

variable {V E I A J : Type*} [Fintype E] {G : SimpleGraph V} {g : Ends I E}
    {π : Continuation V A} {x : V → A} {m h : ℕ} {e : E}
    {T : Finset I} {K : Finset E} {edge : E → Sym2 V}
    {large : V → Prop} {R : J → Finset (Sym2 V)}

def Aligned (G : SimpleGraph V) (g : Ends I E) (T : Finset I) (edge : E → Sym2 V)
    (π : Continuation V A) (x : V → A) (large : V → Prop) :=
  ∀ i ∈ T, ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ edge (g i false) = s(u,v) ∧
    edge (g i true) = s(v,w) ∧ π.link v (x v) u w ∧ large v

lemma pass_zone {P : Sequence G}
    (hal : Aligned G g T edge π x large)
    (hk : ∀ i ∈ T, ∀ b, g i b ∈ K) (hp : P.hit (edge e))
    (hs : Stable G (through π large (K.image edge)) x P.hit) :
    ∀ f ∈ zone g T e, P.hit (edge f) := by
  let U := univ.filter fun f => P.hit (edge f)
  have he : e ∈ U := mem_filter.mpr ⟨mem_univ _,hp⟩
  have hh : stable g T U := by
    intro i hi b hb
    obtain ⟨u,v,w,ha,hb',hu,hw,hl,hv⟩ := hal _ hi
    have hu' := mem_image_of_mem edge (hk _ hi false)
    have hw' := mem_image_of_mem edge (hk _ hi true)
    rw [hu] at hu'
    rw [hw] at hw'
    have hc : (through π large (K.image edge)).link v (x v) u w := ⟨hl,hv,hu',hw'⟩
    have ht := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases b
    · rw [hu] at ht
      rw [Bool.not_false,hw]
      exact hs _ _ _ ha hb' hc ht
    · rw [hw,Sym2.eq_swap] at ht
      rw [Bool.not_true,hu,Sym2.eq_swap]
      exact hs _ _ _ hb'.symm ha.symm ((through π large _).sym _ _ _ _ hc) ht
  exact fun f hf => (mem_filter.mp (((zone_mem.mp hf) U hh).mp he)).2

theorem cover_zone (hg : Girth G (10*h)) (hπ : ∀ u v, ¬π.link v (x v) u u)
    (hx : ∀ Q : Sequence G, Danger large R h m Q → ¬ Q.passage π x)
    (hal : Aligned G g T edge π x large)
    (hk : ∀ i ∈ T, ∀ b, g i b ∈ K) (hm : 2 < m)
    (hk' : K.card < m) (he : edge e ∈ G.edgeSet) :
    ∃ P : Sequence G, P.len ≤ m ∧ P.passage π x ∧
      (∀ i, 0 < i → i < P.len → large (P.atV i)) ∧
      (∀ f ∈ zone g T e, P.hit (edge f)) := by
  let B := K.image edge
  let rule := through π large B
  have hn := no_circuit hg hπ hx B
  have hb (P : Sequence G) (hp : P.len = m) (hP : P.passage rule x) : False :=
    (not_lt.mpr (through_length hP (by omega))) (by
      rw [hp]
      exact card_image_le.trans_lt hk')
  obtain ⟨P,hP⟩ := longest rule x (by omega : 0 < m) he
  exact ⟨P,hP.short,fun i hi hi' => (hP.fits i hi hi').1,
    fun i hi hi' => (hP.fits i hi hi').2.1,pass_zone hal hk hP.meets
      (stable_hit hP.fits (hP.terminal hn hb) (hP.reverse.terminal hn hb))⟩

end LinearArboricity.Terminal.Links
