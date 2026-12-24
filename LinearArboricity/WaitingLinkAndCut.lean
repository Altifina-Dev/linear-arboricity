import LinearArboricity.WaitingLinked

/-! The link and cut part of the terminal split. The initial balanced
signing may be supplied by the trial colouring on the real passages. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Sequence Directions Trace Signs LocalLemma Sampling

universe u

variable {V W E : Type u} {J : Type*} [Fintype W] [Fintype V] [Fintype E] [Fintype J]
    {G : SimpleGraph W} {d b M r l N D k m n t : ℕ} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {s : E → Bool} {hub : V → Prop} {L : ℝ} {raw : Sym2 W → E}
    {P : V → J} {w : J → ℝ}

theorem link_and_cut (U : Type*)
    (hd : ∀ v, G.degree v ≤ 4) (route : Routes G raw M)
    (hi : ∀ e ∈ G.edgeSet, raw e ∈ S)
    (hu : ∀ v, degree g S v ≤ D) (hb : Budget d b M r N D L)
    (hs : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (hw : ∀ j, 0 ≤ w j) (hk : ∀ j, (hubs hub P j).card ≤ k)
    (hu' : ∀ v, hub v → (degree g S v : ℝ) ≤ 2*w (P v))
    (hm : 0 < m) (hn : 0 < n) (hN : 6*m+1 < N)
    (hg : Girth G (17*l)) (hl : 2 < l) (ht : 0 < t)
    (hl' : 100*b ≤ l) (ht' : 100*(3*t*(2*r+2+12*n)) ≤ l)
    (ht'' : 100*(3*t*(2*(4+30*n)+1)) ≤ b) :
    ∃ label sign, Linked g c S hub P w k m n L G raw U r l t M N label sign := by
  obtain ⟨F,R,a,Q,y,f,hp,hq,hf⟩ := signed_prepare r hs
  have he : F ∪ R ⊆ S := union_subset hp.inside (hp.strips.sub.trans sdiff_subset)
  have he' (v) : degree g (F ∪ R) v ≤ degree g S v := sum_le_sum_of_subset he
  obtain ⟨x,T,z,ho,hc,hx⟩ := select hf hd route (fun v => (he' v).trans (hu v)) hb
  obtain ⟨hr,hr',_,hb',_,_,_,hlb,_⟩ := hb
  obtain ⟨p⟩ := plan hf x hr hr' hp hq P w hw hlb hk
    (fun v hv => (Nat.cast_le.mpr (he' v)).trans (hu' v hv)) hm hn hN hx
  refine ⟨p.label,p.sign,p.free,p.cost,p.occupied_bound,p.hub_size hr,
    p.across hr (hp.strips.sub.trans sdiff_subset),?_⟩
  intro B R' hi' hs'
  subst raw
  obtain ⟨F'⟩ := p.fragments hr R' hi hs' (represents R' b g R r) ho hc hx
  have hg' : Girth G (4*l) := fun v q hq => lt_of_le_of_lt (by omega) (hg v q hq)
  exact Trace.tests hg' (by omega) ht (p.arrows route hi hs')
    (F'.many hg hl hb' hl' ht' ht'')

end LinearArboricity.Terminal.Links
