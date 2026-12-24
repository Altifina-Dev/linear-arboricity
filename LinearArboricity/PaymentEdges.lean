import LinearArboricity.PaymentPorts
import LinearArboricity.CutTransferReroute

/-! The two systems of actual edges at one stage. The first uses
the free graph. The second uses only edges of the unpaid pool. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {J : SimpleGraph V} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {Y : Type u} [Fintype Y] {n : ℕ}
    {M : SimpleGraph Y} {R : b.BodyID → b.Ink i → V → Finset Y}
    {P : Finset (Cycles.Nibble.Link Y n)} {f : Y → Bool}
    {l : Fin n → b.BodyID} {a e : Fin n → V}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

attribute [local instance 2500] Body.adjDec

lemma separate_edges (c : ColorsAt b i s A) (j : b.BodyID) (x y : V)
    (h : (c.T j).R.Adj x y) : ¬(c.T j).Q.Adj x y := by
  rw [c.source.free_edges] at h
  rw [c.source.reserve]
  exact fun he => h.2 ⟨i,by simp [waiting],he⟩

lemma degree_union {G H : SimpleGraph V} (h : ∀ x y, G.Adj x y → ¬H.Adj x y) (v : V) :
    (G ⊔ H).degree v = G.degree v + H.degree v := by
  have he : (G ⊔ H).neighborFinset v = G.neighborFinset v ∪ H.neighborFinset v := by
    ext; simp
  rw [← card_neighborFinset_eq_degree,he,card_union_of_disjoint]
  · rfl
  · exact disjoint_left.mpr fun _ hu hv =>
      h _ _ ((mem_neighborFinset _ _ _).mp hu) ((mem_neighborFinset _ _ _).mp hv)

namespace Moves

variable (z : Moves c W) (hm : Sites M R)
    (hc : ∀ j k v, (R j k v).card = Job.tokens z.p z.x j k v)
    (h : StageMatching c.T M R b.d (b.quota i) (b.time i) l a e f P)
    {p q : ∀ k, Port P R k → Port P R k}

noncomputable def edges (d : Replacement p q (labelOf P R) (sideOf c.T P R) (siteOf P R)
    (Job.unused z.p z.x)) (j : b.BodyID) (k : b.Ink i) :=
  first P R j k ⊔ Ports.second d j k

include hm hc h

theorem edges_join (d : Replacement p q (labelOf P R) (sideOf c.T P R) (siteOf P R)
    (Job.unused z.p z.x)) : Joins z (z.edges d) := by
  have post := c.frame.post_payment z.paid.toChosen hm hc
  have hs (j : b.BodyID) (k m : b.Ink i) (x y : V) (hx : (first P R j k).Adj x y) :
      ¬(Ports.second d j m).Adj x y := fun he =>
    separate_edges c j x y (h.first_le post j k hx) (Ports.source d j m he).1
  refine ⟨?_,fun j k => sup_le_sup (h.first_le post j k) (Ports.source d j k),?_⟩
  · rintro j k hk m hm u v (hf|hf) (hg|hg)
    · exact h.first_apart post j k hk m hm u v hf hg
    · exact (hs j k m u v hf hg).elim
    · exact (hs j m k u v hg hf).elim
    · exact Ports.apart d j k hk m hm u v hf hg
  · intro j k v
    unfold edges
    rw [degree_union (hs j k k), Ports.degree,h.first_degree post,hc]

theorem reconnect (g : Scale.Growth 60000000 b.d) (hp : ∀ k, Pairing (p k)) :
    ∃ (q : ∀ k, Port P R k → Port P R k)
      (d : Replacement p q (labelOf P R) (sideOf c.T P R) (siteOf P R)
        (Job.unused z.p z.x)), Joins z (z.edges d) := by
  have hw : Scale.L3 b.d ^ 45 ≤ Stage.minimum b.d := by
    have hh := b.large.regular.one.trans (three_lower b.large)
    exact (pow_le_pow_right₀ hh (show 45 ≤ 5000 by decide)).trans
      (b.large.sizes.three_le.trans (minimum_four b.large le_rfl))
  obtain ⟨q,d⟩ := c.frame.reroute z.paid.toChosen hm hc h g b.growth hw
    (fun j => c.split.cuts j) hp
  exact ⟨q,d,z.edges_join hm hc h d⟩

end Moves
end LinearArboricity.Payment
