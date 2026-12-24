import LinearArboricity.PaymentRoom

/-! Pairing the ports left after the first joins, with the old
connections determined by paths in the actual color graph. -/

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

namespace Ports

omit [Fintype Y] in
lemma total (P : Finset (Nibble.Link Y n)) (R : b.BodyID → b.Ink i → V → Finset Y)
    (k : b.Ink i) (v : V) :
    count (siteOf P R k) v = ∑ j, (leftOver P (R j k v)).card := by
  let U := Σ j, ↥(leftOver P (R j k v))
  have he : Fintype.card U = ∑ j, (leftOver P (R j k v)).card := by
    simp [U,Fintype.card_sigma]
  rw [← he,← card_univ]
  symm
  refine card_bij (fun y _ => (⟨y.1,v,y.2⟩ : Port P R k))
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_ ?_
  · rintro ⟨j,x⟩ _ ⟨l,y⟩ _ he
    obtain rfl : j = l := congrArg Sigma.fst he
    have hh : x = y := by simpa using he
    subst y
    rfl
  · rintro ⟨j,u,x⟩ h
    obtain rfl : u = v := (mem_filter.mp h).2
    exact ⟨⟨j,x⟩,mem_univ _,rfl⟩

end Ports

lemma degree_batch {k : ℕ} {I : Type*} [Fintype I] (R : Fin k → SimpleGraph V)
    (Y : I → Fin k → SimpleGraph V) (c : Fin k) (v : V) :
    (filled R Y c).degree v ≤ (R c).degree v + ∑ j, (Y j c).degree v := by
  convert (degree_sup (R c) (joined (fun l => Y l c) univ) v).trans
    (Nat.add_le_add_left (degree_sum (fun l => Y l c) v) ((R c).degree v)) using 1
  unfold filled
  congr 1
  exact Subsingleton.elim _ _

namespace Moves

variable (z : Moves c W) (hm : Sites M R)
    (hc : ∀ j k v, (R j k v).card = Job.tokens z.p z.x j k v)
    (h : StageMatching c.T M R b.d (b.quota i) (b.time i) l a e f P)
    {p q : ∀ k, Port P R k → Port P R k}

include hm hc h

lemma room (k : b.Ink i) : Ports.Room (filled c.F (first P R) k) (siteOf P R k) := by
  intro v
  rw [Ports.total]
  refine (Nat.add_le_add_right (degree_batch _ _ _ _) _).trans ?_
  rw [add_assoc, ← sum_add_distrib]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (fun j _ => ?_)) _) (c.split.capacity k v)
  rw [h.first_degree (c.frame.post_payment z.paid.toChosen hm hc),hc]
  exact (z.paid.available j k v).1

theorem rerouted (g : Scale.Growth 60000000 b.d) :
    ∃ (p q : ∀ k, Port P R k → Port P R k)
      (d : Replacement p q (labelOf P R) (sideOf c.T P R) (siteOf P R)
        (Job.unused z.p z.x)), Joins z (z.edges d) ∧
        ∀ k, Ports.PathPairs (filled c.F (first P R) k) (siteOf P R k) (p k) := by
  choose p hp using fun k => (z.room hm hc h k).pair
    (c.frame.balanced z.paid.toChosen hm hc h k)
  obtain ⟨q,d,hj⟩ := z.reconnect hm hc h g (fun k => (hp k).toPairing)
  exact ⟨p,q,d,hj,hp⟩

end Moves
end LinearArboricity.Payment
