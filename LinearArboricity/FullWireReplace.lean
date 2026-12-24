import LinearArboricity.FullWireCircuit
import LinearArboricity.PaymentBefore

/-! The second joins with circuits expressed as reachability among
the ports and components as reachability among their labels. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}

open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join FullWire

variable {Y : Type u} [Fintype Y] {n : ℕ} {M : SimpleGraph Y}
    {R : b.BodyID → b.Ink i → V → Finset Y}
    {P : Finset (Nibble.Link Y n)} {f : Y → Bool}
    {l : Fin n → b.BodyID} {a e : Fin n → V}

/-- Lemma 11.8. The outside pairing agrees with the actual old paths
and the returned edges simultaneously meet the remaining port demands. -/
theorem stage_replacement (z : Moves c W) (hm : Sites M R)
    (hc : ∀ j k v, (R j k v).card = Job.tokens z.p z.x j k v)
    (hs : StageMatching c.T M R b.d (b.quota i) (b.time i) l a e f P)
    (g : Scale.Growth 60000000 b.d) :
    ∃ (p q : ∀ k, Port P R k → Port P R k)
      (d : Replacement p q (labelOf P R) (sideOf c.T P R) (siteOf P R)
        (Job.unused z.p z.x)), Joins z (z.edges d) ∧
        (∀ k, Ports.PathPairs (filled c.F (first P R) k) (siteOf P R k) (p k)) ∧
        (∀ k m x y, s(siteOf P R k x,siteOf P R k (q k x)) =
          s(siteOf P R m y,siteOf P R m (q m y)) → k = m) ∧
        ∀ k x y, OnCircuit (p k) (q k) x y ↔
          FullWire.Connected (p k) (labelOf P R k) (labelOf P R k x) (labelOf P R k y) := by
  obtain ⟨p,q,d,hj,hp⟩ := z.rerouted hm hc hs g
  exact ⟨p,q,d,hj,hp,color_unique d,fun k =>
    one_circuit (hp k).toPairing (d.pair k) (d.circuit k)⟩

end LinearArboricity.Payment
