import LinearArboricity.PoolValid

/-! Simultaneous disjoint pools in §8.4. The blocked set W is supplied
after the coarse groups have been formed. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Pool
open Body Scale Stage

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q r : ℕ} {ks : List ℕ}
    {P : Finset (SimpleGraph V)}

theorem exists_pools (h : Large d) (hs : Schedule (Stage.minimum d) q ks r)
    (he : d = 2 * q + 1) (hne : ks ≠ []) (f : Family G d P) (hg : Bounded G d)
    (W : Finset V) :
    ∃ (last : Fin ks.length) (Q : Fin ks.length → SimpleGraph V → SimpleGraph V),
      last.val + 1 = ks.length ∧ Pools P d W (time (Scale.tau d) r ks) last Q := by
  have hn := List.length_pos_of_ne_nil hne
  let i : Fin ks.length := ⟨ks.length - 1, by omega⟩
  have hi : i.val + 1 = ks.length := by change ks.length - 1 + 1 = _; omega
  obtain ⟨Q, hQ⟩ := (h.valid hs he i hi).pools f hg W
  exact ⟨i, Q, hi, hQ⟩

end LinearArboricity.Pool
