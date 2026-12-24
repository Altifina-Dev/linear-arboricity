import LinearArboricity.ComponentPieces
import LinearArboricity.StageRounding

/-! Common influence bounds for directed and undirected incidence graphs.
Only tags read the random coordinates. Their names are projections
from the enlarged multigraph used to choose the walks. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w z

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z}
    {S : Finset E} {g : Ends E V} {c : Ends E Bool}
    {m : ℕ} {hub : V → Option J} {name : E → I}

structure Influence (g : Ends E V) (S : Finset E) (hub : V → Option J)
    (m : ℕ) {I : Type z} (name : E → I) : Prop where
  few : ∀ i, ∀ T ⊆ S, ∀ U : Finset V, (∀ e ∈ T, ∃ d, g e d ∈ U) →
    (T.filter fun e => name e = i).card ≤ 4 * U.card
  all : ∀ i, ∀ T ⊆ S, (∀ e ∈ T, ∃ d, (hub (g e d)).isSome) →
    (T.filter fun e => name e = i).card ≤ 8*m

theorem Signals.control {L : List (List (Signed E))} {C : Finset (Signed E)}
    {n : E → Signed E} {b : E → Bool}
    (h : Signals g c S hub m L C n b) : Influence g S hub m n := by
  constructor
  · intro i T ht U hu
    convert h.few i T ht U hu using 2
    congr 1
  · intro i T ht hu
    convert h.all i T ht hu using 2
    congr 1

theorem Influence.pull {D W : Type*} {A : Finset D} {a : Ends D W}
    {p : W → Option J} (h : Influence g S hub m name)
    (e : D ↪ E) (v : W → V) (hs : ∀ d ∈ A, e d ∈ S)
    (hv : ∀ d ∈ A, ∀ b, g (e d) b = v (a d b)) (hp : ∀ x, hub (v x) = p x) :
    Influence a A p m (name ∘ e) := by
  have he (T : Finset D) (i : I) :
      ((T.map e).filter fun f => name f = i).card =
      (T.filter fun d => (name ∘ e) d = i).card := by
    rw [filter_map,card_map]
    rfl
  have hh (T : Finset D) (ht : T ⊆ A) : T.map e ⊆ S := by
    intro f hf
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hf
    exact hs d (ht hd)
  constructor
  · intro i T ht U hu
    rw [← he]
    apply le_trans (h.few i _ (hh T ht) (U.image v) ?_)
    · exact Nat.mul_le_mul_left _ card_image_le
    · intro f hf
      obtain ⟨d,hd,rfl⟩ := mem_map.mp hf
      obtain ⟨b,hb⟩ := hu d hd
      exact ⟨b,mem_image.mpr ⟨_,hb,(hv _ (ht hd) _).symm⟩⟩
  · intro i T ht hu
    rw [← he]
    apply h.all i _ (hh T ht)
    intro f hf
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hf
    obtain ⟨b,hb⟩ := hu d hd
    exact ⟨b,by rw [hv d (ht hd),hp]; exact hb⟩

end LinearArboricity.Fragments
