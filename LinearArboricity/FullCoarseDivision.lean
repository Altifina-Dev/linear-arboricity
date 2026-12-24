import LinearArboricity.FullCoarseAllocate
import LinearArboricity.FirstSplit

/-! A coarse split with a separate allocation at each class. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance Potential Splitting Payment.Prime.Marked

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {σ : Spec V} {S : Bag V} {z u₀ : Dir V}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ}

theorem divide (r : Ranks G H d a)
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d)
    (hm : 0 < m) (hs : Stage.Split (Stage.minimum d) k u)
    (hr : Transfer.Receiver G L N X)
    (h : Active G H N d a X (girth d) l m k (coarsePacket U o H E))
    (hμ : Measures μ w K d) (ho : DirectedSet T o) (hq : Seats σ S u₀ T o k) (ht : E ⊆ T)
    (he : E ⊆ kernelSet H U) (c : V → V → C) :
    ∃ P B Y z, Division G H L N X U T E o a d k u l m c μ w P B Y ∧
      Evenly σ S u₀ ((u : ℝ)/k) z ∧ ∀ j, Seats σ (piece S z j) u₀ (Y j) o (costs k u j) := by
  obtain ⟨hk,hl,hu,hc⟩ := cost_share hs
  let q := fun _ : Unit => coarsePacket U o H E
  obtain ⟨P,B,hel,hP,hr',hx,hw',hb',hc'⟩ :=
    split_packets (q := q) r hd hw hp le_rfl hm (Nat.cast_pos.mpr hk) hl hu hr
      (fun _ => h) (fun _ _ _ _ _ => Subsingleton.elim _ _) hμ
  have hpE : P ⊆ E := by
    intro e he
    obtain ⟨_,he⟩ := hP _ he
    exact he
  have hu' : ∀ e ∈ T, e ∈ B.image Subtype.val → e ∈ E := by
    intro e _ hh
    obtain ⟨e,_,rfl⟩ := mem_image.mp hh
    exact hpE e.property
  have ha : 0 ≤ (u : ℝ)/k ∧ (u : ℝ)/k ≤ 1 := ⟨by linarith only [hl],by linarith only [hu]⟩
  obtain ⟨f,t,hf,hp'⟩ := hc' ()
  have flow := flow_of_values he (ho.sub ht) ha hf
  obtain ⟨b,z,hb,hz,hY⟩ := Sockets.allocate flow c ht hu' hq ha hc
  refine ⟨P,B,_,z,⟨hel,hpE,hr',hx,hw',hb',piece_divide _ b,fun j => (hY j).2,?_⟩,
    hz,fun j => (hY j).1⟩
  intro j
  exact hp' _ _ (takes_of_decides hb j)

end LinearArboricity.Sockets
