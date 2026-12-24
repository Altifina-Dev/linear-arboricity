import LinearArboricity.FullCoarsePacket

/-! The kernel and its sparse orientations use the graph left after
deletion. Its degree upper bound suffices throughout. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

open Scale Potential

variable {B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {q K : ℕ}
    {a : V → V → ℕ} {r : V → ℕ} {W : SimpleGraph V}

variable {L N₀ G₀ : SimpleGraph V}

open Diffusion

theorem start {B N H : SimpleGraph V} {P : Finset (SimpleGraph V)} {ρ θ : ℝ}
    (h : Pool.Large d) (hg : ∀ v, G.degree v ≤ d)
    (b : Body.Prepared G B N H P d ρ θ) : Start H d := by
  have hh : H ≤ G := by
    have hu : H ≤ G \ (B ⊔ N) := by rw [b.bundle.cover]; exact le_sup_left
    exact fun _ _ he => (hu he).1
  have hd (y : V) : H.degree y ≤ d := (degree_le_of_le hh).trans (hg y)
  intro x E σ hσ hl
  exact Potential.initial h.regular.dpos (by linarith only [h.regular.scale] : 4 ≤ L2 d)
    (fun y => Nat.cast_le.mpr (hd y))
    (thin_of_sparse h.growth h.regular b.bundle.sparse hd x) (excess_pos h.growth)
    (Potential.scale h.costs) hσ hl E

theorem ranks {B N : SimpleGraph V} {P : Finset (SimpleGraph V)} {ρ θ : ℝ}
    (hg : ∀ v, G.degree v ≤ d) (b : Body.Prepared G B N H P d ρ θ) :
    ∃ a, Ranks G H d a := by
  have hh : H ≤ G := by
    have hu : H ≤ G \ (B ⊔ N) := by rw [b.bundle.cover]; exact le_sup_left
    exact fun _ _ he => (hu he).1
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun x =>
    sparse_orientation H (Body.ball G x (Body.radius d)) (Body.cutoff d)
      (fun _ => b.bundle.sparse.on_ball hg b.threshold.growth b.threshold.ready x))
  exact ⟨a,fun v => hg v,hh,fun x => (ha x).1,fun x => (ha x).2⟩

theorem opening (sub : G ≤ G₀) (hg : G₀.IsRegularOfDegree d) (hi : Cover.Initial G₀ A d B N X)
    (hrc : Cover.Initial G A d B N X)
    {P : Finset (SimpleGraph V)} {ρ θ : ℝ} (h : Body.Prepared G B N H P d ρ θ)
    (p : Pool.Large d) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (hs : Start H d) : ∃ U a r, Opening G B N H X U q d a r := by
  obtain ⟨U,r,hk⟩ := peel H univ (d / L2 d)
  obtain ⟨a,hr⟩ := Sockets.ranks (fun v => (degree_le_of_le sub).trans (hg v).le) h
  have hh : H ≤ G \ (B ⊔ N) := by rw [h.bundle.cover]; exact le_sup_left
  refine ⟨U,a,r,hr,hk,Transfer.receiver_initial hrc,?_⟩
  intro C _ cat
  have hd' (x) : Signs.degree (endsOf (G \ (B ⊔ N))) univ x ≤ 2*q := by
    rw [degree_graph]
    have ht := h.bounded x
    omega
  obtain ⟨b,hb⟩ := orient_filled hd' (kind _ (classify H U cat))
  exact ⟨b,hb,fun m hm hm' => Sockets.initial_active sub hg hi hh hb hr hk p hd he hs hm hm'⟩

end LinearArboricity.Sockets
