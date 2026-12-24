import LinearArboricity.InitialPacket

/-! Initial data from the actual prepared graph of v44, before the
first split. Any further categorization of the nonkernel positions
may be requested. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

open Scale Potential

variable {B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {q K : ℕ}
    {a : V → V → ℕ} {r : V → ℕ} {W : SimpleGraph V}

structure Opening (G B N H : SimpleGraph V) (X U : Finset V) (q d : ℕ)
    (a : V → V → ℕ) (r : V → ℕ) : Prop where
  ranks : Ranks G H d a
  order : Kernel H univ U r (d / L2 d)
  receiver : Transfer.Receiver G B N X
  choices : ∀ {C : Type u} [Fintype C] (cat : V → V → C),
    ∃ b : Full (endsOf (G \ (B ⊔ N))) q → Bool,
      Oriented (endsOf (G \ (B ⊔ N))) q (kind _ (classify H U cat)) b ∧
        ∀ m : ℝ, 0 < m → m ≤ L2 d ^ 2 →
          Active G H N d a X (girth d) 0 m q (initialPacket H U b)

theorem opening (hg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    {P : Finset (SimpleGraph V)} {ρ θ : ℝ} (h : Body.Prepared G B N H P d ρ θ)
    (p : Pool.Large d) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (hs : Start H d) : ∃ U a r, Opening G B N H X U q d a r := by
  obtain ⟨U,r,hk⟩ := peel H univ (d / L2 d)
  obtain ⟨a,hr⟩ := ranks hg h
  have hh : H ≤ G \ (B ⊔ N) := by rw [h.bundle.cover]; exact le_sup_left
  refine ⟨U,a,r,hr,hk,Transfer.receiver_initial hi,?_⟩
  intro C _ cat
  have hd' (x) : Signs.degree (endsOf (G \ (B ⊔ N))) univ x ≤ 2*q := by
    rw [degree_graph]
    have ht := h.bounded x
    omega
  obtain ⟨b,hb⟩ := orient_filled hd' (kind _ (classify H U cat))
  exact ⟨b,hb,fun m hm hm' => initial_active hg hi hh hb hr hk p hd he hs hm hm'⟩

end LinearArboricity.Splitting
