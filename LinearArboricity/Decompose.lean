import LinearArboricity.Reroot
import LinearArboricity.Witness

/-! Ear decomposition from any specified vertex of a witness. This
allows a count at every vertex, including one other than the center. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} {G : SimpleGraph V} {v x z : V}
    {U A : Finset V} {F B : Finset (Sym2 V)} {i s g : ℕ}

inductive Grown (G : SimpleGraph V) (x : V) :
    Finset V → Finset (Sym2 V) → ℕ → Prop where
  | start : Grown G x {x} ∅ 0
  | step {A B i y z} (h : Grown G x A B i) {p : G.Walk y z} (hp : Ear A B p) :
    Grown G x (A ∪ p.support.toFinset) (B ∪ p.edges.toFinset) (i+1)

theorem Ear.card {p : G.Walk v z} (h : Ear A B p) :
    (B ∪ p.edges.toFinset).card = B.card + p.length := by
  rw [card_union_of_disjoint h.fresh,List.toFinset_card_of_nodup h.trail,Walk.length_edges]

theorem Ear.verts {p : G.Walk v z} (h : Ear A B p) :
    (A ∪ p.support.toFinset).card + 1 = A.card + p.length := by
  rw [← union_sdiff_self_eq_union,card_union_of_disjoint disjoint_sdiff_self_right,
    add_assoc,h.count]

theorem Grown.props (h : Grown G x A B i) :
    x ∈ A ∧ Internal A B ∧ B.card + 1 = A.card + i := by
  induction h with
  | start => simp [Internal]
  | step h hp ih =>
    refine ⟨mem_union_left _ ih.1, ih.2.1.add _, ?_⟩
    rw [hp.card]
    have := hp.verts
    omega

theorem Internal.support (h : Internal U F) (hx : x ∈ U) (p : G.Walk x z)
    (hs : ∀ e ∈ p.edges, e ∈ F) : p.support.toFinset ⊆ U := by
  induction p with
  | nil => simpa using hx
  | @cons a b c e p ih =>
    rw [Walk.support_cons,List.toFinset_cons]
    exact insert_subset hx (ih (h a b (hs _ List.mem_cons_self)).2
      (fun e he => hs _ (List.mem_cons_of_mem _ he)))

variable [Fintype V]

theorem Witness.decompose (w : Witness G v s g U F) (hx : x ∈ U) :
    Grown G x U F s := by
  suffices ∀ n : ℕ, ∀ {A B i}, Grown G x A B i → A ⊆ U → B ⊆ F →
      F.card ≤ n + B.card → Grown G x U F s from
    this F.card .start (singleton_subset_iff.mpr hx) (empty_subset _) (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B i h ha hb hn
    obtain ⟨hx',hi,he⟩ := h.props
    by_cases hdone : F ⊆ B
    · have hcl : U ⊆ A := by
        intro y hy
        refine (w.robust s(x,x) (· ∈ A) ?_ x hx y hy).mp hx'
        exact fun a b he _ => ⟨fun _ => (hi a b (hdone he)).2,fun _ => (hi a b (hdone he)).1⟩
      have hau : A = U := Subset.antisymm ha hcl
      have hbf : B = F := Subset.antisymm hb hdone
      subst A B
      have := w.excess
      rwa [show s = i by omega]
    obtain ⟨a,hu,b,had,hb'⟩ := w.contained.next w.robust ⟨x,hx'⟩ ha hi hdone
    obtain ⟨q,hq,hne,hsub⟩ := w.robust.return_path w.contained w.sub had
    have e : G.Adj a b := w.sub _ had
    obtain ⟨z,p,hp,hps,_⟩ := grow hi hu e hb' q hq hne
    have hs (f) (hf : f ∈ p.edges) : f ∈ F := by
      have hh := hps hf
      rw [Walk.edges_cons,List.mem_cons] at hh
      exact hh.elim (fun h => h.symm ▸ had) (hsub f)
    have hsu := union_subset ha (w.contained.support (ha hu) p hs)
    have hsf := union_subset hb (show p.edges.toFinset ⊆ F from
      fun _ hh => hs _ (List.mem_toFinset.mp hh))
    have hh := card_le_card hsf
    have hl := hp.positive
    rw [hp.card] at hh
    exact ih (n-1) (by omega) (h.step hp) hsu hsf (by rw [hp.card]; omega)

end LinearArboricity.Potential
