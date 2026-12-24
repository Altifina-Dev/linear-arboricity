import LinearArboricity.ChildCounts
import LinearArboricity.KernelCycles

/-! Orient every ball once. The test at (x,v) reads the edges
leaving v inside the ball with center x. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

structure Ranks (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ) : Prop where
  degree : ∀ v, G.degree v ≤ D
  sub : H ≤ G
  distinct : ∀ x, ∀ v ∈ Body.ball G x (Body.radius D), ∀ y ∈ Body.ball G x (Body.radius D),
    a x v = a x y → v = y
  few : ∀ x, ∀ v ∈ Body.ball G x (Body.radius D),
    ((ahead H (Body.ball G x (Body.radius D)) (a x) v).card : ℝ) < Body.cutoff D

theorem ranks {B N : SimpleGraph V} {P : Finset (SimpleGraph V)} {ρ θ : ℝ}
    (hg : G.IsRegularOfDegree D) (b : Body.Prepared G B N H P D ρ θ) :
    ∃ a, Ranks G H D a := by
  have hh : H ≤ G := by
    have hu : H ≤ G \ (B ⊔ N) := by rw [b.bundle.cover]; exact le_sup_left
    exact fun _ _ he => (hu he).1
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun x =>
    sparse_orientation H (Body.ball G x (Body.radius D)) (Body.cutoff D)
      (fun _ => b.local_sparse hg x))
  exact ⟨a,fun v => (hg v).le,hh,fun x => (ha x).1,fun x => (ha x).2⟩

noncomputable def outs (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ) (p : V × V) :=
  if p.2 ∈ Body.ball G p.1 (Body.radius D) then
    (ahead H (Body.ball G p.1 (Body.radius D)) (a p.1) p.2).image (fun y => s(p.2,y))
  else ∅

theorem mem_out {p : V × V} :
    e ∈ outs G H D a p ↔ p.2 ∈ Body.ball G p.1 (Body.radius D) ∧
      ∃ y ∈ Body.ball G p.1 (Body.radius D), H.Adj p.2 y ∧ a p.1 p.2 < a p.1 y ∧ s(p.2,y) = e := by
  by_cases hv : p.2 ∈ Body.ball G p.1 (Body.radius D)
  · simp only [outs,if_pos hv,mem_image,ahead,mem_filter,mem_inter,mem_neighborFinset]
    exact ⟨fun ⟨y,⟨⟨he,hy⟩,hl⟩,eq⟩ => ⟨hv,y,hy,he,hl,eq⟩,
      fun ⟨_,y,hy,he,hl,eq⟩ => ⟨y,⟨⟨he,hy⟩,hl⟩,eq⟩⟩
  · simp [outs,hv]

theorem Ranks.size (r : Ranks G H D a) (p : V × V) :
    ((outs G H D a p).card : ℝ) ≤ Body.cutoff D := by
  unfold outs
  split_ifs with h
  · exact (Nat.cast_le.mpr card_image_le).trans (r.few _ _ h).le
  · simp only [card_empty,Nat.cast_zero,Body.cutoff,L2,Scale.E]
    positivity

end LinearArboricity.Splitting
