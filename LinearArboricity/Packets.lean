import LinearArboricity.Certified

/-! A simultaneous fractional split, stated only in terms of actual
edges, stubs, the orientations and the bounds of the induction. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

variable {M L : SimpleGraph V} {J Z : Type*} [Fintype J] [Fintype Z]
    {μ : J → V → ℝ} {w : J → ℝ} {m k α : ℝ} {g l : ℕ}

open Transfer Protect

structure Packet (V C : Type u) where
  E : Finset (Sym2 V)
  F : SimpleGraph C
  vertex : C → V
  n : C → ℝ

noncomputable def Packet.group (q : Packet V C) (G H : SimpleGraph V) (D : ℕ)
    (a : V → V → ℕ) (X : Finset V) :=
  pack G H D a q.E q.F q.vertex X q.n

structure Active (G H M : SimpleGraph V) (D : ℕ) (a : V → V → ℕ) (X : Finset V)
    (g l : ℕ) (m k : ℝ) (q : Packet V C) : Prop where
  room : Space G H D a q.E q.F q.vertex X q.n
  allowed : Allowed H q.E D g l m k
  outside : ∀ e ∈ q.E, e ∉ M.edgeSet

variable {q : Z → Packet V C}

theorem split_packets (r : Ranks G H D a)
    (d : Transfer.Large K D) (hw : LargeWalk D) (p : Pool.Large D)
    (hg : g ≤ girth D) (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hr : Transfer.Receiver G L M X) (h : ∀ i, Active G H M D a X g l m k (q i))
    (unique : ∀ i j e, e ∈ (q i).E → e ∈ (q j).E → i = j)
    (protect : Measures μ w K D) :
    ∃ (P : Finset (Sym2 V)) (B : Finset ↥P),
      Eligible G M P D ∧ (∀ e ∈ P, ∃ i, e ∈ (q i).E) ∧
      Transfer.Receiver G (enlarge L M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * w j) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G P e → e' = e) ∧
      ∀ i, Certified G H D a (q i).E (q i).F (q i).vertex X (q i).n g l m k α B := by
  let Q := fun i => (q i).group G H D a X
  have hh (i) := (h i).room.ready r d hw p hg hm hk hl hu (h i).allowed (h i).outside
  obtain ⟨z,B,hr',hx,hp,hb,hc⟩ :=
    level (q := Q) d hw hl hu hr r.degree hh unique protect
  let P := candidates Q z X
  have he (e) (he : e ∈ P) : ∃ i, e ∈ (q i).E ∧ z i e = true := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  refine ⟨P,B,candidates_move hr r.degree (fun i => (hh i).outside),?_,hr',hx,hp,hb,?_⟩
  · intro e he'
    obtain ⟨i,hi,_⟩ := he e he'
    exact ⟨i,hi⟩
  · intro i
    apply (h i).room.certified (z := z i) d p hg hm hk hl hu (h i).allowed _ (hc i).1 (hc i).2
    intro e hi hmem
    obtain ⟨e',_,rfl⟩ := mem_image.mp hmem
    obtain ⟨j,hj,hz⟩ := he e' e'.property
    rwa [unique i j _ hi hj]

end LinearArboricity.Splitting
