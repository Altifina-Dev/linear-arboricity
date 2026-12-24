import LinearArboricity.CutTransferRoute

/-!
Physical pool edges and selected windows on a joined cycle.
A pool contributes its whole color matching in the sense that every
one of its edges in this color lies on this cycle.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

attribute [local instance 2500] Nibble.pointDec

namespace Route

variable (r : Route z R) {k : b.Ink i} {w : (r.after k).Walk v v}

noncomputable def labels (r : Route z R) (k : b.Ink i) (v : V) :=
  participants r.P R k (r.onCircuit k v)

noncomputable def pool (r : Route z R) (j : b.BodyID) (k : b.Ink i) :=
  (Ports.second r.replace j k).edgeFinset

lemma pool_sep (k : b.Ink i) (j l : b.BodyID) (hne : j ≠ l) :
    Disjoint (r.pool j k) (r.pool l k) := by
  refine disjoint_left.mpr ?_
  intro e hj hl
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨x,hx,h₁,h₂⟩ := (show (Ports.second r.replace j k).Adj u v from
      mem_edgeFinset.mp hj)
    obtain ⟨y,hy,h₃,h₄⟩ := (show (Ports.second r.replace l k).Adj u v from
      mem_edgeFinset.mp hl)
    have he := r.replace.unique k x k y (h₁.trans h₃.symm) (h₂.trans h₄.symm)
    exact hne (hx.symm.trans ((congrArg
      (fun a : Σ k, Port r.P R k ↦ labelOf r.P R a.1 a.2) he).trans hy))

variable (hw : w.IsCycle)
    (hp : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x))

include hw hp

lemma labels_present : (r.labels k v).Nonempty := (r.joined hw hp).present

lemma pool_on {j : b.BodyID} (hj : j ∈ r.labels k v) :
    ∀ e ∈ r.pool j k, e ∈ w.edges := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u t =>
    obtain ⟨x,hx,rfl,rfl⟩ := (show (Ports.second r.replace j k).Adj u t from
      mem_edgeFinset.mp he)
    have h := ((r.joined hw hp).member r.replace x).mp (hx.symm ▸ hj)
    exact (r.completed k).on_walk hw x (of_decide_eq_true h)

variable {L : Sym2 (Ends.Tip c.F) → Prop} {H : Sym2 (Ends.Tip c.F) → Finset (Sym2 V)}

lemma selected_windows (wi : FixedWindows (Ends.mates c.F) R L H b.d)
    (path : ∀ j e, eligibleWindow (Ends.mates c.F) R L j e → ∀ x ∈ e, ∀ u v, s(u,v) ∈ H e →
      (c.F j).Reachable x.2.1 u ∧ (c.F j).Adj u v)
    (hn : tau b.d^2*b.d/L2 b.d^230/2 ≤
      ((markedPairs (exits (Ends.mates c.F) R L k (r.labels k v)) r.f).card:ℝ)) :
    ∃ B : Finset (Sym2 (Ends.Tip c.F)),
      tau b.d^2*b.d/L2 b.d^230/2 ≤ (B.card:ℝ) ∧
      tau b.d^2*b.d*L2 b.d^260 ≤ ((B.biUnion H).card:ℝ) ∧
      (∀ e ∈ B, ∀ a ∈ H e, a ∈ w.edges) ∧
      (∀ e ∈ B, eligibleWindow (Ends.mates c.F) R L k e) ∧
      ∀ e ∈ B, ∀ u ∈ pathEnds (H e), e ∈ markedPairs (windowsAt (Ends.mates c.F) R L H u) r.f := by
  obtain ⟨B,h₀,h₁,h₂,h₃,h₄⟩ := (r.joined hw hp).windows r.replace r.stage b.large wi hn
  have hb : @Finset.biUnion _ (Sym2 V) Ranks.rankDec B H = B.biUnion H := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hb] at h₁
  refine ⟨B,h₀,h₁,?_,h₃,h₄⟩
  intro e he a ha
  have hh : ∃ x, x ∈ e := by
    induction e using Sym2.inductionOn with
    | _ y z => exact ⟨y,by simp⟩
  obtain ⟨x,hx⟩ := hh
  obtain ⟨p,hp',rfl⟩ := h₂ e he x hx
  have hr : (r.after k).Reachable v (siteOf r.P R k p) := of_decide_eq_true hp'
  induction a using Sym2.inductionOn with
  | _ u t =>
    obtain ⟨hu,ht⟩ := path k e (h₃ e he) _ hx u t ha
    rw [(r.projection p).2] at hu
    obtain ⟨g⟩ := hr.trans (hu.mono (r.old_le k))
    exact walk_subset_cycle (r.completed k).two hw
      (g.append (Walk.cons (r.old_le k ht) Walk.nil)) w.start_mem_support _ (by simp)

end Route
end LinearArboricity.Payment
