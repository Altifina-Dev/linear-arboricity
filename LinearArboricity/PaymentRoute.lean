import LinearArboricity.PaymentCircuit
import LinearArboricity.CutTransferUnused

/-! All replacements of a stage, with the old end assignments,
the matching of triples and the actual edges in the pool. -/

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

structure Route (z : Moves c W) (R : Moves.Places c) where
  assigned : z.Assigned R
  n : ℕ
  l : Fin n → b.BodyID
  a : Fin n → V
  e : Fin n → V
  f : Ends.Tip c.F → Bool
  P : Finset (Nibble.Link (Ends.Tip c.F) n)
  stage : StageMatching c.T (Ends.mates c.F) R b.d (b.quota i) (b.time i) l a e f P
  p : ∀ k, Port P R k → Port P R k
  q : ∀ k, Port P R k → Port P R k
  paths : ∀ k, Ports.PathPairs (filled c.F (first P R) k) (siteOf P R k) (p k)
  replace : Replacement p q (labelOf P R) (sideOf c.T P R) (siteOf P R) (Job.unused z.p z.x)

theorem Moves.route (z : Moves c W) (hr : z.Assigned R) (g : Scale.Growth 60000000 b.d)
    (hh : Frame.Adequate.{u} b.d) {Z : Type u} [Fintype Z]
    (tasks : Z → Cut.Draw.Task (Ends.Tip c.F))
    (h : Checked tasks (tau b.d) (width b.d) (width b.d*togetherCost b.d/2)) :
    ∃ r : Route z R, ∀ x, (tasks x).good r.f := by
  obtain ⟨n,l,a,e,f,P,hs,hf⟩ :=
    c.frame.match_stage z.paid.toChosen hr.sites hr.card g b.growth hh tasks h
  obtain ⟨p,q,d,_,hp⟩ := z.rerouted hr.sites hr.card hs g
  exact ⟨⟨hr,n,l,a,e,f,P,hs,p,q,hp,d⟩,hf⟩

namespace Route

variable (r : Route z R)

noncomputable def J := z.edges r.replace
noncomputable def before := filled c.F (first r.P R)
noncomputable def after := filled c.F r.J

include r in
lemma post : Post c.T (Ends.mates c.F) R b.d (b.quota i) (b.time i) :=
  c.frame.post_payment z.paid.toChosen r.assigned.sites r.assigned.card

lemma joins : Joins z r.J :=
  z.edges_join r.assigned.sites r.assigned.card r.stage r.replace

lemma left : Leftovers c r.J := by
  intro v
  have hs : joined (fun j => (c.T j).R \ joined (r.J j) univ) univ ≤
      joined (StageRanks.remainder c.T r.P R) univ := by
    rintro u w ⟨j,hj,h,hn⟩
    refine ⟨j,hj,h,?_⟩
    rintro ⟨k,hk,hf⟩
    exact hn ⟨k,hk,Or.inl hf⟩
  have hh := r.stage.unused r.post c.frame.rank_size z.paid.inputs.overlap v
  rw [← Nat.cast_sum] at hh
  exact le_trans (Nat.cast_le.mpr ((degree_le_of_le hs).trans (degree_sum _ _))) hh

lemma completed (k : b.Ink i) :
    Ports.Completed (r.before k) (r.after k) (siteOf r.P R k) (r.p k) (r.q k) := by
  refine ⟨z.room r.assigned.sites r.assigned.card r.stage k,r.paths k,
    (r.replace.pair k).toPairing,?_,?_,?_⟩
  · rintro u v (h|⟨j,hj,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j,hj,Or.inl h⟩
  · intro x
    exact Or.inr ⟨labelOf r.P R k x,mem_univ _,Or.inr ⟨x,rfl,rfl,rfl⟩⟩
  · intro v
    have hs : r.after k ≤ filled r.before (Ports.second r.replace) k := by
      rintro u v (h|⟨j,hj,h|h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨j,hj,h⟩)
      · exact Or.inr ⟨j,hj,h⟩
    rw [Ports.total]
    exact (degree_le_of_le hs).trans ((degree_batch _ _ _ _).trans_eq
      (congrArg (fun x => (r.before k).degree v + x)
        (sum_congr rfl fun j _ => Ports.degree r.replace j k v)))

end Route
end LinearArboricity.Payment
