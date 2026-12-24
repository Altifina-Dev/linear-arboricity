import LinearArboricity.WaitingLight

/-! No transfer round can block more than four neighbors of one vertex.
Only one moved edge can meet the neighborhood enlarged by one step. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer

universe u

variable {V : Type u} [Fintype V] {I : Type*}
    {G M H : SimpleGraph V} {d r : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {T : Finset (Finset V)} {B : Finset ↥P} {X : Finset V}
    {v : V}

lemma mark_ball (hs : M ≤ G) {e : Sym2 V} {x : V} (hx : x ∈ mark M e)
    (hy : x ∈ Body.ball G v r) : ∃ w ∈ e, w ∈ Body.ball G v (r + 1) := by
  obtain ⟨w, hw, hu⟩ := mem_biUnion.mp hx
  refine ⟨w, Sym2.mem_toFinset.mp hw, ?_⟩
  rcases mem_insert.mp hu with rfl | hu
  · exact Pool.ball_mono (Nat.le_succ _) hy
  · exact Pool.in_next hy (hs ((mem_neighborFinset _ _ _).mp hu).symm)

lemma Round.unique (a : Round G M P ψ T d B) (hr : 2*r ≤ r0)
    {e f : ↥P} (he : e ∈ B) (hf : f ∈ B) {x y : V}
    (hx : x ∈ e.val) (hy : y ∈ f.val) (hx' : x ∈ Body.ball G v r)
    (hy' : y ∈ Body.ball G v r) : f = e := by
  obtain ⟨_, p, hp⟩ := mem_filter.mp hx'
  obtain ⟨_, q, hq⟩ := mem_filter.mp hy'
  refine a.separate _ he _ hf (mem_near.mpr ⟨x, hx, y, hy,
    mem_filter.mpr ⟨mem_univ _, p.reverse.append q, ?_⟩⟩)
  rw [Walk.length_append, Walk.length_reverse]
  omega

lemma Round.ball (a : Round G M P ψ T d B) (hr : 2*(r+1) ≤ r0)
    (h : Eligible G M P d) (hs : M ≤ G) (v : V) :
    (Body.ball G v r ∩ blocked M B).card ≤ 4 := by
  rcases (Body.ball G v r ∩ blocked M B).eq_empty_or_nonempty with hh | ⟨x, hx⟩
  · simp [hh]
  obtain ⟨hx', hh⟩ := mem_inter.mp hx
  obtain ⟨e, he, hx⟩ := mem_biUnion.mp hh
  obtain ⟨w, hw, hw'⟩ := mark_ball hs hx hx'
  refine le_trans (card_le_card ?_) (h.mark_card e.val)
  intro y hy
  obtain ⟨hy', hh⟩ := mem_inter.mp hy
  obtain ⟨f, hf, hy⟩ := mem_biUnion.mp hh
  obtain ⟨z, hz, hz'⟩ := mark_ball hs hy hy'
  exact a.unique hr he hf hw hz hw' hz' ▸ hy

lemma Round.neighbors (a : Round G M P ψ T d B) (h : Eligible G M P d)
    (hs : M ≤ G) (hh : H ≤ G) (v : V) : degIn H (blocked M B) v ≤ 4 := by
  refine le_trans (card_le_card ?_) (a.ball (r := 1) (by decide) h hs v)
  intro y hy
  obtain ⟨hy', hb⟩ := mem_inter.mp hy
  have ha := hh ((mem_neighborFinset _ _ _).mp hy')
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, .cons ha .nil, by simp⟩, hb⟩

lemma Round.incident (a : Round G M P ψ T d B) (v : V) :
    (B.filter (fun e => v ∈ e.val)).card ≤ 1 := by
  have hv : v ∈ Body.ball G v 0 := mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩
  refine card_le_one.mpr ?_
  intro e he f hf
  exact a.unique (by decide : 2*0 ≤ r0) (mem_filter.mp hf).1 (mem_filter.mp he).1
    (mem_filter.mp hf).2 (mem_filter.mp he).2 hv hv

end LinearArboricity.Transfer
