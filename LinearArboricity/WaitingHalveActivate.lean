import LinearArboricity.WaitingHalveState

/-! Initializing the clean windows and the activated groups. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace RoundBoard

variable (p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ k r z 3 I U)

lemma included (w : I) : p.graph w ≤ b.G := by
  have hh : b.H ≤ b.G \ (b.L₀ ⊔ b.M₀) := by
    rw [b.prepared.bundle.cover]
    exact le_sup_left
  intro u v huv
  exact (hh huv.1).1

lemma clean_edges (h : p.Clean) :
    ∃ S, Transfer.Eligible b.G p.N S b.d ∧ (∀ e ∈ S, ∃ w, e ∈ (p.graph w).edgeSet) ∧
      ∀ w, Windows (p.graph w) S (blockSize b.d 500) 5 := by
  let S := survives (univ.biUnion p.T) p.X
  have hp : ∀ e ∈ S, ∃ w, e ∈ (p.graph w).edgeSet := by
    intro e he
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_survives.mp he).1
    exact ⟨w,mem_list.mp (by rw [p.edges]; exact hw)⟩
  refine ⟨S,⟨fun v => b.degree v,p.exposed.receiver.matching,?_,?_,?_⟩,hp,?_⟩
  · intro e he
    obtain ⟨w,hw⟩ := hp e he
    exact edgeSet_mono (p.included w) hw
  · intro e he v hv
    exact (p.exposed.receiver.clear v).mpr ((mem_survives.mp he).2 v hv)
  · intro e he
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_survives.mp he).1
    exact fun hm => p.exposed.free w e hw (edgeSet_mono le_sup_right hm)
  · obtain ⟨F,Z,Y,hX,hy,hf⟩ := h
    intro w x y q hq hlen
    have hc : Separation.Covers (p.graph w) (Z ∪ Y) S := by
      intro x y he hx hy
      refine mem_survives.mpr ⟨mem_biUnion.mpr ⟨w,mem_univ _,he.2⟩,?_⟩
      rw [hX]
      intro u hu
      rcases Sym2.mem_iff.mp hu with rfl|rfl
      · exact hx
      · exact hy
    have hl : 1000 ≤ q.length := by
      rw [hlen]
      exact_mod_cast (show (1000:ℝ) ≤ blockSize b.d 500 from
        le_trans ((by norm_num : (1000:ℝ) ≤ 1000000000).trans (Links.big b.transfer))
          (blockSize_low b.transfer (by decide)))
    exact hlen.ge.trans ((hf w).clean_window hy (by decide) (p.included w) hc hq hl)

theorem activate (params : Endgame.Parameters b) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (hr : 2^r*k = b.ks.get i) (hz : z ≤ r) (hl : log b.w/2 ≤ k) (hu : (k:ℝ) ≤ 2*log b.w)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) (h : p.Clean) :
    Nonempty (Activated b i s A D k r z I U) := by
  obtain ⟨T,f,part,R,hR,ht,hw⟩ := p.reserve params course hr hl hu hg
  obtain ⟨S,he,hp,hwin⟩ := p.clean_edges h
  have hh := (params.reserve hl hu).degree
  push_cast at hh
  refine ⟨⟨course,p.L,p.N,p.X,p.graph,S,T,f,p.labels,part,R,hr,hz,hh,
    p.labels.room p.capacity p.tests.book,p.tests.book,p.tests.blocked,p.left,p.right,p.expenses,
    ?_,he,hp,hg,ht,hwin,hw,hR.relax (residual_start _ _)⟩⟩
  simp only [p.edges]
  exact p.exposed

end RoundBoard
end LinearArboricity.Channel
