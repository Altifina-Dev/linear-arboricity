import LinearArboricity.WaitingTrialVolume

/-! First transfer. One request for each real-only trial component
ensures that it acquires a vacancy. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Free.Slots

variable {V W I J : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype J]
    {G H M : SimpleGraph V} {L F : SimpleGraph W} {T : Finset W} {X : Finset V}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {φ : Sym2 W → Sym2 V}
    {μ : I → V → ℝ} {R : I → ℝ} {A : J → SimpleGraph W}

omit [Fintype W] in
lemma windows_le {Y : Finset (Sym2 W)} (h : Windows L Y l k) (hs : F ≤ L) :
    Windows F Y l k := by
  intro u v p hp hl
  have hh := h _ (hp.mapLe hs) (by rwa [← Walk.length_edges,sub_edges,Walk.length_edges])
  rwa [sub_edges] at hh

omit [Fintype W] in
lemma girth_le (h : Girth L l) (hs : F ≤ L) : Girth F l := by
  intro u p hp
  have hh := h _ _ (hp.mapLe hs)
  rwa [← Walk.length_edges,sub_edges,Walk.length_edges] at hh

omit [Fintype V] in
lemma clean_subset (hd : Transfer.Large K d) (hg : Girth L (blockSize d 1000))
    (hr : Sparse L T (blockSize d 500))
    (hw : Windows L (eligible L φ S) (blockSize d 500) 10)
    (hs : F ≤ L) (hc : Core F) (hb : Branches F T) (hn : ∃ x y, F.Adj x y) :
    ∃ B : Finset ↥(eligible L φ S), B.card = d^(r0*12) ∧ ∀ e ∈ B, e.val ∈ F.edgeSet := by
  have hl := (length_estimates hd (by decide : 1 ≤ 500)).2.2
  obtain ⟨x,y,hx⟩ := hn
  have hg' : Girth F (22*blockSize d 500) := by
    have hh := blockSize_gap hd (by decide : 500 < 1000)
    exact fun v q hq => lt_of_le_of_lt (by omega) (girth_le hg hs v q hq)
  have he := (mass hd).trans
    (many_targets hc hg' (by omega) (windows_le hw hs) hb hr hs hx)
  let Y := univ.filter fun e : ↥(eligible L φ S) => e.val ∈ F.edgeSet
  have hh : (F.edgeFinset ∩ eligible L φ S).card ≤ Y.card := by
    refine card_le_card_of_surjOn Subtype.val ?_
    intro e he
    obtain ⟨hf,hs⟩ := mem_inter.mp he
    exact ⟨⟨e,hs⟩,mem_filter.mpr ⟨mem_univ _,mem_edgeFinset.mp hf⟩,rfl⟩
  obtain ⟨B,hB,hB'⟩ := exists_subset_card_eq (s := Y) (show d^(r0*12) ≤ Y.card by omega)
  exact ⟨B,hB',fun _ h => (mem_filter.mp (hB h)).2⟩

theorem first (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hg : Girth L (blockSize d 1000)) (hr : Sparse L T (blockSize d 500))
    (hi : Set.InjOn φ L.edgeSet) (hw : Windows L (eligible L φ S) (blockSize d 500) 10)
    (hs : ∀ i, A i ≤ L) (hc : ∀ i, Core (A i)) (hb : ∀ i, Branches (A i) T)
    (hn : ∀ i, ∃ x y, (A i).Adj x y)
    (hj : ∀ i j, ∀ e ∈ (A i).edgeSet, e ∈ (A j).edgeSet → i = j) :
    ∃ B, Transferred G H M X S μ R d B ∧ ∀ i, ∃ e ∈ (A i).edgeSet, φ e ∈ B.image Subtype.val := by
  choose D hD hA using fun i => clean_subset hd hg hr hw (hs i) (hc i) (hb i) (hn i)
  have ht := hd.cover.degree
  have htest : Trails D K d := by
    have hm := (numerical hd hk).2.2
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · rw [hD,← hm]
      exact div_le_self (Nat.cast_nonneg _) (by norm_num)
    · rw [hD,hm]
    · intro e
      refine le_trans (card_le_one.mpr ?_) (show 1 ≤ d^K from pow_pos (by omega : 0 < d) _)
      exact fun i hi j hj' => hj _ _ _ (hA i _ (mem_filter.mp hi).2) (hA j _ (mem_filter.mp hj').2)
  obtain ⟨B,hb,hb',hs',hbreak,hh',hv,hball⟩ :=
    Free.break_many hd hrec he (project (projectMap S hi) htest) hμ
  refine ⟨B,⟨hb,hb',hs',hh',hv,hball,Free.remaining he hb⟩,?_⟩
  intro i
  obtain ⟨e,he,hh⟩ := hbreak i
  obtain ⟨f,hf,rfl⟩ := mem_map.mp hh
  exact ⟨_,hA i _ hf,mem_image.mpr ⟨_,he,rfl⟩⟩

end LinearArboricity.Terminal.Project
