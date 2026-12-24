import LinearArboricity.WaitingSeatCapacity

/-! The retained vertices have prescribed pairings. At all others
the two possible pairings have equal probability. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling Links

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {d K k l m : ℕ} {S : Slots G s} {y : V → Bool} {T : Finset V}

def Sparse (G : SimpleGraph V) (T : Finset V) (l : ℕ) :=
  ∀ P : Sequence G, P.len = 8*l → (P.inside ∩ T).card ≤ 3*l

omit [Fintype V] in
lemma Sparse.tail (h : Sparse G T l) (P : Sequence G) (hp : 16*l ≤ P.len) (b : Bool) :
    (P.tailPath b (8*l) ∩ T).card ≤ 3*l := by
  let Q : Sequence G := ⟨8*l,fun i => P.turn b (P.len-8*l+i),
    fun i hi => by
      dsimp only
      rw [← Nat.add_assoc]
      exact P.adjacent b _ (by omega),by
      intro i j hi hi' hj he
      exact Nat.add_left_cancel (P.distinct (b := b) (i := P.len-8*l+i)
        (j := P.len-8*l+j) (by omega) (by omega) (by omega) he)⟩
  refine le_trans (card_le_card (inter_subset_inter ?_ Subset.rfl)) (h Q rfl)
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hi,hj⟩ := mem_Ioo.mp hi
  refine mem_image.mpr ⟨i-(P.len-8*l),mem_Ioo.mpr ?_,?_⟩
  · change 0 < i-(P.len-8*l) ∧ i-(P.len-8*l) < 8*l
    omega
  · exact congrArg (P.turn b) (Nat.add_sub_of_le hi.le)

noncomputable def toggle (T : Finset V) (v : V) := coin (if v ∈ T then 0 else 1/2)

lemma prescribed (hy : 0 < weight (toggle T) y) (v : V) (hv : v ∈ T) : y v = false := by
  by_contra! h
  have he : toggle T v (y v) = 0 := by simp [toggle,coin,hv,h]
  exact hy.ne' (prod_eq_zero (mem_univ v) he)

omit [Fintype V] in
lemma rare_tail (S : Slots G s) (h : Sparse G T l) (hl : 0 < l)
    (P : Sequence G) (hp : close l m P) (b : Bool) :
    4*l ≤ ((P.tailPath b (8*l)).filter (rare (S.rule le_rfl) (toggle T) (1/2))).card := by
  let A := P.tailPath b (8*l)
  have he : A.card = 8*l-1 := by
    have hi : Set.InjOn (P.turn b) ↑(Ioo (P.len-8*l) P.len) := by
      intro i hi j hj he
      obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
      obtain ⟨_,hj⟩ := mem_Ioo.mp hj
      exact P.distinct (by omega) hi' hj.le he
    unfold A
    rw [tailPath,card_image_of_injOn hi,Nat.card_Ioo]
    have := hp.1
    omega
  have hh : (A ∩ T).card ≤ 3*l := h.tail P hp.1 b
  have hs : (A \ T).card + (A ∩ T).card = A.card := card_sdiff_add_card_inter _ _
  refine le_trans (show 4*l ≤ (A \ T).card by omega) (card_le_card ?_)
  intro v hv
  obtain ⟨ha,hv⟩ := mem_sdiff.mp hv
  refine mem_filter.mpr ⟨ha,?_⟩
  intro u w
  simp only [toggle,if_neg hv]
  exact S.rare_edge le_rfl v u w

theorem pair_retained (S : Slots G s) (hg : Girth G (16*l)) (hl : 0 < l)
    (hd : ∀ v, G.degree v ≤ 4) (h : Sparse G T l)
    (hu : (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4) :
    ∃ y, (∀ v ∈ T, y v = false) ∧ Clear G (S.rule le_rfl) y l m := by
  have ht (v) : ∑ b, toggle T v b = 1 := coin_sum _
  have hp (v) (b) : 0 ≤ toggle T v b := by
    apply coin_pos <;> split <;> norm_num
  obtain ⟨y,hy,he⟩ := exclude hg hl hd hp ht (S.rare_tail h hl) hu
  exact ⟨y,prescribed hy,hg,fun u v => S.proper le_rfl v u _,he⟩

end LinearArboricity.Terminal.Free.Slots
