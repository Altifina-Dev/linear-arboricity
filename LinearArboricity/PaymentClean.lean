import LinearArboricity.PaymentWindows

/-! Blocking a new vertex can spoil at most two edges of any one
color. Charge losses to the watched set of ends of the listed edges. -/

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

namespace Clean

open Terminal.Sequence

variable {G : SimpleGraph V} {S T : Finset (Sym2 V)} {Y X : Finset V}
    {d : ℕ} {η : ℝ}

lemma size (hd : ∀ v, G.degree v ≤ 2) (hs : S ⊆ G.edgeFinset) :
    S.card ≤ (pathEnds S).card * 2 := by
  have hh : S ⊆ (pathEnds S).biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      refine mem_biUnion.mpr ⟨v,mem_biUnion.mpr ⟨_,he,by simp⟩,?_⟩
      rw [incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨hs he,by simp⟩
  exact (card_le_card hh).trans (card_biUnion_le_card_mul _ _ _
    (by intro v _; rw [card_incidenceFinset_eq_degree]; exact hd v))

lemma enough (hd : ∀ v, G.degree v ≤ 2) (hs : S ⊆ G.edgeFinset)
    (hl : 2*log d ^ 12 ≤ (S.card:ℝ)) : log d ^ 12 ≤ ((pathEnds S).card:ℝ) := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (size hd hs)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh,hl]

lemma damage (hd : ∀ v, G.degree v ≤ 2) (hs : S ⊆ G.edgeFinset) (X Y : Finset V) :
    (survives S X).card ≤ (survives S Y).card + (pathEnds S ∩ (Y \ X)).card * 2 := by
  have hh : survives S X ⊆ survives S Y ∪
      (pathEnds S ∩ (Y \ X)).biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    obtain ⟨he,hx⟩ := mem_survives.mp he
    by_cases hn : ∀ v ∈ e, v ∉ Y
    · exact mem_union_left _ (mem_survives.mpr ⟨he,hn⟩)
    push_neg at hn
    obtain ⟨v,hv,hy⟩ := hn
    refine mem_union_right _ (mem_biUnion.mpr ⟨v,mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr hv⟩,
      mem_sdiff.mpr ⟨hy,hx v hv⟩⟩,?_⟩)
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨hs he,hv⟩
  refine (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le_card_mul _ _ _ (by
    intro v _; rw [card_incidenceFinset_eq_degree]; exact hd v)

lemma drift (hd : ∀ v, G.degree v ≤ 2) (hs : S ⊆ G.edgeFinset)
    (hh : ((pathEnds S ∩ (Y \ X)).card:ℝ) ≤ η * (pathEnds S).card)
    (hp : 0 ≤ η) :
    ((survives S X).card:ℝ) ≤ (survives S Y).card + 4*η*S.card := by
  have he := (Nat.cast_le (α := ℝ)).mpr (damage hd hs X Y)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  have hv := (Nat.cast_le (α := ℝ)).mpr (pair_size S)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  linarith only [he,hh,mul_le_mul_of_nonneg_left hv hp]

lemma retain (hd : ∀ v, G.degree v ≤ 2) (hs : S ⊆ G.edgeFinset)
    (hh : ((pathEnds S ∩ (Y \ X)).card:ℝ) ≤ η * (pathEnds S).card)
    (hp : 0 ≤ η) (hm : η ≤ 1/200)
    (hc : S.card ≤ 30*(survives S X).card) :
    (S.card:ℝ)/100 ≤ (survives S Y).card := by
  have he := drift hd hs hh hp
  have hv := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  linarith only [he,hv,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) S.card),
    Nat.cast_nonneg (α := ℝ) S.card]

omit [Fintype V] in
lemma filterLength {l : List (Sym2 V)} (hl : l.Nodup) (S : Finset (Sym2 V)) (X : Finset V) :
    (l.filter (· ∈ survives S X)).length ≤ (survives l.toFinset X).card := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  refine card_le_card fun e he => ?_
  obtain ⟨he,hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
  exact mem_survives.mpr ⟨List.mem_toFinset.mpr he,(mem_survives.mp (of_decide_eq_true hc)).2⟩

omit [Fintype V] in
lemma card_union {I : Type*} (B : Finset I) (E : I → Finset (Sym2 V))
    (h : (B : Set I).PairwiseDisjoint E) (Y : Finset V) :
    (survives (B.biUnion E) Y).card = ∑ j ∈ B, (survives (E j) Y).card := by
  have he : survives (B.biUnion E) Y = B.biUnion fun j => survives (E j) Y := by
    ext e
    simp only [mem_survives,mem_biUnion]
    exact ⟨fun ⟨⟨j,hj,he⟩,hp⟩ => ⟨j,hj,he,hp⟩,fun ⟨j,hj,he,hp⟩ => ⟨⟨j,hj,he⟩,hp⟩⟩
  rw [he,card_biUnion]
  exact fun j hj k hk hn => (h hj hk hn).mono (filter_subset _ _) (filter_subset _ _)

lemma keep_eq (G : SimpleGraph V) (Y : Finset V) :
    (keep G (· ∉ Y)).edgeFinset = survives G.edgeFinset Y := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp [mem_survives,keep]

end Clean
end LinearArboricity.Payment
