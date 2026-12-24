import LinearArboricity.CutTransferRisk

/-!
The two sided tests and coincidence events for the pools. Each mark
is read only by events at one expander.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

abbrev SitePair (J : SimpleGraph Y) := ↥(verts J) × ↥(verts J)

abbrev Queries (T : Payment.Task Y k) :=
  Fin k × Bool ⊕ {v : SitePair T.J // T.Q.Adj v.1 v.2}

abbrev Query (T : I → Payment.Task Y k) := Σ i, Queries (T i)

noncomputable def onSide (T : Payment.Task Y k) (R : Y → Finset V) (d : ℕ) (t : ℝ)
    (A B : Finset Y) :=
  checkSide (fun v : A ↦ R v) (array T.Q A B (share d T.J) t) d t (testRange T.J d t)

noncomputable def events (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V)
    (d : ℕ) (t : ℝ) : Query T → Cut.Draw.Task V
  | ⟨i,.inl (c,true)⟩ => onSide (T i) (R i c) d t (T i).A (T i).B
  | ⟨i,.inl (c,false)⟩ => onSide (T i) (R i c) d t (T i).B (T i).A
  | ⟨i,.inr z⟩ => overlap (fun c ↦ R i c z.val.1) (fun c ↦ R i c z.val.2) (tau d) k

omit [Fintype V] in
lemma local_event {z : Query T} (hx : x ∈ (events T R d t z).scope) :
    ∃ c v, x ∈ R z.1 c v := by
  rcases z with ⟨i,⟨c,_|_⟩|w⟩ <;> simp only [events,onSide,checkSide,Cut.Draw.overlap,Cut.Draw.reads] at hx
  · obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact ⟨_,_,hv⟩
  · obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact ⟨_,_,hv⟩
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hj with hh | hh <;> exact ⟨_,_,hh⟩

lemma StageSize.queries (s : StageSize d k q) (b : (T i).Shape d) :
    (Fintype.card (Queries (T i)) : ℝ) ≤ (n0 d:ℝ)^3 := by
  have hn := s.large.bounds.large
  have hk := (Nat.cast_le (α := ℝ)).mpr (s.small.trans s.large.dom)
  have hj := (Nat.cast_le (α := ℝ)).mpr b.expander.size
  have hh := mul_le_mul hj hj (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ho : (1:ℝ) ≤ n0 d := by linarith only [hn]
  have hs := le_self_pow₀ ho (by decide : 2 ≠ 0)
  have hm := mul_le_mul_of_nonneg_right hn (sq_nonneg (n0 d:ℝ))
  have he := (Nat.cast_le (α := ℝ)).mpr (Fintype.card_subtype_le
    (fun v : SitePair (T i).J ↦ (T i).Q.Adj v.1 v.2))
  simp only [Queries,SitePair,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  linarith only [hk,hh,hs,hm,ho,he]

lemma Post.event_col [Fintype I] (b : Post T M R d q t) (s : StageSize d k q) (x : V) :
    ((univ.filter fun z ↦ x ∈ (events T R d t z).scope).card : ℝ) ≤ (n0 d:ℝ)^3 := by
  let S := univ.filter fun z ↦ x ∈ (events T R d t z).scope
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    let e : Queries (T z.1) → Query T := fun j ↦ ⟨z.1,j⟩
    have hs : S ⊆ univ.image e := by
      intro w hw
      obtain ⟨_,_,hx⟩ := local_event (mem_filter.mp hz).2
      obtain ⟨_,_,hy⟩ := local_event (mem_filter.mp hw).2
      have hh := (b.unique _ _ _ _ _ _ _ hx hy).1
      rcases z with ⟨i,j⟩
      rcases w with ⟨u,v⟩
      change i = u at hh
      subst u
      exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
    exact le_trans (Nat.cast_le.mpr (((card_le_card hs).trans card_image_le).trans_eq card_univ))
      (s.queries (T := T) (b.data z.1))
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

omit [Fintype Y] in
lemma Sites.cells (b : Sites M R) (i : I) (c : Fin k) (A : Finset Y) :
    Cells (fun v : A ↦ R i c v) :=
  ⟨fun _ ↦ b.bound _ _ _,fun _ _ _ h h' ↦ Subtype.ext (b.unique _ _ _ _ _ _ _ h h').2.2⟩

omit [Fintype Y] in
lemma Sites.cell_colors (b : Sites M R) (i : I) (u : Y) :
    Cells (fun c ↦ R i c u) :=
  ⟨fun _ ↦ b.bound _ _ _,fun _ _ _ h h' ↦ (b.unique _ _ _ _ _ _ _ h h').2.1⟩

omit [Fintype Y] in
lemma Sites.near (b : Sites M R) (i : I) (h : u ≠ v) :
    Neighbors (fun c ↦ R i c u) (fun c ↦ R i c v) := by
  refine ⟨b.cell_colors i u,b.cell_colors i v,fun _ ↦ disjoint_left.mpr ?_,?_⟩
  · exact fun _ hx hx' ↦ h (b.unique _ _ _ _ _ _ _ hx hx').2.2
  · intro j l x hx hx'
    rcases mem_union.mp hx with hj | hj <;> rcases mem_union.mp hx' with hl | hl <;>
      exact (b.unique _ _ _ _ _ _ _ hj hl).2.1

end LinearArboricity.Cycles.StageRanks
