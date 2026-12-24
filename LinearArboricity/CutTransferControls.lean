import LinearArboricity.CutTransferRange

/-!
The four control sets in the stage matching. Each point belongs only to
controls associated with one expander.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

abbrev Local (J : SimpleGraph Y) (k : ℕ) :=
  ↥(verts J) ⊕ ↥(verts J) ⊕ (Fin k × ↥(verts J)) ⊕ (Fin k × Bool)

abbrev Index (T : I → Payment.Task Y k) := Σ i, Local (T i).J k

noncomputable def controls (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V)
    (a : Fin n → I) (l r : Fin n → Y) : Index T → Finset (Point V n)
  | ⟨i,.inl u⟩ => (incident a l r i u).image Sum.inl
  | ⟨i,.inr (.inl u)⟩ => (univ.biUnion fun c ↦ R i c u).image Sum.inr
  | ⟨i,.inr (.inr (.inl (c,u)))⟩ => ((T i).Q.neighborFinset u |>.biUnion (R i c)).image Sum.inr
  | ⟨i,.inr (.inr (.inr (c,b)))⟩ =>
    ((if b then (T i).A else (T i).B).biUnion (R i c)).image Sum.inr

noncomputable def sizes (T : I → Payment.Task Y k) (q : ℝ) : Index T → ℝ
  | ⟨_,.inl _⟩ => 2 * q
  | ⟨_,.inr (.inl _)⟩ => 2 * q
  | ⟨_,.inr (.inr (.inl _))⟩ => 2 * q
  | ⟨i,.inr (.inr (.inr _))⟩ => (verts (T i).J).card

def atGroup (R : I → Fin k → Y → Finset V) (a : Fin n → I) (i : I) : Point V n → Prop
  | .inl j => a j = i
  | .inr x => ∃ c v, x ∈ R i c v

omit [Fintype V] in
lemma local_index {z : Index T} {y : Point V n} (hy : y ∈ controls T R a l r z) :
    atGroup R a z.1 y := by
  rcases z with ⟨i,u|u|⟨c,u⟩|⟨c,b⟩⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (at_end hj).1
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
    exact ⟨c,_,hc⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact ⟨_,v,hv⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact ⟨_,v,hv⟩

lemma Sites.group_unique (b : Sites M R) {y : Point V n} {z z' : Index T}
    (hy : y ∈ controls T R a l r z) (hy' : y ∈ controls T R a l r z') :
    z.1 = z'.1 := by
  have h₁ := local_index hy
  have h₂ := local_index hy'
  cases y with
  | inl j => exact Eq.trans (Eq.symm h₁) h₂
  | inr x =>
    obtain ⟨_,_,hx⟩ := h₁
    obtain ⟨_,_,hx'⟩ := h₂
    exact (b.unique _ _ _ _ _ _ _ hx hx').1

lemma StageSize.local_count (s : StageSize d k q) {J : SimpleGraph Y} (h : Expander J d) :
    (Fintype.card (Local J k) : ℝ) ≤ exp (height d) := by
  have hn := s.large.bounds.large
  have hk := (Nat.cast_le (α := ℝ)).mpr (s.small.trans s.large.dom)
  have hj := (Nat.cast_le (α := ℝ)).mpr h.size
  have hh := mul_le_mul hk hj (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ho : (1:ℝ) ≤ n0 d := by linarith only [hn]
  have hs := le_self_pow₀ ho (by decide : 2 ≠ 0)
  have hm := mul_le_mul_of_nonneg_right hn (sq_nonneg (n0 d:ℝ))
  refine le_trans ?_ s.ambient
  simp only [Local,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hk,hj,hh,hs,hm,ho]

lemma Post.occurs [Fintype I] (b : Post T M R d q t) (s : StageSize d k q)
    (a : Fin n → I) (l r : Fin n → Y) (y : Point V n) :
    ((univ.filter fun z ↦ y ∈ controls T R a l r z).card : ℝ) ≤ exp (height d) := by
  let S := univ.filter fun z ↦ y ∈ controls T R a l r z
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    let e : Local (T z.1).J k → Index T := fun j ↦ ⟨z.1,j⟩
    have hs : S ⊆ univ.image e := by
      intro w hw
      have hh := b.group_unique (mem_filter.mp hz).2 (mem_filter.mp hw).2
      rcases z with ⟨i,j⟩
      rcases w with ⟨u,v⟩
      change i = u at hh
      subst u
      exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
    exact le_trans (Nat.cast_le.mpr (((card_le_card hs).trans card_image_le).trans_eq card_univ))
      (s.local_count (b.data z.1).expander)
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

end LinearArboricity.Cycles.StageRanks
