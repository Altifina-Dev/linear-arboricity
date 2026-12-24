import LinearArboricity.FullWireHamilton

/-! Initial and return layers of §11.1. The conclusion for the
return layers measures the fraction of all ordered partitions of
the remaining vertices, with arbitrary fixed endpoints. -/

open Finset Real Equiv
open scoped Classical

namespace LinearArboricity.Cut

open FullProb

variable {U : Type*} [Fintype U] {ζ t : ℝ} {E : U → U → Prop}

/-- Unweighted cut ratio of the bipartite graph of arcs. -/
def LayerCut (E : U → U → Prop) (ζ t α : ℝ) (X Y : Finset U) :=
  CutRatio (arcs (fun u : X => fun v : Y => E u v)) (unitSide X) (unitSide Y)
    (target ζ / 100 * t * α)

omit [Fintype U] in
lemma layer_cut (hp : 0 < ζ) (ht : 0 < t) {X Y : Finset U} {α : ℝ} (ha : 0 ≤ α)
    (h : Expands (arcs (fun u : X => fun v : Y => E u v)) (unitSide X) (unitSide Y)
      (target ζ / 64 * t * α)) : LayerCut E ζ t α X Y := by
  intro S T hs ht'
  have hw (u : X) (v : Y) : 0 ≤ arcs (fun u : X => fun v : Y => E u v) u v := by
    unfold arcs
    split <;> norm_num
  have hh : 0 ≤ target ζ := Real.rpow_nonneg hp.le _
  refine le_trans ?_ ((cut_ratio_iff hw).mpr h S T hs ht')
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hh (by norm_num) (by norm_num)) ht.le) ha

variable [Nonempty U]

/-- Every zone passes the incoming and outgoing tests. In fact the
cut ratio is certified for every ordered pair of equally sized zones. -/
theorem ArcHypotheses.layers_claim (h : ArcHypotheses E ζ t) (hm : Mixing ζ) :
    ∃ T : Zone ζ → Finset U, Zones E ζ t T ∧
      ∀ i j, (T i).card = (T j).card →
        LayerCut E ζ t ((T i).card/(Fintype.card U:ℝ)) (T i) (T j) := by
  let w := widths (Fintype.card U) ζ
  have hw := hm.widths_fit (Fintype.card U)
  have hl (i) : ⌊(Fintype.card U:ℝ)/ζ^40⌋₊ ≤ w i := by
    rcases i with i|(i|i)
    · exact hm.widths_anti _ (by decide : 15 ≤ 40)
    · exact hm.widths_anti _ (by decide : 24 ≤ 40)
    · exact le_rfl
  have hp := h.pos
  have hh : 1 ≤ ⌊(Fintype.card U:ℝ)/ζ^40⌋₊ :=
    Nat.le_floor (by norm_num; linarith only [(le_div_iff₀ (pow_pos hp _)).mpr h.lower_order])
  have hi : Fintype.card (Zone ζ) ≤ Fintype.card U :=
    le_trans (by simpa using sum_le_sum (s := univ) (fun i _ => hh.trans (hl i))) hw
  obtain ⟨S,hs,hd⟩ := reserve_templates hw
  obtain ⟨e,he,hc⟩ := h.choose_layers S hi (fun i => (hl i).trans (hs i).ge)
  let T (i) := (S i).image e
  have hc' (i) : (T i).card = (S i).card := card_image_of_injective _ e.injective
  refine ⟨T,⟨fun i => (hc' i).trans (hs i),?_,?_,?_⟩,?_⟩
  · intro i j hij
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,he⟩ := mem_image.mp hv
    exact disjoint_left.mp (hd i j hij) hx (e.injective he ▸ hy)
  · intro i
    simpa only [hs] using (he i).1
  · intro i
    simpa only [hs] using (he i).2
  · intro i j hij
    rw [hc',hc'] at hij
    rw [hc']
    exact layer_cut hp h.start.matrix.time (by positivity) (hc i j (by simp only [hij])).1

variable {k : ℕ}

noncomputable def divisions (A B C : Finset U) (k : ℕ) :=
  univ.filter fun T : Fin k → Finset U => PartitionRows A B C T ∧ ∀ i, (T i).card = B.card

def ReturnGood (E : U → U → Prop) (ζ t : ℝ) (B C : Finset U)
    (T : Fin k → Finset U) :=
  let α := B.card / (Fintype.card U:ℝ)
  ∀ i ≤ k, let X := rowAt B C T i
           let Y := rowAt B C T (i+1)
           Incoming E X (α*t) (4*(1/ζ^4)) ∧
           Incoming (fun v u => E u v) Y (α*t) (4*(1/ζ^4)) ∧ LayerCut E ζ t α X Y

/-- Uniform probability for the return-layer claim, with A the
complement of the occupied set and B,C the exit and entry zones. -/
theorem ArcHypotheses.return_claim (h : ArcHypotheses E ζ t) {A : Finset U}
    (hx : (Aᶜ.card : ℝ) ≤ (2/ζ^12) * Fintype.card U)
    (hin : ∀ v, ((Aᶜ.filter fun u => E u v).card : ℝ) ≤ 3/ζ^12 * t)
    (hout : ∀ u, ((Aᶜ.filter fun v => E u v).card : ℝ) ≤ 3/ζ^12 * t)
    (B C : Finset U) (hc : C.card = B.card)
    (hm : ⌊(Fintype.card U : ℝ)/ζ^40⌋₊ ≤ B.card)
    (hB : GoodLayer E (ζ^50) t (1/ζ^4) (B.card / (Fintype.card U : ℝ)) B)
    (hC : GoodLayer (fun v u => E u v) (ζ^50) t (1/ζ^4) (C.card / (Fintype.card U : ℝ)) C)
    (hd : Disjoint B C) (hba : Disjoint B A) (hca : Disjoint C A)
    (hk : A.card = k * B.card) :
    let D := divisions A B C k
    0 < (((D.filter (ReturnGood E ζ t B C)).card:ℝ) / D.card) := by
  have ha : 0 < A.card := Nat.cast_pos.mp (h.available hx).1
  have hk' : 0 < k ∧ 0 < B.card := by
    rw [hk] at ha
    constructor <;> apply Nat.pos_of_ne_zero <;> intro he <;> simp [he] at ha
  letI : Nonempty (Fin k) := ⟨⟨0,hk'.1⟩⟩
  have hi : Fintype.card (Fin k) ≤ Fintype.card U := by
    rw [Fintype.card_fin]
    exact (Nat.le_mul_of_pos_right k hk'.2).trans (hk.symm.le.trans (card_le_univ A))
  obtain ⟨S,hs,hu⟩ := templates hk
  obtain ⟨e,he⟩ := h.return_layers hx hin hout B C hc hm hB hC S hi hs
  let T (i : Fin k) := ((S i).image e).image Subtype.val
  have hp : T ∈ divisions A B C k := by
    refine mem_filter.mpr ⟨mem_univ _,⟨hd,hba,hca,fun i u hu => ?_,fun u ha => (hu e u).mp ha⟩,?_⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hu
      exact a.property
    · intro i
      unfold T
      rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ e.injective]
      exact hs i
  have hh : ReturnGood E ζ t B C T := by
    intro i hi X Y
    have hu : X = B ∨ ∃ j, X = T j := by
      cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        have hl : i < k := hi
        exact Or.inr ⟨⟨i,hl⟩,by simp [X,rowAt,hl]⟩
    have hv : Y = C ∨ ∃ j, Y = T j := by
      by_cases hl : i < k
      · exact Or.inr ⟨⟨i,hl⟩,by simp [Y,rowAt,hl]⟩
      · exact Or.inl (by simp [Y,rowAt,hl])
    obtain ⟨hl,hr,hc,_⟩ := he X Y hu hv
    exact ⟨hl,hr,layer_cut h.pos h.start.matrix.time (by positivity) hc⟩
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨T,mem_filter.mpr ⟨hp,hh⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨T,hp⟩))

end LinearArboricity.Cut
