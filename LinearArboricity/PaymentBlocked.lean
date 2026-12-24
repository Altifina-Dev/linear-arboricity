import LinearArboricity.PaymentAmbient
import LinearArboricity.PaymentReservoir

/-! Initial watches for the last reservoir. They are charged only
at the original degree, and very small sets need no protection. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


variable {b : Setup V} {P : Result b}

noncomputable def guards (b : Setup V) :=
  (univ.image (fun v => (reservoir b).neighborFinset v)).filter fun U =>
    log b.d^12 ≤ (U.card:ℝ)

lemma reservoir_le (b : Setup V) : reservoir b ≤ b.G := by
  rintro x y ⟨Q,hq,he⟩
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hq
  exact (b.prepared.bundle.family.sub J hj (b.pools.sub _ J hj he)).1

lemma guard_size (b : Setup V) : Watch b.d 3 (guards b) := by
  refine ⟨fun _ h => (mem_filter.mp h).2,fun v => ?_⟩
  have hh : ((guards b).filter (fun U => v ∈ U)) ⊆
      (b.G.neighborFinset v).image (fun x => (reservoir b).neighborFinset x) := by
    intro U hu
    obtain ⟨hu,hv⟩ := mem_filter.mp hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    have he := ((mem_neighborFinset _ _ _).mp hv).symm
    exact mem_image.mpr ⟨x,(mem_neighborFinset _ _ _).mpr (reservoir_le b he),rfl⟩
  refine ((card_le_card hh).trans card_image_le).trans ?_
  rw [card_neighborFinset_eq_degree]
  exact (b.degree v).trans (Nat.le_self_pow (by decide) _)

lemma tiny (b : Setup V) : log b.d^12 ≤ iota b.w * b.n := by
  have ht := (pow_le_pow_left₀ b.transfer.pos.le b.large.log 12).trans
    (spare_room b (by decide))
  exact ht.trans ((by ring : (b.n:ℝ)/L2 b.d = 1 / L2 b.d * b.n).le.trans
    (mul_le_mul_of_nonneg_right (inverse_cost b) (Nat.cast_nonneg _)))

lemma carried (f : Run b P (guards b)) (v : V) :
    (degIn (reservoir b) f.last.X v:ℝ) ≤ 16*iota b.w*b.n := by
  let U := (reservoir b).neighborFinset v
  by_cases h : log b.d ^ 12 ≤ (U.card:ℝ)
  · have hm : U ∈ guards b := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v),h⟩
    have hs := f.saved U hm
    change (degIn (reservoir b) (f.last.X \ b.X₁) v:ℝ) ≤
      iota b.w / 4 * ((reservoir b).neighborFinset v).card at hs
    rw [card_neighborFinset_eq_degree] at hs
    have hu := degIn_union (reservoir b) b.X₁ (f.last.X \ b.X₁) v
    rw [union_sdiff_of_subset f.last.history.old] at hu
    have hi := b.scales.iota_pos
    have hh := mul_le_mul_of_nonneg_left (reservoir_degree b v) hi.le
    have ht := mul_le_mul_of_nonneg_left (last_duration b) hi.le
    linarith only [hu,hs,reservoir_blocked b v,hh,ht,
      mul_nonneg hi.le (Nat.cast_nonneg (α := ℝ) b.n)]
  · have hu : degIn (reservoir b) f.last.X v ≤ U.card := card_le_card inter_subset_left
    exact (Nat.cast_le.mpr hu).trans ((le_of_not_ge h).trans ((tiny b).trans
      (by linarith only [mul_nonneg b.scales.iota_pos.le (Nat.cast_nonneg (α := ℝ) b.n)])))

lemma sum_cost (G H R : SimpleGraph V) (sub : R ≤ G ⊔ H) (X : Finset V) (v : V) :
    (degIn R X v:ℝ) ≤ degIn G X v + degIn H X v := by
  have hh : R.neighborFinset v ∩ X ⊆
      (G.neighborFinset v ∩ X) ∪ (H.neighborFinset v ∩ X) := by
    intro u hu
    obtain ⟨ha,hx⟩ := mem_inter.mp hu
    rcases sub ((mem_neighborFinset _ _ _).mp ha) with he | he
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,hx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,hx⟩)
  exact_mod_cast (card_le_card hh).trans (card_union_le _ _)

lemma sup_cost (G H : SimpleGraph V) (X : Finset V) (v : V) :
    (degIn (G ⊔ H) X v:ℝ) ≤ degIn G X v + degIn H X v :=
  sum_cost G H _ le_rfl X v

lemma residue_blocked (f : Run b P (guards b)) (v : V) :
    (degIn f.last.remaining f.last.X v:ℝ) ≤ 32*iota b.w*size b/2 := by
  have hh := (Nat.cast_le.mpr (degree_sub (cover_remaining f.last) f.last.X v)).trans
    (sup_cost _ _ _ _)
  have he := sup_cost b.remainder (reservoir b) f.last.X v
  have hr : (degIn b.remainder f.last.X v:ℝ) ≤ iota b.w*b.n :=
    (f.last.neighbors le_rfl none v).2.1
  have hf : (degIn (loose f.last) f.last.X v:ℝ) ≤ freeCost b :=
    (Nat.cast_le.mpr (show degIn (loose f.last) f.last.X v ≤ (loose f.last).degree v
      from card_le_card inter_subset_left)).trans (f.free v)
  have hs : freeCost b ≤ 4 * (b.n:ℝ) * iota b.w := by
    rw [mul_comm _ (iota b.w)]
    exact (free_small b).trans ((by ring :
      4*(b.n:ℝ) / L2 b.d = 1 / L2 b.d * (4*b.n)).le.trans
      (mul_le_mul_of_nonneg_right (inverse_cost b) (by positivity)))
  unfold size
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hh,he,hr,hf,hs,carried f v,b.scales.iota_pos,
    mul_nonneg b.scales.iota_pos.le (Nat.cast_nonneg (α := ℝ) b.n)]

end LinearArboricity.Payment.Prime
