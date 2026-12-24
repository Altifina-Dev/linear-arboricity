import LinearArboricity.CutTransferOffers
import LinearArboricity.CutTransferPorts

/-! Multiplicative control of the sampled cuts gives degrees and expansion. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Assign

open LocalLemma

variable {V J : Type*} [Fintype V] [Fintype J] {tag : V → J} {w : V → ℝ} {a b t ε : ℝ}

def Deviation (W : V → V → ℝ) (E : V → V → Prop) (ε : ℝ) :=
  ∀ A B, let m := crossing W (unitSide V) (unitSide V) A B
    |crossing (arcs E) (unitSide V) (unitSide V) A B - m| ≤ ε * m

variable {W : V → V → ℝ} {E : V → V → Prop} {γ : ℝ}

theorem Deviation.dual (h : Deviation W E ε) : Deviation (transpose W) (fun v u ↦ E u v) ε := by
  intro A B
  have hh := h B A
  rw [crossing_swap W, crossing_swap (arcs E)] at hh
  exact hh

theorem Deviation.ratio (h : Deviation W E ε) (he : ε ≤ 1)
    (hg : Expands W (unitSide V) (unitSide V) γ) :
    Expands (arcs E) (unitSide V) (unitSide V) ((1-ε)*γ) := by
  intro A B
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (hg _ _) (sub_nonneg.mpr he)) ?_
  linarith only [(abs_le.mp (h A B)).1]

theorem Deviation.degrees (h : Deviation W E ε) (ht : 0 < t)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hu : ∀ v, t*(1-ε) ≤ ∑ u, W u v ∧ ∑ u, W u v ≤ t*(1+ε)) :
    Incoming E univ t (3*ε) := by
  intro v
  have hh := h ∅ {v}
  simp only [crossing,rect,unitSide,level,id_eq,sum_empty,compl_empty,sum_singleton,
    zero_add,one_mul,mul_one,arcs] at hh
  simp only [sum_boole] at hh
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  have hp := mul_nonneg ht.le (sq_nonneg ε)
  have he'' := mul_le_mul_of_nonneg_left he' (mul_nonneg ht.le he)
  have h₁ := mul_le_mul_of_nonneg_left (hu v).1 (sub_nonneg.mpr he')
  have h₂ := mul_le_mul_of_nonneg_left (hu v).2 (by linarith only [he] : 0 ≤ 1+ε)
  constructor <;> linarith only [h₁,h₂,hl,hr,hp,he'',mul_nonneg ht.le he]

end LinearArboricity.Cut.Assign

namespace LinearArboricity.Cut.Assign

open LocalLemma

variable {I J : Type*} [Fintype I] [Fintype J] {X : I → Type*} [∀ i, Fintype (X i)]
    {b t ε γ ζ : ℝ} {w : Offer X → ℝ} {tag : Offer X → J} {i : I} {x : J → Option (Offer X)}

omit [Fintype I] [Fintype J] in
theorem Accurate.deviation (h : Accurate tag w ε i x) :
    Deviation (expected w i) (edge tag x i) ε := by
  intro A B
  have he (A B : Finset (X i)) (hh : A.card+B.card ≤ Fintype.card (X i)) :
      |crossing (arcs (edge tag x i)) (unitSide (X i)) (unitSide (X i)) A B -
        crossing (expected w i) (unitSide (X i)) (unitSide (X i)) A B| ≤
      ε * crossing (expected w i) (unitSide (X i)) (unitSide (X i)) A B := by
    by_cases hp : 0 < A.card+B.card
    · simpa only [across_total, across_sum] using h A B ⟨hp,hh⟩
    obtain rfl : A = ∅ := card_eq_zero.mp (by omega)
    obtain rfl : B = ∅ := card_eq_zero.mp (by omega)
    simp [crossing,rect,level]
  by_cases hh : A.card+B.card ≤ Fintype.card (X i)
  · exact he A B hh
  have ha := card_le_univ A
  have hb := card_le_univ B
  simpa only [crossing_compl] using he Aᶜ Bᶜ (by rw [card_compl,card_compl]; omega)

theorem Law.choose (h : Law tag w)
    (he : ∀ i, Expands (expected w i) (unitSide (X i)) (unitSide (X i)) γ)
    (hp : 0 < ε) (he' : ε ≤ 1) (hb : b ≤ ε^2/16*γ)
    (hh : ∑ i, 8*Fintype.card (X i) * exp (-b) < 1) :
    ∃ x, 0 < weight (drop tag w) x ∧ ∀ i, Accurate tag w ε i x := by
  have hs (i) : 2*Fintype.card (X i) * exp (-b) ≤ 1 := by
    have hu := (single_le_sum (f := fun i ↦ 8*Fintype.card (X i) * exp (-b))
      (fun _ _ ↦ by positivity) (mem_univ i)).trans hh.le
    linarith only [hu,show 0 ≤ (Fintype.card (X i):ℝ)*exp (-b) by positivity]
  have hc := (h.union univ (fun i x ↦ ¬ Accurate tag w ε i x)
    (fun i ↦ 8*Fintype.card (X i)*exp (-b))
    (fun i _ ↦ h.accurate i (he i) hp he' hb (hs i))
    (fun x ↦ ¬ ∀ i, Accurate tag w ε i x) (by
      intro x hx
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact ⟨i,mem_univ _,hi⟩)).trans_lt hh
  by_contra! hno
  apply hc.not_ge
  unfold risk mean
  conv => lhs; rw [← weight_sum (drop_sum (tag := tag) (w := w))]
  refine sum_le_sum fun x _ ↦ ?_
  dsimp only
  by_cases hx : 0 < weight (drop tag w) x
  · have hi : ¬ ∀ i, Accurate tag w ε i x := by
      obtain ⟨i,hi⟩ := hno x hx
      exact fun ha ↦ hi (ha i)
    simp [hi]
  · simp [le_antisymm (not_lt.mp hx) (h.prob_nonneg x)]

theorem selected_pos (h : Law tag w) (hx : 0 < weight (drop tag w) x)
    {v : Offer X} (hv : selected tag x v) : 0 < w v := by
  have hp : 0 < drop tag w (tag v) (x (tag v)) := by
    by_contra! hu
    have hz := le_antisymm hu (h.nonneg _ _)
    exact hx.ne' (prod_eq_zero (mem_univ (tag v)) hz)
  simpa [show x (tag v) = some v from hv,drop] using hp

omit [Fintype I] [Fintype J] [∀ i, Fintype (X i)] in
theorem selected_unique {a c : Offer X} (ha : selected tag x a) (hc : selected tag x c)
    (he : tag a = tag c) : a = c := by
  exact Option.some.inj (ha.symm.trans ((congrArg x he).trans hc))

theorem solve_all {V : Type*} [Fintype V] {D : V → V → Prop}
    (a : ArcHypotheses D ζ t) (hm : Mixing ζ) : Join.Solves D := by
  by_cases hn : Nonempty V
  · exact Join.solves a hm
  intro p
  exact ⟨p,fun x ↦ False.elim (hn ⟨x⟩),fun _ _ x ↦ False.elim (hn ⟨x⟩)⟩

theorem Law.solve (h : Law tag w)
    (hi : ∀ i v, t*(1-ε) ≤ ∑ u, expected w i u v ∧ ∑ u, expected w i u v ≤ t*(1+ε))
    (ho : ∀ i u, t*(1-ε) ≤ ∑ v, expected w i u v ∧ ∑ v, expected w i u v ≤ t*(1+ε))
    (he : ∀ i, Expands (expected w i) (unitSide (X i)) (unitSide (X i)) γ)
    (hm : Mixing ζ) (hn : ∀ i, log (Fintype.card (X i)) ≤ ζ) (ht : ζ^6000 ≤ t)
    (hp : 0 < ε) (he' : ε ≤ 1) (hd : 3*ε ≤ 1/ζ^4) (hc : target ζ*t ≤ (1-ε)*γ)
    (hb : b ≤ ε^2/16*γ) (hh : ∑ i, 8*Fintype.card (X i) * exp (-b) < 1) :
    ∃ F : ∀ i, X i → X i → Prop, (∀ i, Join.Solves (F i)) ∧
      (∀ i u v, F i u v → 0 < w ⟨i,u,v⟩) ∧
      ∀ i u v j a b, F i u v → F j a b → tag ⟨i,u,v⟩ = tag ⟨j,a,b⟩ →
        (⟨i,u,v⟩ : Offer X) = ⟨j,a,b⟩ := by
  obtain ⟨x,hx,hs⟩ := h.choose he hp he' hb hh
  refine ⟨edge tag x, fun i ↦ solve_all (ζ := ζ) (t := t) ?_ hm,
    fun _ _ _ h' ↦ selected_pos h hx h',
    fun _ _ _ _ _ _ ha hb he ↦ selected_unique ha hb he⟩
  have ht' := (pow_pos hm.pos _).trans_le ht
  have ha := (hs i).deviation
  exact ⟨hm.base,hn i,ht, (ha.degrees ht' hp.le he' (hi i)).weaken ht'.le hd,
    (ha.dual.degrees ht' hp.le he' (ho i)).weaken ht'.le hd, (ha.ratio he' (he i)).weaken hc⟩

end LinearArboricity.Cut.Assign
