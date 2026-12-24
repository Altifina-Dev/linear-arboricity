import LinearArboricity.FullTerminalDirections

/-! The return lemma of §9.3.4. The exponent in the conclusion
can be taken to be three times the exponent in the hypotheses
plus two. We first keep the exact finite counting factor. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling Directions Sequence Signs Links

namespace Multi

variable {V A I E : Type*} [Fintype V] [Fintype A] [Fintype I] {G : SimpleGraph V}
    {g : Ends E V} {R : Finset E} {s : ℕ} {P : I → Sequence G}
    {pair : Continuation V A} {p : V → A → ℝ} {M n δ d K : ℝ}

/-- The two orientations give the first-to-last and last-to-first conditions. -/
def EndChoices (P : I → Sequence G) (n : ℝ) :=
  ∀ (b : Bool) (x y : V), ∃ T : Finset (V × V), (T.card : ℝ) ≤ n ∧
    ∀ i, (P i).turn b 0 = x → (P i).turn b 1 = y →
      ((P i).turn b ((P i).len - 1), (P i).turn b (P i).len) ∈ T

/-- Different indices describe different directed paths or based cycles. -/
def Separate (P : I → Sequence G) :=
  ∀ i j, (P i).len = (P j).len →
    (∀ a, a ≤ (P i).len → (P i).atV a = (P j).atV a) → i = j

omit [Fintype V] [Fintype I] in
lemma collection (hg : Girth G (2*s)) (hs : 0 < s) (hlo : ∀ i, 2*s ≤ (P i).len)
    (hhi : ∀ i, ((P i).len : ℝ) ≤ M) (hu : Separate P) (he : EndChoices P n) :
    Collection P s ⌊M⌋₊ ⌊n⌋₊ := by
  refine ⟨hg,hs,hlo,fun i => Nat.le_floor (hhi i),hu,?_⟩
  intro b x y
  obtain ⟨T,ht,hh⟩ := he b x y
  exact ⟨T.image Prod.snd,card_image_le.trans (Nat.le_floor ht),
    fun i hx hy => mem_image.mpr ⟨_,hh i hx hy,rfl⟩⟩

theorem return_charge (hg : Girth G (2*s)) (hs : 0 < s)
    (hm : 1 ≤ M) (hn : 1 ≤ n) (hd : ∀ v, (G.degree v : ℝ) ≤ M)
    (hlo : ∀ i, 2*s ≤ (P i).len) (hhi : ∀ i, ((P i).len : ℝ) ≤ M)
    (hu : Separate P) (he : EndChoices P n)
    (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : ∀ i b, (s:ℝ)/2 ≤ (((P i).tailPath b s).filter (rare pair p δ)).card)
    (v : V) :
    ∑ i with v ∈ (P i).inside, mean (weight p) (event ((P i).passage pair)) ≤
      2*(M*((M+1)*M))*n*δ^((s:ℝ)/2) := by
  have hc := collection hg hs hlo hhi hu he
  have h := hc.returns (fun u => Nat.le_floor (hd u)) hp
    (fun i b => Nat.ceil_le.mpr (hr i b))
  have hm' := Nat.floor_le (zero_le_one.trans hm)
  have hn' := Nat.floor_le (zero_le_one.trans hn)
  refine (h.charge hp ht hδ.le hδ' v).trans (mul_le_mul ?_ ?_ (by positivity)
    (by have := zero_le_one.trans hm; have := zero_le_one.trans hn; positivity))
  · gcongr
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ' (Nat.le_ceil _)

lemma polynomial (hd : 2 ≤ d) (hk : 0 ≤ K) :
    2*(d^K*((d^K+1)*d^K)) ≤ d^(3*K+2) := by
  have hp : 0 < d := by linarith
  have hh : 1 ≤ d^K := Real.one_le_rpow (by linarith) hk
  rw [Real.rpow_add hp,show 3*K=K*(3:ℕ) by push_cast; ring,Real.rpow_mul_natCast hp.le]
  norm_num
  have hl : 4 ≤ d^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg (zero_le_one.trans hh) 3),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (d^K))]

theorem returns {P : I → Sequence (graph g R)}
    (hd : 2 ≤ d) (hk : 0 ≤ K) (hn : 1 ≤ n) (hs : 0 < s)
    (hg : Above g R (2*s)) (hm : ∀ v, (Signs.degree g R v:ℝ) ≤ d^K)
    (hlo : ∀ i, 2*s ≤ (P i).len) (hhi : ∀ i, ((P i).len:ℝ) ≤ d^K)
    (hu : Separate P) (he : EndChoices P n)
    (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : ∀ i b, (s:ℝ)/2 ≤ (((P i).tailPath b s).filter (rare pair p δ)).card)
    (v : V) :
    ∑ i with v ∈ (P i).inside, mean (weight p) (event ((P i).passage pair)) ≤
      d^(3*K+2)*n*δ^((s:ℝ)/2) := by
  have h := simple_girth hg (r := 2*s) (by push_cast; exact le_rfl)
  have hh : 1 ≤ d^K := Real.one_le_rpow (by linarith) hk
  refine (return_charge h hs hh hn (fun u =>
    (Nat.cast_le.mpr (degree_le _ _ _)).trans (hm u)) hlo hhi hu he hp ht hδ hδ' hr v).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (polynomial hd hk) (zero_le_one.trans hn)) (by positivity)

end Multi
end LinearArboricity.Terminal
