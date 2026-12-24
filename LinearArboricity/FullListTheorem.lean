import LinearArboricity.FullListPaths

/-! The parameter b of Theorem 4.1 may be real. Truncate only the lists
longer than floor(b)². This leaves a fixed positive load margin. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {P : SimpleGraph V} {n B : ℕ} {b α : ℝ}
    {L T : Fin n → SimpleGraph V}

lemma PathLists.truncated (h : PathLists P L b α) (ha : 0 < α) (ha' : α < 1)
    (ht : Truncated L T B) (hb : B ≤ b) (hs : Sampling.Large α B)
    (hm : (1 - α/2) * b^2 ≤ (B : ℝ)^2) :
    Lists (Paths.contracted P) T B (α/2) := by
  have hc : 0 < 1 - α/2 := by linarith
  have hu (j) : (T j).edgeFinset.card ≤ B^2 := by rw [ht.card]; exact min_le_right _ _
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by have := hs.degree; omega)
  have hl (j) : log B ^ 200 ≤ ((T j).edgeFinset.card : ℝ) := by
    rw [ht.card,Nat.cast_min,Nat.cast_pow]
    refine le_min ((pow_le_pow_left₀ (log_nonneg hB)
      (Real.log_le_log (by linarith : 0 < (B:ℝ)) hb) 200).trans (h.lower j)) ?_
    have he := (pow_le_pow_right₀ (by linarith [hs.log_bound] : 1 ≤ log B)
      (by decide : 200 ≤ 201)).trans hs.tests
    have hh := Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (0.04:ℝ) ≤ 2)
    exact he.trans (by simpa using hh)
  have hp (j) : 0 < ((T j).edgeFinset.card : ℝ) :=
    (pow_pos (by linarith [hs.log_bound] : 0 < log B) _).trans_le (hl j)
  have hr (j) : (1 - α/2) * (L j).edgeFinset.card ≤ ((T j).edgeFinset.card : ℝ) := by
    rw [ht.card,Nat.cast_min,Nat.cast_pow]
    exact le_min (mul_le_of_le_one_left (by positivity) (by linarith))
      ((mul_le_mul_of_nonneg_left (h.upper j) hc.le).trans hm)
  have hl' (x) : load T x ≤ 1 - α/2 := by
    have hu' : (1 - α/2) * load T x ≤ load L x := by
      unfold load
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have ho : (0 : ℝ) < (L i).edgeFinset.card :=
        (hp i).trans_le (Nat.cast_le.mpr (card_le_card (edgeFinset_mono (ht.subset i))))
      rw [← mul_div_assoc, div_le_div_iff₀ (hp i) ho]
      have hd : ((T i).degree x : ℝ) ≤ (L i).degree x := by
        exact_mod_cast degree_le_of_le (v := x) (ht.subset i)
      rw [mul_comm (1 - α/2), mul_assoc]
      exact mul_le_mul hd (hr i) (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ hc
    linarith only [hu',h.budget x,sq_nonneg α]
  refine ⟨Paths.matching h.paths,fun i j hij ↦ (h.separate hij).mono
    (edgeSet_mono (ht.subset i)) (edgeSet_mono (ht.subset j)),?_,hl,hu,
    fun j x ↦ (degree_le_of_le (ht.subset j)).trans (h.atMostTwo j x),?_,hl'⟩
  · intro j x y he
    obtain ⟨hx,hy,hn⟩ := h.ends j x y (ht.subset _ he)
    exact ⟨(Paths.support h.paths x).mpr hx,(Paths.support h.paths y).mpr hy,
      fun hxy ↦ hn hxy.2.1⟩
  · intro x
    have hsum : (∑ j, ((T j).degree x : ℝ)) ≤ load T x * (B : ℝ)^2 := by
      unfold load
      rw [sum_mul]
      refine sum_le_sum fun j _ ↦ ?_
      have he : ((T j).edgeFinset.card : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hu j
      exact le_trans (div_mul_cancel₀ _ (hp j).ne').symm.le
        (mul_le_mul_of_nonneg_left he (div_nonneg (Nat.cast_nonneg _) (hp j).le))
    have hh := hsum.trans (mul_le_of_le_one_left (sq_nonneg _)
      ((hl' x).trans (by linarith : 1 - α/2 ≤ 1)))
    exact_mod_cast hh

/-- v44 Theorem 4.1. The threshold is chosen before b and the path family. -/
theorem full_list_theorem (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    ∃ B : ℝ, ∀ b ≥ B, ∀ (V : Type u) [Fintype V] (n : ℕ)
      (P : SimpleGraph V) (L : Fin n → SimpleGraph V),
      PathLists P L b α → ∃ D, Pick L D ∧ IsLinearForest (P ⊔ D) := by
  obtain ⟨K,hK⟩ := list_theorem.{u} (α/2) (by positivity) (by linarith)
  obtain ⟨E,hE⟩ := Sampling.large_eventually ha
  refine ⟨max (max K E : ℕ) (4/α),fun b hb V fV n P L h ↦ ?_⟩
  obtain ⟨hB,hb'⟩ := max_le_iff.mp hb
  let B := ⌊b⌋₊
  obtain ⟨hk,he⟩ := max_le_iff.mp (Nat.le_floor hB)
  have hs := hE B he
  have hp : 0 < b := (by positivity : 0 < 4/α).trans_le hb'
  have hu : (B : ℝ) ≤ b := Nat.floor_le hp.le
  have hl : (1 - α/2) * b^2 ≤ (B : ℝ)^2 := by
    have hg : 4 ≤ b * α := (div_le_iff₀ ha).mp hb'
    have hh : b < B + (1:ℝ) := Nat.lt_floor_add_one _
    have hm : 32 ≤ (B:ℝ) := by exact_mod_cast hs.degree
    have hh' : (b - 1)^2 ≤ (B : ℝ)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith only [mul_le_mul_of_nonneg_right hg hp.le,hh']
  obtain ⟨T,ht⟩ := truncate L B
  have lt := h.truncated ha ha' ht hu hs hl
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have hempty (j : Fin n) : False := by
      have hz : (T j).edgeFinset = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e
        induction e using Sym2.inductionOn with
        | _ x _ => exact isEmptyElim x
      have hm := (pow_pos (by linarith [hs.log_bound] : 0 < log B) _).trans_le (lt.lower j)
      simp [hz] at hm
    exact ⟨⊥,⟨fun x ↦ isEmptyElim x,fun j ↦ (hempty j).elim⟩,by simpa using h.paths⟩
  | inr hV =>
    obtain ⟨D,a,hD⟩ := hK B hk V n _ T lt
    have pick := a.enlarge ht.subset h.separate
    exact ⟨D,pick,Paths.restore h pick hD⟩

end LinearArboricity.Cycles
