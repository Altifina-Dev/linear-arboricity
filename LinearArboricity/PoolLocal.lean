import LinearArboricity.PoolTests

/-! Local-lemma neighborhoods are defined by shared vertices of the tests.
The inputs themselves are unordered pairs. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Pool
open Body LocalLemma

universe u

variable {V : Type u} [Fintype V] {I K : Type*} [Fintype I] [Fintype K]
    {d n : ℕ} {p : Option I → ℝ} {t : I → ℝ} {last : I}

lemma Law.avoid_tests (law : Law p) (hn : (32 : ℝ) ≤ n) (S : K → Finset V)
    (hs : ∀ i, (S i).card ≤ n) (hc : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ 2 * n)
    (good : K → Draw V I → Prop)
    (read : ∀ i (x y : Draw V I), (∀ a ∈ S i, ∀ b ∈ S i, x s(a,b) = y s(a,b)) →
      (good i x ↔ good i y))
    (fail : ∀ i, chance p (fun x => ¬ good i x) ≤ 1 / (n : ℝ)^8) :
    ∃ x, ∀ i, good i x := by
  let D v := univ.filter fun i => v ∈ S i
  let N i := (S i).biUnion D
  let R i := (S i).sym2
  have hp : (0 : ℝ) < n := by linarith
  have hb : 2 / (n : ℝ)^8 < 1 := by
    have hh := pow_le_pow_right₀ (show 1 ≤ (n : ℝ) by linarith) (show 1 ≤ 8 by decide)
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hn, hh]
  have hdeg (i) : (N i).card * (2 / (n : ℝ)^8) ≤ 1 / 2 := by
    have hh : (N i).card ≤ n * (2 * n) := by
      refine card_biUnion_le.trans ((sum_le_sum (s := S i) (fun v _ => hc v)).trans ?_)
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hs i)
    have hh' : ((N i).card : ℝ) ≤ (n : ℝ) * (2 * n) := by exact_mod_cast hh
    have h8 : 8 ≤ (n : ℝ)^6 := by
      have := pow_le_pow_right₀ (show 1 ≤ (n : ℝ) by linarith) (show 1 ≤ 6 by decide)
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh', mul_le_mul_of_nonneg_right h8 (sq_nonneg (n : ℝ))]
  have hoff : ∀ i k, i ≠ k → i ∉ N k → Disjoint (R i) (R k) := by
    intro i k _ h
    apply disjoint_left.mpr
    intro e hi hk
    obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
    exact h (mem_biUnion.mpr ⟨x, (mk_mem_sym2_iff.mp hk).1,
      mem_filter.mpr ⟨mem_univ _, (mk_mem_sym2_iff.mp hi).1⟩⟩)
  have he (i) : chance p (fun x => ¬ good i x) ≤ 2 / (n : ℝ)^8 / 2 := by
    rw [show (2 : ℝ) / (n : ℝ)^8 / 2 = 1 / (n : ℝ)^8 by ring]
    exact fail i
  obtain ⟨x, hx⟩ := avoid (fun _ : Sym2 V => p) (fun _ => law.pos) (fun _ => law.sum)
    (fun i x => ¬ good i x) R (fun i x y h => not_congr (read i x y
      (fun a ha b hb => h _ (mk_mem_sym2_iff.mpr ⟨ha,hb⟩)))) N hoff _
      (by positivity) hb hdeg he
  exact ⟨x, fun i => not_not.mp (hx i)⟩

lemma Valid.stage (h : Valid d p t last) {J : SimpleGraph V} (e : Expander J d)
    (hg : Bounded J d) (W : Finset V) (i : I) :
    chance p (fun x => ¬ StageTest J d p t W i x) ≤
      6 * (n0 d : ℝ) * tiny (n0 d) := by
  have hc := h.law.subsets h.sizes.large e.size (CutTest J p i) (fun X hx _ => h.expand e i X hx)
  have hv := h.law.all (S := verts J) (fun v x =>
    DegreeTest J d p t i v univ x ∧ DegreeTest J d p t i v W x)
    (fun v _ => h.law.both (h.degree hg i v univ) (h.degree hg i v W))
  refine le_trans (h.law.both hv hc) ?_
  linarith only [mul_le_mul_of_nonneg_right
    (show ((verts J).card : ℝ) ≤ n0 d by exact_mod_cast e.size) (tiny_pos (n0 d)).le]

end LinearArboricity.Pool
