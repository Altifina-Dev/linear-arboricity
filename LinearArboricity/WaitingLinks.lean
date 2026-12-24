import LinearArboricity.WaitingShort
import LinearArboricity.Batch

/-! Apply one local lemma to the long and short return tests. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling Sequence Directions

universe u

variable {V I J : Type u} [Fintype V] [Fintype I] [Fintype J]
    {A : Type*} [Fintype A] {p : V → A → ℝ} {S : I → Finset V}
    {E : I → (V → A) → Prop} {a b d δ n : ℝ} {s : ℕ}

lemma event_batch (read : ∀ i x y, (∀ v ∈ S i, x v = y v) → (E i x ↔ E i y))
    (size : ∀ i, ((S i).card : ℝ) ≤ d)
    (bound : ∀ i, mean (weight p) (event (E i)) ≤ a)
    (charge : ∀ v, ∑ i with v ∈ S i, mean (weight p) (event (E i)) ≤ b) :
    Batch p (fun x => ∀ i, ¬ E i x) a b d := by
  refine ⟨I,I,inferInstance,inferInstance,id,S,fun i => event (E i),
    fun _ _ => event_nn _ _,?_,?_,charge,size,?_⟩
  · intro i x y h
    simp only [event,read i x y h]
  · intro i
    simpa [sum_filter] using bound i
  · intro x hall i hi
    have := hall i
    simp [event,hi] at this

lemma Returns.batch (h : Returns p E S s δ n d) (hp : ∀ v a, 0 ≤ p v a)
    (ht : ∀ v, ∑ a, p v a = 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    Batch p (fun x => ∀ i, ¬ E i x) (n*δ^s) (n*δ^s) d := by
  have hc := h.charge hp ht hd hd'
  refine event_batch h.read h.size ?_ hc
  intro i
  obtain ⟨v,hv⟩ := h.nonempty i
  refine le_trans ?_ (hc v)
  apply single_le_sum _ (mem_filter.mpr ⟨mem_univ i,hv⟩)
  intro j _
  exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hp _ _) (event_nn _ _)

variable {G : SimpleGraph V} {π : Continuation V A} {h D : ℕ}
    {T : J → SegmentTest V h} {N : ℝ}

lemma short_batch (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 ≤ δ) (hδ' : 64*δ ≤ 1) (hr : ∀ j, ∀ v ∈ (T j).starts, rare π p δ v)
    (hg : ∀ x, ∀ q : G.Walk x x,
      q.IsCycle → 100 * (↑(10*h : ℕ) : ℝ) * Real.log D < q.length)
    (hs : 2*h ≤ D^3) (hh : 1 ≤ h) (hd : 1 ≤ Real.log D) (hh' : ↑h ≤ d)
    (hN : ∀ v, ((univ.filter fun j => v ∈ (T j).starts).card : ℝ) ≤ N) :
    Batch p (fun x => ∀ j, ¬ (T j).crowded G π x) (2^h * (64*δ)^((h+3)/4))
      (N * (2^h * (64*δ)^((h+3)/4))) d := by
  have hb (j) := (T j).bound G π hp ht hδ hδ' (hr j) ((T j).heavy G hg hs hh hd)
  refine event_batch (fun j => (T j).read G π)
    (fun j => (Nat.cast_le.mpr (T j).size).trans hh') hb ?_
  intro v
  refine (sum_le_sum (s := univ.filter fun j => v ∈ (T j).starts)
    (fun j _ => hb j)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hN v) (by positivity)

theorem links (hret : Returns p E S s δ n d) (hp : ∀ v a, 0 ≤ p v a)
    (ht : ∀ v, ∑ a, p v a = 1) (hδ : 0 ≤ δ) (hδ' : 64*δ ≤ 1)
    (hr : ∀ j, ∀ v ∈ (T j).starts, rare π p δ v)
    (hg : ∀ x, ∀ q : G.Walk x x,
      q.IsCycle → 100 * (↑(10*h : ℕ) : ℝ) * Real.log D < q.length)
    (hs : 2*h ≤ D^3) (hh : 1 ≤ h) (hd : 1 ≤ Real.log D) (hh' : ↑h ≤ d)
    (hN : ∀ v, ((univ.filter fun j => v ∈ (T j).starts).card : ℝ) ≤ N)
    (hn : 0 ≤ n) (hN' : 1 ≤ N)
    (budget : (1+d) * (n*δ^s + N * (2^h * (64*δ)^((h+3)/4))) ≤ 1/4) :
    ∃ x, 0 < weight p x ∧ (∀ i, ¬ E i x) ∧ ∀ j, ¬ (T j).crowded G π x := by
  have h1 := hret.batch hp ht hδ (by linarith only [hδ'])
  have h2 := short_batch hp ht hδ hδ' hr hg hs hh hd hh' hN
  have h0 : 0 ≤ N := by linarith
  refine (h1.and h2).choose hp ht (by positivity) ?_
  rw [add_mul,one_mul] at budget
  refine le_trans (add_le_add ?_ le_rfl) budget
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · exact (le_mul_of_one_le_left (by positivity) hN').trans
      (le_add_of_nonneg_left (by positivity))

end LinearArboricity.Terminal
