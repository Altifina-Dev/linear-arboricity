import LinearArboricity.WaitingReads
import LinearArboricity.WaitingEvents

/-! Scheduling the three kinds of tag tests with other sign requirements
at the same level. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.TagTest
open Sampling LocalLemma

universe u

variable {V I : Type*} [Fintype V] [Fintype I] {J : Type u} [Fintype J]
    {m : V → J → ℕ} {c : V → J → ℝ} {M : I → V → J → ℕ} {C : I → V → J → ℝ}
    {k b r W K R A s : ℝ} {Y : Finset V} {g : V → ℝ}

structure Test (J : Type u) [Fintype J] where
  read : Finset J
  fail : (J → Bool) → Prop
  rate : ℝ
  depends : ∀ x y, (∀ j ∈ read, x j = y j) → (fail x ↔ fail y)
  tail : mean (weight (fun _ : J => coin (1/2))) (fun x => if fail x then 1 else 0) ≤
    2 * exp (-rate)

noncomputable def Data.test (d : Data m c k b) (h : Vector Y g s A)
    (hs : 0 < s) (ha : 0 < A) (hr : 0 < R) (hk : 1 ≤ k) : Test J where
  read := inputs m Y
  fail x := A/R*s < |∑ v, g v * inc c k x v|
  rate := s/(2*b*R^2)
  depends x y he := by
    have hh := d.read h x y he
    dsimp only at hh
    rw [hh]
  tail := d.vector_tail h hs ha hr hk

noncomputable def Level.test (h : Level M C k b K) (u v : V) (hr : 0 < R) : Test J where
  read := pair_inputs M u v
  fail x := K/R < |pairs C k u v x - bias C k u v|
  rate := K/(4*b*R^2)
  depends x y he := by rw [h.read u v x y he]
  tail := h.tail u v hr

noncomputable def Family.test (h : Family m c k b r W) (hk : 1 ≤ k) : Test J where
  read := inputs m univ
  fail x := 2*b*W*k^(-(3 : ℝ)/4) < energy c k x
  rate := b*W/(8*r*√k)
  depends x y he := by rw [h.read x y he]
  tail := h.tail hk

variable {L : Type u} [Fintype L] {T : L → Test J} {a D H N : ℝ}

def Scheduled (T : L → Test J) (a D : ℝ) :=
  ∀ i, 4*(1 + 2*(T i).read.card*D) ≤ (T i).rate ∧
  ∀ j ∈ (T i).read, ∑ l with j ∈ (T l).read, exp (-(T l).rate/4) ≤ a

lemma scheduled_of_count (h : ∀ i, H ≤ (T i).rate)
    (hrow : ∀ i, 4*(1 + 2*(T i).read.card*D) ≤ (T i).rate)
    (hcol : ∀ j, ((univ.filter fun i => j ∈ (T i).read).card : ℝ) ≤ N)
    (hn : N * exp (-H/4) ≤ a) : Scheduled T a D := by
  intro i
  exact ⟨hrow i, fun j _ => (total_weight (S := fun l => (T l).read)
    (h := fun l => (T l).rate) j (hcol j) h).trans hn⟩

theorem Scheduled.batch (h : Scheduled T a D) (ha : 0 ≤ a) (hd : 0 ≤ D) :
    RootTests (fun _ : J => coin (1/2)) (fun x => ∀ i, ¬ (T i).fail x) a D := by
  refine RootTests.of_events (fun i => (T i).read) (fun i => (T i).fail)
    (fun i => (T i).rate) (fun i => (T i).depends) (fun i => (T i).tail) hd
    (fun i => (h i).1) ?_ (fun _ hall => hall)
  intro j
  by_cases hj : ∃ i, j ∈ (T i).read
  · obtain ⟨i,hi⟩ := hj
    exact (h i).2 j hi
  · have he : (univ.filter fun i => j ∈ (T i).read) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun i hi => hj ⟨i,(mem_filter.mp hi).2⟩)
    rw [he, sum_empty]
    exact ha

theorem Scheduled.choose (h : Scheduled T a D) (ha : 0 ≤ a) (hd : 0 ≤ D)
    {P : (J → Bool) → Prop} (ht : RootTests (fun _ : J => coin (1/2)) P b D)
    (hb : a+b ≤ D) : ∃ x, (∀ i, ¬ (T i).fail x) ∧ P x := by
  obtain ⟨x, _, hh⟩ := ((h.batch ha hd).and ht).choose
    (fun _ => coin_pos (by norm_num) (by norm_num)) (fun _ => coin_sum _) hb
  exact ⟨x,hh⟩

end LinearArboricity.TagTest
