import LinearArboricity.DenseTests
import LinearArboricity.DenseHalves

/-! Initial marks in §5.2 of v44. Each tested entry lies on one strand.
Missing end edges include fixed points, where no loop is available. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

abbrev Test := Layer ⊕ Fin 21 ⊕ Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool)

def stop (d : Bool) : Layer := if d then 21 else 0
def parity (k : Layer) : Bool := decide (k.val % 2 ≠ 0)

lemma parity_succ (s : Fin 21) : parity s.succ = !parity s.castSucc := by
  unfold parity
  change decide ((s.val + 1) % 2 ≠ 0) = !decide (s.val % 2 ≠ 0)
  by_cases h : s.val % 2 = 0
  · simp [h, show (s.val + 1) % 2 ≠ 0 by omega]
  · simp [h, show (s.val + 1) % 2 = 0 by omega]

lemma test_size : Fintype.card Test = 53 := by simp [Test, Layer]

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
  {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {μ : ℝ} {f : Frame U q n}

noncomputable def sampling (l : Line n) : Test → Finset (Label n)
  | .inr (.inr (.inr (.inl (d, h)))) => active d l h
  | .inr (.inr (.inr (.inr (_, h)))) => half n h
  | _ => univ

def faulty (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (j : Batch) (l : Line n) (t : Test)
    (ω : Placement n) (a : Label n) : Prop :=
  let v := fun (k : Layer) => f.vertex ω j (layer j k)
  let S := special U (U \ f.layers) T I F (f.paint ω j (shade l a))
  match t with
  | .inl k => v k (axis (parity k) l a) ∈ S
  | .inr (.inl s) => ¬ H.Adj (v s.castSucc (axis (parity s.castSucc) l a))
      (v s.succ (axis (parity s.succ) l a))
  | .inr (.inr (.inl d)) => v (stop d) (mate d l a) ∈ S
  | .inr (.inr (.inr (.inl (d, _)))) =>
      ¬ H.Adj (v (stop d) (mate d l a)) (v (stop d) (axis d l a))
  | .inr (.inr (.inr (.inr (d, _)))) => mate d l a = axis d l a

lemma Prepared.test (hp : Prepared H U T I p m n μ f F) (hm : MarkScale m μ)
    (j : Batch) (l : Line n) (t : Test) :
    Fourth (hits (sampling l t) (faulty H f T I F j l t)) (3 * μ * m) m := by
  rcases t with k | s | d | ⟨d, h⟩ | ⟨d, h⟩
  · exact hp.test_special hm j l (layer j k) (axis (parity k) l)
      (fun he => axis_inj _ _ (by rw [he]; simp))
  · have hh := hp.test_step hm j l
      (show layer j s.castSucc ≠ layer j s.succ from fun he =>
        consecutive_ne (.inl rfl) (layer_inj j he)) (parity s.castSucc)
    rw [← parity_succ] at hh
    exact hh
  · apply hp.test_special hm j l (layer j (stop d)) (mate d l)
    rcases l with ⟨p, c⟩
    intro he
    change p = none at he
    subst p
    exact mate_color_inj _ _
  · exact hp.test_end hm j l (layer j (stop d)) d h
  · apply Fourth.bound
    intro ω
    refine le_trans ?_ (show (1 : ℝ) ≤ 3 * μ * m by linarith only [hm.wide])
    rw [hits_eq]
    norm_cast
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha', ha⟩ := mem_filter.mp ha
    obtain ⟨hb', hb⟩ := mem_filter.mp hb
    exact fixed_half_unique hp.coprime d l
      ((half_mem.mp ha').trans (half_mem.mp hb').symm) ha hb

def tag (d : Bool) (c a : Label n) : Label n := if d then column c a else a

omit [NeZero n] in
lemma tag_axis (l : Line n) (a : Label n) (d : Bool) :
    tag d (shade l a) (axis false l a) = axis d l a := by
  cases d
  · rfl
  · exact axis_column l a

/-- All the edges and ordinary incidences required to keep a strand.
The two tests of graph adjacency at the ends also exclude fixed points. -/
def Clean (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (j : Batch) (c a : Label n) : Prop :=
  let v := fun (k : Layer) => f.vertex ω j (layer j k)
  let S := special U (U \ f.layers) T I F (f.paint ω j c)
  (∀ k, v k (tag (parity k) c a) ∉ S) ∧
  (∀ s : Fin 21, H.Adj (v s.castSucc (tag (parity s.castSucc) c a))
    (v s.succ (tag (parity s.succ) c a))) ∧
  ∀ d, v (stop d) (across d c (tag d c a)) ∉ S ∧
    H.Adj (v (stop d) (across d c (tag d c a))) (v (stop d) (tag d c a))

omit [NeZero n] in
lemma Clean.not_fixed (ω : Placement n) (j : Batch) (c a : Label n)
    (hc : Clean H f T I F ω j c a) (d : Bool) :
    across d c (tag d c a) ≠ tag d c a := by
  intro he
  exact (hc.2.2 d).2.ne (congrArg _ he)

lemma clean_of_no_fault (ω : Placement n) (j : Batch) (l : Line n) (a : Label n)
    (h : ∀ t, a ∈ sampling l t → ¬ faulty H f T I F j l t ω a) :
    Clean H f T I F ω j (shade l a) (axis false l a) := by
  unfold Clean
  simp only [tag_axis]
  refine ⟨fun k => h (.inl k) (mem_univ _), fun s => ?_, fun d => ?_⟩
  · exact of_not_not (h (.inr (.inl s)) (mem_univ _))
  · refine ⟨h (.inr (.inr (.inl d))) (mem_univ _), ?_⟩
    have hh : a ∈ half n a.1 := half_mem.mpr rfl
    have he : mate d l a ≠ axis d l a :=
      h (.inr (.inr (.inr (.inr (d, a.1))))) hh
    exact of_not_not (h (.inr (.inr (.inr (.inl (d, a.1))))) (mem_filter.mpr ⟨hh, he.symm⟩))

end LinearArboricity.Dense.Template
