import LinearArboricity.DenseCertified

/-! Local verification of the graph and witness conditions at a
single switch. The two optional outgoing colors must lead to guarded
strands at the opposite ends of the cross edges. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {g : Bool → Fin q} {s : Pivot n}
    {Q P R : Finset (Cell n)} {L : Finset (StrandID n)} {z : Label n}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {a : Job n → Label n}

def Available (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (Q : Finset (Cell n)) := ∀ s : Pivot n, s.2.2 ∉ Q → s.present H f ω

lemma Rerouted.available (hr : Rerouted H f T I F ω m μ δ P a) (hq : P ⊆ Q) :
    Available H f ω Q := by
  intro s hs
  have hc := clean_of_available (x := s.2.2) (fun h => hs (hq (hr.covers h))) s.1
  exact hc.step (level_step s.2.1 false)

omit [Fintype V] [NeZero n] in
lemma Pivot.same_step {s t : Pivot n} (ht : t ∈ s.square z) : t.2.1 = s.2.1 := by
  simp only [square, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rfl

omit [Fintype V] [NeZero n] in
lemma Pivot.in_grant {s t : Pivot n} (ht : t ∈ s.square z) :
    t = s ∨ t.id ∈ (s.grant z).use := by
  simp only [square, mem_insert, mem_singleton] at ht
  simp only [grant, mem_insert, mem_singleton]
  rcases ht with rfl | rfl | rfl | rfl <;> simp

omit [Fintype V] [NeZero n] in
lemma Pivot.single (s : Pivot n) (z : Label n) (f : Frame U q n)
    (ω : Placement n) (g : Bool → Fin q) : Single Q (s.swap z f ω g) := by
  intro u hu v hv he _
  exact Prod.ext (congrArg (fun x : StrandID n => x.1) he) (Prod.ext
    ((same_step hu).trans (same_step hv).symm) (congrArg (fun x : StrandID n => x.2) he))

omit [Fintype V] [NeZero n] in
lemma Pivot.cross_allowed (hs : (s.grant z).use ⊆ L) (d : Bool) : (s.cross z d).id ∈ L := by
  apply hs
  cases d <;> simp [grant]

def Permitted (f : Frame U q n) (ω : Placement n) (Q P : Finset (Cell n))
    (L : Finset (StrandID n)) (s : Pivot n) (z : Label n) (d : Bool) (i : Fin q) :=
  i ≠ s.swapPaint z f ω ∧ Leads f ω Q P L ((s.other z).vertex f ω (!d)) i

omit [Fintype V] [NeZero n] in
lemma Pivot.swap_ne (s : Pivot n) (z : Label n) (f : Frame U q n) (ω : Placement n) :
    s.swapPaint z f ω ≠ s.paint f ω := fun he => auxiliary_ne _ _ _ (paint_inj he).2

omit [Fintype V] [NeZero n] in
lemma permitted_self (h : Guarded Q P L (s.other z).id) (d : Bool) :
    Permitted f ω Q P L s z d (s.paint f ω) :=
  ⟨(s.swap_ne z f ω).symm, (s.other z).id, level s.2.1 (!d), h, rfl, rfl⟩

omit [Fintype V] [NeZero n] in
theorem Pivot.certified (ha : Available H f ω Q) (ht : Tracked Q P L)
    (hp : s.present H f ω) (hu : s.2.2 ∈ Q ∨ s.id ∈ L)
    (h : s.row.1 ≠ z.1) (hs : (s.grant z).use ⊆ L)
    (hg : ∀ d, Permitted f ω Q P L s z d (g d)) :
    Certified H f ω Q P L (s.swap z f ω g) := by
  have hf (d) : (s.cross z d).2.2 ∉ Q := (mem_sdiff.mp (ht _ (cross_allowed hs d))).2
  have hc (d) : s.cross z d ∈ (s.swap z f ω g).domain := by
    cases d <;> simp [swap, square]
  have hw (d) : Witnessed f ω Q P L (s.swap z f ω g) (s.cross z d)
      ((s.swap z f ω g).assign (s.cross z d)) := by
    rw [swap_cross h]
    refine Or.inl ⟨!d, ?_⟩
    rw [cross_end h]
    exact (hg d).2
  refine ⟨ht, ?_, ?_, s.single z f ω g, ?_, ?_⟩
  · intro t hmem
    rcases in_grant hmem with rfl | hh
    · exact hp
    exact ha _ (mem_sdiff.mp (ht _ (hs hh))).2
  · intro t hmem
    rcases in_grant hmem with rfl | hh
    · exact hu
    exact Or.inr (hs hh)
  · intro t hmem
    simp only [swap, square, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [swap_center]
      exact swap_ne _ _ _ _
    · rw [swap_other]
      exact swap_ne s z f ω
    · rw [swap_cross h]
      exact (hg false).1
    · rw [swap_cross h]
      exact (hg true).1
  · intro t hmem
    simp only [swap, square, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [swap_center]
      exact Or.inr fun d => ⟨t.cross z d, hc d, hf d, rfl, rfl, cross_start h f ω d⟩
    · rw [swap_other]
      refine Or.inr fun d => ⟨s.cross z (!d), hc _, hf _, rfl, rfl, ?_⟩
      simpa only [Bool.not_not] using cross_end h f ω (!d)
    · exact hw false
    · exact hw true

end LinearArboricity.Dense.Template
