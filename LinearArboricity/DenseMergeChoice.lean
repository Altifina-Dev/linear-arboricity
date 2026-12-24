import LinearArboricity.DenseMergeCount

/-! Selection of the other two strands in §5.4. We take them to be
partners in the matching that preserves halves. This forces opposite
directions of traversal, and gives an explicit connecting path on one
side of the four switches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P W X : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V} {t : ℕ}
    {S : Finset (Pivot n)} {s : Pivot n} {c a z z' : Label n} {j : Batch}

def mateRow (c : Label n) (d : Bool) (a : Label n) := if d then lastRow c a else rho c a

omit [NeZero n] in
lemma mateRow_inj (c : Label n) (d : Bool) : Function.Injective (mateRow c d) := by
  cases d
  · exact rho_inj _
  · exact lastRow_inj _

omit [NeZero n] in
lemma mateRow_halves (c z : Label n) :
    (mateRow c c.1 z).1 = z.1 ∧ (mateRow c (!c.1) z).1 = !z.1 := by
  obtain ⟨b, g⟩ := c
  obtain ⟨d, a⟩ := z
  cases b <;> cases d <;> exact ⟨rfl, rfl⟩

lemma available_rows {u w : ℕ} (h : Capacity X t u w) (c a : Label n)
    (A : Finset (Label n)) (ha : 20 * (w + 2 * u) < A.card) :
    ∃ z ∈ A, z ∉ avoidSwitch X t c a ∧ mateRow c c.1 z ∉ avoidSwitch X t c a ∧
      mateRow c (!c.1) z ∉ avoidSwitch X t c a ∧
      mateRow c c.1 (mateRow c (!c.1) z) ∉ avoidSwitch X t c a := by
  let B := avoidSwitch X t c a
  let bad := fun f : Label n → Label n => univ.filter fun z => f z ∈ B
  let f := mateRow c c.1
  let g := mateRow c (!c.1)
  have hc (r) (hi : Function.Injective r) : (bad r).card ≤ 5 * (w + 2 * u) :=
    (card_le_card_of_injOn r (fun _ hz => (mem_filter.mp hz).2) hi.injOn).trans (h.switch c a)
  have hf : Function.Injective f := mateRow_inj _ _
  have hg : Function.Injective g := mateRow_inj _ _
  have he : ((B ∪ bad f) ∪ (bad g ∪ bad (f ∘ g))).card < A.card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (h.switch c a) (hc f hf)))
      ((card_union_le _ _).trans (Nat.add_le_add (hc g hg) (hc _ (hf.comp hg)))))) ?_
    omega
  obtain ⟨z, hz, hh⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨z, hz, ?_⟩
  simpa only [bad, mem_union, mem_filter, mem_univ, true_and, Function.comp_apply,
    not_or, and_assoc] using hh

lemma switch_free (h : z ∉ avoidSwitch X t c a) : (c, z) ∉ X :=
  (allowed (three_allowed (switch_allowed h).1).1).1

lemma mate_free (h : z ∉ avoidSwitch X t c a) (d : Bool) : (c, mateRow c d z) ∉ X := by
  have hh := three_allowed (switch_allowed h).1
  cases d
  · exact (allowed hh.2.1).1
  · exact (allowed hh.2.2).1

omit [NeZero n] [Fintype V] in
lemma OriginalOnFree.follow (h : OriginalOnFree H f ω C X) {a : StrandID n}
    (hx : a.2 ∉ X) (k l : Layer) :
    (colored H f ω C (a.paint f ω)).Reachable (a.vertex f ω k) (a.vertex f ω l) := by
  rcases le_total k l with hh | hh
  · exact StrandID.between hh (fun s _ _ => h a hx s)
  · exact (StrandID.between hh (fun s _ _ => h a hx s)).symm

lemma Rerouted.mate_reach (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : P ⊆ X) (h : OriginalOnFree H f ω C X) (j : Batch)
    (hz : z ∉ avoidSwitch X t c a) (d : Bool) :
    (joined H f T I F ω g C (f.paint ω j c)).Reachable
      (strand f ω j c z 0) (strand f ω j c (mateRow c d z) 0) := by
  let b : StrandID n := (j, c, z)
  have hc : Clean H f T I F ω j c z :=
    clean_of_available (x := (c, z)) (fun h => switch_free hz (hp (hr.covers h))) _
  have he : (joined H f T I F ω g C (f.paint ω j c)).Adj (b.vertex f ω (stop d))
      ((b.partner d).vertex f ω (stop d)) := by
    rw [b.partner_vertex]
    exact joined_internal _ (hc.tip g d)
  exact ((h.follow (a := b) (switch_free hz) 0 (stop d)).mono (joined_colored _)).trans
    (he.reachable.trans ((h.follow (a := b.partner d) (mate_free hz d) (stop d) 0).mono
      (joined_colored _)))

def Away (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (C : Allocation q n) (x : V) (j : Batch) (c z : Label n) :=
  ¬ (joined H f T I F ω g C (f.paint ω j c)).Reachable x (strand f ω j c z 0)

structure ChosenRows (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (C : Allocation q n) (X : Finset (Cell n)) (t : ℕ)
    (x : V) (j : Batch) (c a z z' : Label n) : Prop where
  first : z ∉ avoidSwitch X t c a
  second : z' ∉ avoidSwitch X t c a
  halves : a.1 ≠ z.1 ∧ a.1 ≠ z'.1
  different : z ≠ z'
  matched : z' = mateRow c c.1 z
  outside : Away H f T I F ω g C x j c z
  outside' : Away H f T I F ω g C x j c z'

theorem Spent.choose_rows (h : Spent W X t S) (hb : MergeBudget W m t)
    (hr : Rerouted H f T I F ω m μ δ P g) (hp : P ⊆ X)
    (hc : OriginalOnFree H f ω C X)
    (hw : m ≤ 2 * (univ.filter (Away H f T I F ω g C x j c)).card) (a : Label n) :
    ∃ z z', ChosenRows H f T I F ω g C X t x j c a z z' := by
  have hh := hb.margin
  obtain ⟨z, hz, h₁, h₂, h₃, h₄⟩ := available_rows (h.capacity hb) c a
    (univ.filter (Away H f T I F ω g C x j c)) (by omega)
  have hout := (mem_filter.mp hz).2
  have hgood (z) (ha : a.1 ≠ z.1) (hz : Away H f T I F ω g C x j c z)
      (hz₁ : z ∉ avoidSwitch X t c a) (hz₂ : mateRow c c.1 z ∉ avoidSwitch X t c a) :
      ChosenRows H f T I F ω g C X t x j c a z (mateRow c c.1 z) := by
    have hcl : Clean H f T I F ω j c z :=
      clean_of_available (x := (c, z)) (fun h => switch_free hz₁ (hp (hr.covers h))) _
    have hn := (StrandID.mate (a := (j, c, z)) hcl c.1).2.2.1
    exact ⟨hz₁, hz₂, ⟨ha, by rwa [(mateRow_halves c z).1]⟩,
      fun he => hn (Prod.ext rfl (Prod.ext rfl he.symm)), rfl, hz,
      fun hu => hz (hu.trans (hr.mate_reach hp hc j hz₁ c.1).symm)⟩
  by_cases hn : a.1 = z.1
  · have hh' : a.1 ≠ (mateRow c (!c.1) z).1 := by rw [hn, (mateRow_halves c z).2]; simp
    exact ⟨_, _, hgood _ hh' (fun hu => hout
      (hu.trans (hr.mate_reach hp hc j h₁ (!c.1)).symm)) h₃ h₄⟩
  · exact ⟨_, _, hgood _ hn hout h₁ h₂⟩

end LinearArboricity.Dense.Template
