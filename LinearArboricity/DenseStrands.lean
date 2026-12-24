import LinearArboricity.DenseBatch
import LinearArboricity.DenseForest

/-! A color in coordinates (position along the layer order, row label).
Its strands are vertical paths and its other edges are the end matchings. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

abbrev Point (n : ℕ) := Layer × Label n

variable {n : ℕ}

def strandGraph (c : Label n) : SimpleGraph (Point n) where
  Adj a b := (consecutive a.1 b.1 ∧ a.2 = b.2) ∨
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧
      ((a.1 = 0 ∧ rho c a.2 = b.2) ∨ (a.1 = 21 ∧ lastRow c a.2 = b.2)))
  symm a b h := by
    rcases h with ⟨hl, he⟩ | ⟨hl, hne, h⟩
    · exact .inl ⟨consecutive_symm hl, he.symm⟩
    · refine .inr ⟨hl.symm, hne.symm, ?_⟩
      rcases h with ⟨ha, he⟩ | ⟨ha, he⟩
      · exact .inl ⟨hl.symm.trans ha, by rw [← he, rho_rho]⟩
      · exact .inr ⟨hl.symm.trans ha, by rw [← he, lastRow_lastRow]⟩
  loopless _ h := h.elim (fun h => consecutive_ne h.1 rfl) (fun h => h.2.1 rfl)

private def before (c : Label n) (k : Layer) (a : Label n) : Point n :=
  if k.val = 0 then (k, rho c a) else (⟨k.val - 1, by omega⟩, a)

private def after (c : Label n) (k : Layer) (a : Label n) : Point n :=
  if k.val = 21 then (k, lastRow c a) else (⟨min 21 (k.val + 1), by omega⟩, a)

variable [NeZero n]

private lemma neighbors (c : Label n) (k : Layer) (a : Label n) :
    (strandGraph c).neighborFinset (k, a) ⊆ {before c k a, after c k a} := by
  rintro ⟨l, b⟩ hb
  rw [SimpleGraph.mem_neighborFinset] at hb
  change (consecutive k l ∧ a = b) ∨
    (k = l ∧ a ≠ b ∧ ((k = 0 ∧ rho c a = b) ∨ (k = 21 ∧ lastRow c a = b))) at hb
  rw [mem_insert, mem_singleton]
  rcases hb with ⟨hs, rfl⟩ | ⟨rfl, _, h⟩
  · rcases hs with h | h
    · right
      rw [after, if_neg (by omega)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · left
      rw [before, if_neg (by omega)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl

lemma degree_bound (c : Label n) (v : Point n) : (strandGraph c).degree v ≤ 2 := by
  obtain ⟨k, a⟩ := v
  refine (card_le_card (neighbors c k a)).trans ?_
  exact (card_insert_le _ _).trans (by simp)

lemma has_end (hc : Nat.Coprime n 30) (c : Label n) :
    ∃ v, (strandGraph c).degree v < 2 := by
  rcases fixed_exists hc c with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨(0, a), ?_⟩
    have hs : (strandGraph c).neighborFinset (0, a) ⊆ {after c 0 a} := by
      intro v hv
      have hh := neighbors c 0 a hv
      have hb : before c 0 a = (0, a) := by change ((0 : Layer), rho c a) = _; rw [ha]
      rw [mem_insert, hb] at hh
      exact hh.resolve_left (fun h => (strandGraph c).notMem_neighborFinset_self _ (h ▸ hv))
    exact lt_of_le_of_lt (card_le_card hs) (by simp)
  · refine ⟨(21, a), ?_⟩
    have hs : (strandGraph c).neighborFinset (21, a) ⊆ {before c 21 a} := by
      intro v hv
      have hh := neighbors c 21 a hv
      have hb : after c 21 a = (21, a) := by change ((21 : Layer), lastRow c a) = _; rw [ha]
      rw [mem_insert, hb, mem_singleton] at hh
      exact mem_singleton.mpr (hh.resolve_right (fun h =>
        (strandGraph c).notMem_neighborFinset_self _ (h ▸ hv)))
    exact lt_of_le_of_lt (card_le_card hs) (by simp)

omit [NeZero n] in
lemma straight (c a : Label n) (k : Layer) : (strandGraph c).Reachable (0, a) (k, a) := by
  induction k using Fin.induction with
  | zero => exact .rfl
  | succ i ih =>
    have he : (strandGraph c).Adj (i.castSucc, a) (i.succ, a) := .inl ⟨.inl rfl, rfl⟩
    exact ih.trans he.reachable

omit [NeZero n] in
lemma turn (c a : Label n) : (strandGraph c).Reachable (0, a) (0, tour c a) := by
  have ha : (strandGraph c).Reachable (0, a) (0, rho c a) := by
    by_cases h : a = rho c a
    · exact (congrArg (fun x => ((0 : Layer), x)) h) ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (.inr ⟨rfl, h, .inl ⟨rfl, rfl⟩⟩)
  have hb : (strandGraph c).Reachable (21, rho c a) (21, tour c a) := by
    by_cases h : rho c a = tour c a
    · rw [h]
    · exact SimpleGraph.Adj.reachable (.inr ⟨rfl, h, .inr ⟨rfl, rfl⟩⟩)
  exact ((ha.trans (straight c _ _)).trans hb).trans (straight c _ _).symm

lemma same_half (hc : Nat.Coprime n 30) (c : Label n) (i : Bool) (x y : ZMod n) :
    (strandGraph c).Reachable (0, (i, x)) (0, (i, y)) := by
  have h (k : ℕ) : (strandGraph c).Reachable (0, (i, x)) (0, (i, x - k * 2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let a : Label n := (i, x - k * 2)
      have ht := (turn c a).trans (turn c (tour c a))
      rw [tour_twice] at ht
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact ih.trans ht
  let z := (x - y) * (2 : ZMod n)⁻¹
  have he : x - z * 2 = y := by
    unfold z
    rw [mul_assoc, ZMod.inv_mul_of_unit _ (unit_two hc), mul_one, sub_sub_cancel]
  have ht := h z.val
  rwa [ZMod.natCast_zmod_val, he] at ht

lemma connected (hc : Nat.Coprime n 30) (c : Label n) : (strandGraph c).Connected := by
  refine ⟨?_⟩
  rintro ⟨k, a⟩ ⟨l, b⟩
  refine ((straight c a k).symm.trans ?_).trans (straight c b l)
  have hs : ∀ a b : Label n, a.1 = b.1 →
      (strandGraph c).Reachable (0, a) (0, b) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    change i = j at h
    subst j
    exact same_half hc c i x y
  by_cases h : a.1 = b.1
  · exact hs a b h
  · refine (turn c a).trans (hs _ _ ?_)
    rw [tour_flip]
    revert h
    cases a.1 <;> cases b.1 <;> decide

theorem linear (hc : Nat.Coprime n 30) (c : Label n) : IsLinearForest (strandGraph c) := by
  refine ⟨?_, degree_bound c⟩
  intro v w hw
  obtain ⟨z, hz⟩ := has_end hc c
  exact hz.ne (saturated (degree_bound c) hw ((connected hc c).preconnected v z))

end LinearArboricity.Dense.Template
