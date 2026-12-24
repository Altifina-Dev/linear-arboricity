import LinearArboricity.CoverMatching
import LinearArboricity.Recolor

/-! Rotating the uncolored edge in the proof of Vizing's theorem. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {F : Fin q → SimpleGraph V} {x y z : V} {i j : Fin q}

structure Proper (G : SimpleGraph V) (F : Fin q → SimpleGraph V) : Prop where
  part : Partitions G F
  degree : ∀ i x, (F i).degree x ≤ 1

def Colorable (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ F : Fin q → SimpleGraph V, Proper G F

lemma Proper.delete (p : Proper G F) (x y : V) :
    Proper (eraseEdge G x y) (fun i => eraseEdge (F i) x y) :=
  ⟨p.part.delete _ _, fun i v => (degree_le_of_le (eraseEdge_le _ _ _)).trans (p.degree i v)⟩

lemma Proper.fill (p : Proper G F) (he : x ≠ y) (hn : ¬ G.Adj x y)
    (hx : (F i).degree x = 0) (hy : (F i).degree y = 0) :
    Proper (addEdge G x y) (insertColor F i x y) := by
  refine ⟨p.part.insertColor _ he hn hx (by omega), fun j u => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [insertColor, if_pos rfl]
    have hn' : ¬ (F i).Adj x y := fun h => hn (p.part.2.1 i h)
    by_cases h : u = x
    · rw [h, degree_addEdge_left he hn', hx]
    by_cases h' : u = y
    · rw [h', degree_addEdge_right he hn', hy]
    rw [degree_addEdge_of_ne h h']
    exact p.degree _ _
  · rw [insertColor, if_neg hj]
    exact p.degree _ _

lemma Proper.finish (p : Proper (eraseEdge G x y) F) (he : G.Adj x y)
    (hx : (F i).degree x = 0) (hy : (F i).degree y = 0) : Colorable G q := by
  have hh := p.fill he.ne (eraseEdge_missing _ _ _) hx hy
  rw [add_eraseEdge he] at hh
  exact ⟨_, hh⟩

lemma Proper.spare {d : ℕ} {F : Fin (d+1) → SimpleGraph V} (p : Proper G F)
    (hd : G.degree x < d) (k : Fin (d+1)) :
    ∃ i, i ≠ k ∧ (F i).degree x = 0 := by
  by_contra! h
  apply hd.not_ge
  calc
    d = ∑ _i ∈ univ.erase k, 1 := by simp
    _ ≤ ∑ i ∈ univ.erase k, (F i).degree x :=
      sum_le_sum fun i hi => Nat.pos_of_ne_zero (h i (mem_erase.mp hi).1)
    _ ≤ ∑ i, (F i).degree x := sum_le_sum_of_subset (subset_univ _)
    _ = _ := (p.part.degree_eq_sum x).symm

lemma Proper.rotate (p : Proper (eraseEdge G x y) F) (he : G.Adj x y)
    (hy : (F i).degree y = 0) (hz : (F i).Adj x z) :
    ∃ R, Proper (eraseEdge G x z) R ∧ (R i).degree z = 0 ∧ (R i).Adj x y ∧
      ∀ j, j ≠ i → R j = F j := by
  have hxz := p.part.2.1 i hz
  have hzy : z ≠ y := fun e => eraseEdge_missing _ _ _ (e ▸ hxz)
  have he' : (eraseEdge G x z).Adj x y :=
    (eraseEdge_adj _ _ _ _ _).mpr ⟨he, by simp [hz.ne, hzy.symm]⟩
  have hL := degree_addEdge_left hz.ne (eraseEdge_missing (F i) x z)
  have hR := degree_addEdge_right hz.ne (eraseEdge_missing (F i) x z)
  rw [add_eraseEdge hz] at hL hR
  have h1 := p.degree i x
  have h2 := p.degree i z
  have h' := p.delete x z
  have hcomm : eraseEdge (eraseEdge G x y) x z = eraseEdge (eraseEdge G x z) x y := by
    ext a b
    simp only [eraseEdge_adj]
    tauto
  rw [hcomm] at h'
  have hy' : (eraseEdge (F i) x z).degree y = 0 :=
    Nat.eq_zero_of_le_zero ((degree_le_of_le (eraseEdge_le _ _ _)).trans hy.le)
  have hp := h'.fill he.ne (eraseEdge_missing _ _ _) (i := i)
    (show (eraseEdge (F i) x z).degree x = 0 by omega) hy'
  rw [add_eraseEdge he'] at hp
  refine ⟨_, hp, ?_, ?_, fun j hj => ?_⟩
  · rw [insertColor, if_pos rfl, degree_addEdge_of_ne hz.ne.symm hzy]
    omega
  · exact (insertColor_adj _ _ _ _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩, he.ne⟩)
  · rw [insertColor, if_neg hj]
    exact eraseEdge_of_not_adj (fun h => hj (((p.part.2.2 x z).mp hxz).unique h hz))

end LinearArboricity.Cover
