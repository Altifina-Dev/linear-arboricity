import LinearArboricity.ClusterBlock
import LinearArboricity.Regular

/-! Regular completion without creating a dense set, §7. Rather than
enumerate subgraphs of a cube, count the joining edges at each doubling. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Completion

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ}

def side (b : Bool) : V ↪ V × Bool :=
  ⟨fun v => (v, b), fun _ _ h => congrArg Prod.fst h⟩

noncomputable def slice (Y : Finset (V × Bool)) (b : Bool) : Finset V :=
  univ.filter fun v => (v, b) ∈ Y

theorem split (Y : Finset (V × Bool)) :
    Y = (slice Y false).map (side false) ∪ (slice Y true).map (side true) := by
  ext ⟨x, b⟩
  cases b <;> simp [slice, side]

omit [Fintype V] in
theorem sides_disjoint (A B : Finset V) :
    Disjoint (A.map (side false)) (B.map (side true)) := by
  apply disjoint_left.mpr
  rintro ⟨v, b⟩
  cases b <;> simp [side]

theorem internal (G : SimpleGraph V) (d : ℕ) (A : Finset V) (b : Bool) :
    ∑ y ∈ A.map (side b), degIn (double G d) (A.map (side b)) y =
    ∑ y ∈ A, degIn G A y := by
  rw [sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [degIn_as_sum, degIn_as_sum, sum_map]
  exact sum_congr rfl fun y _ => by simp [side, double]

theorem cross (G : SimpleGraph V) (d : ℕ) (A B : Finset V) (b c : Bool) (hne : b ≠ c) :
    ∑ y ∈ A.map (side b), degIn (double G d) (B.map (side c)) y ≤ A.card := by
  rw [sum_map]
  have h (x : V) : degIn (double G d) (B.map (side c)) (side b x) ≤ 1 := by
    have hc : (double G d).neighborFinset (side b x) ∩ B.map (side c) ⊆ {side c x} := by
      intro z hz
      obtain ⟨hadj, hm⟩ := mem_inter.mp hz
      obtain ⟨y, _, rfl⟩ := mem_map.mp hm
      have hh := ((double G d).mem_neighborFinset _ _).mp hadj
      have e : x = y := (hh.resolve_left (fun ht => hne ht.1)).1
      exact mem_singleton.mpr (congrArg (side c) e.symm)
    unfold degIn
    convert (card_le_card hc).trans (card_singleton _).le using 3
    congr 1
    exact Subsingleton.elim _ _
  simpa using sum_le_sum (s := A) (fun x _ => h x)

theorem count (G : SimpleGraph V) (d : ℕ) (A B : Finset V) :
    let Y := A.map (side false) ∪ B.map (side true)
    (∑ y ∈ Y, degIn (double G d) Y y) ≤ (∑ y ∈ A, degIn G A y) +
      (∑ y ∈ B, degIn G B y) + 2 * min A.card B.card := by
  let L := A.map (side false)
  let R := B.map (side true)
  let H := double G d
  have hd : Disjoint L R := sides_disjoint A B
  have he (y) : degIn H (L ∪ R) y = degIn H L y + degIn H R y := by
    simp only [degIn_as_sum, sum_union hd]
  have bound : ∑ y ∈ L, degIn H R y ≤ min A.card B.card := by
    refine le_min (cross G d A B false true (by decide)) ?_
    rw [Cluster.degree_sum_swap]
    exact cross G d B A true false (by decide)
  change (∑ y ∈ L ∪ R, degIn H (L ∪ R) y) ≤ _
  simp_rw [he, sum_union hd, sum_add_distrib]
  rw [Cluster.degree_sum_swap H R L, internal G d A false, internal G d B true]
  omega

end LinearArboricity.Completion
