import LinearArboricity.DenseBalance

/-! Pairing excess incidences with missing incidences at a given vertex.
The requests use distinct starting edges within every vertex-color pair. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {q : ℕ} {K : Fin q → SimpleGraph V}
  {r : Fin q → V → ℕ}

noncomputable def excessAt (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) (x : V)
    (i : Fin q) : ℕ := (K i).degree x - r i x

noncomputable def deficitAt (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) (x : V)
    (i : Fin q) : ℕ := r i x - (K i).degree x

abbrev Excesses (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) (x : V) :=
  Σ i, Fin (excessAt K r x i)

abbrev Deficits (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) (x : V) :=
  Σ i, Fin (deficitAt K r x i)

abbrev Requests (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) :=
  Σ x, Excesses K r x

lemma incidence_balance (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) (x : V)
    (i : Fin q) : (K i).degree x + deficitAt K r x i = r i x + excessAt K r x i := by
  unfold deficitAt excessAt
  omega

lemma vertex_balance (x : V) (h : ∑ i, (K i).degree x = ∑ i, r i x) :
    Fintype.card (Excesses K r x) = Fintype.card (Deficits K r x) := by
  have he := sum_congr (rfl : (univ : Finset (Fin q)) = univ)
    (fun i _ => incidence_balance K r x i)
  rw [sum_add_distrib, sum_add_distrib, h] at he
  simpa [Excesses, Deficits, Fintype.card_sigma] using (Nat.add_left_cancel he).symm

structure Book (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) where
  pair : ∀ x, Excesses K r x ≃ Deficits K r x
  edge : ∀ x i, Fin (excessAt K r x i) ↪ (K i).neighborFinset x

theorem book_exists (h : ∀ x, ∑ i, (K i).degree x = ∑ i, r i x) : Nonempty (Book K r) := by
  have he (x i) : Nonempty (Fin (excessAt K r x i) ↪ (K i).neighborFinset x) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le _ _
  exact ⟨⟨fun x => Fintype.equivOfCardEq (vertex_balance x (h x)), fun x i => (he x i).some⟩⟩

def source (z : Requests K r) : Fin q := z.2.1
def Book.dest (B : Book K r) (z : Requests K r) : Fin q := (B.pair z.1 z.2).1
def Book.via (B : Book K r) (z : Requests K r) : V := B.edge z.1 z.2.1 z.2.2

lemma source_excess (z : Requests K r) : r (source z) z.1 < (K (source z)).degree z.1 :=
  Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt z.2.2.isLt)

lemma Book.dest_deficit (B : Book K r) (z : Requests K r) :
    (K (B.dest z)).degree z.1 < r (B.dest z) z.1 :=
  Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt (B.pair z.1 z.2).2.isLt)

lemma Book.distinct (B : Book K r) (z : Requests K r) : source z ≠ B.dest z := by
  intro he
  have hh := source_excess z
  rw [he] at hh
  exact hh.asymm (B.dest_deficit z)

lemma Book.edge_adj (B : Book K r) (z : Requests K r) :
    (K (source z)).Adj z.1 (B.via z) :=
  (SimpleGraph.mem_neighborFinset _ _ _).mp (B.edge z.1 z.2.1 z.2.2).property

lemma Book.edge_inj (B : Book K r) {z w : Requests K r}
    (hx : z.1 = w.1) (hi : source z = source w) (he : B.via z = B.via w) : z = w := by
  obtain ⟨x, i, a⟩ := z
  obtain ⟨y, j, b⟩ := w
  change x = y at hx
  change i = j at hi
  subst y j
  have hab : a = b := (B.edge x i).injective (Subtype.ext he)
  subst b
  rfl

lemma copies (N : Fin q → ℕ) (i : Fin q) :
    (∑ z : Σ j, Fin (N j), if z.1 = i then 1 else 0 : ℕ) = N i := by
  rw [Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

lemma outgoing (K : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) (x : V) (i : Fin q) :
    (∑ z : Excesses K r x, if source (K := K) (r := r) ⟨x, z⟩ = i then 1 else 0 : ℕ)
      = excessAt K r x i := copies _ _

lemma Book.incoming (B : Book K r) (x : V) (i : Fin q) :
    (∑ z : Excesses K r x, if B.dest ⟨x, z⟩ = i then 1 else 0 : ℕ) = deficitAt K r x i :=
  (Equiv.sum_comp (B.pair x) (fun z => if z.1 = i then 1 else 0)).trans (copies _ _)

lemma Book.incidence (B : Book K r) (i : Fin q) :
    (univ.filter fun z : Requests K r => source z = i ∨ B.dest z = i).card =
      ∑ x, (excessAt K r x i + deficitAt K r x i) := by
  have he (z : Requests K r) :
      (if source z = i ∨ B.dest z = i then 1 else 0 : ℕ) =
        (if source z = i then 1 else 0) + (if B.dest z = i then 1 else 0) := by
    by_cases h : source z = i
    · have hh : B.dest z ≠ i := fun hh => B.distinct z (h.trans hh.symm)
      simp [h, hh]
    · simp [h]
  have hc : (univ.filter fun z : Requests K r => source z = i ∨ B.dest z = i).card =
      ∑ z : Requests K r, if source z = i ∨ B.dest z = i then 1 else 0 := by
    rw [← sum_filter]
    simp
  rw [hc, Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [he, sum_add_distrib, outgoing, B.incoming]

lemma Book.even (B : Book K r) (i : Fin q) (h : (∑ x, r i x) % 2 = 0) :
    (univ.filter fun z : Requests K r => source z = i ∨ B.dest z = i).card % 2 = 0 := by
  have he := sum_congr (rfl : (univ : Finset V) = univ)
    (fun x _ => incidence_balance K r x i)
  rw [sum_add_distrib, sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges] at he
  rw [B.incidence, sum_add_distrib]
  omega

end LinearArboricity.Dense.Template
