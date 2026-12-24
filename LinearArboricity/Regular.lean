import LinearArboricity.Basic

/-! Regular completion by doubling (§1) and the reduction to odd degree (§2.4). -/

open scoped Classical
open SimpleGraph

namespace LinearArboricity

universe u w

variable {V : Type u} {W : Type w} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {q d : ℕ}

theorem IsLinearForest.pullback (h : IsLinearForest H) (f : V ↪ W) :
    IsLinearForest (H.comap f) := by
  refine ⟨h.1.of_comap f, fun v => le_trans ?_ (h.2 (f v))⟩
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_embedding (Embedding.mapNeighborSet (Embedding.comap f H) v)

theorem HasPartition.pullback (hp : HasPartition H q) (e : G ↪g H) :
    HasPartition G q := by
  obtain ⟨F, hF, hle, hu⟩ := hp
  refine ⟨fun i => (F i).comap e.toEmbedding, fun i => (hF i).pullback _, ?_, ?_⟩
  · intro i x y h
    exact e.map_rel_iff.mp (hle i h)
  · intro x y
    exact (Embedding.map_adj_iff e (v := x) (w := y)).symm.trans (hu (e x) (e y))

/-- The extra edges form a matching between corresponding deficient vertices. -/
def double (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V × Bool) where
  Adj x y := (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
  symm := by
    rintro x y (⟨h, a⟩ | ⟨h, ne, lt⟩)
    · exact .inl ⟨h.symm, a.symm⟩
    · exact .inr ⟨h.symm, ne.symm, h ▸ lt⟩
  loopless := by
    rintro x (⟨_, a⟩ | ⟨_, ne, _⟩)
    · exact G.loopless _ a
    · exact ne rfl

def firstCopy (G : SimpleGraph V) (d : ℕ) : G ↪g double G d where
  toFun x := (x, false)
  inj' _ _ h := congrArg Prod.fst h
  map_rel_iff' := by
    intro x y
    change (false = false ∧ G.Adj x y ∨ x = y ∧ false ≠ false ∧ G.degree x < d) ↔ _
    simp

theorem degree_double (G : SimpleGraph V) (d : ℕ) (v : V) (b : Bool) :
    (double G d).degree (v, b) = G.degree v + if G.degree v < d then 1 else 0 := by
  let f : V ↪ V × Bool := ⟨fun w => (w, b), fun _ _ h => congrArg Prod.fst h⟩
  let S := (G.neighborFinset v).map f
  have hS (w : V) (c : Bool) : (w, c) ∈ S ↔ c = b ∧ G.Adj v w := by
    simp [S, f, eq_comm (a := b), and_comm]
  have hN : (double G d).neighborFinset (v, b) =
      if G.degree v < d then insert (v, !b) S else S := by
    ext ⟨w, c⟩
    rw [mem_neighborFinset]
    change (b = c ∧ G.Adj v w ∨ v = w ∧ b ≠ c ∧ G.degree v < d) ↔ _
    split <;> rename_i hd <;> cases b <;> cases c <;> simp [hS, hd, eq_comm]
  have hc : S.card = G.degree v := Finset.card_map _
  have hn : (v, !b) ∉ S := by simp [hS]
  rw [← card_neighborFinset_eq_degree, hN]
  split <;> simp [Finset.card_insert_of_notMem hn, hc]

/-- At each iteration the largest possible deficiency decreases by one.
Each copy is an induced subgraph of the next graph. -/
theorem regular_completion_aux (k : ℕ) [Nonempty V]
    (hd : ∀ v, G.degree v ≤ d) (hk : ∀ v, d ≤ G.degree v + k) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
      H.IsRegularOfDegree d ∧ Nonempty (G ↪g H) := by
  induction k generalizing V with
  | zero =>
    exact ⟨V, inferInstance, inferInstance, G, fun v => Nat.le_antisymm (hd v)
      (by simpa using hk v), ⟨Embedding.refl⟩⟩
  | succ k ih =>
    have h₁ : ∀ z, (double G d).degree z ≤ d := by
      rintro ⟨v, b⟩
      rw [degree_double]
      have := hd v
      split <;> omega
    have h₂ : ∀ z, d ≤ (double G d).degree z + k := by
      rintro ⟨v, b⟩
      rw [degree_double]
      have := hk v
      split <;> omega
    obtain ⟨W, fW, nW, H, hreg, ⟨e⟩⟩ := ih h₁ h₂
    exact ⟨W, fW, nW, H, hreg, ⟨(firstCopy G d).trans e⟩⟩

theorem regular_completion [Nonempty V] (hd : ∀ v, G.degree v ≤ d) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
      H.IsRegularOfDegree d ∧ Nonempty (G ↪g H) :=
  regular_completion_aux d hd (fun _ => Nat.le_add_left _ _)

/-- Increasing an even bound by one does not cost another color. -/
theorem odd_completion [Nonempty V] (hd : ∀ v, G.degree v ≤ d) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
      H.IsRegularOfDegree (2 * (d / 2) + 1) ∧ Nonempty (G ↪g H) := by
  apply regular_completion
  intro v
  have := hd v
  omega

end LinearArboricity
