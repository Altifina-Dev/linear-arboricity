import LinearArboricity.ClusterColoring
import LinearArboricity.Opening

/-! Restrict a coloring from the bigger graph in Theorem 4.2.
Only the copy of the input graph is retained. It need not be induced. -/

open SimpleGraph Finset
open scoped Classical

namespace LinearArboricity

universe u w

variable {V : Type u} {W : Type w} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ} {θ : ℝ}

theorem IsLinearForest.mono {A B : SimpleGraph V}
    (hB : IsLinearForest B) (h : A ≤ B) : IsLinearForest A :=
  ⟨hB.1.anti h, fun x => (degree_le_of_le h).trans (hB.2 x)⟩

def restrictColor (G : SimpleGraph V) (f : V ↪ W) (B : SimpleGraph W) : SimpleGraph V :=
  G ⊓ B.comap f

theorem Partitions.restrict {F : Fin q → SimpleGraph W} (hp : Partitions H F)
    (f : V ↪ W) (h : G ≤ H.comap f) :
    Partitions G (fun i => restrictColor G f (F i)) := by
  refine ⟨fun i => ((hp.1 i).pullback f).mono inf_le_right, fun _ => inf_le_left, ?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨i, hi, hu⟩ := (hp.2.2 (f x) (f y)).mp (h hxy)
    exact ⟨i, ⟨hxy, hi⟩, fun j hj => hu j hj.2⟩
  · exact fun ⟨_, hxy, _⟩ => hxy.1

theorem degree_restrict_le (G : SimpleGraph V) (f : V ↪ W) (B : SimpleGraph W) (x : V) :
    (restrictColor G f B).degree x ≤ B.degree (f x) := by
  let L := restrictColor G f B
  have le : L ≤ B.comap f := inf_le_right
  have hc : (B.comap f).degree x ≤ B.degree (f x) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_embedding (Embedding.mapNeighborSet (Embedding.comap f B) x)
  exact (degree_le_of_le le).trans hc

theorem receiver_restrict {A : Finset (Finset V)} (G : SimpleGraph V)
    (f : V ↪ W) (B : SimpleGraph W)
    (h : ∀ U ∈ A, θ / 200 * U.card ≤ ((U.filter fun x => B.degree (f x) ≤ 1).card : ℝ)) :
    Receiver (restrictColor G f B) A θ := by
  intro U hU
  refine (h U hU).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hxu, hdeg⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxu, (degree_restrict_le G f B x).trans hdeg⟩

/-- Edges selected from cycle lists are removed everywhere else and joined to
the active part M of the receiver. B includes all the reserved components. -/
theorem finish_opening {A : Finset (Finset V)} (f : V ↪ W) (hG : G ≤ H.comap f)
    (F : Fin q → SimpleGraph W) (r : Fin q) (B M D : SimpleGraph W)
    (hle : ∀ i, F i ≤ H) (hu : ∀ x y, H.Adj x y → ∃! i, (F i).Adj x y)
    (hf : ∀ i, i ≠ r → ∀ v, (F i).degree v ≤ 2)
    (hF : IsLinearForest (F r)) (hsplit : F r = B ⊔ M)
    (hdisj : Disjoint B.support (M ⊔ D).support)
    (hreserved : ∀ U ∈ A, θ / 200 * U.card ≤
      ((U.filter fun x => B.degree (f x) ≤ 1 ∧ f x ∉ (M ⊔ D).support).card : ℝ))
    (hd : D ≤ H) (hsel : IsLinearForest (M ⊔ D))
    (hh : ∀ i, i ≠ r → HitsCycles (F i) D) :
    ∃ (L : Fin q → SimpleGraph V) (r : Fin q), Partitions G L ∧ Receiver (L r) A θ := by
  have hb : IsLinearForest B := hF.mono (by rw [hsplit]; exact le_sup_left)
  have hr : F r ⊔ D = B ⊔ (M ⊔ D) := by rw [hsplit, sup_assoc]
  have hrec : IsLinearForest (F r ⊔ D) := hr.symm ▸ hb.disjoint_sup hsel hdisj
  have hp := move_partition hle hu hd hrec hf hh
  refine ⟨_, r, hp.restrict f hG, ?_⟩
  apply receiver_restrict
  intro U hU
  refine (hreserved U hU).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hx, hdeg, hfree⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, ?_⟩
  have he : move F r D r = B ⊔ (M ⊔ D) := by simp [move, hr]
  rw [he, degree_sup_of_untouched (f x) hfree]
  exact hdeg

end LinearArboricity
