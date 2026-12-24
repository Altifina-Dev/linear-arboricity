import LinearArboricity.Transversal

/-! A transversal with a prescribed number of representatives of each label. -/

open Finset
open scoped Classical

namespace LinearArboricity.Transversal

variable {I X : Type*} [Fintype I] {m r : ℕ}

omit [Fintype I] in
theorem blocks (Z : Finset X) (label : X → I) (k : I → ℕ)
    (supply : ∀ i, k i * m ≤ (Z.filter fun x => label x = i).card) :
    ∃ f : ((Σ i, Fin (k i)) × Fin m) ↪ X, ∀ z, f z ∈ Z ∧ label (f z) = z.1.1 := by
  let T (i : I) := Z.filter fun x => label x = i
  have he (i) : Nonempty (Fin (k i) × Fin m ↪ ↥(T i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [T] using supply i)
  let e (i) := (he i).some
  let f (z : (Σ i, Fin (k i)) × Fin m) := (e z.1.1 (z.1.2, z.2)).val
  have hf (z) : f z ∈ Z ∧ label (f z) = z.1.1 :=
    mem_filter.mp (e z.1.1 (z.1.2, z.2)).property
  have hi : Function.Injective f := by
    rintro ⟨⟨i, a⟩, b⟩ ⟨⟨j, c⟩, d⟩ h
    have hij := (hf (⟨i, a⟩, b)).2.symm.trans ((congrArg label h).trans (hf (⟨j, c⟩, d)).2)
    change i = j at hij
    subst j
    have heq : (a, b) = (c, d) := (e i).injective (Subtype.ext h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rfl
  exact ⟨⟨f, hi⟩, hf⟩

theorem many (Z : Finset X) (label : X → I) (k : I → ℕ) (conflict : X → X → Prop)
    (hs : Symmetric conflict) (hm : 2 ≤ m) (hr : 16 * r ≤ m)
    (supply : ∀ i, k i * m ≤ (Z.filter fun x => label x = i).card)
    (limit : ∀ x ∈ Z, (Z.filter fun y => conflict x y).card ≤ r) :
    ∃ T ⊆ Z, (∀ i, (T.filter fun x => label x = i).card = k i) ∧
      (T : Set X).Pairwise fun x y => ¬conflict x y := by
  obtain ⟨f, hf⟩ := blocks Z label k supply
  let J := Σ i, Fin (k i)
  let R (x y : J × Fin m) := conflict (f x) (f y)
  have hc : ∀ x : J × Fin m, (univ.filter fun y : J × Fin m =>
      x.1 ≠ y.1 ∧ R x y).card ≤ r := by
    intro x
    refine le_trans ?_ (limit (f x) (hf x).1)
    exact card_le_card_of_injOn f
      (fun z hz => mem_filter.mpr ⟨(hf z).1, (mem_filter.mp hz).2.2⟩) f.injective.injOn
  obtain ⟨p, hp⟩ := independent R hm hr (fun _ _ h => hs h) (by
    intro z
    convert hc z using 3)
  let a : J ↪ X := ⟨fun j => f (j, p j), fun _ _ h => congrArg Prod.fst (f.injective h)⟩
  have ha (j : J) : a j ∈ Z ∧ label (a j) = j.1 := hf (j, p j)
  refine ⟨univ.map a, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hx
    exact (ha j).1
  · intro i
    let b : Fin (k i) ↪ X := ⟨fun z => a ⟨i, z⟩, fun _ _ h =>
      eq_of_heq (Sigma.mk.inj (a.injective h)).2⟩
    have eq : ((univ.map a).filter fun x => label x = i) = univ.map b := by
      ext x
      constructor
      · intro hx
        obtain ⟨hm', hlabel⟩ := mem_filter.mp hx
        obtain ⟨⟨j, c⟩, _, rfl⟩ := mem_map.mp hm'
        have e : j = i := (ha ⟨j, c⟩).2.symm.trans hlabel
        subst j
        exact mem_map.mpr ⟨c, mem_univ _, rfl⟩
      · intro hx
        obtain ⟨c, _, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_map.mpr ⟨⟨i, c⟩, mem_univ _, rfl⟩, (ha ⟨i, c⟩).2⟩
    rw [eq, card_map, card_univ, Fintype.card_fin]
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    exact hp i j (fun h => hne (congrArg a h))

end LinearArboricity.Transversal
