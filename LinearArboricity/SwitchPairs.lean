import LinearArboricity.SwitchForest

/-!
# Pairing incidences of one color

An injection from the smaller neighborhood to the larger pairs all
incidences on the smaller side. If u and v are connected, the injection
can be chosen to include the first and last incidences of one path.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity

universe u

variable {V : Type u} {A B : Finset V} {P : V → Prop}

private theorem filter_le_of_embedding [DecidablePred P] (f : A ↪ B)
    (hf : ∀ a : A, P a ↔ P (f a)) :
    (A.filter P).card ≤ (B.filter P).card := by
  let g : A.filter P → B.filter P := fun x ↦
    let a : A := ⟨x.val, (mem_filter.mp x.property).1⟩
    ⟨(f a).val, mem_filter.mpr ⟨(f a).property, (hf a).mp (mem_filter.mp x.property).2⟩⟩
  apply card_le_card_of_injective (f := g)
  intro x y heq
  have he : f ⟨x.val, (mem_filter.mp x.property).1⟩ =
      f ⟨y.val, (mem_filter.mp y.property).1⟩ := by
    have he' := congrArg Subtype.val heq
    exact Subtype.ext he'
  have he' := congrArg Subtype.val (f.injective he)
  exact Subtype.ext he'

variable [Fintype V] {G : SimpleGraph V} {u v : V}

theorem switched_degree_left_le (G : SimpleGraph V) (hu : ¬ P u) (v : V) :
    (switched G u v P).degree u ≤
      ((G.neighborFinset u).filter fun w ↦ ¬ P w).card +
      ((G.neighborFinset v).filter P).card := by
  have eq : (switched G u v P).neighborFinset u =
      ((G.neighborFinset u).filter fun w ↦ ¬ P w) ∪ ((G.neighborFinset v).filter P) := by
    ext x
    by_cases h : P x <;> simp [switched_adj_left hu, h]
  rw [← card_neighborFinset_eq_degree, eq]
  exact card_union_le _ _

theorem switched_degree_le (f : G.neighborFinset u ↪ G.neighborFinset v)
    (hu : ¬ P u) (hv : ¬ P v) (hf : ∀ a : G.neighborFinset u, P a ↔ P (f a)) :
    ∀ w, (switched G u v P).degree w ≤ max (G.degree w) (G.degree v) := by
  have h₁ := filter_le_of_embedding f hf
  have h₂ := filter_le_of_embedding (P := fun w ↦ ¬ P w) f (fun w ↦ not_congr (hf w))
  have hs := filter_card_add_filter_neg_card_eq_card (s := G.neighborFinset v) P
  rw [card_neighborFinset_eq_degree] at hs
  intro w
  by_cases hw : w = u
  · rw [hw]
    have := switched_degree_left_le G hu v
    omega
  by_cases hw' : w = v
  · rw [hw', switched_symm]
    have := switched_degree_left_le G hv u
    omega
  rw [switched_degree_outside hw hw']
  exact le_max_left _ _

/-- Each paired incidence constrains two switch decisions. Each end belongs
to at most one pair on its side. A vertex adjacent to both u and v occurs
once on each side, so its two incidences need not be paired to each other. -/
structure ColorPairs (G : SimpleGraph V) (u v : V) (R : V → V → Prop) : Prop where
  edges : ∀ {a b}, R a b → G.Adj u a ∧ G.Adj v b
  left : ∀ {a a' b}, R a b → R a' b → a = a'
  right : ∀ {a b b'}, R a b → R a b' → b = b'
  preserve : ∀ P : V → Prop, ¬ P u → ¬ P v →
    (∀ a b, R a b → (P a ↔ P b)) → IsLinearForest (switched G u v P)

theorem ColorPairs.symm {R : V → V → Prop} (h : ColorPairs G u v R) :
    ColorPairs G v u (fun a b ↦ R b a) := by
  refine ⟨fun h' ↦ (h.edges h').symm, fun h₁ h₂ ↦ h.right h₁ h₂,
    fun h₁ h₂ ↦ h.left h₁ h₂, fun P hv hu hp ↦ ?_⟩
  rw [switched_symm]
  exact h.preserve P hu hv (fun a b hab ↦ (hp b a hab).symm)

private theorem choose_pairs (h : IsLinearForest G) (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hd : G.degree u ≤ G.degree v) :
    ∃ f : G.neighborFinset u ↪ G.neighborFinset v,
      ∀ P : V → Prop, ¬ P u → ¬ P v →
        (∀ a : G.neighborFinset u, P a ↔ P (f a)) → (switched G u v P).IsAcyclic := by
  obtain ⟨f⟩ : Nonempty (G.neighborFinset u ↪ G.neighborFinset v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_coe, card_neighborFinset_eq_degree] using hd)
  by_cases hc : G.Reachable u v
  · obtain ⟨a, b, ha, hb, hp⟩ := exists_path_pair hne hn hc
    let x : G.neighborFinset u := ⟨a, (G.mem_neighborFinset _ _).mpr ha⟩
    let y : G.neighborFinset v := ⟨b, (G.mem_neighborFinset _ _).mpr hb⟩
    let g := f.trans (Equiv.swap (f x) y).toEmbedding
    have hg : g x = y := Equiv.swap_apply_left _ _
    refine ⟨g, fun P hu hv he ↦ acyclic_switched_connected h.1 hne hu hv hc
      (hp P hu hv ?_)⟩
    specialize he x
    rw [hg] at he
    exact he
  · exact ⟨f, fun _ hu hv _ ↦ acyclic_switched_disconnected h.1 hne hu hv hc⟩

private theorem color_pairs_of_le (h : IsLinearForest G) (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hd : G.degree u ≤ G.degree v) : ∃ R, ColorPairs G u v R := by
  obtain ⟨f, hf⟩ := choose_pairs h hne hn hd
  let R (a b : V) := ∃ x : G.neighborFinset u, x.val = a ∧ (f x).val = b
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨x, rfl, rfl⟩
    exact ⟨(G.mem_neighborFinset _ _).mp x.property, (G.mem_neighborFinset _ _).mp (f x).property⟩
  · rintro a a' b ⟨x, rfl, rfl⟩ ⟨y, rfl, hy⟩
    exact congrArg Subtype.val (f.injective (Subtype.ext hy.symm))
  · rintro a b b' ⟨x, rfl, rfl⟩ ⟨y, hy, rfl⟩
    rw [show y = x from Subtype.ext hy]
  · intro P hu hv he
    have hp : ∀ x : G.neighborFinset u, P x ↔ P (f x) :=
      fun x ↦ he _ _ ⟨x, rfl, rfl⟩
    exact ⟨hf P hu hv hp, fun w ↦
      (switched_degree_le f hu hv hp w).trans (max_le (h.2 w) (h.2 v))⟩

theorem exists_color_pairs (h : IsLinearForest G) (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ R, ColorPairs G u v R := by
  rcases le_total (G.degree u) (G.degree v) with hd | hd
  · exact color_pairs_of_le h hne hn hd
  · obtain ⟨R, hr⟩ := color_pairs_of_le h hne.symm (fun hvu ↦ hn hvu.symm) hd
    exact ⟨_, hr.symm⟩

end LinearArboricity
