import LinearArboricity.FullClaimLayers

/-! The two combinatorial claims concerning paths through the
connection layers and cycles in the switch layers of §11.1. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Zones

open Quad

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {T : Zone ζ → Finset U} {x y : I → U}

omit [Fintype U] [Nonempty U] in
private lemma follows {P : List U} {L : List (Finset U)} (hp : P ∈ routes L) :
    List.Forall₂ (fun u S => u ∈ S) P L := by
  induction L generalizing P with
  | nil =>
    simp [routes] at hp
    subst P
    exact .nil
  | cons S L ih =>
    rw [routes] at hp
    obtain ⟨⟨u,Q⟩,h,rfl⟩ := mem_map.mp hp
    obtain ⟨hu,hQ⟩ := mem_product.mp h
    exact List.Forall₂.cons hu (ih hQ)

theorem connect_claim (a : Zones E ζ t T) (h : ArcHypotheses E ζ t) (hm : Mixing ζ)
    (he : Ends (ends T) x y) (d : I → ℕ)
    (hd : ∀ i, d i = ⌈ζ^3⌉₊ - 1 ∨ d i = ⌈ζ^3⌉₊) :
    ∃ P : I → List U, (∀ i, (P i).length = d i ∧
      List.Forall₂ (fun u S => u ∈ S) (P i) ((connections T).take (d i)) ∧
      (x i :: (P i ++ [y i])).Nodup ∧ (x i :: (P i ++ [y i])).IsChain E) ∧
      ∀ i j, i ≠ j → Disjoint (x i :: (P i ++ [y i])).toFinset (x j :: (P j ++ [y j])).toFinset := by
  have hh : (connections T).length = ⌈ζ^3⌉₊ := List.length_ofFn
  let L (i) := (connections T).take (d i)
  have hl (i) : L i = connections T ∨ L i = (connections T).dropLast := by
    unfold L
    rcases hd i with hi|hi
    · right
      rw [hi,← hh,List.dropLast_eq_take]
    · left
      rw [hi,← hh,List.take_length]
  obtain ⟨P,hP,hsep⟩ := a.connect h hm he L hl
  refine ⟨P,fun i => ⟨?_,follows (hP i).1,(hP i).2⟩,hsep⟩
  rw [route_length (hP i).1]
  unfold L
  rw [List.length_take,hh,min_eq_left]
  have := hd i
  omega

theorem cycles4 (a : Zones E ζ t T) (h : ArcHypotheses E ζ t) (hm : Mixing ζ) :
    let m := widthAt (Fintype.card U) ζ 40
    ∃ (x : Fin (m-1) → U) (P : Fin (m-1) → List U),
      (∀ i, (x i :: P i).Nodup ∧
        (x i :: (P i ++ [x i])).IsChain (both E (left T) (right T)) ∧
        4 ∣ (x i :: P i).length ∧ ((x i :: P i).length:ℝ) ≤ 100 * log (Fintype.card U)) ∧
      ∀ i j, i ≠ j → Disjoint (x i :: P i).toFinset (x j :: P j).toFinset := by
  intro m
  obtain ⟨B,hB,hd⟩ := a.cycles h hm (Nat.sub_le m 1)
  choose x P hx hp using fun i => (hB i).2.2
  have hs (i) : (x i :: P i).toFinset ⊆ B i :=
    fun u hu => (hx i).inside u (List.mem_toFinset.mp hu)
  refine ⟨x,P,fun i => ⟨(hx i).distinct,(hx i).chain,Nat.dvd_of_mod_eq_zero (hp i),?_⟩,
    fun i j hij => (hd i j hij).mono (hs i) (hs j)⟩
  rw [← List.toFinset_card_of_nodup (hx i).distinct]
  exact (Nat.cast_le.mpr (card_le_card (hs i))).trans (hB i).2.1

end LinearArboricity.Cut.Zones
