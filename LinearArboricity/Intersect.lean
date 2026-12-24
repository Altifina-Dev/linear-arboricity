import LinearArboricity.SmallSets

/-! A connected family of at most n expanders can be indexed by a
subset of a ball of radius n in the intersection graph. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments

variable {J V I : Type*} [Fintype J] [Fintype I] {U : J → Finset V}
    {N n : ℕ}

noncomputable def meet (U : J → Finset V) (x : J) :=
  univ.filter fun y => ∃ v ∈ U x, v ∈ U y

theorem meet_count (hv : ∀ j, (U j).card ≤ N)
    (hu : ∀ v, (univ.filter fun j => v ∈ U j).card ≤ N) (j : J) :
    (meet U j).card ≤ N^2 := by
  let A (v) := univ.filter fun j => v ∈ U j
  have he : meet U j ⊆ (U j).biUnion A := by
    intro l hl
    obtain ⟨v,hv,hl⟩ := (mem_filter.mp hl).2
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  apply ((card_le_card he).trans card_biUnion_le).trans
  apply (sum_le_sum (s := U j) (fun v _ => hu v)).trans
  rw [sum_const,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ (hv j)

theorem clouds_power (hN : 2 ≤ N) :
    N * ((N^2+1)^n+1)^n ≤ N^(1 + (3*n+1)*n) := by
  have hn : 1 ≤ N := by omega
  have hm (x : ℕ) (hx : 1 ≤ x) : x+1 ≤ x*N := by
    exact le_trans (show x+1 ≤ x*2 by omega) (Nat.mul_le_mul_left x hN)
  have ha : N^2+1 ≤ N^3 := by
    simpa [pow_succ] using hm (N^2) (one_le_pow₀ hn)
  have he : (N^2+1)^n+1 ≤ N^(3*n+1) := by
    rw [pow_succ N (3*n),pow_mul]
    exact (hm _ (one_le_pow₀ (by omega))).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left ha n))
  rw [pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he n)

theorem family_frequency {L : Type*} [Fintype L]
    (hv : ∀ j, (U j).card ≤ N) (hu : ∀ v, (univ.filter fun j => v ∈ U j).card ≤ N)
    (hi : Fintype.card I ≤ N) (hn : 2 ≤ N) (g : L → I) (P : L → Finset J)
    (he : ∀ x y, g x = g y → P x = P y → x = y)
    (hp : ∀ l, (P l).card ≤ n) (hl : ∀ l, Linked (meet U) (P l)) (j : J) :
    (univ.filter fun l => j ∈ P l).card ≤ N^(1 + (3*n+1)*n) := by
  let T := univ.filter fun l => j ∈ P l
  let A := T.image P
  have hh : A.card ≤ ((N^2+1)^n+1)^n := by
    refine linked_count (meet_count hv hu) j A ?_
    intro Y hY
    obtain ⟨l,hl',rfl⟩ := mem_image.mp hY
    exact ⟨hl l,(mem_filter.mp hl').2,hp l⟩
  have hd : Function.Injective (fun l => (g l,P l)) :=
    fun a b h => he a b (congrArg Prod.fst h) (congrArg Prod.snd h)
  have he' : T.image (fun l => (g l,P l)) ⊆ univ ×ˢ A := by
    intro x hx
    obtain ⟨l,hl',rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hl'⟩
  have hc := card_le_card he'
  rw [card_image_of_injective _ hd,card_product,card_univ] at hc
  exact hc.trans ((Nat.mul_le_mul hi hh).trans (clouds_power hn))

end LinearArboricity.Fragments
