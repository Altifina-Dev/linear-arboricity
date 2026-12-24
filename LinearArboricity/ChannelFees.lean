import LinearArboricity.ChannelGap
import LinearArboricity.ChannelPanel

/-! Count the charges for each expander across the entire level. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

open Fragments

def index (V C : Type u) (j : J) : I × Bool → Node V J I C :=
  fun p => atHub C j p.1 p.2

omit [Fintype I] [Fintype C] [Fintype J] [Fintype V] in
theorem index_inj (j : J) : Function.Injective (index (I := I) V C j) := by
  rintro ⟨i,b⟩ ⟨r,d⟩ he
  simpa [index,atHub] using he

omit [Fintype C] [Fintype J] [Fintype V] in
theorem all_hubs (j : J) (p : Node V J I C) :
    hub p = some j ↔ p ∈ univ.image (index V C j) := by
  rcases p with ⟨i,⟨v,d,e⟩|⟨k,d⟩⟩
  · simp [hub,index,atHub]
  · simp [hub,index,atHub,eq_comm]

omit [Fintype C] [Fintype J] in
theorem sees (j : J) (e : Arc V I U) (b : Bool)
    (he : hub (ends (pos l a false) (pos l a true) e b) = some j) :
    e ∈ tagsAt (pile l) j := by
  rcases e with ⟨i,e⟩|y
  · cases b <;> simp [ends,pos,hub] at he
  · have hh : l.col y = j := by
      cases b <;> cases hd : l.dir y <;> simp [ends,pos,hd,atHub,atTag,hub] at he <;>
        exact he
    exact mem_tagsAt.mpr ⟨_,_,(in_pile _).mpr ⟨y,hh,rfl,rfl,rfl⟩⟩

omit [Fintype C] [Fintype J] in
theorem fee_total {d : ℕ} (h : Fee (pos l a false) (pos l a true) hub d B) (j : J) :
    ∑ i, fee B j i ≤
      (⌈(((tagsAt (pile l) j).card : ℝ) + 4*Fintype.card I) / (d:ℝ)^3⌉₊ : ℝ) := by
  have hh := h j _ (sees j) _ (all_hubs j)
  rw [card_image_of_injective _ (index_inj _),sum_image (index_inj _).injOn,
    Fintype.sum_prod_type,card_univ,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow] at hh
  rw [show 2*((Fintype.card I:ℝ)*2) = 4*Fintype.card I by ring] at hh
  exact hh

omit [Fintype J] in
theorem tag_count (l : Labels U J I V) (j : J) :
    ((tagsAt (pile l) j).card : ℝ) =
      ∑ i, ∑ v, ((pile l j i v).card : ℝ) := by
  have hh := (distinct l).each (fun _ => true) true j
  simpa [uses,Fragments.mult,Fragments.fiber] using hh.symm

end LinearArboricity.Channel
