import LinearArboricity.FullLineRoom

/-! No socket has an end at an expander hub, so the charge still
depends only on tags. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → (V ⊕ Sym2 V) × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

omit [Fintype C] [Fintype J] in
theorem tally_hub (g : Arc V I U → ℝ) (j : J) (i : I) (b d : Bool) :
    tally (pos l a d) g (atHub C j i b) =
    ∑ y ∈ votes l j i b (!d), g (.inr y) := by
  have he (y : U) : pos l a d (.inr y) = atHub C j i b ↔
      l.col y = j ∧ l.grp y = i ∧ l.half y = b ∧ l.dir y = !d := by
    cases hd : l.dir y <;> cases d <;> simp [pos,hd,atTag,atHub] <;> tauto
  rw [tally,Fintype.sum_sum_type]
  simp only [he,votes,sum_filter]
  have hu (e : I × Sym2 V) : pos l a d (.inl e) ≠ atHub C j i b := by
    rcases e with ⟨i,e⟩
    simp [pos,atHub]
  simp only [hu,if_false,sum_const_zero,zero_add]

omit [Fintype C] [Fintype J] in
theorem net_value (A : I → Finset (Sym2 V)) (f : I → Sym2 V → ℝ)
    (j : J) (i : I) (b : Bool) :
    net (pos l a false) (pos l a true) (values A f) (atHub C j i b) =
      (diff l j i b : ℝ) / 2 := by
  rw [net_eq,tally_hub,tally_hub]
  simp [values,diff]
  ring

variable {l a} {z : Arc V I U → ℤ} {B : Node (V ⊕ Sym2 V) J I C → ℤ}

omit [Fintype C] [Fintype J] in
theorem Plan.net_diff (h : Plan l a A f z B) (j : J) (i : I) (b : Bool) :
    net (pos l a false) (pos l a true) (fun e => (z e : ℝ)) (atHub C j i b) =
      (diff (l.branch (mark z)) j (i,true) b : ℝ) := by
  rw [net_eq,tally_hub,tally_hub,h.mark_sum,h.mark_sum,diff,votes_branch,votes_branch]
  simp

omit [Fintype C] [Fintype J] in
theorem Plan.gap (h : Plan l a A f z B) (j : J) (i : I) (b : Bool) :
    |diff (l.branch (mark z)) j (i,true) b - diff (l.branch (mark z)) j (i,false) b| ≤
      2 * B (atHub C j i b) + 1 := by
  have hh := h.bin (atHub C j i b)
  rw [h.net_diff,net_value,← diff_sum l (mark z),Int.cast_add,abs_lt] at hh
  let L := diff (l.branch (mark z)) j (i,true) b
  let R := diff (l.branch (mark z)) j (i,false) b
  let c := B (atHub C j i b)
  have he : |(L : ℝ) - R| < 2*(c:ℝ) + 2 := by
    rw [abs_lt]
    constructor <;> linarith only [hh.1,hh.2]
  have hi : |L - R| < 2*c + 2 := by exact_mod_cast he
  change |L - R| ≤ 2*c+1
  omega


omit [Fintype C] [Fintype J] in
theorem Plan.hubs (h : Plan l a A f z B) (hn : ∀ x, 0 ≤ B x) (j : J) (i : I) :
    Payment.HubSplit (loss l j i) (loss (l.branch (mark z)) j (i,true))
      (loss (l.branch (mark z)) j (i,false)) (fee B j i) 0 := by
  apply Payment.HubSplit.of_signs (diff (l.branch (mark z)) j (i,true))
    (diff (l.branch (mark z)) j (i,false)) (fun b => B (atHub C j i b)) _
    le_rfl le_rfl (fun _ => hn _) (le_of_eq (add_zero _).symm) (h.gap j i)
  simp only [diff_sum,Int.cast_sum,loss,le_refl]

open Fragments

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
  letI : DecidableEq (V ⊕ Sym2 V) := Classical.typeDecidableEq _
  have hh := h j _ (sees j) _ (all_hubs j)
  rw [card_image_of_injective _ (index_inj _),sum_image (index_inj _).injOn,
    Fintype.sum_prod_type,card_univ,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow] at hh
  rw [show 2*((Fintype.card I:ℝ)*2) = 4*Fintype.card I by ring] at hh
  exact hh

omit [Fintype C] [Fintype J] in
theorem fee_bound {d : ℕ} (h : Fee (pos l a false) (pos l a true) hub d B)
    (j : J) {w k : ℝ} (hd : 8 ≤ (d : ℝ)) (hw : 0 ≤ w)
    (hk : 1 ≤ k) (hc : Fintype.card I * k ≤ (d : ℝ))
    (ht : ∀ i, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*w) :
    ∑ i, fee B j i ≤ 2*max 1 (w / d) := by
  apply (fee_total h j).trans
  apply two_fees hd
  rw [tag_count]
  apply add_le_add
  · have hh := sum_le_sum (s := univ) (fun i _ => ht i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hc hw]
  · gcongr
    exact Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) hk).trans hc)


end LinearArboricity.Sockets.Line
