import LinearArboricity.TagChildren

/-! Simultaneous estimates for every pair, with the bias retained. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {U : J → Finset V} {w : J → ℝ} {k b K N : ℝ} {n d : ℕ}
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}

open Body Scale

omit [Fintype W] [Fintype I] [Fintype V] in
theorem rows_of_sigma {F : J → Type u} [∀ j, Fintype (F j)] {R : ℝ}
    (h : ∀ j, (Fintype.card (F j) : ℝ) ≤ R) :
    Rows (Sigma.fst : (Σ j, F j) → J) R := by
  intro j
  have he : (univ.filter fun t : Σ j, F j => t.1 = j) ⊆
      (univ : Finset (F j)).image (Sigma.mk j) := by
    rintro ⟨l,m⟩ hl
    have hh : l = j := (mem_filter.mp hl).2
    subst l
    exact mem_image.mpr ⟨m,mem_univ _,rfl⟩
  apply (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans
  rw [card_univ]
  exact h j

def PairOK (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool) (k K R : ℝ)
    (x : W → Bool) :=
  ∀ j u v, |pairs (co T name bit j) k u v x - bias (co T name bit j) k u v| ≤ K/R

theorem Law.all_pairs (h : Law T name k K cap N) (bit : E → Bool)
    (hd : Pool.Large d) (z : Regime k K d (L4 d) N cap)
    (hv : ∀ j, (U j).card ≤ n0 d)
    (ht : ∀ j i v, v ∉ U j → T j i v = ∅) :
    Checked d (PairOK T name bit k K (L4 d)) := by
  let F (j : J) := ↥(U j) × ↥(U j)
  have he (j) : (Fintype.card (F j) : ℝ) ≤ width (L4 d) := by
    have hu : (2 : ℝ) ≤ L2 d ^ 2000 := by
      exact (by norm_num : (2:ℝ) ≤ 16).trans (hd.regular.scale.trans
        (le_self_pow₀ hd.regular.one (by decide)))
    have hh := scale_width hd (n := 2) (by exact_mod_cast hu)
    apply le_trans _ hh
    simp only [F,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,sq]
    gcongr <;> exact hv _
  have hx := h.pairs_ok bit z (rows_of_sigma (F := F) he)
    (fun l => l.2.1.val) (fun l => l.2.2.val)
  obtain ⟨A,f,Y,X,y,c,c',e,t,o,p,r⟩ := hx
  refine ⟨A,f,Y,X,y,c,c',e,t,o,p,?_⟩
  intro x h' j u v
  have hh := div_nonneg h.positive.le hd.pos.le
  by_cases hu : u ∈ U j
  · by_cases hv : v ∈ U j
    · exact le_of_not_gt (r x h' ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩)
    · rw [(child_out (fun i => ht j i v hv) name bit x u k).1,sub_self,abs_zero]
      exact hh
  · rw [(child_out (fun i => ht j i u hu) name bit x v k).2,sub_self,abs_zero]
    exact hh

end LinearArboricity.Fragments
