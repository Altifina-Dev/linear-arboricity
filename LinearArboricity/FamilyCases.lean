import LinearArboricity.FamilyJoin

/-! No family-size assumption beyond the chosen cutoff enters the
variance assertion on the resulting split. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {U : J → Finset V} {w : J → ℝ} {k b K N : ℝ} {n d : ℕ}
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}

abbrev Region (U : J → Finset V) (n : ℕ) :=
  {P : Finset J // P.Nonempty ∧ P.card ≤ n ∧ Linked (meet U) P}

theorem size_exponent (hd : Pool.Large d) (hn : (n : ℝ) ≤ L2 d ^ 25) :
    ((1+(3*n+1)*n : ℕ) : ℝ) ≤ L2 d ^ 2000 := by
  have ha := hd.regular.one
  have hh : 1 ≤ L2 d^25 := one_le_pow₀ ha
  have hh' : 1 ≤ L2 d^50 := one_le_pow₀ ha
  push_cast
  calc
    _ ≤ 1 + (3*L2 d^25+1)*L2 d^25 := by gcongr
    _ ≤ 5*L2 d^50 := by linarith only [hh',pow_le_pow_right₀ ha (by decide : 25 ≤ 50)]
    _ ≤ L2 d*L2 d^50 := by gcongr; linarith only [hd.regular.scale]
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ ha (by decide)

omit [Fintype V] in
theorem regions (hd : Pool.Large d) (hv : ∀ j, (U j).card ≤ n0 d)
    (hu : ∀ v, (univ.filter fun j => v ∈ U j).card ≤ n0 d)
    (hi : Fintype.card I ≤ d) (hn : (n : ℝ) ≤ L2 d ^ 25) (j : J) :
    ((univ.filter fun l : I × Region U n => j ∈ l.2.val).card : ℝ) ≤ width (L4 d) := by
  have he : 2 ≤ d := by exact_mod_cast (show (2 : ℝ) ≤ d from hd.four.trans
    (scale_range hd).high)
  refine le_trans ?_ (scale_width hd (size_exponent hd hn))
  rw [← Nat.cast_pow]
  apply Nat.cast_le.mpr
  exact family_frequency hv hu (hi.trans hd.dom) (he.trans hd.dom)
    Prod.fst (fun l : I × Region U n => l.2.val)
    (fun _ _ h h' => Prod.ext h (Subtype.ext h'))
    (fun l => l.2.property.2.1) (fun l => l.2.property.2.2) j

def Families (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (w : J → ℝ) (k b : ℝ) (n : ℕ) (x : W → Bool) :=
  ∀ i (P : Finset J), P.card ≤ n →
    square (raised (fun j => co T name bit j i) k x) P ≤
      2*b*(∑ j ∈ P, w j)*k^(-(3:ℝ)/4)

theorem Law.allFamilies (h : Law T name k K cap N) (bit : E → Bool)
    (hd : Pool.Large d) (z : Regime k K d (L4 d) N cap)
    (hv : ∀ j, (U j).card ≤ n0 d)
    (hu : ∀ v, (univ.filter fun j => v ∈ U j).card ≤ n0 d)
    (hi : Fintype.card I ≤ d) (hn : (n : ℝ) ≤ L2 d ^ 25)
    (hl : Limited T name b) (hb : 1 ≤ b) (hcap : ∀ j, cap j ≤ b)
    (ht : ∀ j i v, v ∉ U j → T j i v = ∅)
    (hs : ∀ i j, ∑ v, ((T j i v).card : ℝ) ≤ 4*k*w j)
    (hw : ∀ j, d ≤ w j * L4 d) :
    Checked d (Families T name bit w k b n) := by
  let L := I × Region U n
  let g (l : L) := l.1
  let P (l : L) := l.2.val
  let s (l : L) := ∑ j ∈ P l, w j
  have ha (l : L) : 0 < s l := by
    refine sum_pos (fun j _ => ?_) l.2.property.1
    exact pos_of_mul_pos_left (hd.regular.dpos.trans_le (hw j)) hd.pos.le
  have hx (l : L) : ∑ v, ∑ j ∈ P l, ((T j (g l) v).card : ℝ) ≤ 4*k*s l := by
    unfold s
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun j _ => hs (g l) j
  have hy (l : L) : ((P l).card : ℝ) ≤ L4 d := by
    exact ((Nat.cast_le.mpr l.2.property.2.1).trans hn).trans
      ((pow_le_pow_right₀ hd.regular.one (by decide : 25 ≤ 5000)).trans hd.separate)
  have hz (l : L) : d * ((P l).card : ℝ) ≤ s l * L4 d := by
    have hh := sum_le_sum (s := P l) (fun j _ => hw j)
    rw [sum_const,nsmul_eq_mul,mul_comm,← sum_mul] at hh
    exact hh
  have hh := h.families_ok (P := P) (i := g) (s := s) bit z (regions hd hv hu hi hn)
    hl hb hcap (fun l => l.2.property.1) ha hx hy hz
  obtain ⟨A,f,Y,X,y,c,c',e,t,o,p,r⟩ := hh
  refine ⟨A,f,Y,X,y,c,c',e,t,o,p,?_⟩
  intro x h' i Q hq
  apply squares (U := U)
  · intro j v hv
    simp [raised,TagTest.inc,delta,co,coeff,fiber,ht j i v hv]
  · intro B hB hn' hb'
    let l : L := (i,⟨B,hn',(card_le_card hB).trans hq,hb'⟩)
    rw [← energy_eq]
    exact le_of_not_gt (r x h' l)

end LinearArboricity.Fragments
