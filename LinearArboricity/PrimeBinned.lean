import LinearArboricity.PrimeBins
import LinearArboricity.PrimeRun

/-! Running the directed splits down to the separation threshold. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {J : Type u} [Fintype J] {F D : J → SimpleGraph V}

omit [Fintype I] in
lemma Books.bisect (b : Books G H L M X A μ N s T U Y F)
    {C : J → Bool → SimpleGraph V}
    (hc : ∀ j e, count (F j) e = count (C j false) e + count (C j true) e) :
    Books G H L M X A μ N s T U Y (fun j : J × Bool => C j.1 j.2) := by
  refine ⟨b.receiver,b.extends_receiver,b.grows,fun e => ?_,b.previous,b.measures⟩
  rw [b.account e,Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro j _
  simpa only [Fintype.sum_bool,add_comm] using hc j e

noncomputable def red (D : SimpleGraph V) (Y : Finset V) (p : ℕ) :=
  Separation.critical D D univ Y (fun _ => 0) (Free.girth p)

def Few (F D : SimpleGraph V) (Y : Finset V) (p z : ℕ) :=
  F ≤ D ∧ (∀ v, F.degree v ≤ 2*z) ∧
    ∀ x, (Separation.critical F D univ Y (fun _ => 0) (Free.girth p) x).card ≤ 2

omit [Fintype I] in
theorem Books.bin_down (b : Books G H L M X A μ N s T U Y F)
    (hc : Fintype.card J * (2^l*z) = k)
    (hf : ∀ j, F j ≤ D j)
    (hb : ∀ j, Binned (F j) (red (D j) Y p) o (2^l*z) (2^l)) :
    ∃ (Q : Type u) (_ : Fintype Q) (W E : Q → SimpleGraph V),
      Fintype.card Q * z = k ∧ Books G H L M X A μ N s T U Y W ∧
      ∀ j, Few (W j) (E j) Y p z := by
  induction l generalizing J with
  | zero =>
    simp only [pow_zero,one_mul] at hc hb
    refine ⟨J,inferInstance,F,D,hc,b,fun j => ⟨hf j,(hb j).degree,fun x => ?_⟩⟩
    refine (card_le_card ?_).trans ((hb j).endpoints x)
    exact fun _ h => mem_inter.mpr ⟨(mem_filter.mp h).1,
      Separation.critical_mono (hf j) x h⟩
  | succ l ih =>
    rw [pow_succ',mul_assoc] at hc
    simp only [pow_succ',mul_assoc] at hb
    choose C hC hC' using fun j => (hb j).split
    apply ih (b.bisect hC) (D := fun j => D j.1)
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc]
      exact hc
    · exact fun j => (hC' j.1 j.2).1.trans (hf j.1)
    · exact fun j => (hC' j.1 j.2).2

lemma Guard.block {W : SimpleGraph V} (h : Guard G H W Y a o η p m m l)
    (hs : W ≤ H) (v : V) :
    (degIn W Y v:ℝ) ≤ 2*(blockedBound η p l * m) := by
  let x : ↥(univ : Finset V) := ⟨v,mem_univ _⟩
  have hh := add_le_add (h.neighbors (x,false)) (h.neighbors (x,true))
  have he : portion H W.edgeFinset = W := by
    refine le_antisymm ?_ (fun _ _ ha => ⟨hs ha,mem_edgeFinset.mpr ha⟩)
    exact fun _ _ ha => mem_edgeFinset.mp ha.2
  rw [Coarse.block_piece (all_kernel hs),Coarse.block_piece (all_kernel hs),← Nat.cast_add,
    Balance.piece_count,he,← two_mul] at hh
  exact hh

lemma Guard.red_bound {W : SimpleGraph V} (h : Guard G H W Y a o η p m m l)
    (hs : W ≤ H) (hd : Transfer.Large r p) (hj : (l:ℝ) ≤ 10*log p)
    (hm : 0 < (m:ℝ)) (hz : 2*(excess p:ℝ) + 2*(blockedBound η p l * m) ≤ n) (x : V) :
    (red W Y p x).card ≤ n := by
  have hh := Separation.critical_bound (G := W) (x := x) (t := 0)
    (U := univ) (r := fun _ => 0) hd (depth_ok hd hj) hm h.allowed hs
    (fun _ he => mem_edgeFinset.mpr he) (by simp) Y
  have hh' : ((red W Y p x).card:ℝ) < 0 + 2*(excess p:ℝ) + degIn W Y x :=
    by exact_mod_cast hh
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hh',hz,h.block hs x])

end LinearArboricity.Payment.Prime
