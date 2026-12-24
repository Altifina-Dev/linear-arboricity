import LinearArboricity.PaymentOutside

/-! The kernel bounds on the two copies imply bounds at the original
vertex. For a real group its degree is controlled by the same two
quotas, including any unused capacity. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}

lemma portion_degree (ho : DirectedSet T o) (hq : Quota T o k) (H : SimpleGraph V) (x : V) :
    (portion H T).degree x ≤ 2*k := by
  have hh (i : Bool) : (Balance.piece ((portion H T).neighborFinset x) (o x) i).card ≤ k := by
    refine le_trans ?_ (hq.size x i)
    refine card_le_card_of_injOn (fun y => s(x,y)) ?_ ?_
    · intro y hy
      obtain ⟨hy,hi⟩ := mem_filter.mp hy
      have he := (mem_neighborFinset _ _ _).mp hy
      exact mem_occupied.mpr ⟨he.2,(ho.at_end he.2 hi).1⟩
    · intro y _ z _ he
      rcases Sym2.eq_iff.mp he with h|h
      · exact h.2
      · exact h.2.trans h.1
  rw [← card_neighborFinset_eq_degree, ← Balance.piece_count _ (o x), two_mul]
  exact Nat.add_le_add (hh false) (hh true)

lemma block_piece (he : E ⊆ kernelSet H U) (x : ↥U) (o : V → V → Bool)
    (X : Finset V) (i : Bool) :
    (obstructed (lifted U o H E) original X (x,i)).card =
    (Balance.piece ((portion H E).neighborFinset x.val ∩ X) (o x.val) i).card := by
  let W := Balance.piece ((portion H E).neighborFinset x.val ∩ X) (o x.val) i
  have hh : obstructed (lifted U o H E) original X (x,i) =
      W.image (fun y => s(x.val,y)) := by
    ext e
    constructor
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_filter.mp hj
      have hv := (mem_neighborFinset _ _ _).mp ha
      exact mem_image.mpr ⟨original j, mem_filter.mpr ⟨mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr ⟨hv.1,hv.2.1⟩,hb⟩,hv.2.2.1⟩,rfl⟩
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,hi⟩ := mem_filter.mp hy
      obtain ⟨hy,hb⟩ := mem_inter.mp hy
      have ha := (mem_neighborFinset _ _ _).mp hy
      have hu := (mem_kernelSet.mp (he ha.2)).2.2
      exact mem_image.mpr ⟨(⟨y,hu⟩,o y x.val), mem_filter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr ⟨ha.1,ha.2,hi,rfl⟩,hb⟩,rfl⟩
  rw [hh,card_image_of_injective]
  intro y z hyz
  rcases Sym2.eq_iff.mp hyz with h|h
  · exact h.2
  · exact h.2.trans h.1

lemma lift_piece (he : E ⊆ kernelSet H U) (x : ↥U) (o : V → V → Bool)
    (i : Bool) : kernelDegree U o H E (x,i) =
      ((Balance.piece ((portion H E).neighborFinset x.val) (o x.val) i).card:ℝ) := by
  have hh := block_piece he x o univ i
  simp only [obstructed, mem_univ, filter_true, inter_univ] at hh
  rw [← hh]
  exact congrArg (fun n : ℕ => (n:ℝ)) ((lift_projection o he).card (x,i)).symm

lemma kernel_sum (he : E ⊆ kernelSet H U) (x : ↥U) (o : V → V → Bool) :
    kernelDegree U o H E (x,false) + kernelDegree U o H E (x,true) =
      (portion H E).degree x.val := by
  rw [lift_piece he,lift_piece he, ← Nat.cast_add,Balance.piece_count]
  rfl

lemma outside_zero (he : E ⊆ kernelSet H U) (hx : x ∉ U) :
    (portion H E).degree x = 0 := by
  apply Body.degree_out
  intro hv
  obtain ⟨y,hy⟩ := Body.mem_verts.mp hv
  exact hx (mem_kernelSet.mp (he hy.2)).2.1

variable (h : Branch G H M U X d k l m a o T E)
include h

lemma kernel_bound (v : V) :
    (degIn (portion H E) X v:ℝ) ≤ blockBound d l * (portion H E).degree v := by
  by_cases hv : v ∈ U
  · let x : ↥U := ⟨v,hv⟩
    have hh := add_le_add (h.neighbors (x,false)) (h.neighbors (x,true))
    rw [block_piece h.kernel, block_piece h.kernel, ← Nat.cast_add, Balance.piece_count,
      ← mul_add, kernel_sum h.kernel] at hh
    exact hh
  · have hh : degIn (portion H E) X v ≤ (portion H E).degree v := card_le_card inter_subset_left
    rw [outside_zero h.kernel hv, Nat.cast_zero, mul_zero]
    exact_mod_cast hh.trans (outside_zero h.kernel hv).le

lemma kernel_large (hd : Pool.Large d) (hk : Stage.minimum d ≤ k)
    (v : V) (hv : (portion H E).degree v ≠ 0) :
    log d ^ 12 ≤ (portion H E).degree v := by
  have hx : v ∈ U := Classical.byContradiction fun hh => hv (outside_zero h.kernel hh)
  let x : ↥U := ⟨v,hx⟩
  have hh := add_le_add (h.degree (x,false)) (h.degree (x,true))
  rw [kernel_sum h.kernel] at hh
  have hl := pow_le_pow_left₀ (zero_le_one.trans hd.growth.log_degree.le) hd.log 12
  have hp := hd.regular.pos
  have hc : 4 * L2 d * (L2 d ^ 12 + 8) ≤ k := by
    have he := hd.regular.scale
    have hu := pow_le_pow_right₀ hd.regular.one (by decide : 14 ≤ 5000)
    have ho : L2 d ^ 5000 ≤ k := hd.separate.trans (minimum_four hd hk)
    have hg : L2 d ^ 2 ≤ L2 d ^ 13 := pow_le_pow_right₀ hd.regular.one (by decide)
    linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hp.le 13),hu,ho,hg,
      mul_le_mul_of_nonneg_right he hp.le, pow_nonneg hp.le 13]
  have hw := (le_div_iff₀ (by positivity : 0 < 4 * L2 d)).mpr
    (show (L2 d ^ 12 + 8) * (4 * L2 d) ≤ k by rw [mul_comm]; exact hc)
  linarith only [hh,hl,hw,pow_nonneg hp.le 12]

end LinearArboricity.Payment.Coarse
