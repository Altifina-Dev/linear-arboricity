import LinearArboricity.PrimeRate
import LinearArboricity.PaymentPrime

/-! A transfer that protects sets from both the old and new scales. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer
open Protect Payment LocalLemma Sampling

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {J : Type*} [Fintype J]
    {G H M : SimpleGraph V} {d p K : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {μ : J → V → ℝ} {R : J → ℝ} {X : Finset V}
    {T A : Finset (Finset V)}

attribute [local instance 2500] decEdge

lemma Eligible.old_overlap (h : Eligible G M P p) (t : Watch d 6 T) (e : ↥P) :
    (univ.filter fun C : ↥T => e ∈ touching M P C.val).card ≤ 4 * d ^ 6 := by
  let F v := T.filter fun C => v ∈ C
  have hu : (univ.filter fun C : ↥T => e ∈ touching M P C.val).card ≤
      ((mark M e.val).biUnion F).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h' => Subtype.ext h')
    intro C hC
    obtain ⟨v, hv, he⟩ := (mem_filter.mp (mem_filter.mp hC).2).2
    exact mem_biUnion.mpr ⟨v, he, mem_filter.mpr ⟨C.property, hv⟩⟩
  refine hu.trans (card_biUnion_le.trans ((sum_le_sum (s := mark M e.val)
    (fun v _ => t.overlap v)).trans ?_))
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h.mark_card _)

set_option maxHeartbeats 600000 in
lemma Eligible.old_tests (h : Eligible G M P p) (hp : Large K p) (hd : Large 6 d)
    (hle : p ≤ d) (t : Watch d 6 T) :
    RootTests (fun _ : ↥P ↦ coin (1/scale p^2))
      (fun x ↦ ∀ C ∈ T, hits (touching M P C) x ≤ cap p C.card)
      (fee (height p)) (2*fee (height p)) := by
  let S := fun C : ↥T ↦ touching M P C.val
  let bad := fun (C : ↥T) (x : ↥P → Bool) ↦ ¬ hits (S C) x ≤ cap p C.val.card
  have hh (C : ↥T) : ((S C).card:ℝ) ≤ 2*(C.val.card:ℝ)*p :=
    by exact_mod_cast h.touch_card C.val
  have hlog : log p ≤ log d := Real.log_le_log hp.cover.pos (by exact_mod_cast hle)
  refine RootTests.of_events S bad (fun C ↦ rate p C.val.card) ?_ ?_ (by unfold fee; positivity)
    ?_ ?_ (fun _ hh C hC ↦ not_not.mp (hh ⟨C,hC⟩))
  · intro C x y he
    simp only [bad,hits_read (S C) x y he]
  · intro C
    have hu : 1 ≤ scale p := hp.one.trans hp.d_le
    have ht := rate_tail hp (Nat.cast_nonneg _) (hh C)
    have h' : 0 ≤ rate p C.val.card := by unfold rate; positivity
    have he := hits_tail (S C) (by positivity : 0 ≤ 1/scale p^2)
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (n := 2) hu) |>.trans
        (by norm_num)) hp.pos.le (H := √(rate p C.val.card)) (u := cap p C.val.card)
      (by rw [Real.sq_sqrt h']; exact ht)
    rw [Real.sq_sqrt h'] at he
    refine le_trans (le_of_eq ?_) he
    apply congrArg
    funext x
    simp [bad]
  · intro C
    exact rate_row hp ((pow_le_pow_left₀ hp.pos.le hlog _).trans (t.size _ C.property)) (hh C)
  · intro e
    have ha : ((univ.filter fun C : ↥T ↦ e ∈ S C).card : ℝ) ≤ exp (10*height d) := by
      refine le_trans ?_ (show 4*(d:ℝ)^6 ≤ exp (10*height d) by
        linarith only [hd.hit_cols,exp_pos (10*height d)])
      exact_mod_cast h.old_overlap t e
    refine (total_weight (S := S) (h := fun C ↦ rate p C.val.card) (H := height d ^ 2) e ha (fun C ↦ rate_ge hp hle (t.size _ C.property))).trans
      ((fee_bound hd.height).trans ?_)
    simp only [fee,Real.exp_le_exp,height]
    linarith only [pow_le_pow_left₀ hp.pos.le hlog 2]

omit [Fintype J] in
theorem separate_prime (ho : Large 6 d) (hle : p ≤ d) (w : Watch d 6 A) (hd : Large K p) (h : Eligible G M P p) (ht : Tests P ψ p)
    (t : Intervals μ p K T) : ∃ B, Round G M P ψ T p B ∧
      ∀ C ∈ A, ((C ∩ blocked M B).card:ℝ) ≤ 1/log p^3 * C.card := by
  let S := fun C : ↥T => touching M P C.val
  have hs (C : ↥T) : ((S C).card : ℝ) ≤ 2 * (Transfer.width p : ℝ) * p := by
    rw [← t.size C.val C.property]
    exact_mod_cast h.touch_card C.val
  have hh : Inputs (near G P) ψ S (scale p) (Transfer.height p) (log p) (allowance p) (limit p) :=
    ⟨h.neighbors hd, ht.test, hd.height, hd.pos.le, hd.budget, fun C => hd.hits (hs C),
      hd.capacity, ht.support, ht.overlap, fun C => (hs C).trans hd.hit_rows,
      fun e => le_trans (by exact_mod_cast h.touch_overlap t e) hd.hit_cols⟩
  obtain ⟨x,B,hold,hi,hb,hl,hu⟩ := hh.separate_with (h.old_tests hd ho hle w)
  refine ⟨B,⟨hb,hl,?_⟩,?_⟩
  swap
  ·
    intro C hc
    have hs' : touching M P C ∩ B ⊆ (touching M P C).filter (fun e ↦ x e) := by
      intro e he
      obtain ⟨ha,hb⟩ := mem_inter.mp he
      exact mem_filter.mpr ⟨ha,hi _ hb⟩
    have he : ((touching M P C ∩ B).card : ℝ) ≤ cap p C.card :=
      (Nat.cast_le.mpr (card_le_card hs')).trans (hold C hc)
    have hh' : ((C ∩ blocked M B).card:ℝ) ≤ 4*(touching M P C ∩ B).card :=
      by exact_mod_cast h.blocked_card B C
    refine hh'.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)
    unfold cap
    exact le_of_eq (by ring)
  intro C hc
  have he : ((touching M P C ∩ B).card : ℝ) ≤ allowance p := hu ⟨C, hc⟩
  have hh' : ((C ∩ blocked M B).card : ℝ) ≤ 4 * (touching M P C ∩ B).card :=
    by exact_mod_cast h.blocked_card B C
  refine hh'.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)
  unfold allowance
  exact le_of_eq (by ring)

theorem transfer_prime (ho : Large 6 d) (hle : p ≤ d) (w : Watch d 6 A) (hd : Large K p) (r : Receiver G H M X)
    (h : Eligible G M P p) (ht : Tests P ψ p) (hm : Measures μ R K p) :
    ∃ T B, Intervals μ p K T ∧ Round G M P ψ T p B ∧
      Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧
      (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2 / log p ^ 3 * R j) ∧
      (∀ i, ∃ e ∈ B, 0 < ψ i e) ∧ Loss X (X ∪ blocked M B) A (1/log p^3) := by
  obtain ⟨T, t⟩ := hm.intervals hd
  obtain ⟨B, b,hl⟩ := separate_prime ho hle w hd h ht t
  refine ⟨T, B, t, b, b.receive h r,
    disjoint_left.mpr (fun x hx hy => (r.clear x).mp (h.clean_blocked hy) hx),
    fun j => t.transfer hm hd j _ b.upper, ?_, ?_⟩
  swap
  ·
    intro C hc
    refine le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter subset_rfl ?_))) (hl C hc)
    exact fun _ hh ↦ (mem_union.mp (mem_sdiff.mp hh).1).resolve_left (mem_sdiff.mp hh).2
  intro i
  by_contra! hle
  have hh : ∑ e ∈ B, ψ i e ≤ 0 := sum_nonpos hle
  have hs : 0 < scale p := hd.cover.pos.trans_le hd.d_le
  exact (not_lt.mpr hh) (lt_of_lt_of_le (by positivity) (b.lower i))

end LinearArboricity.Transfer
