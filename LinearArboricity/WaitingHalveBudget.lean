import LinearArboricity.WaitingHalveTags

/-! Each sample reads only tags at its vertices. The same schedule
used in the cost-two split applies at all preceding levels. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W R I : Type u} [Fintype R] [Fintype W] [Fintype J] [Fintype V]
    [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V} {z : I → Bool} {part : I → Bool}
    {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {sample : W → Qualified G task d limit → Finset V}
    {name : I → R} {bit : I → Bool}

omit [Fintype W] [Fintype I] in
lemma mark_size (ht : Room tags task c) (hu : Distinct tags) (B : Finset J) (i : W) (v : V) :
    (marked tags B i v).card ≤ 2*c := by
  rw [marked_count hu]
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun j => ((tags j i v).card : ℝ))
    (subset_univ B) (fun _ _ _ => Nat.cast_nonneg _)).trans (ht.fits i v)
  exact_mod_cast hh

omit [Fintype W] [Fintype I] in
lemma Saved.read_size (h : Saved L tags T p part sample low) (hs : Subjects task d q t)
    (ht : Room tags task c) (hu : Distinct tags) (hd : Transfer.Large K d)
    (hc : 2*c ≤ L2 d) (hl : limit ≤ 2*d) (a : Query W G task d limit) :
    ((reads tags sample a).card:ℝ) ≤ Scores.unit d ^ 102 := by
  have he : (reads tags sample a).card ≤ (sample a.1 a.2).card*(2*c) :=
    card_biUnion_le_card_mul _ _ _ fun v _ => mark_size ht hu _ _ v
  have hh := (Nat.cast_le.mpr (card_le_card (h.support a.1 a.2))).trans
    (grounds_size hs a.2.property hl)
  have he' : ((2*c:ℕ):ℝ) ≤ L2 d := by exact_mod_cast hc
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul hh he' (by positivity)
    (by have := hs.large.regular.pos; positivity)).trans ?_
  have hp := hs.large.regular.pos
  have ht := (mul_le_mul_of_nonneg_left (degree_bound hd (by decide : 13 ≤ 1000))
    (by norm_num : (0:ℝ) ≤ 2))
  have hi : 2*L2 d^13 ≤ Scores.unit d ^ 2 := by nlinarith only [ht,unit_big hd]
  rw [mul_right_comm, mul_assoc (2:ℝ),← pow_succ]
  refine (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)).trans_eq ?_
  rw [← unit_eq d,← pow_add]

lemma law_cap (h : Pool.Large d) : 12 ≤ L2 d ^ 600 + 2 :=
  le_trans (by linarith only [h.regular.scale] : 12 ≤ L2 d + 2)
    (add_le_add (le_self_pow₀ h.regular.one (by decide)) le_rfl)

omit [Fintype R] [Fintype I] in
lemma law_widen (hd : Transfer.Large K d) (hk : Transfer.r0*12+6 ≤ K)
    (h : Law tags name c k (fun _ => 12) (8*(d:ℝ)^3)) :
    Law tags name c k (fun _ => 12) ((d:ℝ)^K) := by
  refine ⟨h.pos,h.cost,h.positive,h.bound,h.space,h.each,fun w => (h.total w).trans ?_⟩
  have he : 8 ≤ (d:ℝ) := by exact_mod_cast (show 8 ≤ d by have := hd.cover.degree; omega)
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hd.one (by omega)

end LinearArboricity.Terminal.Project
