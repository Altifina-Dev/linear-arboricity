import LinearArboricity.WaitingHalveCapacity

/-! The sum of the marking charges at any intermediate level is
bounded by eight times the larger of one and the scaled body mass. -/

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

variable {j : J}

omit [Fintype I] in
lemma tag_volume (ht : Room tags task c) (hk : Fintype.card W * c = k) (j : J) :
    (Fragments.tagsAt tags j).card ≤ 2*k*(verts (task j).J).card := by
  let R := (univ : Finset W) ×ˢ verts (task j).J
  let U (x : W × V) := tags j x.1 x.2
  have he : Fragments.tagsAt tags j ⊆ R.biUnion U := by
    intro e he
    obtain ⟨i,v,hv⟩ := Fragments.mem_tagsAt.mp he
    refine mem_biUnion.mpr ⟨(i,v),mem_product.mpr ⟨mem_univ _,?_⟩,hv⟩
    by_contra hn
    rw [ht.tags _ _ _ hn] at hv
    contradiction
  have hu (x : W × V) (_ : x ∈ R) : (U x).card ≤ 2*c := by
    have hh := (single_le_sum (s := univ) (f := fun j => ((tags j x.1 x.2).card:ℝ))
      (fun _ _ => by positivity) (mem_univ j)).trans (ht.fits x.1 x.2)
    exact_mod_cast hh
  refine ((card_le_card he).trans (card_biUnion_le_card_mul _ _ (2*c) hu)).trans_eq ?_
  rw [card_product,card_univ]
  generalize (verts (task j).J).card = n
  rw [← hk]
  ring

lemma fees_estimate {g N n d : ℕ} {w : ℝ} (hd : 1 ≤ (d:ℝ)) (hg : g ≤ d)
    (hu : ((n:ℝ) ≤ d*w)) (hn : N ≤ 2*d*n) :
    (2:ℝ) * ⌈((N:ℝ)+g)/(d:ℝ)^3⌉₊ ≤ 8*max 1 (w/d) := by
  have hp := zero_lt_one.trans_le hd
  have ht : (N:ℝ) ≤ 2*d*((d:ℝ)*w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(d:ℝ)))
    exact_mod_cast hn
  have hg' : (g:ℝ) ≤ (d:ℝ)^3 := (Nat.cast_le.mpr hg).trans (le_self_pow₀ hd (by decide))
  have hh : ((N:ℝ)+g)/(d:ℝ)^3 ≤ 2*(w/d)+1 := by
    rw [div_le_iff₀ (by positivity)]
    refine (add_le_add ht hg').trans_eq ?_
    field_simp
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((N:ℝ)+g)/(d:ℝ)^3)
  linarith only [hh,he,le_max_left (1:ℝ) (w/d),le_max_right (1:ℝ) (w/d)]

omit [Fintype I] in
lemma level_fee (hs : Subjects task d q t) (hd : Transfer.Large K d)
    (ht : Room tags task c) (hk : Fintype.card W * c = k)
    (hw : Fintype.card W ≤ d) (j : J) :
    (2:ℝ)*⌈(((Fragments.tagsAt tags j).card:ℝ) + Fintype.card W)/(d:ℝ)^3⌉₊ ≤
      8*baseMass d (task j).J := by
  have he := (hs.sites j).expander.weight_le hs.large.regular
  have hu := (div_le_iff₀ (pow_pos hs.large.regular.pos _)).mp he
  have hp := hs.large.regular.pos
  have hw' : 0 ≤ weight d (task j).J := (div_nonneg (Nat.cast_nonneg _) (by positivity)).trans he
  refine fees_estimate (n := (verts (task j).J).card) hd.one hw ?_ ?_
  · rw [mul_comm]
    exact hu.trans (mul_le_mul_of_nonneg_left (power_bound hd (by decide)) hw')
  · exact (tag_volume ht hk _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs.stage))

end LinearArboricity.Terminal.Project
