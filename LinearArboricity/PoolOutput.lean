import LinearArboricity.PoolDrawAll

/-! Conversion from local tests to the four properties of §8.4. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Pool

open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {G J : SimpleGraph V}
    {d : ℕ} {p : Option I → ℝ} {t : I → ℝ} {last : I} {P : Finset (SimpleGraph V)}
    {W X Y : Finset V}

structure Pools (P : Finset (SimpleGraph V)) (d : ℕ) (W : Finset V)
    (t : I → ℝ) (last : I) (Q : I → SimpleGraph V → SimpleGraph V) : Prop where
  sub : ∀ i, ∀ J ∈ P, Q i J ≤ J
  unique : ∀ i j, ∀ J ∈ P, ∀ u v, (Q i J).Adj u v → (Q j J).Adj u v → i = j
  degree : ∀ i, ∀ J ∈ P, ∀ v ∈ verts J,
    t i * (share d J v - 1 / L4 d) ≤ (Q i J).degree v ∧
      ((Q i J).degree v : ℝ) ≤ t i * (share d J v + 1 / L4 d)
  ratio : ∀ i, ∀ J ∈ P, ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = verts J →
    min (∑ v ∈ X, share d J v) (∑ v ∈ Y, share d J v) / L2 d ^ 2100 / 2 ≤
      (cutSize (Q i J) X : ℝ) / t i
  blocked : ∀ i, ∀ J ∈ P, ∀ v ∈ verts J,
    (degIn (Q i J) W v : ℝ) ≤ t i / ((d : ℝ) - 1) * degIn J W v + t i / L4 d
  sparse : ∀ U : Finset V, U.Nonempty → (U.card : ℝ) ≤ (d : ℝ) ^ (0.01 : ℝ) →
    ∃ v ∈ U, degIn (aggregate (P.image (Q last))) U v ≤ 2 * cap d

lemma cut_in_subgraph {Q : SimpleGraph V} (hs : Q ≤ J) (hd : Disjoint X Y)
    (hu : X ∪ Y = verts J) : cutSize Q X = between Q X Y := by
  refine sum_congr rfl fun v _ => ?_
  unfold degIn
  congr 1
  ext y
  simp only [mem_sdiff, mem_inter, mem_neighborFinset]
  constructor
  · intro h
    have hh : y ∈ verts J := mem_verts.mpr ⟨v, hs h.1.symm⟩
    rw [← hu] at hh
    exact ⟨h.1, (mem_union.mp hh).resolve_left h.2⟩
  · intro h
    exact ⟨h.1, disjoint_right.mp hd h.2⟩

lemma Valid.time_pos (h : Valid d p t last) (i : I) : 0 < t i := by
  have ha := h.sizes.four
  have hb := h.sizes.log
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
    (pow_pos (lt_of_lt_of_le zero_lt_one ha) _)) (lt_of_lt_of_le zero_lt_one hb)) (h.tail i)

omit [Fintype I] in
lemma half (i : I) {x : Draw V I}
    (ht : StageTest J d p t W i x) (hd : Disjoint X Y) (hu : X ∪ Y = verts J)
    (hc : X.card ≤ Y.card) :
    (p (some i) * between J X Y) / 2 ≤ between (select J x (some i)) X Y := by
  by_cases hn : X.Nonempty
  · have hh := ht.2 X (hu ▸ subset_union_left) hn
    have he : verts J \ X = Y := by
      rw [← hu]
      ext v
      simp only [mem_sdiff, mem_union]
      have h' : v ∈ Y → v ∉ X := fun hv => disjoint_right.mp hd hv
      tauto
    unfold CutTest at hh
    rw [he] at hh
    exact hh hc
  · simp [not_nonempty_iff_eq_empty.mp hn, between]

lemma Valid.ratio (h : Valid d p t last) (i : I) {x : Draw V I} (e : Expander J d)
    (hg : Bounded J d) (ht : StageTest J d p t W i x)
    (hd : Disjoint X Y) (hu : X ∪ Y = verts J) :
    min (∑ v ∈ X, share d J v) (∑ v ∈ Y, share d J v) / L2 d ^ 2100 / 2 ≤
      (cutSize (select J x (some i)) X : ℝ) / t i := by
  have hh : (p (some i) * between J X Y) / 2 ≤ between (select J x (some i)) X Y := by
    rcases le_total X.card Y.card with hc | hc
    · exact half i ht hd hu hc
    · rw [between_comm J, between_comm (select _ _ _)]
      exact half i ht hd.symm ((union_comm _ _).trans hu) hc
  rw [h.fraction] at hh
  have he := e.ratio h.sizes.ready hg hd hu
  rw [cut_eq_between hd hu] at he
  rw [cut_in_subgraph (Q := select J x (some i)) (fun _ _ h => h.1) hd hu, le_div_iff₀ (h.time_pos i)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 2)) (h.time_pos i).le) ?_
  convert hh using 1
  ring

lemma Valid.local_sparse (h : Valid d p t last) {x : Draw V I} (f : Family G d P)
    (ht : ∀ k, Good G P d p t last W k x) (U : Finset V) (hne : U.Nonempty)
    (hu : (U.card : ℝ) ≤ (d : ℝ) ^ (0.01 : ℝ)) :
    ∃ v ∈ U, degIn (aggregate (P.image (fun J => select J x (some last)))) U v ≤ 2 * cap d := by
  let Q := aggregate (P.image (fun J => select J x (some last)))
  have hs : Q ≤ select G x (some last) := by
    rintro u v ⟨K, hK, he⟩
    obtain ⟨J, hJ, rfl⟩ := mem_image.mp hK
    exact ⟨f.sub _ hJ he.1, he.2⟩
  have hh : 0 < cap d := by
    have := h.sizes.log
    have := h.sizes.cap
    exact_mod_cast (show (0 : ℝ) < cap d by linarith)
  have hc : U.card < 2 ^ radius d := (show U.card < d by
    exact_mod_cast hu.trans_lt h.sizes.last).trans_le (radius_big h.sizes.growth)
  refine degenerate (G := G) (Q := Q) (fun _ _ he => (hs he).1) hh hc hne ?_
  intro v X hx hX
  by_cases hn : X.Nonempty
  · have hb := ht (.inr v) X hx hn ((show (X.card : ℝ) ≤ U.card by
      exact_mod_cast card_le_card hX).trans hu)
    refine le_trans ?_ hb
    refine sum_le_sum fun u _ => card_le_card ?_
    intro z hz
    obtain ⟨hz', hzx⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs ((mem_neighborFinset _ _ _).mp hz')), hzx⟩
  · simp [not_nonempty_iff_eq_empty.mp hn, inc, between]

theorem Valid.pools (h : Valid d p t last) (f : Family G d P) (hg : Bounded G d)
    (W : Finset V) : ∃ Q, Pools P d W t last Q := by
  obtain ⟨x, ht⟩ := h.draw f hg W
  let Q (i : I) (J : SimpleGraph V) := select J x (some i)
  have he (i : I) (J) (hj : J ∈ P) : StageTest J d p t W i x :=
    ht (.inl ⟨J, hj⟩) i (mem_univ i)
  refine ⟨Q, fun _ _ _ _ _ e => e.1, ?_, ?_, ?_, ?_, h.local_sparse f ht⟩
  · intro i j J _ u v hi hj
    exact Option.some.inj (hi.2.symm.trans hj.2)
  · intro i J hj v hv
    have hs := (he i J hj |>.1 v hv).1
    unfold DegreeTest Close at hs
    rw [between_univ, between_univ, h.fraction] at hs
    unfold share Q
    constructor
    · convert hs.2 using 1; ring
    · convert hs.1 using 1; ring
  · intro i J hj X Y hd hu
    exact h.ratio i (f.expander J hj) (fun v =>
      (degree_le_of_le (f.sub _ hj)).trans_lt (hg v)) (he i J hj) hd hu
  · intro i J hj v hv
    have hs := (he i J hj |>.1 v hv).2
    unfold DegreeTest Close at hs
    rw [between_singleton, between_singleton, h.fraction] at hs
    exact hs.1

end LinearArboricity.Pool
