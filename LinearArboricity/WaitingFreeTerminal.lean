import LinearArboricity.WaitingFreeScale

/-! The terminal proposition for the primed case. The hypotheses on
the groups are the girth and clean windows at cost two. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sequence Trace Directions Transfer Protect

universe u

variable {V : Type u} [Fintype V] {G H M : SimpleGraph V}
    {X : Finset V} {S : Finset (Sym2 V)} {l m N t K d : ℕ}
    {I : Type*} [Fintype I] {μ : I → V → ℝ} {R : I → ℝ}
    {J : Type*} [Fintype J] {L : J → SimpleGraph V}

noncomputable def target (d : ℕ) := ⌈(d:ℝ)*(log d)^10⌉₊
noncomputable def window (d : ℕ) := ⌈(log d)^22⌉₊
noncomputable def girth (d : ℕ) := ⌈(log d)^30⌉₊

lemma target_le (hd : Transfer.Large K d) (hk : r0*12+1 ≤ K) : target d+1 ≤ d^K := by
  have he : log d ≤ (d:ℝ) := le_trans (Real.log_le_sub_one_of_pos hd.cover.pos)
    (sub_le_self _ zero_le_one)
  have h : target d ≤ d^11 := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_pow,pow_succ' (d:ℝ) 10]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.pos.le he _) (Nat.cast_nonneg _)
  have ht := hd.cover.degree
  have hu : 12 ≤ K := le_trans (by decide) hk
  have hv : 0 < d^11 := pow_pos (by omega) _
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < d) hu)
  rw [pow_succ]
  have := Nat.mul_le_mul_left (d^11) ht
  omega

lemma window_le (hd : Transfer.Large K d) :
    1000 ≤ window d ∧ window d ≤ d^22 ∧ 17*window d ≤ girth d ∧
      3*⌈(log d)^3⌉₊ < window d ∧ (log d)^3 ≤ (window d : ℝ) := by
  let z := log d
  have hz : 1000 ≤ z := hd.log
  have h1 : 1 ≤ z := by linarith only [hz]
  have h2 : z ≤ z^3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
  have h3 : z^4 ≤ (window d : ℝ) := (pow_le_pow_right₀ h1 (by decide : 4 ≤ 22)).trans
    (Nat.le_ceil _)
  have h4 : 1000 * z^3 ≤ (window d : ℝ) := by
    rw [pow_succ'] at h3
    exact (mul_le_mul_of_nonneg_right hz (pow_nonneg (by linarith only [hz]) _)).trans h3
  have h5 : z^3 ≤ (window d : ℝ) := by linarith only [h4,hz,h2]
  refine ⟨?_,?_,?_,?_,h5⟩
  · exact_mod_cast hz.trans (h2.trans h5)
  · refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hd.pos.le ((Real.log_le_sub_one_of_pos hd.cover.pos).trans
      (sub_le_self _ zero_le_one)) _
  · have hu : (window d:ℝ) < z^22 + 1 := Nat.ceil_lt_add_one (pow_nonneg hd.pos.le _)
    have hv : z^23 ≤ (girth d:ℝ) := (pow_le_pow_right₀ h1 (by decide : 23 ≤ 30)).trans
      (Nat.le_ceil _)
    rw [pow_succ'] at hv
    have hh := mul_le_mul_of_nonneg_right hz (pow_nonneg hd.pos.le 22)
    have h' : (17:ℝ)*window d ≤ girth d := by
      change 1000*z^22 ≤ z*z^22 at hh
      linarith only [hu,hv,hh,one_le_pow₀ h1 (n := 22)]
    exact_mod_cast h'
  · have hu : (⌈z^3⌉₊:ℝ) < z^3 + 1 := Nat.ceil_lt_add_one (pow_nonneg hd.pos.le _)
    have h' : (3:ℝ)*⌈z^3⌉₊ < window d := by linarith only [hu,hz,h2,h4]
    exact_mod_cast h'

lemma lengths (hd : Transfer.Large K d) (hk : r0*12+1 ≤ K) :
    ∃ m : ℕ, 2 * window d ≤ m ∧ 2*m+1 ≤ d^K ∧ (m:ℝ) = scale d ^ 12 := by
  let m := d^(r0*12)
  have ht := hd.cover.degree
  have hp : 0 < d := by omega
  have hm : 0 < m := pow_pos hp _
  refine ⟨m,?_,?_,?_⟩
  · have hh := (window_le hd).2.1
    refine le_trans ?_ (Nat.pow_le_pow_right hp (by decide : 23 ≤ r0*12))
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) hh
  · refine le_trans ?_ (Nat.pow_le_pow_right hp hk)
    rw [pow_succ]
    change 2*m+1 ≤ m*d
    have := Nat.mul_le_mul_left m ht
    omega
  · rw [scale,← pow_mul]
    exact Nat.cast_pow _ _

lemma remaining {B : Finset ↥S} (he : Transfer.Eligible G M S d)
    (hrec : Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B)) :
    Transfer.Eligible G (remain M B) (survives S (blocked M B)) d := by
  refine ⟨he.degree,hrec.matching,fun _ h => he.sub _ (mem_survives.mp h).1,?_,?_⟩
  · intro e h x hx
    obtain ⟨hh,h'⟩ := mem_survives.mp h
    obtain ⟨y,hy⟩ := he.clean _ hh x hx
    exact ⟨y,hy,h' x hx,fun hb => h' x hx (he.closed hy.symm hb)⟩
  · intro e h ha
    apply he.free e (mem_survives.mp h).1
    exact edgeSet_mono (Cycles.keep_le M (· ∉ blocked M B)) ha

lemma Children.sub {C : Bool → SimpleGraph V} (h : Children H N C) (b : Bool) : C b ≤ H := by
  rw [← h.cover]
  cases b
  · exact le_sup_left
  · exact le_sup_right

theorem terminal (hd : Transfer.Large K d) (hk : r0*12+1 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hs : ∀ j, L j ≤ G)
    (hg : ∀ j, Girth (L j) (girth d)) (hdeg : ∀ j v, (L j).degree v ≤ 4)
    (hdis : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hw : ∀ j, Windows (L j) S (window d) 5) :
    ∃ (B : Finset ↥S) (C : J → Bool → SimpleGraph V),
      Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/log d^3 * R j) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      (∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4) ∧
      Transfer.Eligible G (remain M B) (survives S (blocked M B)) d ∧
      (∀ j, Children (L j \ moved B) (target d) (C j)) ∧
      ∀ j b, Windows (C j b) (survives S (blocked M B)) (window d) 10 := by
  obtain ⟨hl,_,h17,ht',hz⟩ := window_le hd
  obtain ⟨m,hm,hm',hm''⟩ := lengths hd hk
  have hg' (j) : Girth (L j) (17*window d) := fun v p hp => h17.trans_lt (hg j v p hp)
  have ht : 0 < ⌈(log d)^3⌉₊ := Nat.ceil_pos.mpr (pow_pos hd.pos _)
  have hu := passage_budget hd (by omega) hm' hz
  have hb := trace_budget hd (target_le hd hk) hm' (Nat.le_ceil _)
  have hclean := fun j => (hw j).weaken.enough (by omega) hm hm''
  obtain ⟨B,C,hb,hb',hs',hh',hv,hball,hC⟩ :=
    split_all hd hrec he hμ hg' hdeg hdis (by omega) ht ht' (by omega) hu hb hm''.le
      (by omega) hclean
  refine ⟨B,C,hb,hb',hs',hh',hv,hball,remaining he hb,hC,?_⟩
  intro j b
  have hsub : C j b ≤ L j := ((hC j).sub b).trans sdiff_le
  exact ((hw j).subset hsub).after (hsub.trans (hs j)) hl hball

end LinearArboricity.Terminal.Free
