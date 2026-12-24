import LinearArboricity.WaitingPort

/-! Charges per bipartite expander summed over all groups of the
stage. Here P records the expander at each hub. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E J : Type*} [Fintype V] {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop} {a : E → Bool}

variable (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c S s hub h).Choice)

noncomputable local instance (priority := 2500) sigmaEq {U : Type*} {D : U → Type*} :
    DecidableEq (Sigma D) := fun _ _ => Classical.propDecidable _

noncomputable def someLinks (B : Finset (Link h)) (v : V) :=
  univ.filter fun p : PositiveAt h v => (⟨v,p⟩ : Link h) ∈ B

noncomputable def hubs (hub : V → Prop) (P : V → J) (j : J) :=
  univ.filter fun v => hub v ∧ P v = j

lemma fibers (B : Finset (Link h)) (P : V → J) (j : J) :
    ∑ v ∈ hubs hub P j, (someLinks h B v).card =
      (B.filter fun i => P i.1 = j).card := by
  let T := (hubs hub P j).sigma (someLinks h B)
  have he : T = B.filter fun i => P i.1 = j := by
    ext i
    rcases i with ⟨v,i⟩
    have hu : hub v := hub_link h ⟨v,i⟩
    simp [T,hubs,someLinks,hu,and_comm]
  rw [← he,card_sigma]

lemma total_weight (P : V → J) (j : J) {w : ℝ}
    (hu : ∀ v ∈ hubs hub P j, (degree g S v : ℝ) ≤ 2*w) :
    ((univ.filter fun i : Link h => P i.1 = j).card : ℝ) ≤ (hubs hub P j).card * w := by
  rw [← fibers h univ P j, Nat.cast_sum]
  have he (v) (hv : v ∈ hubs hub P j) : ((someLinks h univ v).card : ℝ) ≤ w := by
    have hh := hu v hv
    rw [← count_left hub h (mem_filter.mp hv).2.1, Nat.cast_mul,Nat.cast_ofNat] at hh
    simp only [someLinks,mem_univ,filter_true,card_univ,PositiveAt,Fintype.card_coe]
    linarith only [hh]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum he

lemma restricted_weight (P : V → J) (j : J) {L : ℝ} (hl : 2 ≤ L)
    (hh : ∀ v, (X.filter fun e => g e (a e) = v).card ≤ 2) :
    (((univ ∩ restrictedLinks h x L X a).filter fun i => P i.1 = j).card : ℝ) ≤
      (hubs hub P j).card * L := by
  rw [univ_inter,← fibers h _ P j,Nat.cast_sum]
  have he (v) (hv : v ∈ hubs hub P j) :
      ((someLinks h (restrictedLinks h x L X a) v).card : ℝ) ≤ L := by
    have hu : someLinks h (restrictedLinks h x L X a) v = limited h x L X a v := by
      ext i
      simp only [someLinks,restrictedLinks,mem_filter,mem_univ,true_and]
    rw [hu]
    exact limited_bound h x (mem_filter.mp hv).2.1 hl (hh v)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum he

lemma cut_cost (P : V → J) (j : J) (B : Finset (Link h)) (z : Finset E → Bool) :
    ∑ v ∈ hubs hub P j, |∑ e ∈ S, contribution g c v e
      (s e == z (zone (incidence h x).adj (univ \ B) e))| ≤
      2*((B.filter fun i => P i.1 = j).card:ℤ) := by
  rw [← fibers h B P j,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun v hv => side_cost h x (mem_filter.mp hv).2.1 (someLinks h B v) _ ?_
  intro i hi
  have hn : (⟨v,i⟩ : Link h) ∈ univ \ B :=
    mem_sdiff.mpr ⟨mem_univ _,fun ha => hi (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  exact congrArg z (joined.zone_eq (joined_edge (g := (incidence h x).adj) hn false true))

variable [Fintype E] [Fintype J]

theorem cut_links (P : V → J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (k : ℕ) {L : ℝ} (hl : 2 ≤ L)
    (hh : ∀ v, (X.filter fun e => g e (a e) = v).card ≤ 2)
    (hk : ∀ j, (hubs hub P j).card ≤ k)
    (hu : ∀ v, hub v → (degree g S v : ℝ) ≤ 2*w (P v))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ B : Finset (Link h),
      (∀ j, (B.filter fun i => P i.1 = j).card ≤
        ⌈(k:ℝ)*w j / m⌉₊ + ⌈(k:ℝ)*L / n⌉₊) ∧
      ∀ e, (zone (incidence h x).adj (univ \ B) e).card ≤ 6*m+1 ∧
        (piece (incidence h x).adj (univ \ B) e ∩ restrictedLinks h x L X a).card ≤ 6*n ∧
        (zone (incidence h x).adj (univ \ B) e ∩ X).card ≤ 2+12*n := by
  let p := incidence h x
  let A := restrictedLinks h x L X a
  obtain ⟨B,_,hb,ht⟩ :=
    cuts (p.degree_two univ) hm hn (fun i => P i.1) A
  refine ⟨B,?_,?_⟩
  · intro j
    have hu' (v) (hv : v ∈ hubs hub P j) : (degree g S v : ℝ) ≤ 2*w j := by
      obtain ⟨hv,hv'⟩ := (mem_filter.mp hv).2
      exact hv' ▸ hu v hv
    refine (hb j).trans (Nat.add_le_add (Nat.ceil_mono ?_) (Nat.ceil_mono ?_))
    · exact div_le_div_of_nonneg_right ((total_weight h P j hu').trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) (hw j))) (by positivity)
    · exact div_le_div_of_nonneg_right ((restricted_weight h x P j hl hh).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) (by linarith only [hl]))) (by positivity)
  · intro e
    let T := univ \ B
    obtain ⟨hu,hv⟩ := ht (piece p.adj T e) (by unfold piece; exact filter_subset _ _) e (piece_connected _ _ _)
    have hc := p.restricted T A e X a (fun i _ => charge_limit h x i)
    exact ⟨(zone_bound _ _ _).trans (Nat.add_le_add_right hu 1),hv,
      hc.trans (by omega)⟩

end LinearArboricity.Terminal.Links
