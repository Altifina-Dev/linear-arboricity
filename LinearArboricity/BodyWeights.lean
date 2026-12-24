import LinearArboricity.BodyBundle

/-! Degree shares and expander weights in §8.2. -/

open Finset SimpleGraph LinearArboricity.Scale
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G H J : SimpleGraph V} {d : ℕ}
    {A : Finset (SimpleGraph V)} {X Y : Finset V} {v : V}

noncomputable def share (d : ℕ) (J : SimpleGraph V) (v : V) : ℝ :=
  J.degree v / ((d : ℝ) - 1)

noncomputable def weight (d : ℕ) (J : SimpleGraph V) := ∑ v, share d J v

noncomputable def mass (d : ℕ) (A : Finset (SimpleGraph V)) (v : V) :=
  ∑ J ∈ A, share d J v

noncomputable def total (d : ℕ) (A : Finset (SimpleGraph V)) :=
  ∑ J ∈ A, weight d J

def Bounded (G : SimpleGraph V) (d : ℕ) : Prop := ∀ v, G.degree v < d

lemma Ready.denom (h : Ready d) : 0 < (d : ℝ) - 1 := sub_pos.mpr h.degree

lemma share_nonneg (h : Ready d) (J : SimpleGraph V) (v : V) : 0 ≤ share d J v :=
  div_nonneg (Nat.cast_nonneg _) h.denom.le

lemma sum_div {α : Type*} (S : Finset α) (f : α → ℝ) (r : ℝ) :
    (∑ x ∈ S, f x) / r = ∑ x ∈ S, f x / r := by
  simp only [div_eq_mul_inv, sum_mul]

lemma weight_edges (d : ℕ) (J : SimpleGraph V) :
    weight d J = 2 * J.edgeFinset.card / ((d : ℝ) - 1) := by
  unfold weight share
  rw [← sum_div, ← Nat.cast_sum, J.sum_degrees_eq_twice_card_edges]
  simp

lemma weight_verts (d : ℕ) (J : SimpleGraph V) :
    weight d J = ∑ v ∈ verts J, share d J v := by
  symm
  exact sum_subset (subset_univ _) (fun _ _ h => by simp [share, degree_out h])

lemma mass_total (d : ℕ) (A : Finset (SimpleGraph V)) :
    ∑ v, mass d A v = total d A := sum_comm

lemma Family.mass_eq (f : Family G d A) (v : V) :
    mass d A v = share d (aggregate A) v := by
  unfold mass share
  rw [← sum_div, f.degree, Nat.cast_sum]

lemma Family.mass_bound (f : Family G d A) (h : Ready d) (hg : Bounded G d) (v : V) :
    0 ≤ mass d A v ∧ mass d A v ≤ 1 := by
  rw [f.mass_eq]
  refine ⟨share_nonneg h _ _, (div_le_iff₀ h.denom).mpr ?_⟩
  rw [one_mul, le_sub_iff_add_le]
  exact_mod_cast (show (aggregate A).degree v + 1 ≤ d from
    Nat.succ_le_of_lt (lt_of_le_of_lt (degree_le_of_le f.le) (hg v)))

lemma Expander.share_le (e : Expander J d) (h : Ready d) (hv : v ∈ verts J) :
    1 / L2 d ^ 12 ≤ share d J v := by
  have hp := h.pos
  have hd := h.denom
  have h1 := e.degree v hv
  unfold floorDeg at h1
  unfold share
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith only [(div_le_iff₀ (by positivity)).mp h1]

lemma Expander.order (e : Expander J d) :
    floorDeg d ≤ ((verts J).card : ℝ) := by
  obtain ⟨x, hx⟩ := e.ne
  refine le_trans (e.degree x hx) (Nat.cast_le.mpr ?_)
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  exact mem_verts.mpr ⟨x, ((mem_neighborFinset _ _ _).mp hy).symm⟩

lemma Expander.weight_le (e : Expander J d) (h : Ready d) :
    (verts J).card / (L2 d ^ 12) ≤ weight d J := by
  rw [weight_verts]
  have ht := sum_le_sum (s := verts J) fun v hv => e.share_le h hv
  simpa [nsmul_eq_mul, ← mul_div_assoc] using ht

lemma Expander.lower (e : Expander J d) (h : Ready d) :
    d / (L2 d ^ 24) ≤ weight d J := by
  have he := div_le_div_of_nonneg_right e.order (pow_nonneg h.pos.le 12)
  unfold floorDeg at he
  rw [div_div, ← pow_add] at he
  exact he.trans (e.weight_le h)

lemma Family.overlap (f : Family G d A) (h : Ready d) (hg : Bounded G d) (v : V) :
    ((A.filter fun J => v ∈ verts J).card : ℝ) ≤ L2 d ^ 12 := by
  let S := A.filter fun J => v ∈ verts J
  have ht : ∑ _J ∈ S, 1 / L2 d ^ 12 ≤ mass d S v :=
    sum_le_sum fun J hJ => (f.expander J (mem_filter.mp hJ).1).share_le h (mem_filter.mp hJ).2
  have hu := ht.trans ((f.restrict (filter_subset _ _)).mass_bound h hg v).2
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (pow_pos h.pos _),
    one_mul] at hu
  exact hu

end LinearArboricity.Body
