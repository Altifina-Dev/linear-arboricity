import LinearArboricity.FullClaimTriples
import LinearArboricity.FullStrictFilter

/-! The weighted degree estimates of Claim 11.7 for any retained
label family with the stated total loss at every vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks LinearArboricity.Scale

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {n : ℕ}
    {I Y : Type u} [Fintype Y] {k d : ℕ} {q t : ℝ} {M : SimpleGraph V}
    {R : I → Fin k → Y → Finset V} {T : I → Payment.Task Y k}
    {a : Fin n → I} {l r : Fin n → Y}

/-- Both the conditional expectation and the tail bound use the
weighted degree of the retained hypergraph. -/
theorem Post.filtered_tripledegrees (b : Post T M R d q t) (s : StageSize d k q)
    {Q : I → SimpleGraph Y} (f : LabelFilter T M R d Q)
    (h : Lists Q a l r) (y : Point V n)
    (hy : ∀ x, Sum.inr x = y → ∃ i c u, x ∈ R i c u) :
    let A := candidate M R a l r
    let w : Link V n → ℝ := feeAt T d a l r
    let μ := meanDegree d k
    let D := actualDegree A w y
    |givenFree (tau d) y D - μ| ≤ μ / height d ^ 9 ∧
    1 - exp (-(L3 d ^ 100)) ≤ givenFree (tau d) y
      (fun x => if |D x - μ| ≤ μ / height d ^ 8 then 1 else 0) := by
  intro A w μ D
  let W := weight (fun _ : V => coin (tau d))
  let m := (∑ e ∈ star A y, w e) * factor (tau d) y
  have hm : |m - μ| ≤ μ / height d ^ 9 := by
    unfold m
    cases y with
    | inl j => exact b.filtered_label_mean s f h j
    | inr x =>
      obtain ⟨i,c,u,hx⟩ := hy x rfl
      exact b.filtered_token_mean s f h hx
  have ht : tau d < 1 := by linarith only [s.half]
  constructor
  · have hh : givenFree (tau d) y D = mean W (score A w y) :=
      givenFree_transform A w y ht id
    rw [hh,score_mean]
    exact hm
  let good (z : ℝ) : ℝ := if |z - μ| ≤ μ / height d ^ 8 then 1 else 0
  change _ ≤ givenFree (tau d) y (fun x => good (actualDegree A w y x))
  rw [givenFree_transform A w y ht good]
  have hw (e : Link V n) : 0 ≤ w e ∧ w e ≤ 1 := b.label_weight (f.sub _ (h.adj e.1))
  have hc : ∀ j v, (A j).degree v ≤ 2 := fun j => b.degree (h.distinct j) _
  have hx : 0 < μ := s.mean_pos
  have hk := s.positive
  have hp := s.pos
  have hs : μ / height d ^ 9 ≤ μ / height d ^ 8 / 2 := by
    field_simp
    linarith only [s.height_big]
  let bad (x : V → Bool) : ℝ := if μ / height d ^ 8 / 2 < |score A w y x - m| then 1 else 0
  have hb : mean W bad ≤ exp (-(L3 d ^ 100)) :=
    (score_tail hw (b.separate h.toLabels) hc s.large.tau.1 s.large.tau.2
      (by positivity) (by positivity : 0 ≤ μ / height d ^ 8 / 2)
      (b.filtered_cap s f h y)).trans s.triple_tail
  have he : mean W (fun x => 1 - bad x) ≤ mean W (fun x => good (score A w y x)) := by
    refine mean_le (fun _ => prod_nonneg fun _ _ => coin_pos s.large.tau.1 s.large.tau.2 _) ?_
    intro x
    unfold bad good
    split
    · split <;> norm_num
    · rename_i hn
      have hh : |score A w y x - μ| ≤ μ / height d ^ 8 :=
        (abs_sub_le _ m _).trans (by linarith only [not_lt.mp hn,hm,hs])
      rw [if_pos hh,sub_zero]
  rw [mean_sub,mean_const (weight_sum (fun _ => coin_sum _))] at he
  exact le_trans (sub_le_sub_left hb _) he

end LinearArboricity.Cycles.StageRanks
