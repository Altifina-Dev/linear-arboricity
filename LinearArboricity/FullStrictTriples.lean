import LinearArboricity.FullStrictDegrees
import LinearArboricity.FullStrictPath
import LinearArboricity.CutTransferFrame

/-! Claim 11.7 with both exclusions in the manuscript. The label
test at a paid stage uses the counts after cancellations. Its path
condition refers to every real path component of every color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks
open Payment.Ends Nibble Ranks LinearArboricity.Scale

attribute [local instance 2500] pointDec rankDec

universe u

variable {V I : Type u} [Fintype V] {k d n : ℕ} {F : Fin k → SimpleGraph V}
    {R : I → Fin k → V → Finset (Tip F)} {T : I → Payment.Task V k}
    {a : Fin n → I} {l r : Fin n → V} {q t : ℝ}

/-- The expectation and concentration assertions for any enumeration
of the labels surviving the two exclusions. -/
theorem Post.strict_tripledegrees (b : Post T (mates F) R d q t) (s : StageSize d k q)
    (hf : ∀ c v, (F c).degree v ≤ 2)
    (hp : ∀ i c v, ∀ x ∈ R i c v, x.1 = c ∧ x.2.1 = v)
    (h : Lists (strictLabels T F R d) a l r) (y : Point (Tip F) n)
    (hy : ∀ x, Sum.inr x = y → ∃ i c u, x ∈ R i c u) :
    let A := candidate (mates F) R a l r
    let w : Link (Tip F) n → ℝ := feeAt T d a l r
    let μ := meanDegree d k
    let D := actualDegree A w y
    |givenFree (tau d) y D - μ| ≤ μ / height d ^ 9 ∧
    1 - exp (-(L3 d ^ 100)) ≤ givenFree (tau d) y
      (fun x => if |D x - μ| ≤ μ / height d ^ 8 then 1 else 0) := by
  haveI : NeZero k := ⟨ne_of_gt (Nat.cast_pos.mp s.positive)⟩
  exact b.filtered_tripledegrees s (b.strict_filter hf hp) h y hy

end LinearArboricity.Cycles.StageRanks

namespace LinearArboricity.Payment.Moves.Assigned
open Body Scale Cycles Cycles.StageRanks Cycles.Nibble Cycles.Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}
    {z : Moves c W} {R : Places c}

variable (h : z.Assigned R)
include h

theorem label_iff (j : b.BodyID) (u v : V) :
    (strictLabels c.T c.F R b.d j).Adj u v ↔ (c.T j).R.Adj u v ∧
      |tokenJoint z.p z.x j u v -
        b.ks.get i * share b.d j.val u * share b.d j.val v| ≤
          2 * b.ks.get i / √(L4 b.d) ∧
      ((univ.filter fun k => Ends.pathWithEnds (c.F k) u v).card : ℝ) ≤
        b.ks.get i / √(L4 b.d) := by
  have he : Ends.pathColors c.F u v =
      univ.filter fun k => Ends.pathWithEnds (c.F k) u v := by
    ext k
    simp only [mem_filter,mem_univ,true_and]
    exact Ends.pathColors_iff c.split.degree
  change (_ ∧ agrees c.T R b.d j u v ∧ _) ↔ _
  simp only [agrees,propShare,c.frame.body,joint,h.card,tokenJoint,he]

/-- At every actual stage enumerate exactly these labels. Each
label is tested unconditionally, each token given it is not a port. -/
theorem tripledegrees :
    ∃ (n : ℕ) (a : Fin n → b.BodyID) (l r : Fin n → V),
      Lists (strictLabels c.T c.F R b.d) a l r ∧
      ∀ y : Point (Ends.Tip c.F) n, (∀ x, Sum.inr x = y → ∃ j k u, x ∈ R j k u) →
        let G := candidate (Ends.mates c.F) R a l r
        let w : Link (Ends.Tip c.F) n → ℝ := feeAt c.T b.d a l r
        let μ := meanDegree b.d (b.ks.get i)
        let D := actualDegree G w y
        |givenFree (tau b.d) y D - μ| ≤ μ / height b.d ^ 9 ∧
        1 - exp (-(L3 b.d ^ 100)) ≤ givenFree (tau b.d) y
          (fun x => if |D x - μ| ≤ μ / height b.d ^ 8 then 1 else 0) := by
  obtain ⟨n,a,l,r,hl⟩ := labels (strictLabels c.T c.F R b.d)
  have hp := c.frame.post_payment z.paid.toChosen h.sites h.card
  exact ⟨n,a,l,r,hl,hp.strict_tripledegrees c.frame.rank_size c.split.degree h.place hl⟩

end LinearArboricity.Payment.Moves.Assigned
