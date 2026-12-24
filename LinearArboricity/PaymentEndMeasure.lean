import LinearArboricity.PaymentEndAccount

/-! Running the stage measures and the cost-two densities in the
same transfers. Freshness makes the accounting additive over rounds. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

namespace Supply

variable (p : Supply b i s A D n W I U) {z : I → Bool} {Y : Finset V}

open Transfer

lemma positive (b : Setup V) (i : b.Time) : (0:ℝ) < b.ks.get i :=
  (pow_pos b.large.pos 10).trans_le (Payment.minimum b.large (Waiting.cost_lower b.schedule i))

include p in
lemma size : Fintype.card W * 2 = b.ks.get i := by
  exact_mod_cast p.book.cost

noncomputable def order (p : Supply b i s A D n W I U) : W × Bool ≃ b.Ink i :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,p.size])

include p in
lemma inhabited : Nonempty W := by
  have ha : 0 < b.ks.get i := by exact_mod_cast positive b i
  exact Fintype.card_pos_iff.mp (by have := p.size; omega)

lemma scale (b : Setup V) : (power:ℝ) ≤ L2 b.d^2000 := by
  refine le_trans ?_ (pow_le_pow_right₀ b.large.regular.one (by decide : 6 ≤ 2000))
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) b.large.regular.scale 6)
  norm_num [power,r0]

noncomputable def measure :=
  Sum.elim (b.measure A) (fun u : b.BodyID × W => density (multiplicity p.tags) 2 u.1 u.2)

noncomputable def mass (b : Setup V) {i : b.Time} (A : Finset (Finset V)) (D : b.Tasks i) (W : Type u) :=
  Sum.elim (b.amount A) (fun u : b.BodyID × W => 2 * weight b.d (D u.1).J)

lemma measures : Protect.Measures p.measure (mass b A D W) power b.d := by
  have hh : (p.r:ℝ) ≤ L2 b.d^2 := (by exact_mod_cast Nat.le_succ p.r :
    (p.r:ℝ) ≤ ↑(p.r+1:ℕ)).trans p.steps
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  have h := (b.measures p.course.watch).combine (p.book.protect p.subjects hh p.course.source) hd
  refine ⟨h.range,h.bound,h.large,fun v => (h.overlap v).trans ?_⟩
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma payments {E F : Finset V} (he : Disjoint p.X E) (hf : Disjoint (p.X ∪ E) F)
    (loss : ∀ a, ∑ v ∈ E ∪ F, p.measure a v ≤ 4/log b.d^3 * mass b A D W a) :
    (∀ a, ∑ v ∈ (p.X ∪ E ∪ F) \ s.X, b.measure A a v ≤
      ((p.m+2:ℕ):ℝ) * (2/log b.d^3) * b.amount A a) ∧
    ∀ j w, ∑ v ∈ (p.X ∪ E ∪ F) \ p.X, density (multiplicity p.tags) 2 j w v ≤
      4/log b.d^3 * (2*weight b.d (D j).J) := by
  have hu : Disjoint p.X (E ∪ F) := disjoint_union_right.mpr
    ⟨he,hf.mono_left subset_union_left⟩
  have heq (Z : Finset V) (hz : Z ⊆ p.X) :
      (p.X ∪ E ∪ F) \ Z = (p.X \ Z) ∪ (E ∪ F) := by
    ext v
    have hh : v ∈ Z → v ∉ E ∪ F := fun h => disjoint_left.mp (hu.mono_left hz) h
    simp only [mem_sdiff,mem_union] at hh ⊢
    tauto
  constructor
  · intro a
    rw [heq s.X p.exposed.grows,sum_union (hu.mono_left sdiff_subset)]
    have hl : ∑ v ∈ E ∪ F, b.measure A a v ≤ 4/log b.d^3 * b.amount A a :=
      loss (.inl a)
    exact (add_le_add (p.exposed.cost a) hl).trans_eq (by push_cast; ring)
  · intro j w
    rw [heq p.X Subset.rfl,sdiff_self,bot_eq_empty,empty_union]
    exact loss (.inr (j,w))

end Supply
end LinearArboricity.Payment.Endgame
