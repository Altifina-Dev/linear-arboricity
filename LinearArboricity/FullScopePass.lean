import LinearArboricity.FullScopeLocated
import LinearArboricity.FullScopeCost
import LinearArboricity.FullLastFinish

/-! Compare the final colors to a specified level. The same parent
map is used for edges, tags, sockets, and both side estimates. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

open Channel Sockets

structure Descent (L : W → SimpleGraph V) (tags : b.BodyID → W → V → Finset I)
    (X : Finset V) (R : W → Bag V) (c : ColorsAt b i s A)
    (F : b.Ink i → Bag V) (leaf : b.Ink i → W) (k : ℕ) : Prop where
  real : ∀ t, c.F t ≤ L (leaf t)
  count : ∀ f : W → ℕ, ∑ t, f (leaf t) = ∑ w, f w * k
  totals : ∀ j v (f : W → ℕ),
    ∑ t, f (leaf t) * (c.T j).tag t v = ∑ w, f w * (tags j w v).card
  sockets : ∀ t, F t ⊆ R (leaf t)
  cost : ∀ a, ∑ v ∈ c.X \ X, b.measure A a v ≤ 4/log b.d^3 * b.amount A a

namespace Supply

variable (p : Supply b i s A D n W I U) {z : I → Bool} {Y : Finset V}
    {order : W × Bool ≃ b.Ink i}

open Transfer
variable {σ : Spec V} {S : Bag V} {R : W → Bag V}

lemma pass {C : W → Bool → SimpleGraph V} {B : Finset ↥p.S}
    {B' : Finset ↥(survives p.S (blocked p.M B))}
    (h : Located σ S R p.L (fun w v => ∑ j, (p.tags j w v).card) 2)
    (hc : ∀ w, Free.Children ((p.L w \ moved B) \ moved B') (Free.target b.d) (C w))
    (hf : ∀ c v, (colorGraph C order c).degree v + ∑ j, (p.task order z j).tag c v ≤ 2) :
    ∃ F : b.Ink i → Bag V, Located σ S F (colorGraph C order)
      (fun c v => ∑ j, (p.task order z j).tag c v) 1 ∧
        ∀ c, F c ⊆ R (order.symm c).1 := by
  let L : W × Bool → SimpleGraph V := fun j => C j.1 j.2
  let M := fun (c : W × Bool) (v : V) => ∑ j, (p.task order z j).tag (order c) v
  have hh (c v) : (L c).degree v + M c v ≤ 2*1 := by
    have := hf (order c) v
    change (C (order.symm (order c)).1 (order.symm (order c)).2).degree v + M c v ≤ 2 at this
    rw [Equiv.symm_apply_apply] at this
    exact this
  have he (w v) : M (w,false) v + M (w,true) v ≤ ∑ j, (p.tags j w v).card := by
    unfold M
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [p.count,p.count]
    exact (Balance.piece_count (p.tags j w v) z).le
  obtain ⟨Q,hQ,hsub⟩ := Located.split (k := 1) h hh
    (fun w => degree_children (hc w) (sdiff_le.trans sdiff_le)) he
  refine ⟨Q ∘ order.symm,⟨hQ.toDistribution.reindex order.symm,fun j => hQ.separate _,?_⟩,
    fun j => hsub (order.symm j)⟩
  intro j v
  simpa only [M,Equiv.apply_symm_apply] using hQ.fits (order.symm j) v

end Supply

end LinearArboricity.Payment.Endgame
