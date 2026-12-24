import LinearArboricity.PaymentShelter

/-! Each cycle in a retained color remains eligible at the end of
the second pass. These estimates also apply to the colors produced
in that second pass. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}

open Sequence

def Quality (p : ℕ) (Z : Finset V) (G : SimpleGraph V) :=
  (∀ v, G.degree v ≤ 2) ∧
  ∀ v (w : G.Walk v v), w.IsCycle →
    (p:ℝ)*log p^10 ≤ w.edges.toFinset.card ∧
    ((w.edges.toFinset.card:ℝ)/100 ≤ (survives w.edges.toFinset Z).card)

lemma primed_length (hp : Pool.Large p) :
    0 < Free.window p ∧ 2 * Free.window p ≤ Free.target p := by
  have hh := hp.growth.log_degree
  have h₀ : 0 < log p := by linarith
  refine ⟨Nat.ceil_pos.mpr (by positivity),le_trans ?_ (Clean.scale hp).2.2⟩
  apply Nat.mul_le_mul_left
  exact Nat.ceil_mono ((pow_le_pow_left₀ h₀.le hp.log 22).trans
    (pow_le_pow_right₀ hp.regular.one (by decide : 22 ≤ 500)))

lemma quality (hp : Pool.Large p) (hd : ∀ v, H.degree v ≤ 2)
    (hg : Directions.Girth H (Free.target p))
    (hw : Windows H (survives G.edgeFinset X) (Free.window p) 10)
    (hx : ∀ S, Clean.Ring H S → ((S ∩ (Y \ X)).card:ℝ) ≤ 1/200 * S.card) :
    Quality p Y H := by
  refine ⟨hd,fun v w hc => ?_⟩
  have hh := (Clean.cycle_size hp hg hc).2
  have hl := primed_length hp
  have hs := Clean.cycle hw hl.1 hc (hl.2.trans_lt (hg v w hc))
  exact ⟨hh,Clean.retain hd (Clean.walk_sub w) (hx _ ⟨_,_,hc,rfl⟩) (by norm_num) le_rfl hs⟩

namespace Output

omit [Fintype I]

variable (f : Output G H L M X A μ N p k K) {t l m : ℕ}

lemma final (hp : Pool.Large p) (j : Fin k) : Quality p f.Z (f.F j) :=
  quality hp (f.degree j) (f.girth j) (f.windows j) (by intro S _; simp)

lemma retained (hp : Pool.Large p) (hK : K / log p ≤ 1/200)
    (e : Fin t ⊕ Fin l ≃ Fin k) {E : SimpleGraph V}
    (b : Output G E f.B f.U f.Z A (Protect.exterior (older (f.kept e)))
      (Protect.exteriorSize (older (f.kept e))) p m K)
    (j : Fin t) : Quality p b.Z (f.kept e j) := by
  refine quality hp (f.degree _) (f.girth _) (f.windows _) ?_
  intro S hs
  have hh : S ∈ older (f.kept e) :=
    mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have ht := b.measures ⟨S,hh⟩
  unfold Protect.exterior Protect.exteriorSize at ht
  rw [Protect.indicator_sum] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

end Output
end LinearArboricity.Payment.Prime
