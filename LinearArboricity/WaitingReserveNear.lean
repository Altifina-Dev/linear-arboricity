import LinearArboricity.WaitingReserveScale

/-! Families linked by walks of length at most the test window.
Counting in the common graph works for every group and descendant. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {G : SimpleGraph V} {k d K : ℕ} {task : J → Task V k} {limit q t : ℝ}

abbrev Qualified (G : SimpleGraph V) (task : J → Task V k) (d : ℕ) (limit : ℝ) :=
  {B : Finset J // qualify G task d limit B}

abbrev Query (W : Type u) (G : SimpleGraph V) (task : J → Task V k) (d : ℕ) (limit : ℝ) :=
  W × Qualified G task d limit

def selected (a : Query W G task d limit) := a.2.val

lemma near_bound (h : Subjects task d q t) (hd : Transfer.Large K d)
    (hg : ∀ v, G.degree v ≤ d) (j : J) :
    (near G task d j).card ≤ (n0 d^2)^2 := by
  have hh (v : V) :
      ((ball G v (window d)).biUnion fun w => univ.filter fun l => w ∈ verts (task l).J).card ≤
        n0 d^2 := by
    refine (card_biUnion_le_card_mul _ _ (n0 d) (fun w _ => h.overlap w)).trans ?_
    rw [sq]
    exact Nat.mul_le_mul_right _ ((ball_le hg _ _).trans (window_ball h.large hd))
  refine (card_biUnion_le_card_mul _ _ (n0 d^2) (fun v _ => hh v)).trans ?_
  rw [sq (n0 d^2)]
  have he := h.large.bounds.large
  have hp : 1 ≤ n0 d := by exact_mod_cast (show (1:ℝ) ≤ n0 d by linarith)
  exact Nat.mul_le_mul_right _ ((h.sites j).size.trans (le_self_pow₀ hp (by decide)))

noncomputable def frequency (d : ℕ) :=
  let n := ⌊L2 d^25⌋₊
  (n0 d^2) ^ (1+(3*n+1)*n)

lemma query_count (h : Subjects task d q t) (hd : Transfer.Large K d)
    (hg : ∀ v, G.degree v ≤ d) (hw : Fintype.card W ≤ d) (hl : limit ≤ 2*d) (j : J) :
    (univ.filter fun a : Query W G task d limit => j ∈ selected a).card ≤ frequency d := by
  let T := univ.filter fun a : Query W G task d limit => j ∈ selected a
  let A := T.image selected
  let n := ⌊L2 d^25⌋₊
  have hh : A.card ≤ (((n0 d^2)^2+1)^n+1)^n := by
    refine linked_count (near_bound h hd hg) j A ?_
    intro Y hY
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hY
    refine ⟨a.2.property.2.2,(mem_filter.mp ha).2,?_⟩
    refine Nat.le_floor ?_
    refine (qualify_size a.2.property h hl).trans ?_
    rw [show (25:ℕ)=24+1 by rfl,pow_succ' _ 24]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.large.regular.scale])
      (pow_nonneg h.large.regular.pos.le _)
  have he : T.image (fun a => (a.1,selected a)) ⊆ univ ×ˢ A := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩
  have hinj : Function.Injective (fun a : Query W G task d limit => (a.1,selected a)) :=
    by
      intro a b he
      have hh : a.1 = b.1 ∧ a.2.val = b.2.val := Prod.mk.inj he
      exact Prod.ext hh.1 (Subtype.ext hh.2)
  have hc := card_le_card he
  rw [card_image_of_injective _ hinj,card_product,card_univ] at hc
  have hp : 2 ≤ n0 d := by exact_mod_cast (show (2:ℝ) ≤ n0 d by linarith only [h.large.bounds.large])
  have hu : n0 d ≤ n0 d ^ 2 := le_self_pow₀ (by omega) (by decide)
  exact hc.trans ((Nat.mul_le_mul (hw.trans (h.large.dom.trans hu)) hh).trans (clouds_power (hp.trans hu)))

end LinearArboricity.Terminal.Project
