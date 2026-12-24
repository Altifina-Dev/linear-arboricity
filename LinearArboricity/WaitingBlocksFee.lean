import LinearArboricity.WaitingBlocksEstimate

/-! A blockwise estimate yields a local bound and an aggregate
bound for all groups of the stage. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots

universe u

variable {W U J V A : Type u} [Fintype W] [Fintype U] [Fintype V] [Fintype A]
    {I : Type*} [Fintype I] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {S : Free.Slots G s} {y : V → Bool} {pos : I → Position V A}
    {node : I → Option U} {coeff : I → Bool} {P : U → J} {w : J → ℝ}
    {label : Piece V A → Label (Piece V A)} {sign : Piece V A → Bool}
    {group : U → W} {d K k m : ℕ}

noncomputable def charge (node : I → Option U) (coeff : I → Bool) (z : I → Bool) (u : U) :=
  |∑ i ∈ atHub node u, value (coeff i)*value (z i)|

omit [Fintype U] in
lemma charge_nonneg (node : I → Option U) (coeff : I → Bool) (z : I → Bool) (u : U) :
    0 ≤ charge node coeff z u := abs_nonneg _

noncomputable def inflated (W : Type u) [Fintype W] (m d k : ℕ) (w : J → ℝ) (j : J) :=
  (sumCost W m d (w j) : ℝ) * (d^3:ℕ) / k

lemma inflated_le (W : Type u) [Fintype W] (m : ℕ) (hd : 0 < d) (hk : 0 < k)
    (w : J → ℝ) (j : J) :
    sumCost W m d (w j) ≤ blockCost k d (inflated W m d k w j) := by
  have hh : (k:ℝ) * inflated W m d k w j / ↑(d^3:ℕ) = sumCost W m d (w j) := by
    unfold inflated
    field_simp
  rw [blockCost,Links.fee,hh,Nat.ceil_natCast]
  exact Nat.le_add_right _ _

noncomputable def bin {R : Type*} (P : U → R) (j : R) :=
  univ.filter fun v => P v = j

lemma bin_iff {R : Type*} (P : U → R) (j : R) (u : U) : u ∈ bin P j ↔ P u = j := by
  simp [bin]

lemma bin_eq (P : U → J) (group : U → W) (m : ℕ) (b : J × Blocks W m) :
    bin (divide P group m) b = univ.filter fun u => divide P group m u = b := by
  ext u
  rw [bin_iff,mem_filter,and_iff_right (mem_univ _)]

omit [Fintype V] [Fintype A] in
lemma combine (P : U → J) (group : U → W) (m d : ℕ) (w : J → ℝ) (f : U → ℤ)
    (h : ∀ b, ∑ v ∈ bin (divide P group m) b, f v ≤
      2*(blockCost m d (w b.1):ℤ)) (j : J) :
    ∑ v ∈ univ.filter (fun v => P v = j), f v ≤ 2*(sumCost W m d (w j):ℤ) := by
  rw [← divide_sum P group m j]
  simp_rw [← bin_eq]
  refine le_trans (sum_le_sum (s := univ) (fun b _ => h (j,b))) ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul,card_univ,sumCost,Nat.cast_mul]
  exact le_of_eq (by ring)

lemma combine_ready
    (hr : Ready S y pos node coeff (divide P group m) (fun b => w b.1) m d label sign)
    (hd : 0 < d) (hk : 0 < k) :
    Ready S y pos node coeff P (inflated W m d k w) k d label sign := by
  refine ⟨⟨hr.plan.free,?_,hr.plan.size,hr.plan.localSize,hr.plan.familySize,hr.plan.tests⟩,
    hr.capacity,hr.tests⟩
  intro j x
  refine (combine P group m d w _ (fun b => hr.plan.cost b x) j).trans ?_
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (inflated_le W m hd hk w j)) (by norm_num)

lemma single
    (hr : Ready S y pos node coeff (divide P group m) (fun b => w b.1) m d label sign)
    (x : Label (Piece V A) → Bool) (u : U) :
    charge node coeff (fun i => S.colour y label sign x (pos i)) u ≤
      2*(blockCost m d (w (P u)):ℤ) := by
  refine le_trans ?_ (hr.cost x (divide P group m u))
  exact single_le_sum (f := charge node coeff (fun i => S.colour y label sign x (pos i)))
    (fun _ _ => abs_nonneg _) ((bin_iff _ _ _).mpr rfl)

end LinearArboricity.Terminal.Project
