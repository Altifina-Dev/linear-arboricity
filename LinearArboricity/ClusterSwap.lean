import LinearArboricity.StarIteration
import LinearArboricity.ClusterCandidates

/-!
# Exchanging colors at a common center in §2.4, Step 3

Remove the second edge first. Its color becomes available at the center,
so we can recolor the first edge, then insert the second edge in the first
color. At each cluster this has the effect of just one recoloring.
-/

open scoped Classical
open Finset SimpleGraph

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} {q : ℕ} {G : SimpleGraph V} {F B : Fin q → SimpleGraph V}
  {i j r : Fin q} {x y w : V} {U X : Finset V}

def exchangeColors (F : Fin q → SimpleGraph V) (i j : Fin q) (x y w : V) :=
  insertColor (recolor (fun k ↦ eraseEdge (F k) y w) j x w) i y w

theorem exchange_first (hy : y ∉ U) (hw : w ∉ U) :
    FixedAt (exchangeColors F i j x y w) (recolor F j x w) U := by
  intro z hz k b
  have hzy : z ≠ y := fun e ↦ hy (e ▸ hz)
  have hzw : z ≠ w := fun e ↦ hw (e ▸ hz)
  simp [exchangeColors, recolor, insertColor_adj, eraseEdge_adj, hzy, hzw]

theorem exchange_second (hx : x ∉ U) (hw : w ∉ U) :
    FixedAt (exchangeColors F i j x y w) (recolor F i y w) U := by
  intro z hz k b
  have hzx : z ≠ x := fun e ↦ hx (e ▸ hz)
  have hzw : z ≠ w := fun e ↦ hw (e ▸ hz)
  simp [exchangeColors, recolor, insertColor_adj, eraseEdge_adj, hzx, hzw]

theorem exchange_outside (hx : x ∉ U) (hy : y ∉ U) (hw : w ∉ U) :
    FixedAt (exchangeColors F i j x y w) F U := by
  apply (exchange_first (F := F) (i := i) (j := j) (x := x) hy hw).trans
  exact fun z hz k b ↦ recolor_off (fun e : z = x ↦ hx (e ▸ hz))
    (fun e : z = w ↦ hw (e ▸ hz)) k b

variable [Fintype V]

theorem degree_decreased (h : IsLinearForest G) (hx : G.Adj x w) :
    (eraseEdge G x w).degree w ≤ 1 := by
  have he := degree_addEdge_right hx.ne (eraseEdge_missing G x w)
  rw [add_eraseEdge hx] at he
  have := h.2 w
  omega

theorem exchange_partition (hp : Partitions G F) (hi : (F i).Adj x w) (hj : (F j).Adj y w)
    (hne : i ≠ j) (hxy : x ≠ y) (hx : (F j).degree x = 0) (hy : (F i).degree y = 0) :
    Partitions G (exchangeColors F i j x y w) := by
  let L := fun k ↦ eraseEdge (F k) y w
  have hL : Partitions (eraseEdge G y w) L := hp.delete y w
  have he : (eraseEdge G y w).Adj x w := by
    rw [eraseEdge_adj]
    exact ⟨hp.2.1 i hi, by simp [hxy, hi.ne]⟩
  have hx' : (L j).degree x = 0 :=
    Nat.eq_zero_of_le_zero ((degree_le_of_le (eraseEdge_le _ _ _)).trans hx.le)
  have hB := hL.recolor he hx' (degree_decreased (hp.1 j) hj)
  have hir : L i = F i := eraseEdge_of_not_adj (fun h ↦
    hne (((hp.2.2 y w).mp (hp.2.1 j hj)).unique h hj))
  have hy' : (recolor L j x w i).degree y = 0 := by
    rw [degree_recolor_off hxy.symm hj.ne, hir, hy]
  have hw' : (recolor L j x w i).degree w ≤ 1 := by
    rw [recolor_old hne, hir]
    exact degree_decreased (hp.1 i) hi
  have hnew := hB.insertColor i hj.ne (eraseEdge_missing _ _ _) hy' hw'
  rw [add_eraseEdge (hp.2.1 j hj)] at hnew
  exact hnew

theorem exchange_receiver (hp : Partitions G F) (hi : (F i).Adj x w) (hj : (F j).Adj y w)
    (hir : i ≠ r) (hjr : j ≠ r) :
    exchangeColors F i j x y w r = F r := by
  have hi' : ¬ (F r).Adj x w :=
    fun h ↦ hir (((hp.2.2 x w).mp (hp.2.1 i hi)).unique hi h)
  have hj' : ¬ (F r).Adj y w :=
    fun h ↦ hjr (((hp.2.2 y w).mp (hp.2.1 j hj)).unique hj h)
  simp [exchangeColors, recolor, insertColor, Ne.symm hir, Ne.symm hjr,
    eraseEdge_of_not_adj hj', eraseEdge_of_not_adj hi']

theorem FixedAt.odd_eq (h : FixedAt B F U) : oddCount B U = oddCount F U := by
  simp only [oddCount, h.cut_eq]

theorem FixedAt.incidence_le_of_recolor (h : FixedAt B (recolor F i x w) U)
    (hw : w ∉ U) (hX : X ⊆ U) (k : Fin q) :
    ∑ z ∈ X, (B k).degree z ≤ (∑ z ∈ X, (F k).degree z) + 1 := by
  have heq : ∑ z ∈ X, (B k).degree z = ∑ z ∈ X, (recolor F i x w k).degree z :=
    sum_congr rfl fun _ hz ↦ h.degree_eq (hX hz) k
  rw [heq]
  by_cases hx : x ∈ X
  · exact incidence_recolor_le hx (fun hw' ↦ hw (hX hw')) k
  · apply le_trans _ (Nat.le_add_right _ _)
    exact sum_le_sum fun z hz ↦
      (degree_recolor_off (F := F) (i := i) (fun e : z = x ↦ hx (e ▸ hz))
        (fun e : z = w ↦ hw (e ▸ hX hz)) k).le

variable {d : ℕ} {θ γ ρ : ℝ} {S R : Finset (Pair V)}
  {D : Pair V → Finset V} {s : Pair V → ℕ} {M : Pair V → V → Finset V}
  {e f : Candidate V q}

/-- An unblocked pair gives a legal exchange. Both affected clusters gain
two odd colors, all other clusters and the receiver retain their colors,
and each subset of any cluster gains at most one incidence per color. -/
theorem swap (p : Plan G S d θ (threshold d γ) D s M R)
    (hs : Selection G d θ (θ / 2) ρ S) (hp : Partitions (exterior G S) F)
    (he : Remaining G S d D M R F r e) (hf : Remaining G S d D M R F r f)
    (hw : e.center = f.center) (hef : ¬ Blocks F e f) (hfe : ¬ Blocks F f e) :
    ∃ B, Partitions (exterior G S) B ∧ B r = F r ∧
      oddCount B e.part.1 = oddCount F e.part.1 + 2 ∧
      oddCount B f.part.1 = oddCount F f.part.1 + 2 ∧
      (∀ P ∈ S, P ≠ e.part → P ≠ f.part → FixedAt B F P.1) ∧
      (∀ P ∈ S, ∀ X ⊆ P.1, ∀ i, ∑ x ∈ X, (B i).degree x ≤ (∑ x ∈ X, (F i).degree x) + 1) := by
  simp only [Blocks, not_or, ne_eq, not_not] at hef hfe
  have heS := (p.active e.part he.active).1
  have hfS := (p.active f.part hf.active).1
  have hex := p.subset hs heS he.leaf
  have hfy := p.subset hs hfS hf.leaf
  have hfree : e.center ∈ free S :=
    (mem_inter.mp ((p.selected e.part he.active).edges _ he.leaf he.edge)).2
  have hwe := mem_free.mp hfree _ heS
  have hwf := mem_free.mp hfree _ hfS
  have hed := hs.disjoint heS hfS hef.1
  have hye := disjoint_right.mp hed hfy
  have hxf := disjoint_left.mp hed hex
  have hxy : e.leaf ≠ f.leaf := fun h ↦ hye (h ▸ hex)
  have hj : (F f.color).Adj f.leaf e.center := by rw [hw]; exact hf.adj
  let B := exchangeColors F e.color f.color e.leaf f.leaf e.center
  have hbe : FixedAt B (recolor F f.color e.leaf e.center) e.part.1 :=
    exchange_first hye hwe
  have hbf : FixedAt B (recolor F e.color f.leaf e.center) f.part.1 :=
    exchange_second hxf hwf
  refine ⟨B, exchange_partition hp he.adj hj hef.2.1 hxy hef.2.2.2 hfe.2.2.2,
    exchange_receiver hp he.adj hj he.useful hf.useful, ?_, ?_, ?_, ?_⟩
  · have hj' : f.color ∉ oddColors F e.part.1 := mt mem_oddColors.mp hef.2.2.1
    rw [hbe.odd_eq, oddCount_recolor hp hex hwe he.adj hef.2.1 (mt mem_oddColors.mp he.even),
      if_neg hj']
  · have hi' : e.color ∉ oddColors F f.part.1 := mt mem_oddColors.mp hfe.2.2.1
    rw [hbf.odd_eq, oddCount_recolor hp hfy hwf hj hfe.2.1 (mt mem_oddColors.mp hf.even),
      if_neg hi']
  · intro P hP hne hnf
    exact exchange_outside (disjoint_right.mp (hs.disjoint hP heS hne) hex)
      (disjoint_right.mp (hs.disjoint hP hfS hnf) hfy) (mem_free.mp hfree _ hP)
  · intro P hP X hX k
    by_cases hnf : P = f.part
    · subst P
      exact hbf.incidence_le_of_recolor hwf hX k
    · have hnot := disjoint_right.mp (hs.disjoint hP hfS hnf) hfy
      have hwP := mem_free.mp hfree _ hP
      have hb : FixedAt B (recolor F f.color e.leaf e.center) P.1 :=
        exchange_first hnot hwP
      exact hb.incidence_le_of_recolor hwP hX k

end LinearArboricity.Cluster
