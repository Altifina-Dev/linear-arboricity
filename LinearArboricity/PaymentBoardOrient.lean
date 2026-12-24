import LinearArboricity.PaymentBoardBranch

/-! A new orientation of a whole coarse batch, with virtual
edges still present. The kernel is a separate bin at each vertex.
Both kernel copies retain the old lower bound by integrality. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace First

lemma orient_bins {G H : SimpleGraph V} (hs : H ≤ G)
    (hd : ∀ x, G.degree x ≤ 2*k) {C : Type} [Fintype C]
    (c : V → V → C) (a : C) (hc : ∀ x y, c x y = a ↔ H.Adj x y) :
    ∃ o, DirectedSet (edgeList G) o ∧ Quota (edgeList G) o k ∧
      ∀ v j, H.degree v ≤ 2*(Balance.piece (H.neighborFinset v) (o v) j).card + 1 := by
  obtain ⟨f,hf⟩ := Signs.orient_filled (g := endsOf G) (k := k)
    (fun x => by rw [degree_graph]; exact hd x) (kind G c)
  let o := Splitting.side (fun e => f (.inl e))
  refine ⟨o,directed_edges _ f,initial_quota hf,fun v j => ?_⟩
  have hh := (hf.split v a j).2
  rw [position_count,degree_kind] at hh
  have he : (G.neighborFinset v).filter (fun y => c v y = a) = H.neighborFinset v := by
    ext y
    simp only [mem_filter,hc,mem_neighborFinset]
    exact and_iff_right_of_imp fun h => hs h
  have hu : (G.neighborFinset v).filter (fun y => c v y = a ∧ o v y = j) =
      Balance.piece (H.neighborFinset v) (o v) j := by
    rw [← he,Balance.piece,filter_filter]
  rw [← card_neighborFinset_eq_degree,← hu]
  rw [he] at hh
  exact hh

def wholeGraph (b : Setup V) (i : b.Time) := portion (full b) (b.E i)

def innerGraph (b : Setup V) (i : b.Time) := portion b.H (kernel b i)

lemma whole_edges (b : Setup V) (i : b.Time) :
    edgeList (wholeGraph b i) = b.E i := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_list]
    exact ⟨fun h => h.2,fun h => ⟨mem_list.mp ((branch b i).1 h),h⟩⟩

lemma fresh (b : Setup V) (i : b.Time) :
    ∃ o, DirectedSet (b.E i) o ∧ Quota (b.E i) o (b.ks.get i) ∧
      ∀ v j, (innerGraph b i).degree v ≤
        2*(Balance.piece ((innerGraph b i).neighborFinset v) (o v) j).card + 1 := by
  obtain ⟨_,N,W,h⟩ := branch b i
  have hs : innerGraph b i ≤ wholeGraph b i :=
    fun _ _ he => ⟨sub_full b he.1,(mem_inter.mp he.2).1⟩
  have hd : ∀ v, (wholeGraph b i).degree v ≤ 2*b.ks.get i :=
    Coarse.portion_degree h.directed h.quota (full b)
  have he := orient_bins hs hd (fun v w => decide ((innerGraph b i).Adj v w)) true
    (fun _ _ => decide_eq_true_iff)
  rw [whole_edges] at he
  exact he

lemma keep_lower {x : ℝ} {a c l : ℕ} (ha : x ≤ a) (hc : x ≤ c)
    (hl : a+c ≤ 2*l+1) : x ≤ l := by
  rcases le_total a l with h|h
  · exact ha.trans (Nat.cast_le.mpr h)
  by_cases hh : a = l
  · exact hh ▸ ha
  exact hc.trans (Nat.cast_le.mpr (by omega))

variable {o : V → V → Bool}

def Even (b : Setup V) (i : b.Time) (o : V → V → Bool) :=
  ∀ v j, (innerGraph b i).degree v ≤
    2*(Balance.piece ((innerGraph b i).neighborFinset v) (o v) j).card + 1

lemma kernel_low (h : Even b i o) (x : Copy b.S) :
    (b.ks.get i:ℝ)/(4*L2 b.d) - 8 ≤ kernelDegree b.S o b.H (kernel b i) x := by
  obtain ⟨_,N,W,hb⟩ := branch b i
  rcases x with ⟨x,j⟩
  have h0 := hb.degree (x,false)
  have h1 := hb.degree (x,true)
  rw [Coarse.lift_piece hb.kernel] at h0 h1 ⊢
  refine keep_lower h0 h1 ?_
  rw [Balance.piece_count]
  exact h x.val j

end First
end LinearArboricity.Channel
