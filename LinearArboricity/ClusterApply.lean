import LinearArboricity.ClusterPlan
import LinearArboricity.ClusterCompress
import LinearArboricity.ClusterDensity

/-! Step 2 of v44 §2.4. Use one common receiver after compressing all pieces. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {d q : ℕ} {θ ρ : ℝ} {t : ℕ → ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V}

noncomputable def pieces (S : Finset (Pair V)) (D : Pair V → Finset V) :=
  S.biUnion fun P => {D P, P.1 \ D P}

lemma Plan.pieces_ok (p : Plan G S d θ t D s M R) (hs : Selection G d θ (θ / 2) ρ S) :
    (∀ I ∈ pieces S D, I ⊆ (free S)ᶜ) ∧
    ((pieces S D : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  have sub : ∀ P ∈ S, ∀ I ∈ ({D P, P.1 \ D P} : Finset (Finset V)), I ⊆ P.1 := by
    intro P hp I hi
    rcases mem_insert.mp hi with rfl | hi'
    · exact p.subset hs hp
    · obtain rfl := mem_singleton.mp hi'
      exact sdiff_subset
  constructor
  · intro I hi x hx
    obtain ⟨P, hp, hi'⟩ := mem_biUnion.mp hi
    exact mem_compl.mpr fun hw => mem_free.mp hw P hp (sub P hp I hi' hx)
  · intro I hi J hj hne
    obtain ⟨P, hp, hi'⟩ := mem_biUnion.mp hi
    obtain ⟨Q, hq, hj'⟩ := mem_biUnion.mp hj
    by_cases he : P = Q
    · subst Q
      simp only [mem_insert, mem_singleton] at hi' hj'
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact (hne rfl).elim
      · exact disjoint_sdiff_self_right
      · exact sdiff_disjoint
      · exact (hne rfl).elim
    · exact (hs.disjoint hp hq he).mono (sub P hp I hi') (sub Q hq J hj')

lemma exterior_adj (G : SimpleGraph V) (S : Finset (Pair V)) (x y : V) :
    (exterior G S).Adj x y ↔ G.Adj x y ∧ (x ∈ free S ∨ y ∈ free S) := by
  rw [free_eq_compl]
  simp only [exterior, outsideClusters, mem_singleton, forall_eq, mem_compl]
  tauto

lemma exterior_degree (G : SimpleGraph V) {x : V} (hx : x ∉ free S) :
    (exterior G S).degree x = degIn G (free S) x := by
  have he : (exterior G S).neighborFinset x = G.neighborFinset x ∩ free S := by
    ext y
    simp [exterior_adj, hx]
  exact congrArg card he

lemma Selection.independent (hs : Selection G d θ (θ / 2) ρ S) (ht : θ ≤ 1 / 10)
    (hreg : G.IsRegularOfDegree d) :
    IndependentBound (exterior G S) (free S)ᶜ (d / 5) := by
  constructor
  · intro x hx y hy
    simp [exterior_adj, mem_compl.mp hx, mem_compl.mp hy]
  · intro x hx
    have hn := mem_compl.mp hx
    rw [exterior_degree G hn]
    rw [mem_free] at hn
    push_neg at hn
    obtain ⟨P, hp, hv⟩ := hn
    have hb := hs.degree_out ht hreg hp hv
    omega

lemma Selection.color_compressed (hs : Selection G d θ (θ / 2) ρ S)
    (hr : ρ ≤ 1 / 10) (hreg : G.IsRegularOfDegree d)
    (hcolor : ExteriorColoring V d q θ ρ) {A : Finset (Finset V)} (ha : ExteriorFamily A d)
    (hh : IndependentBound H (free S)ᶜ (d / 5))
    (hag : AgreesOutside (free S)ᶜ H (exterior G S)) :
    ∃ (F : Fin q → SimpleGraph V) (r : Fin q), Partitions H F ∧ Receiver (F r) A θ := by
  refine hcolor H A ?_ (hs.compressed_sparse hr ?_ ?_) ha
  · intro v
    by_cases hv : v ∈ (free S)ᶜ
    · exact (hh.bound v hv).trans (Nat.div_le_self _ _)
    · rw [hag.degree v hv, ← hreg v]
      exact SimpleGraph.degree_le_of_le (fun _ _ h => h.1)
  · intro x hx y hy hxy
    exact ((hag.adj x (notMem_compl.mpr hx) y (notMem_compl.mpr hy)).mp hxy).1
  · exact fun y hy => hh.bound y (mem_compl.mpr hy)

/-- The pointwise application, with the two numerical requirements on the
star threshold displayed explicitly. -/
theorem Plan.apply_coloring (p : Plan G S d θ t D s M R) (hs : Selection G d θ (θ / 2) ρ S)
    (ht : θ ≤ 1 / 10) (hθ : 0 < θ) (hr : ρ ≤ 1 / 10) (hd : 5 ≤ d)
    (htp : ∀ n : ℕ, 0 < n → 0 < t n)
    (hts : ∀ n : ℕ, (d : ℝ) ^ (0.04 : ℝ) * t n ≤ θ * d * n / 100)
    (hreg : G.IsRegularOfDegree d) (hrev : Reversal V) (hcolor : ExteriorColoring V d q θ ρ) :
    ∃ (F : Fin q → SimpleGraph V) (r : Fin q), Partitions (exterior G S) F ∧
      (∀ I ∈ pieces S D, ∀ i, Limited (exterior G S) (F i) I (d / 5)) ∧
      ∀ P ∈ R, θ ^ 2 / 3000 * d * s P ≤
        ∑ w ∈ (free S).filter (fun x => (F r).degree x ≤ 1), (loadAt (D P) (M P) w : ℝ) := by
  obtain ⟨hb, hdis⟩ := p.pieces_ok hs
  obtain ⟨ha, ha'⟩ := p.valid_family hs ht hreg (by omega)
  obtain ⟨F, r, hp, hrec, hlim⟩ := compress_family (R := family R (free S) D M d ((d : ℝ) ^ (0.04 : ℝ))) hrev (by omega : 0 < d / 5)
    (hs.independent ht hreg) hb hdis
    (fun U hu => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (ha' U hu hx'))
    (fun _ hh hag => hs.color_compressed hr hreg hcolor ha hh hag)
  refine ⟨F, r, hp, hlim, ?_⟩
  intro P hp'
  obtain ⟨hP, hn⟩ := p.active P hp'
  have hpos := lt_of_lt_of_le hn (p.blocks P hP hn).scale
  have hd' : 0 < d := by omega
  have hc := candidates_of_family (z := (d : ℝ) ^ (0.04 : ℝ)) hreg p.selected hθ (by positivity)
    (fun x => (F r).degree x ≤ 1) (by
      intro U hu
      convert hrec U hu using 4) hp' (htp _ hpos) (hts _)
  convert hc using 3

end LinearArboricity.Cluster
