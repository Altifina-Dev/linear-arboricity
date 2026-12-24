import LinearArboricity.WaitingWitness

/-! Summing the degree excess of the union of the witness paths
bounds the number of short returning directions. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Directions
open Body

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s d : ℕ} {S : Finset V}

variable (f : ∀ i : ↥(records G S s), Witness G S s i.val)

lemma through (z : V) (hz : z ∈ (carrier f).support) :
    ∃ i, z ∈ (f i).walk.support := by
  obtain ⟨w,hw⟩ := hz
  obtain ⟨i,_,hh⟩ := mem_biUnion.mp ((carrier_mem f s(z,w)).mp hw)
  exact ⟨i,(f i).walk.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hh)⟩

lemma near : Near G (carrier f) S s := by
  intro z hz
  obtain ⟨i,hi⟩ := through f _ hz
  refine ⟨i.val.1,(f i).start,((f i).walk.takeUntil z hi).reverse,?_⟩
  rw [Walk.length_reverse]
  exact ((f i).walk.length_takeUntil_le hi).trans (f i).short

lemma carrier_two {z : V} (hz : z ∈ verts (carrier f) \ S) : 2 ≤ (carrier f).degree z := by
  obtain ⟨hz,hs⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi⟩ := through f _ (mem_verts.mp hz)
  exact interior (f i).walk (f i).simple hi (fun he => hs (he ▸ (f i).start))
    (fun he => hs (he ▸ (f i).finish)) (route_mem f i)

lemma carrier_volume : volume (carrier f) ≤ 2*s*((records G S s).card : ℝ) := by
  have he : (carrier f).edgeFinset = routes f := by
    ext e
    rw [mem_edgeFinset,carrier_mem]
  have hs : (routes f).card ≤ (records G S s).card * s := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_sum (s := (univ : Finset ↥(records G S s)))
      (fun i _ => (List.toFinset_card_le (l := (f i).walk.edges)).trans
        (show (f i).walk.edges.length ≤ s by rw [Walk.length_edges]; exact (f i).short))
    simpa using hh
  rw [volume_edges,he,mul_assoc,mul_comm (s : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num)

lemma carrier_degree (x : V) (hx : x ∈ S) :
    (directions G S s x).card ≤ (carrier f).degree x := by
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  let i : ↥(records G S s) :=
    ⟨(x,y),mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hy,rfl⟩⟩⟩
  rw [mem_neighborFinset]
  exact route_mem f i s(x,y) (by simp [Witness.walk,i])

lemma carrier_excess :
    ((records G S s).card : ℝ) - 2*S.card ≤ excess (carrier f) := by
  let H := carrier f
  let T := verts H \ S
  have h1 : ((records G S s).card : ℝ) ≤ ∑ v ∈ S, (H.degree v : ℝ) := by
    rw [records_card,Nat.cast_sum]
    exact sum_le_sum fun v hv => Nat.cast_le.mpr (carrier_degree f v hv)
  have h2 : (2 : ℝ) * T.card ≤ ∑ v ∈ T, (H.degree v : ℝ) := by
    have hh := sum_le_sum (s := T) (fun v hv =>
      (show (2 : ℝ) ≤ H.degree v by exact_mod_cast carrier_two f hv))
    simpa [mul_comm] using hh
  have hsub : verts H ⊆ S ∪ T := by
    intro x hx
    by_cases h : x ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hh : volume H = ∑ v ∈ S ∪ T, (H.degree v : ℝ) :=
    sum_subset hsub fun v _ hv => by rw [degree_out hv, Nat.cast_zero]
  rw [sum_union (show Disjoint S T from disjoint_left.mpr
    fun _ hx ht => (mem_sdiff.mp ht).2 hx)] at hh
  have ht : ((verts H).card : ℝ) ≤ S.card + (T.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change _ ≤ volume H - 2 * (verts H).card
  linarith only [h1,h2,hh,ht]

theorem directions_bound
    (hg : ∀ x, ∀ p : G.Walk x x, p.IsCycle → 100 * s * log d < p.length)
    (hs : S.card ≤ d^3) (hs' : 1 ≤ s) (hd : 1 ≤ log d) :
    ∑ x ∈ S, (directions G S s x).card ≤ 4*S.card := by
  let w := fun i : ↥(records G S s) => Classical.choice (records_witness i)
  have hh := sparse (carrier_sub w) hg (near w) hs hs' hd (Nat.cast_nonneg _)
    (carrier_volume w) (carrier_excess w)
  rw [← records_card]
  exact_mod_cast hh

end LinearArboricity.Terminal.Directions
