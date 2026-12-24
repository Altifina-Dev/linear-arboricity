import LinearArboricity.FullHostTable

/-! Supply the painting and retain the initial receiver edges in the
regular host construction of Theorem 4.2. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Scale Stage Sockets

universe u

variable {V : Type u} [Fintype V] {d q r : ℕ} {ks : List ℕ}
    {G E R B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {θ : ℝ}
    {σ : Spec V}

/-- Convert the partition of the socket names into the color map for
all new pendant edges. Values away from R are immaterial. -/
lemma painting {F : Fin q → SimpleGraph V} {i : Fin q} {W : Fin q → Bag V}
    (h : Painted σ R.edgeFinset F W) (hi : W i = ∅) :
    ∃ p : Sym2 V → Fin q, (∀ e ∈ R.edgeFinset, p e ≠ i) ∧
      (∀ e ∈ R.edgeFinset, ∀ e' ∈ R.edgeFinset,
        σ.cls e = σ.cls e' → p e = p e' → e = e') ∧
      ∀ j v, (F j).degree v + (R.edgeFinset.filter fun e ↦ σ.site e = v ∧ p e = j).card ≤ 2 := by
  let p := fun e ↦ if he : e ∈ R.edgeFinset then (h.once e he).exists.choose else i
  have hp (e) (he : e ∈ R.edgeFinset) : e ∈ W (p e) := by
    rw [show p e = _ from dif_pos he]
    exact (h.once e he).exists.choose_spec
  refine ⟨p,fun e he h' ↦ ?_,fun e he e' he' hc hj ↦ ?_,fun j v ↦ ?_⟩
  · have hh := hp e he
    rw [h',hi] at hh
    exact notMem_empty _ hh
  · have hh := hp e he
    rw [hj] at hh
    exact card_le_one_iff.mp (h.separate (p e') (σ.cls e'))
      (mem_filter.mpr ⟨hh,hc⟩) (mem_filter.mpr ⟨hp e' he',rfl⟩)
  · refine (Nat.add_le_add_left (card_le_card ?_) _).trans (h.space j v)
    intro e he
    obtain ⟨he,hv,hj⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hj ▸ hp e he,hv⟩

noncomputable local instance (priority := 2500) markedDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

theorem MarkedOutput.host (h : MarkedOutput σ R.edgeFinset (G \ R) A q d θ B N X ks r)
    (ht : 0 < θ) (ht' : θ < 1 / 10) (hd : Scale.Ready d θ)
    (hd' : 40 * log d ^ 8 ≤ (d : ℝ) ^ (0.04 : ℝ)) (he : d = 2 * q + 1)
    (hg : G.IsRegularOfDegree d) (ha : ExteriorFamily A d)
    (hs : Schedule (Stage.minimum d) q ks r) (hi : Cover.Initial (G \ R) A d B N X)
    (hr : R ≤ E) (hk : E \ R ≤ B ⊔ N) :
    ∃ (F : Fin (q + 1) → SimpleGraph V) (i : Fin (q + 1)) (B' M : SimpleGraph V)
      (n : ℕ) (T : Fin n → SimpleGraph V) (p : Sym2 V → Fin (q + 1)),
      Detach.Built G E σ.site σ.cls A d θ R F i B' M T p := by
  obtain ⟨F,i,Z,color,mono,⟨W,painted,empty⟩,hp,hx⟩ := h
  obtain ⟨n,C,a⟩ := enumerate F i
  obtain ⟨L,k,phase,H,sub,rest,hr',ports,windows,lengths⟩ := hx n C a
  have hc : StageCounts L k d (tau d) ks.length ks.get phase :=
    ⟨hs.total.trans_eq he.symm,ports,windows⟩
  have hh (x : V) : (H.degree x : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hr' x).trans (Nat.le_succ _)
  have bd (x : V) : (G \ R).degree x ≤ d :=
    (degree_le_of_le (show G \ R ≤ G from fun _ _ he ↦ he.1)).trans (hg x).le
  have rows := derive_table_le ht ht' bd a color sub rest hh (hs.sizes he hd ht) hc lengths
  obtain ⟨T,ts,host⟩ := finalize_indexed ht ht' hd.growth.degree.le hd' ha hi hp color a sub rows
  obtain ⟨p,hp',h₁,h₂⟩ := painting painted empty
  exact ⟨F,i,_,_,n,T,p,hr,host,⟨C,a,ts⟩,hk.trans mono,hp',h₁,h₂⟩

end LinearArboricity.Cycles
