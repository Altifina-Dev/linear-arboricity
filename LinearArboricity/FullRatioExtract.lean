import LinearArboricity.FullRatioMaximum
import LinearArboricity.FullRatioBounds
import LinearArboricity.FullBodyBounds

/-! The extraction rule in §8.2, including both maximizations at
every step. The surviving graph and family satisfy the same bundle
and preparation predicates used for the stages and the pools. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body.Ratio

universe u

variable {V : Type u} [Fintype V] {G H J D : SimpleGraph V} {W U : Finset V}
    {d : ℕ} {P : Finset (SimpleGraph V)}

structure Step (G H D : SimpleGraph V) (W U : Finset V) (d : ℕ) : Prop where
  sub : H ≤ G
  ne : W.Nonempty
  size : W.card ≤ n0 d
  minimum : ∀ v ∈ W, cutoff d ≤ degIn H W v
  maximum : Maximum H W D
  ratio : Maximizes D d W U

lemma Step.lower (h : Step G H D W U d) : cutoff d / 2 ≤ avg D W := by
  have he : (W.card : ℝ) * cutoff d ≤ inc H W := by
    simpa [inc,between] using sum_le_sum (s := W) h.minimum
  have hh : (inc H W : ℝ) ≤ 2 * inc D W := by exact_mod_cast h.maximum.half
  exact (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h.ne))).mpr (by linarith only [hh,he])

lemma Step.vertex (h : Step G H D W U d) {x : V} (hx : x ∈ W) :
    cutoff d / 2 ≤ degIn D W x := by
  have he : (degIn H W x:ℝ) ≤ 2 * degIn D W x := by exact_mod_cast h.maximum.local_half hx
  linarith only [he,h.minimum x hx]

lemma Step.density (h : Step G H D W U d) (hd : Ready d) :
    cutoff d / (4*exp 1) ≤ ((inc D U:ℝ) / 2) / U.card := by
  have hh := h.ratio.density hd h.size h.lower
  unfold avg at hh
  rw [show 4*exp 1 = 2*exp 1*2 by ring,← div_div,
    div_right_comm (inc D U : ℝ) 2 U.card]
  exact div_le_div_of_nonneg_right hh (by norm_num)

lemma Step.meets (h : Step G H D W U d) (hd : Ready d) {v : V} (hv : v ∈ U) :
    floorDeg d ≤ (inside D U).degree v := by
  have hb := h.ratio.restrict hd h.size h.lower
  have he := (density_floor hd).trans (h.ratio.density hd h.size h.lower)
  rw [inside_degree D hv]
  linarith only [he,hb.degree hv]

lemma Step.uses (h : Step G H D W U d) (hd : Ready d) : verts (inside D U) = U := by
  ext x
  rw [mem_verts]
  constructor
  · rintro ⟨y,he⟩
    exact he.2.1
  · intro hx
    exact ((inside D U).degree_pos_iff_mem_support _).mp
      (by exact_mod_cast hd.floor_pos.trans_le (h.meets hd hx))

lemma Step.extracted (h : Step G H D W U d) (hd : Ready d) :
    inside D U ≤ G ∧ Expander (inside D U) d := by
  obtain ⟨Z,hz⟩ := h.maximum.sides
  refine ⟨fun _ _ he => h.sub (h.maximum.sub he.1),
    ⟨Z,fun _ _ he => hz _ _ he.1⟩,?_,?_,?_,?_⟩
  · rw [h.uses hd]
    exact h.ratio.ne
  · rw [h.uses hd]
    exact (card_le_card h.ratio.sub).trans h.size
  · rw [h.uses hd]
    exact fun _ => h.meets hd
  · intro X Y hdis hxy hc
    rw [h.uses hd] at hxy
    rw [inside_cut D hdis hxy]
    linarith only [(h.ratio.restrict hd h.size h.lower).expand hdis hxy hc]

lemma next_step (h : ¬LocalSparse G d) :
    ∃ D W U, Step G G D W U d := by
  unfold LocalSparse at h
  push_neg at h
  obtain ⟨W,hw,hc,hh⟩ := h
  obtain ⟨D,hd⟩ := maximum_exists G W
  obtain ⟨U,hu⟩ := choose D d hw
  exact ⟨D,W,U,le_rfl,hw,hc,hh,hd,hu⟩

inductive Extracts (d : ℕ) :
    SimpleGraph V → Finset (SimpleGraph V) → SimpleGraph V → Prop where
  | stop {H} (h : LocalSparse H d) : Extracts d H ∅ H
  | step {G H D W U P J} (h : Step G H D W U d)
      (tail : Extracts d (G \ inside D U) P J) : Extracts d G (insert (inside D U) P) J

lemma Extracts.bundle (h : Extracts d G P H) (hd : Ready d) : Bundle G d P H := by
  induction h with
  | stop h =>
    refine ⟨⟨by simp,by simp,by simp⟩,h,?_,by simp⟩
    ext x y
    simp [aggregate]
  | step h _ ih => exact ih.insert (h.extracted hd).1 (h.extracted hd).2

section

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) :
    DecidableRel L.Adj := fun _ _ => Classical.propDecidable _

theorem extract_all (G : SimpleGraph V) (hd : Ready d) :
    ∃ P H, Extracts d G P H := by
  suffices ∀ n : ℕ, ∀ L : SimpleGraph V, L.edgeFinset.card < n → ∃ P H, Extracts d L P H from
    this _ G (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro L hn; omega
  | succ n ih =>
    intro L hn
    by_cases h : LocalSparse L d
    · exact ⟨_,_,.stop h⟩
    obtain ⟨D,W,U,h⟩ := next_step h
    obtain ⟨hJ,e⟩ := h.extracted hd
    obtain ⟨x,hx⟩ := e.ne
    obtain ⟨y,hy⟩ := mem_verts.mp hx
    let M := L \ inside D U
    have hl : M < L := lt_of_le_not_ge (fun _ _ h => h.1)
      (fun h => (h (hJ hy)).2 hy)
    have hc := edge_lt hl
    obtain ⟨P,H,b⟩ := ih M (by omega)
    exact ⟨_,_,.step h b⟩

end

variable {B N R : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {θ ρ : ℝ}

theorem prepare_deleted (hd : Threshold ρ θ d) (hp : 0 < ρ) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hreg : G.IsRegularOfDegree d) (hi : Cover.Initial G A d B N X)
    (hs : ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d (ρ / 2) Y)
    (R : SimpleGraph V) :
    ∃ P H, Extracts d ((G \ R) \ (B ⊔ N)) P H ∧ Prepared (G \ R) B N H P d ρ θ := by
  obtain ⟨P,H,h⟩ := extract_all ((G \ R) \ (B ⊔ N)) hd.ready
  have b := h.bundle hd.ready
  have hb : Bounded ((G \ R) \ (B ⊔ N)) d :=
    bounded_off hreg hi.sub
      (fun x => ((B ⊔ N).degree_pos_iff_mem_support _).mp (hi.spanning x))
      (fun _ _ h => ⟨h.1.1,h.2⟩)
  refine ⟨P,H,h,hd,hb,b,eta_pos hp ht,?_⟩
  intro S hS small
  exact (b.family.restrict hS).escape hd.ready hb (fun _ _ h => h.1.1)
    small hp ht ht' hd.escape hs

end LinearArboricity.Body.Ratio
