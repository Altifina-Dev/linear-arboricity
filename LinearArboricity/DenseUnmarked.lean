import LinearArboricity.DenseReady

/-! Incidences along a strand outside the enlarged marked set.
The only initial edges it meets are the two end-matching edges. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

lemma home_layer (j : Batch) (k : Layer) :
    home (layer j k) = j ↔ k = 0 ∨ k = 21 := by
  rw [← layer_end]
  exact Fin.ext_iff

lemma home_tip (j : Batch) (d : Bool) : home (layer j (stop d)) = j := by
  rw [home_layer]
  cases d
  · exact .inl rfl
  · exact .inr rfl

lemma side_tip (j : Batch) (d : Bool) : side (layer j (stop d)) = d := by
  rw [side, home_tip, direction]
  change parity ((order j).symm (order j (stop d))) = d
  rw [Equiv.symm_apply_apply]
  cases d <;> rfl

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {j : Batch} {c a : Label n} {k : Layer} {y : V}

noncomputable def strand (f : Frame U q n) (ω : Placement n)
    (j : Batch) (c a : Label n) (k : Layer) : V :=
  f.vertex ω j (layer j k) (tag (parity k) c a)

noncomputable def oppositeEnd (f : Frame U q n) (ω : Placement n)
    (j : Batch) (c a : Label n) (d : Bool) : V :=
  f.vertex ω j (layer j (stop d)) (across d c (tag d c a))

omit [NeZero n] in
lemma Clean.ordinary (hc : Clean H f T I F ω j c a) (k : Layer) :
    strand f ω j c a k ∉ T (f.paint ω j c) ∪ I (f.paint ω j c) ∧
      (F (f.paint ω j c)).degree (strand f ω j c a k) = 0 :=
  ordinary_of_nonspecial (f.vertex_mem _ _ _ _) (hc.1 k)

lemma Clean.tip (hc : Clean H f T I F ω j c a) (g : Job n → Label n) (d : Bool) :
    (internal H f T I F ω g (f.paint ω j c)).Adj (strand f ω j c a (stop d))
      (oppositeEnd f ω j c a d) := by
  let k := layer j (stop d)
  let x := tag d c a
  let y := across d c x
  have hh : home k = j := home_tip _ _
  have hx : across (side k) c x = y := by rw [show side k = d from side_tip _ _]
  have hxy : H.Adj (f.vertex ω (home k) k x) (f.vertex ω (home k) k y) := by
    rw [hh]
    exact (hc.2.2 d).2.symm
  obtain ⟨e, he, hk, hcol, b, hb, hb'⟩ := eligible_with hx hxy
  have hv : endVertex f ω e b = strand f ω j c a (stop d) := by
    have hs : parity (stop d) = d := by cases d <;> rfl
    rw [endVertex, hb, hk, hh, strand, hs]
  have hw : endVertex f ω e (!b) = oppositeEnd f ω j c a d := by
    rw [endVertex, hb', hk, hh]
    rfl
  have hi : original f ω e = f.paint ω j c := by rw [original, hk, hh, hcol]
  have hn : e ∉ jobs H f T I F ω := by
    intro hn
    obtain ⟨b', hs⟩ := (mem_jobs.mp hn).2.2
    rw [hi] at hs
    have : b' = b ∨ b' = !b := by cases b' <;> cases b <;> decide
    rcases this with h | h
    · rw [h, hv] at hs
      exact hc.1 _ hs
    · rw [h, hw] at hs
      exact (hc.2.2 d).1 hs
  exact ⟨e, he, by rw [assignedColor, if_neg hn, hi], b, hv, hw⟩

omit [NeZero n] [Fintype V] in
lemma request_entry {e : Job n} {b : Bool}
    (hv : endVertex f ω e b = strand f ω j c a k)
    (hi : replacement f ω g e = f.paint ω j c) : entry (request ω e b) (g e) = (c, a) := by
  obtain ⟨hj, hg⟩ := paint_inj hi
  rw [← request_vertex, hj] at hv
  have hk : e.1 = layer j k := place_layer hv
  rw [hk, strand] at hv
  have hl := f.vertex_inj _ _ _ hv
  have hd : direction e.1 (target e.1) = parity k := by
    rw [hj, hk, direction]
    change parity ((order j).symm (order j k)) = _
    rw [Equiv.symm_apply_apply]
  have hr : request ω e b = (some (parity k), tag (parity k) c a) :=
    Prod.ext (congrArg some hd) hl
  rw [hr, hg]
  cases parity k <;> simp [entry, axis, tag, shade]

lemma Rerouted.unmarked_internal (hr : Rerouted H f T I F ω m μ δ P g)
    (hn : (c, a) ∉ P)
    (h : (internal H f T I F ω g (f.paint ω j c)).Adj (strand f ω j c a k) y) :
    k = 0 ∨ k = 21 := by
  obtain ⟨e, _, hi, b, hx, _⟩ := h
  unfold assignedColor at hi
  split at hi
  · have hh := (mem_sdiff.mp (hr.marks e ‹_› b)).1
    rw [request_entry hx hi] at hh
    exact False.elim (hn hh)
  · have hk : e.1 = layer j k := place_layer hx
    exact (home_layer _ _).mp (hk ▸ (paint_inj hi).1)

def initial (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (i : Fin q) (x y : V) :=
  addEdge (F i ⊔ internal H f T I F ω g i) x y

lemma initial_adj {i : Fin q} {x u v : V} (hu : u ∈ T i) (hv : v ∈ T i)
    (ho : x ∉ T i ∪ I i ∧ (F i).degree x = 0) :
    (initial H f T I F ω g i u v).Adj x y ↔ (internal H f T I F ω g i).Adj x y := by
  have hn : ¬ (F i).Adj x y := fun h =>
    (((F i).degree_pos_iff_exists_adj x).mpr ⟨y, h⟩).ne' ho.2
  have hu' : x ≠ u := fun h => ho.1 (mem_union_left _ (h.symm ▸ hu))
  have hv' : x ≠ v := fun h => ho.1 (mem_union_left _ (h.symm ▸ hv))
  simp [initial, addEdge_adj, hn, hu', hv']

lemma Rerouted.neighbor_unique (hr : Rerouted H f T I F ω m μ δ P g)
    {i : Fin q} {x u : V}
    (hy : (internal H f T I F ω g i).Adj x y)
    (hu : (internal H f T I F ω g i).Adj x u) : y = u :=
  card_le_one.mp (hr.matching i x) y ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy)
    u ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu)

theorem Rerouted.unmarked (hr : Rerouted H f T I F ω m μ δ P g)
    (hn : (c, a) ∉ P) {u v : V}
    (hu : u ∈ T (f.paint ω j c)) (hv : v ∈ T (f.paint ω j c)) :
    (initial H f T I F ω g (f.paint ω j c) u v).Adj (strand f ω j c a k) y ↔
      ∃ d, k = stop d ∧ y = oppositeEnd f ω j c a d := by
  have hc : Clean H f T I F ω j c a :=
    clean_of_available (x := (c, a)) (fun h => hn (hr.covers h)) j
  rw [initial_adj hu hv (hc.ordinary k)]
  constructor
  · intro h
    rcases hr.unmarked_internal hn h with rfl | rfl
    · exact ⟨false, rfl, hr.neighbor_unique h (hc.tip g false)⟩
    · exact ⟨true, rfl, hr.neighbor_unique h (hc.tip g true)⟩
  · rintro ⟨d, rfl, rfl⟩
    exact hc.tip g d

theorem Rerouted.isolated (hr : Rerouted H f T I F ω m μ δ P g)
    {i : Fin q} {x u v z : V} (hu : u ∈ T i) (hv : v ∈ T i)
    (hxy : (internal H f T I F ω g i).Adj x y)
    (hz : (initial H f T I F ω g i u v).Reachable x z) : z = x ∨ z = y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact .inl rfl
  | @tail a b _ hab ih =>
    rcases ih with rfl | rfl
    · rw [initial_adj hu hv (hr.ordinary_edge hxy).2] at hab
      exact .inr (hr.neighbor_unique hab hxy)
    · rw [initial_adj hu hv (hr.ordinary_edge hxy.symm).2] at hab
      exact .inl (hr.neighbor_unique hab hxy.symm)

end LinearArboricity.Dense.Template
