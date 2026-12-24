import LinearArboricity.DenseIntact

/-! The graph of a color after the interchanges, with no formal edge.
Its only vertices of degree one are the two prescribed ends. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {a : StrandID n} {s : Pivot n}
    {Q P W : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F J : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V}

def baseGraph (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n) (i : Fin q) :=
  F i ⊔ internal H f T I F ω g i

def joined (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (C : Allocation q n) (i : Fin q) :=
  baseGraph H f T I F ω g i ⊔ colored H f ω C i

lemma joined_internal (i : Fin q) :
    internal H f T I F ω g i ≤ joined H f T I F ω g C i :=
  fun _ _ h => Or.inl (Or.inr h)

lemma joined_colored (i : Fin q) : colored H f ω C i ≤ joined H f T I F ω g C i :=
  le_sup_right

omit [NeZero n] in
lemma disjoint_sup_degree {K L J : SimpleGraph V} (hj : J = K ⊔ L) (h : ∀ x y, K.Adj x y → ¬ L.Adj x y) (x : V) :
    J.degree x = K.degree x + L.degree x := by
  have he : J.neighborFinset x = K.neighborFinset x ∪ L.neighborFinset x := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, hj, SimpleGraph.sup_adj]
    simp
  have hd : Disjoint (K.neighborFinset x) (L.neighborFinset x) := by
    refine disjoint_left.mpr fun y hk hl => h x y ?_ ?_
    · exact (K.mem_neighborFinset x y).mp hk
    · exact (L.mem_neighborFinset x y).mp hl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_union_of_disjoint hd]
  rfl

lemma Prepared.separate (hp : Prepared H U T I p m n μ f F) (i : Fin q)
    (h : (F i).Adj x y) (hx : x ∈ f.layers) (hy : y ∈ f.layers) : False := by
  rcases (hp.colored.partition.2.1 i h).2 with hx' | hy'
  · exact (mem_sdiff.mp hx').2 hx
  · exact (mem_sdiff.mp hy').2 hy

lemma Prepared.base_degree (hp : Prepared H U T I p m n μ f F) (i : Fin q) (x : V) :
    (baseGraph H f T I F ω g i).degree x =
      (F i).degree x + (internal H f T I F ω g i).degree x := by
  refine disjoint_sup_degree (K := F i) (L := internal H f T I F ω g i) rfl ?_ x
  intro u v h hi
  have hh := insideLayer_le f H (internal_le _ _ _ _ _ _ _ _ hi)
  exact hp.separate _ h hh.2.1 hh.2.2

lemma Prepared.joined_degree (hp : Prepared H U T I p m n μ f F) (i : Fin q) (x : V) :
    (joined H f T I F ω g C i).degree x =
      (baseGraph H f T I F ω g i).degree x + (Template.colored H f ω C i).degree x := by
  refine disjoint_sup_degree (K := baseGraph H f T I F ω g i)
    (L := Template.colored H f ω C i) rfl ?_ x
  intro u v h hi
  have hh := colored_le _ _ _ _ _ hi
  rcases h with hx | hx
  · exact hp.separate _ hx hh.1.2.1 hh.1.2.2
  · exact hh.2 (internal_le _ _ _ _ _ _ _ _ hx)

lemma Prepared.joined_le (hp : Prepared H U T I p m n μ f F) (i : Fin q) :
    joined H f T I F ω g C i ≤ H := by
  rintro u v ((h | h) | h)
  · exact (hp.colored.partition.2.1 _ h).1
  · exact (insideLayer_le f H (internal_le _ _ _ _ _ _ _ _ h)).1
  · exact (colored_le _ _ _ _ _ h).1.1

def FixedDegrees (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (C : Allocation q n) :=
  ∀ x i, (colored H f ω C i).degree x = required H f T I F ω g i x

lemma FixedDegrees.balance (h : FixedDegrees H f T I F ω g C)
    (hp : Prepared H U T I p m n μ f F) (hr : Rerouted H f T I F ω m μ δ P g)
    (i : Fin q) (x : V) :
    (joined H f T I F ω g C i).degree x + weight (T i) (I i) x = if x ∈ U then 2 else 0 := by
  have hh := hr.filled hp i x
  rw [hp.joined_degree, hp.base_degree, h, required]
  omega

lemma FixedDegrees.nonzero (h : FixedDegrees H f T I F ω g C)
    (hp : Prepared H U T I p m n μ f F) (hr : Rerouted H f T I F ω m μ δ P g)
    (hx : 0 < (joined H f T I F ω g C i).degree x) :
    (joined H f T I F ω g C i).degree x = if x ∈ T i then 1 else 2 := by
  have hh := h.balance hp hr i x
  unfold weight at hh
  by_cases hu : x ∈ U <;> by_cases ht : x ∈ T i <;> by_cases hi : x ∈ I i <;>
    simp [hu, ht, hi] at hh ⊢ <;> omega

/- A nonempty set of vertices cannot have two neighbors at every
vertex if all the edges there lift to a finite linear forest. -/
omit [NeZero n] in
lemma no_closed_lift {Z : Type*} [Fintype Z] {K : SimpleGraph Z} (hk : IsLinearForest K)
    (J : SimpleGraph V) (e : Z → V) (S : V → Prop)
    (hs : ∀ a, S (e a) → 2 ≤ J.degree (e a))
    (hl : ∀ a, S (e a) → ∀ y, J.Adj (e a) y → S y ∧ ∃ b, K.Adj a b ∧ e b = y)
    (a : Z) (ha : S (e a)) : False := by
  have he (a) (ha : S (e a)) :
      J.neighborFinset (e a) = (K.neighborFinset a).image e ∧ 2 ≤ K.degree a := by
    have hu : J.neighborFinset (e a) ⊆ (K.neighborFinset a).image e := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := (hl a ha y ((J.mem_neighborFinset _ _).mp hy)).2
      exact mem_image_of_mem _ ((K.mem_neighborFinset _ _).mpr hb)
    have hh : ((K.neighborFinset a).image e).card ≤ K.degree a := card_image_le
    have hd : 2 ≤ (J.neighborFinset (e a)).card := hs a ha
    exact ⟨eq_of_subset_of_card_le hu ((hh.trans (hk.2 a)).trans hd),
      hd.trans ((card_le_card hu).trans hh)⟩
  have hreach (b) (hb : K.Reachable a b) : S (e b) := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hb
    induction hb with
    | refl => exact ha
    | @tail z y _ hy ih =>
      have hx : e y ∈ J.neighborFinset (e z) := by
        rw [(he z ih).1]
        exact mem_image_of_mem _ ((K.mem_neighborFinset _ _).mpr hy)
      exact (hl z ih _ ((J.mem_neighborFinset _ _).mp hx)).1
  obtain ⟨b, hb, hh⟩ := reaches_leaf hk a
  exact Nat.not_lt_of_ge (he b (hreach _ hb)).2 hh

end LinearArboricity.Dense.Template

/-! If no intact run were reachable from a between-layer edge, every
edge encountered would be an edge of the original Hamilton path. The
closed set of degree-two vertices this would produce is impossible. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {a : StrandID n} {d : Bool} {s : Pivot n}
    {Q P W : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V}

omit [Fintype V] [NeZero n] in
lemma template_mate (hm : Mate a (a.partner d)) (f : Frame U q n) (ω : Placement n)
    {hx : a.vertex f ω (stop d) ∈ f.layers}
    {hy : (a.partner d).vertex f ω (stop d) ∈ f.layers} :
    ((f.placed ω).forest (labels ω) (a.paint f ω)).Adj
      ⟨a.vertex f ω (stop d), hx⟩ ⟨(a.partner d).vertex f ω (stop d), hy⟩ := by
  rw [Frame.forest, StrandID.paint, f.placed_paint]
  change (strandGraph a.2.1).Adj (placement f ω a.1 a.2.1
    ⟨strand f ω a.1 a.2.1 a.2.2 (stop d), hx⟩) (placement f ω a.1 a.2.1
    ⟨strand f ω a.1 a.2.1 (a.partner d).2.2 (stop d), hy⟩)
  rw [placement_strand, placement_strand]
  refine Or.inr ⟨rfl, ?_, ?_⟩
  · intro he
    exact hm.2.2.1 (Prod.ext rfl (Prod.ext rfl he.symm))
  · cases d
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

lemma Rerouted.tip_edge (hr : Rerouted H f T I F ω m μ δ P g)
    (hn : a.2 ∉ P) {k : Layer}
    (h : (baseGraph H f T I F ω g (a.paint f ω)).Adj (a.vertex f ω k) y) :
    (internal H f T I F ω g (a.paint f ω)).Adj (a.vertex f ω k) y ∧
      ∃ (hx : a.vertex f ω k ∈ f.layers) (hy : y ∈ f.layers),
      ((f.placed ω).forest (labels ω) (a.paint f ω)).Adj ⟨a.vertex f ω k, hx⟩ ⟨y, hy⟩ := by
  have hc : Clean H f T I F ω a.1 a.2.1 a.2.2 :=
    clean_of_available (x := a.2) (fun h => hn (hr.covers h)) _
  have hi := h.resolve_left (fun h => ((F _).degree_pos_iff_exists_adj _ |>.mpr
    ⟨y, h⟩).ne' (hc.ordinary k).2)
  refine ⟨hi, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = stop d := by
    rcases hr.unmarked_internal hn hi with hk | hk
    · exact ⟨false, hk⟩
    · exact ⟨true, hk⟩
  have he := hr.neighbor_unique hi (hc.tip g d)
  rw [← a.partner_vertex d] at he
  subst y
  exact ⟨strand_mem _ _ _ _ _ _, strand_mem _ _ _ _ _ _, template_mate (StrandID.mate hc d) f ω⟩

lemma FixedDegrees.at_internal (h : FixedDegrees H f T I F ω g C)
    (hp : Prepared H U T I p m n μ f F) (hr : Rerouted H f T I F ω m μ δ P g)
    (hi : (internal H f T I F ω g i).Adj x y) :
    ∃ z, (colored H f ω C i).Adj x z := by
  obtain ⟨_, hn, hz⟩ := hr.ordinary_edge hi
  have hh : 0 < (joined H f T I F ω g C i).degree x :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr ⟨y, joined_internal _ hi⟩
  have hd := h.nonzero hp hr hh
  rw [hp.joined_degree, hp.base_degree, hz, if_neg (fun ht => hn (mem_union_left _ ht))] at hd
  apply (SimpleGraph.degree_pos_iff_exists_adj _ _).mp
  have := hr.matching i x
  omega

def Blocked (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (W : Finset (Cell n)) (C : Allocation q n) (i : Fin q) (x : V) :=
  (∃ y, (colored H f ω C i).Adj x y) ∧
    ¬HasRun H f ω C W (joined H f T I F ω g C) i x

namespace DegreeState

variable (h : DegreeState H f T I F ω g P Q W m μ δ A)
  (hr : Rerouted H f T I F ω m μ δ P g)
include h hr

lemma unchanged (hx : Blocked H f T I F ω g W (A.patch.total f ω) i x)
    (hxy : (colored H f ω (A.patch.total f ω) i).Adj x y) :
    (strips H f ω i).Adj x y ∧
      ∃ (a : StrandID n) (k : Layer), a.paint f ω = i ∧ a.vertex f ω k = x ∧ a.2 ∉ P := by
  obtain ⟨s, hs, hi, d, rfl, rfl⟩ := hxy
  have hn : s ∉ A.patch.domain := fun he =>
    hx.2 (h.valid.changed_run hr h.subset (joined_colored i) (joined_internal i) he hi d)
  have he : s.paint f ω = i := by rwa [Patch.total, if_neg hn] at hi
  have ht := (s.present_iff d).mp hs
  rw [he] at ht
  exact ⟨ht, s.id, level s.2.1 d, he, rfl,
    fun hh => hn (h.changed (mem_initialPivots.mpr ⟨h.subset hh, hs⟩))⟩

lemma blocked_two (hp : Prepared H U T I p m n μ f F)
    (hx : Blocked H f T I F ω g W (A.patch.total f ω) i x) :
    2 ≤ (joined H f T I F ω g (A.patch.total f ω) i).degree x := by
  obtain ⟨y, hy⟩ := hx.1
  obtain ⟨a, k, rfl, rfl, hn⟩ := (h.unchanged hr hx hy).2
  have hc : Clean H f T I F ω a.1 a.2.1 a.2.2 :=
    clean_of_available (x := a.2) (fun h => hn (hr.covers h)) _
  have hh : 0 < (joined H f T I F ω g (A.patch.total f ω) (a.paint f ω)).degree
      (a.vertex f ω k) := (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr ⟨y, joined_colored _ hy⟩
  have hd : FixedDegrees H f T I F ω g (A.patch.total f ω) := h.degrees
  have hu : a.vertex f ω k ∉ T (a.paint f ω) := fun ht =>
    (hc.ordinary k).1 (mem_union_left _ ht)
  rw [hd.nonzero hp hr hh, if_neg hu]

lemma lift_blocked (hp : Prepared H U T I p m n μ f F)
    (hx : Blocked H f T I F ω g W (A.patch.total f ω) i x)
    (hy : (joined H f T I F ω g (A.patch.total f ω) i).Adj x y) :
    Blocked H f T I F ω g W (A.patch.total f ω) i y ∧
    ∃ (hx : x ∈ f.layers) (hy : y ∈ f.layers),
      ((f.placed ω).forest (labels ω) i).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hn := fun h' => hx.2 (HasRun.move h' hy.reachable)
  rcases hy with he | he
  · obtain ⟨z, hz⟩ := hx.1
    obtain ⟨a, k, rfl, rfl, hm⟩ := (h.unchanged hr hx hz).2
    obtain ⟨hi, hu⟩ := hr.tip_edge hm he
    have hd : FixedDegrees H f T I F ω g (A.patch.total f ω) := h.degrees
    exact ⟨⟨hd.at_internal hp hr hi.symm, hn⟩, hu⟩
  · exact ⟨⟨⟨x, he.symm⟩, hn⟩, (h.unchanged hr hx he).1.2⟩

theorem between_run (hp : Prepared H U T I p m n μ f F)
    (hy : (colored H f ω (A.patch.total f ω) i).Adj x y) :
    HasRun H f ω (A.patch.total f ω) W (joined H f T I F ω g (A.patch.total f ω)) i x := by
  by_contra hn
  let S := Blocked H f T I F ω g W (A.patch.total f ω) i
  have hh : S x := ⟨⟨y, hy⟩, hn⟩
  have ha := ((f.placed ω).partition hp.coprime (labels ω)).1.1 i
  refine no_closed_lift ha (joined H f T I F ω g (A.patch.total f ω) i)
    Subtype.val S (fun _ hx => h.blocked_two hr hp hx) ?_
    ⟨x, (colored_le _ _ _ _ _ hy).1.2.1⟩ hh
  intro u hu v hv
  obtain ⟨hs, _, hv', he⟩ := h.lift_blocked hr hp hu hv
  exact ⟨hs, ⟨v, hv'⟩, he, rfl⟩

end DegreeState

end LinearArboricity.Dense.Template

/-! Claim on intact runs, v44 §5.4. A component using only the initial
forest would have to be a path joining two prescribed ends, contrary
to acyclicity after adding their formal edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P W : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V} {p : Fin q → V → V}

omit [Fintype V] [NeZero n] in
lemma no_reach_of_acyclic_add (ha : (addEdge H x y).IsAcyclic)
    (hne : x ≠ y) (hn : ¬ H.Adj x y) : ¬H.Reachable x y := by
  have hb : (addEdge H x y).IsBridge s(x, y) := by
    refine SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mpr ⟨?_, ?_⟩
    · exact (addEdge_adj H x y _ _).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · intro v p hp
      exact False.elim (ha p hp)
  intro hr
  refine (SimpleGraph.isBridge_iff.mp hb).2 (hr.mono ?_)
  intro a b hh
  refine ⟨Or.inl hh, fun he => ?_⟩
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at he
  have he := he.1
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn hh
  · exact hn hh.symm

omit [NeZero n] in
lemma reaches_positive (hx : 0 < H.degree x) (h : H.Reachable x y) : 0 < H.degree y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hy _ => exact (H.degree_pos_iff_exists_adj _).mpr ⟨_, hy.symm⟩

omit [NeZero n] in
lemma reaches_external {X D E : Finset V} {K J : SimpleGraph V} (hle : H ≤ J)
    (h : EndsReady H X D E) (hd : ∀ x, 0 < J.degree x →
      J.degree x = if x ∈ D then 1 else 2)
    (hs : ∀ x, J.degree x = H.degree x + K.degree x)
    (hx : 0 < J.degree x) :
    ∃ y, J.Reachable x y ∧ ∃ z, K.Adj y z := by
  by_contra hn
  have hdeg (y) (hy : H.Reachable x y) :
      H.degree y = if y ∈ D then 1 else 2 := by
    have hh := hy.mono hle
    have hzero : K.degree y = 0 := Nat.eq_zero_of_not_pos
      (fun he => hn ⟨y, hh, (K.degree_pos_iff_exists_adj y).mp he⟩)
    have hv := hd y (reaches_positive hx hh)
    rwa [hs, hzero, add_zero] at hv
  obtain ⟨a, ha, hl⟩ := reaches_leaf h.linear x
  have hu := hdeg a ha
  have had : a ∈ D := by split at hu <;> first | assumption | omega
  rw [if_pos had] at hu
  obtain ⟨b, ⟨hne, hb, hv⟩, _⟩ := other_endpoint h.linear hu
  have hb' := hdeg b (ha.trans hb)
  have hbd : b ∈ D := by split at hb' <;> first | assumption | omega
  exact no_reach_of_acyclic_add (h.formal had hbd hne.symm).1 hne.symm (h.no_pair had hbd) hb

def Runs (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (C : Allocation q n) (W : Finset (Cell n)) :=
  ∀ i x, 0 < (joined H f T I F ω g C i).degree x →
    HasRun H f ω C W (joined H f T I F ω g C) i x

theorem DegreeState.runs (h : DegreeState H f T I F ω g P Q W m μ δ A)
    (hr : Rerouted H f T I F ω m μ δ P g) (hp : Prepared H U T I p m n μ f F) :
    Runs H f T I F ω g (A.patch.total f ω) W := by
  intro i x hx
  have hd : FixedDegrees H f T I F ω g (A.patch.total f ω) := h.degrees
  obtain ⟨y, hy, z, hz⟩ := reaches_external (K := colored H f ω (A.patch.total f ω) i)
    (J := joined H f T I F ω g (A.patch.total f ω) i) (fun _ _ h => Or.inl h)
    (hr.ready hp i) (fun _ hh => hd.nonzero hp hr hh) (hp.joined_degree i) hx
  exact (h.between_run hr hp hz).move hy

def OriginalOnFree (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (C : Allocation q n) (W : Finset (Cell n)) :=
  ∀ a : StrandID n, a.2 ∉ W → ∀ k, a.Intact H f ω C k

theorem DegreeState.intact (h : DegreeState H f T I F ω g P Q W m μ δ A)
    (hr : Rerouted H f T I F ω m μ δ P g) :
    OriginalOnFree H f ω (A.patch.total f ω) W := by
  intro a ha k
  exact untouched_intact (hr.available h.subset) (fun hh => ha (h.valid.subset hh))
    (fun hh => ha (h.valid.cert.marked h.valid.subset hh))

end LinearArboricity.Dense.Template
