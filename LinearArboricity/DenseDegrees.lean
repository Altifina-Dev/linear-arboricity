import LinearArboricity.DenseOpeningColor

/-! Initial switches for every occupied pivot, with one simultaneous
identity for all changes of degree. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P : Finset (Cell n)} {M : WalkMarks n}
    {E : Type*} {A : Finset E} {s : E → Pivot n} {d : E → Bool}
    {c : E → Change V q} {w : E → V} {t : ℕ} {S : Finset (Pivot n)}
    {u : Pivot n} {z : Pivot n → Label n}

namespace Launch

variable (h : Launch A H f ω Q c w s d)
include h

theorem partial_apply (hd : Different f ω A c) (ha : Available H f ω Q)
    (hy : Begun Q (initialPivots H f ω Q) t ω (launchExits A s (launchExit f ω c w)) M z)
    (hs : S ⊆ initialPivots H f ω Q) :
    let Z := launchExits A s (launchExit f ω c w)
    let R := reservations Q ω Z z S
    ∃ B : Board q n, B.Valid H f ω Q R ∧ Covers Q B.patch S ∧ waiting B Q R ω z Z S ∧
      ∀ p : V → Fin q → ℤ, B.patch.effect f ω p =
        ∑ u ∈ S, ∑ a ∈ launchGroup A s u, unpaid f ω c w s z p a := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨Patch.empty f ω, ∅⟩, ?_, ?_, ?_, ?_⟩
    · simp [reservations]
      exact ⟨Subset.refl _, Certified.empty _ _ _ _⟩
    · simp [Covers, Patch.empty]
    · simp [waiting]
    · simp [Patch.empty, Patch.effect]
  | @insert u S hn ih =>
    have hu := hs (mem_insert_self _ _)
    have hh := (subset_insert _ _).trans hs
    obtain ⟨B, hb, hc, hw, he⟩ := ih hh
    obtain ⟨B', hb', hc', hw', he'⟩ := h.apply_one hd ha hu hn (hy.rows u hu)
      hb hc hw (hy.unused hh hu hn)
    dsimp only
    rw [reserve_insert]
    refine ⟨B', hb', hc', hw', ?_⟩
    intro p
    rw [he', he, sum_insert hn, add_comm]

theorem render (hd : Different f ω A c) (ha : Available H f ω Q)
    (hy : Begun Q (initialPivots H f ω Q) t ω (launchExits A s (launchExit f ω c w)) M z) :
    ∃ B : Board q n, B.Valid H f ω Q M.all ∧ initialPivots H f ω Q ⊆ B.patch.domain ∧
      (∀ a ∈ A, B.Ready Q M.all (resume ω (s a) (z (s a)) (launchExit f ω c w a)).id) ∧
      ∀ p : V → Fin q → ℤ, B.patch.effect f ω p = ∑ a ∈ A, unpaid f ω c w s z p a := by
  obtain ⟨B, hb, hc, hw, he⟩ := h.partial_apply hd ha hy (Subset.refl _)
  have hs := hy.reservations_subset (Subset.refl _)
  refine ⟨B, hb.mono hs, hc.1, fun a ha =>
    (hw _ (h.initial a ha) _ (self_exit ha)).mono hs, ?_⟩
  intro p
  rw [he]
  exact sum_fiberwise_of_maps_to (g := s) (s := A) (t := initialPivots H f ω Q)
    (fun a ha => h.initial a ha) (unpaid f ω c w s z p)

end Launch

end LinearArboricity.Dense.Template

/-! The interchanges in §5.3. All requested incidences are realized
by an actual edge partition of the graph between layers. Every changed
edge retains a witness for the next component argument. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P Q : Finset (Cell n)} {g : Job n → Label n}
  {r : Fin q → V → ℕ} {B : Book L r} {D : Plan f ω P B m μ δ}
  {R : Rotor D.polygons} {z : Triple (Requests L r) → Label n}
  {w : Arrow (Requests L r) → V} {p : Arrow (Requests L r) → Arrow (Requests L r)}

omit [NeZero n] in
lemma WalkInput.correspond (h : WalkInput D R Q z w p)
    (s : Arrow (Requests L r) → Pivot n) (y : Pivot n → Label n)
    (a) (ha : a ∈ arrows D.polygons) :
    Correspond (D.cursor R z w s y a).ink (D.atInk R z a)
      (D.cursor R z w s y (p a)).ink (D.atInk R z (p a)) := by
  rcases h.match_colors a ha with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨congrArg (f.placed ω).inks hr, congrArg (f.placed ω).inks hl⟩
  · exact Or.inr ⟨congrArg (f.placed ω).inks hr, congrArg (f.placed ω).inks hl⟩

theorem Schedule.render (S : Schedule H Q D R z w p) (h : WalkInput D R Q z w p)
    (ha : Available H f ω Q) :
    ∃ B' : Board q n, B'.Valid H f ω Q S.final.all ∧
      initialPivots H f ω Q ⊆ B'.patch.domain ∧
      ∀ v : V → Fin q → ℤ, B'.patch.effect f ω v =
        ∑ a ∈ arrows D.polygons, delta v (D.changeAt R z a) := by
  obtain ⟨B₀, hb, hi, hu, he⟩ := S.launch.render h.distinct ha S.opening
  obtain ⟨B₁, hb', hi', he'⟩ := S.walks.render ha (h.correspond _ _) hb hu
  refine ⟨B₁, hb', hi.trans hi', ?_⟩
  intro v
  rw [he', he, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sub_add_cancel _ _

structure Recolored (H : SimpleGraph V) (Q W : Finset (Cell n))
    (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (A : Board q n) : Prop where
  valid : A.Valid H f ω Q W
  changed : initialPivots H f ω Q ⊆ A.patch.domain
  effect : Implements D R z (colored H f ω (A.patch.total f ω))
  total : (W.card : ℝ) ≤ 30728384720 * μ * m ^ 2
  sparse : ∀ l, ((slice W l).card : ℝ) ≤ 280000000000 * δ * m

theorem Schedule.recolor {B : Book (strips H f ω) (required H f T I F ω g)}
    {D : Plan f ω P B m μ δ} {R : Rotor D.polygons}
    {z : Triple (Requests (strips H f ω) (required H f T I F ω g)) → Label n} {w p}
    (S : Schedule H Q D R z w p) (h : WalkInput D R Q z w p)
    (hc : Nat.Coprime n 30) (hr : Rerouted H f T I F ω m μ δ P g)
    (hb : Bounded f B m μ δ) (hs : RouteScale m μ δ) :
    ∃ A, Recolored H Q S.final.all D R z A := by
  have hq := D.chosen.extends_marks.trans h.sites.extends_marks
  obtain ⟨A, ha, hi, he⟩ := S.render h (hr.available hq)
  refine ⟨A, ha, hi, ?_, S.total h.sites hb, S.sparse hs⟩
  intro x i
  have hv : A.patch.domain ⊆ presentPivots H f ω :=
    fun s h => mem_presentPivots.mpr (ha.cert.inside s h)
  rw [Patch.difference hc hv, he]

end LinearArboricity.Dense.Template

/-! The precise degree conclusion of v44 §5.3 and the remaining task
of joining components in §5.4. The latter no longer depends on the
request bookkeeping. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P Q W : Finset (Cell n)} {g : Job n → Label n}
  {A : Board q n}

structure DegreeState (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n)
    (P Q W : Finset (Cell n)) (m : ℕ) (μ δ : ℝ) (A : Board q n) : Prop where
  subset : P ⊆ Q
  valid : A.Valid H f ω Q W
  changed : initialPivots H f ω Q ⊆ A.patch.domain
  degrees : ∀ x i, (colored H f ω (A.patch.total f ω) i).degree x = required H f T I F ω g i x
  total : (W.card : ℝ) ≤ 30728384720 * μ * m ^ 2
  sparse : ∀ l, ((slice W l).card : ℝ) ≤ 280000000000 * δ * m

lemma DegreeState.filled (h : DegreeState H f T I F ω g P Q W m μ δ A)
    {p : Fin q → V → V} (hp : Prepared H U T I p m n μ f F)
    (hr : Rerouted H f T I F ω m μ δ P g) (i : Fin q) (x : V) (hx : x ∈ U) :
    (F i).degree x + (internal H f T I F ω g i).degree x +
      (colored H f ω (A.patch.total f ω) i).degree x + weight (T i) (I i) x = 2 := by
  have he := hr.filled hp i x
  rw [if_pos hx] at he
  rw [h.degrees, required]
  omega

def ComponentMerging : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 100000000000000 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P Q W : Finset (Cell n)} {g : Job n → Label n} {A : Board q n},
      Prepared H U T I p m n μ f F → Rerouted H f T I F ω m μ δ P g → RouteScale m μ δ →
      DegreeState H f T I F ω g P Q W m μ δ A →
      ∃ C : Allocation q n,
        (∀ x i, (colored H f ω C i).degree x = required H f T I F ω g i x) ∧
        ∀ i, ∀ x ∈ U, 0 < (F i).degree x + (internal H f T I F ω g i).degree x +
          (colored H f ω C i).degree x → ∃ t ∈ T i,
            (F i ⊔ (internal H f T I F ω g i ⊔ colored H f ω C i)).Reachable x t

theorem interchanges_of_merging (h : ComponentMerging.{u}) : Interchanges.{u} := by
  obtain ⟨μ, δ, hμ, hs, hd, hd', hg, N, ha⟩ := h
  refine ⟨μ, δ, hμ, hs, hd, hd', hg, N, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P g B D R Q z w p' hpre hb hr hB hW hscale S
  obtain ⟨A, hA⟩ := S.recolor hW hpre.coprime hr hB hscale
  have hh : DegreeState H f T I F ω g P Q S.final.all m μ δ A :=
    ⟨D.chosen.extends_marks.trans hW.sites.extends_marks, hA.valid, hA.changed,
      (realizes_iff B _).mp ((D.effects R z _).mp hA.effect), hA.total, hA.sparse⟩
  obtain ⟨C, hC, hconn⟩ := ha hm hpre hr hscale hh
  exact ⟨colored H f ω C, colored_le H f ω C, colored_unique hpre.coprime H f ω C,
    (D.effects R z _).mpr ((realizes_iff B _).mpr hC), hconn⟩

theorem layouts_of_merging (h : ComponentMerging.{u}) : TemplateLayouts.{u} :=
  layouts_of_interchanges (interchanges_of_merging h)

theorem extension_of_merging (h : ComponentMerging.{u}) : DenseExtension.{u} :=
  extension_of_interchanges (interchanges_of_merging h)

end LinearArboricity.Dense.Template
