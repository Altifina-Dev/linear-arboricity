import LinearArboricity.DenseScoreAll

/-! Initial switches may carry zero, one or two walks. The requested
departure color determines the final color of each cross edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P : Finset (Cell n)} {L : Finset (StrandID n)}
    {E : Type*} {A : Finset E} {s : E → Pivot n} {d : E → Bool}
    {c : E → Change V q} {w : E → V} {u : Pivot n} {a : E} {e : Bool} {z : Label n}

noncomputable def launchExit (f : Frame U q n) (ω : Placement n) (c : E → Change V q)
    (w : E → V) (a : E) : Exit n := (site f (w a), (f.placed ω).inks (c a).toColor)

noncomputable def launchSide (A : Finset E) (s : E → Pivot n) (d : E → Bool)
    (u : Pivot n) (e : Bool) := (launchGroup A s u).filter fun a => d a = e

lemma mem_launchSide : a ∈ launchSide A s d u e ↔ (a ∈ A ∧ s a = u) ∧ d a = e := by
  simp [launchSide, launchGroup]

noncomputable def send (f : Frame U q n) (ω : Placement n) (A : Finset E)
    (s : E → Pivot n) (d : E → Bool) (c : E → Change V q) (u : Pivot n) (e : Bool) :=
  if h : (launchSide A s d u e).Nonempty then (c h.choose).toColor else u.paint f ω

def Different (f : Frame U q n) (ω : Placement n) (A : Finset E) (c : E → Change V q) :=
  ∀ a ∈ A, ((f.placed ω).inks (c a).fromColor).1 ≠ ((f.placed ω).inks (c a).toColor).1

namespace Launch

variable (h : Launch A H f ω Q c w s d)
include h

lemma ink (ha : a ∈ A) :
    (f.placed ω).inks (c a).fromColor = (s a).ink := by
  rw [← (h.names a ha).1, Pivot.paint, f.placed_paint]
  rfl

lemma target (ha : a ∈ A) :
    (s a).layer (!(d a)) = site f (w a) := by
  rw [← (h.names a ha).2.2, Pivot.site]

lemma diverse (hd : Different f ω A c) (u : Pivot n) :
    Diverse u (launchExits A s (launchExit f ω c w) u) := by
  constructor
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨ha', rfl⟩ := mem_filter.mp ha
    have hh := hd a ha'
    rw [h.ink ha'] at hh
    exact hh
  · intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    exact congrArg _ (show a = b from of_not_not fun hn =>
      (h.separate a ha b hb hn (ha'.trans hb'.symm)).2 he)

lemma side_singleton (ha : a ∈ launchSide A s d u e) : launchSide A s d u e = {a} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨ha, ?_⟩
  obtain ⟨⟨ha, ha'⟩, hd⟩ := mem_launchSide.mp ha
  intro b hb
  obtain ⟨⟨hb, hb'⟩, hd'⟩ := mem_launchSide.mp hb
  exact of_not_not fun hn => (h.separate b hb a ha hn (hb'.trans ha'.symm)).1 (hd'.trans hd.symm)

lemma permitted (hd : Different f ω A c)
    (hm : Guarded Q P L (u.other z).id)
    (hr : ∀ x ∈ launchExits A s (launchExit f ω c w) u, Guarded Q P L (resume ω u z x).id)
    (e : Bool) : Permitted f ω Q P L u z e (send f ω A s d c u e) := by
  unfold send
  split
  · rename_i hn
    obtain ⟨⟨ha, he⟩, hd'⟩ := mem_launchSide.mp hn.choose_spec
    let a := hn.choose
    have hi := hd a ha
    rw [h.ink ha, he] at hi
    have hl := h.target ha
    rw [he, hd'] at hl
    have hx := hr (launchExit f ω c w a) (by rw [← he]; exact self_exit ha)
    have hh := permit_arrival (f := f) hl hi hx
    change Permitted _ _ _ _ _ _ _ _ ((f.placed ω).inks.symm
      ((f.placed ω).inks (c a).toColor)) at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hh
  · exact permitted_self hm e

end Launch

end LinearArboricity.Dense.Template

/-! The initial interchanges realize each requested change less its
unpaid change at the arrival vertex. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q : Finset (Cell n)}
    {E : Type*} {A : Finset E} {s : E → Pivot n} {d : E → Bool}
    {c : E → Change V q} {w : E → V} {u : Pivot n} {a : E} {e : Bool} {z : Pivot n → Label n}

noncomputable def unpaid (f : Frame U q n) (ω : Placement n) (c : E → Change V q)
    (w : E → V) (s : E → Pivot n) (z : Pivot n → Label n)
    (p : V → Fin q → ℤ) (a : E) :=
  delta p (c a) - debt f ω p (resume ω (s a) (z (s a)) (launchExit f ω c w a))
    ((f.placed ω).inks (c a).fromColor)

lemma inkPaint_inks (f : Frame U q n) (ω : Placement n) (i : Fin q) :
    inkPaint f ω ((f.placed ω).inks i) = i := (f.placed ω).inks.symm_apply_apply _

namespace Launch

variable (h : Launch A H f ω Q c w s d)
include h

lemma transfer (ha : a ∈ A) (z : Pivot n → Label n) (p : V → Fin q → ℤ) :
    (s a).shift (z (s a)) f ω p (d a) (c a).toColor = unpaid f ω c w s z p a := by
  have ht := h.target ha
  have he := crossing ht ((f.placed ω).inks (c a).toColor) f ω (z (s a))
  rw [Pivot.shift, he, (h.names a ha).2.1, (h.names a ha).1, unpaid, delta, debt, inkPaint_inks]
  simp only [launchExit, resume, inkPaint_inks]
  ring

lemma side_effect (u : Pivot n) (e : Bool) (z : Pivot n → Label n) (p : V → Fin q → ℤ) :
    u.shift (z u) f ω p e (send f ω A s d c u e) =
      ∑ a ∈ launchSide A s d u e, unpaid f ω c w s z p a := by
  unfold send
  split
  · rename_i hn
    conv_rhs => rw [h.side_singleton hn.choose_spec, sum_singleton]
    rw [← h.transfer
      (mem_launchSide.mp hn.choose_spec).1.1]
    have hh := mem_launchSide.mp hn.choose_spec
    rw [hh.1.2, hh.2]
  · rename_i hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, Pivot.shift_self]

lemma start_effect (hrow : u.row.1 ≠ (z u).1) (p : V → Fin q → ℤ) :
    (u.swap (z u) f ω (send f ω A s d c u)).effect f ω p =
      ∑ a ∈ launchGroup A s u, unpaid f ω c w s z p a := by
  rw [Pivot.swap_effect hrow, h.side_effect, h.side_effect]
  have hh := sum_fiberwise (launchGroup A s u) d (unpaid f ω c w s z p)
  rw [← hh]
  simp [launchSide, add_comm]

end Launch

end LinearArboricity.Dense.Template

/-! Initial switches can be applied in any order. Occupied cells and
the markings made by already applied switches together form the set
to avoid in the induction. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P R : Finset (Cell n)} {M : WalkMarks n}
    {Z : Pivot n → Finset (Exit n)} {z : Pivot n → Label n}
    {B : Board q n} {L : Finset (StrandID n)} {a : StrandID n} {S T : Finset (Pivot n)}
    {t : ℕ} {s : Pivot n}

noncomputable def reservations (Q : Finset (Cell n)) (ω : Placement n)
    (Z : Pivot n → Finset (Exit n)) (z : Pivot n → Label n) (S : Finset (Pivot n)) :=
  Q ∪ S.biUnion fun s => newly ω s (z s) (Z s)

lemma reserve_insert :
    reservations Q ω Z z (insert s S) = reservations Q ω Z z S ∪ newly ω s (z s) (Z s) := by
  rw [reservations, biUnion_insert, union_comm (newly _ _ _ _), ← union_assoc]
  rfl

lemma Begun.reservations_subset (h : Begun Q T t ω Z M z) (hs : S ⊆ T) :
    reservations Q ω Z z S ⊆ M.all := by
  refine union_subset h.bounds.init ?_
  intro x hx
  obtain ⟨s, h₁, h₂⟩ := mem_biUnion.mp hx
  exact h.occupied _ (hs h₁) h₂

lemma Begun.unused (h : Begun Q T t ω Z M z) (hs : S ⊆ T)
    (hu : s ∈ T) (hn : s ∉ S) :
    Disjoint (newly ω s (z s) (Z s)) (reservations Q ω Z z S) := by
  refine disjoint_union_right.mpr ⟨h.fresh _ hu, disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨u, h₁, h₂⟩ := mem_biUnion.mp hx'
  exact disjoint_left.mp (h.separate s hu u (hs h₁) (fun he => hn (he.symm ▸ h₁))) hx h₂

lemma Guarded.mono (h : Guarded Q P L a) (hp : P ⊆ R) : Guarded Q R L a :=
  ⟨h.1, fun b hb => ⟨sdiff_subset_sdiff hp (Subset.refl _) (h.2 b hb).1, (h.2 b hb).2⟩⟩

lemma Board.Ready.mono (h : B.Ready Q P a) (hp : P ⊆ R) : B.Ready Q R a :=
  ⟨h.1.mono hp, h.2⟩

lemma Board.Valid.mono (h : B.Valid H f ω Q P) (hp : P ⊆ R) : B.Valid H f ω Q R := by
  refine ⟨h.subset.trans hp, ⟨?_, h.cert.inside, h.cert.used, h.cert.single, h.cert.changes, ?_⟩⟩
  · intro a ha
    exact sdiff_subset_sdiff hp (Subset.refl _) (h.cert.tracked a ha)
  · intro s hs
    exact (h.cert.witness s hs).extend (Subset.refl _) (fun _ hg => hg.mono hp)

def Covers (Q : Finset (Cell n)) (X : Patch q n) (S : Finset (Pivot n)) :=
  S ⊆ X.domain ∧ ∀ s ∈ X.domain, s.2.2 ∈ Q → s ∈ S

lemma Covers.add {X : Patch q n} {g : Bool → Fin q} (h : Covers Q X S)
    (hu : s.row.1 ≠ (z s).1) (hd : Disjoint (s.extra (z s)) Q) :
    Covers Q (X.add (s.swap (z s) f ω g)) (insert s S) := by
  refine ⟨insert_subset ?_ (h.1.trans subset_union_left), ?_⟩
  · exact mem_union_right _ (mem_insert_self _ _)
  · intro a ha hq
    rcases mem_union.mp ha with ha | ha
    · exact mem_insert_of_mem (h.2 _ ha hq)
    rcases Pivot.square_mem hu ha with hh | ⟨_, hh⟩
    · exact mem_insert.mpr (Or.inl hh)
    exact False.elim (disjoint_left.mp hd hh hq)

end LinearArboricity.Dense.Template

/-! Applying one initial switch to the current allocation, including
the cross edges of both requests when the center is shared. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {Q P : Finset (Cell n)} {M : WalkMarks n}
    {E : Type*} {A : Finset E} {s : E → Pivot n} {d : E → Bool}
    {c : E → Change V q} {w : E → V} {B : Board q n} {S : Finset (Pivot n)}
    {u : Pivot n} {z : Pivot n → Label n}

def waiting (B : Board q n) (Q P : Finset (Cell n)) (ω : Placement n)
    (z : Pivot n → Label n) (Z : Pivot n → Finset (Exit n)) (S : Finset (Pivot n)) :=
  ∀ s ∈ S, ∀ e ∈ Z s, B.Ready Q P (resume ω s (z s) e).id

theorem Launch.apply_one (h : Launch A H f ω Q c w s d) (hd : Different f ω A c)
    (ha : Available H f ω Q) (hu : u ∈ initialPivots H f ω Q) (hn : u ∉ S)
    (hy : u.row.1 ≠ (z u).1)
    (hb : B.Valid H f ω Q P) (hc : Covers Q B.patch S)
    (hw : waiting B Q P ω z (launchExits A s (launchExit f ω c w)) S)
    (hf : Disjoint (newly ω u (z u) (launchExits A s (launchExit f ω c w) u)) P) :
    let Z := launchExits A s (launchExit f ω c w)
    let R := P ∪ newly ω u (z u) (Z u)
    ∃ B' : Board q n, B'.Valid H f ω Q R ∧ Covers Q B'.patch (insert u S) ∧
      waiting B' Q R ω z Z (insert u S) ∧
      ∀ p : V → Fin q → ℤ, B'.patch.effect f ω p = B.patch.effect f ω p +
        ∑ a ∈ launchGroup A s u, unpaid f ω c w s z p a := by
  let Z := launchExits A s (launchExit f ω c w)
  let G := advanceGrant ω u (z u) (Z u)
  let Y := u.swap (z u) f ω (send f ω A s d c u)
  obtain ⟨hq, hp⟩ := mem_initialPivots.mp hu
  have hdiv := h.diverse hd u
  have hg := hdiv.valid hy ω
  have hm : (u.other (z u)).id ∈ G.guard := mem_union_left _ (mem_singleton_self _)
  have he (x) (hx : x ∈ Z u) : (resume ω u (z u) x).id ∈ G.guard :=
    mem_union_right _ (mem_image_of_mem _ hx)
  have hy' : Certified H f ω Q (P ∪ newly ω u (z u) (Z u)) (B.used ∪ G.use) Y :=
    Pivot.certified ha (hg.track hb.cert.tracked hb.subset hf) hp (Or.inl hq) hy
      (subset_union_left.trans subset_union_right)
      (h.permitted hd (hg.new hb.cert.tracked hb.subset hf hm)
        (fun _ hx => hg.new hb.cert.tracked hb.subset hf (he _ hx)))
  have hr : Disjoint (u.extra (z u)) P := hf.mono_left subset_union_left
  have hi : Compatible Q B.patch Y :=
    Compatible.square hy hb.cert hb.subset hr (Or.inl ⟨hq, fun hh => hn (hc.2 _ hh hq)⟩)
  refine ⟨B.add G Y, hb.add hg hf hy' hi, hc.add hy (hr.mono_right hb.subset), ?_, ?_⟩
  · intro a ha x hx
    rcases mem_insert.mp ha with rfl | ha
    · refine hb.ready hg hf (he _ hx) ?_
      intro t ht ht'
      have ht₁ := congrArg (fun r : StrandID n => r.1) ht'
      rcases Pivot.square_mem hy ht with rfl | ⟨ht₂, _⟩
      · exact hdiv.1 _ hx ht₁
      · exact hdiv.1 _ hx (ht₂.symm.trans ht₁)
    · have hh := hw _ ha x hx
      obtain ⟨hp', hq'⟩ := mem_sdiff.mp (hh.marked hb)
      refine hh.add hg hf (Untouched.square hy ?_ (disjoint_right.mp hr hp'))
      intro he'
      apply hq'
      rw [← he']
      exact hq
  · intro p
    exact (Patch.effect_add hi.disjoint p).trans
      (congrArg (B.patch.effect f ω p + ·) (h.start_effect hy p))

end LinearArboricity.Dense.Template
