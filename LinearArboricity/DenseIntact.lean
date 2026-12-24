import LinearArboricity.DenseDegrees

/-! Four consecutive intact steps can always be taken at one of
the two ends of a strand in the proof of v44 §5.4. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {a : StrandID n} {i : Fin q}
    {C : Allocation q n} {J : Fin q → SimpleGraph V} {W : Finset (Cell n)}
    {x y : V} {k l : Layer}

namespace StrandID

def pivot (a : StrandID n) (k : Fin 21) : Pivot n := (a.1, k, a.2)

noncomputable def vertex (a : StrandID n) (f : Frame U q n) (ω : Placement n) (k : Layer) :=
  strand f ω a.1 a.2.1 a.2.2 k

noncomputable def paint (a : StrandID n) (f : Frame U q n) (ω : Placement n) :=
  f.paint ω a.1 a.2.1

def Intact (a : StrandID n) (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (C : Allocation q n) (k : Fin 21) :=
  (a.pivot k).present H f ω ∧ C (a.pivot k) = a.paint f ω

lemma intact_adj {k : Fin 21} (h : a.Intact H f ω C k) :
    (colored H f ω C (a.paint f ω)).Adj (a.vertex f ω k.castSucc) (a.vertex f ω k.succ) :=
  ⟨a.pivot k, h.1, h.2, false, rfl, rfl⟩

lemma between (hkl : k ≤ l) (h : ∀ s : Fin 21, k.val ≤ s.val → s.val < l.val → a.Intact H f ω C s) :
    (colored H f ω C (a.paint f ω)).Reachable (a.vertex f ω k) (a.vertex f ω l) := by
  induction l using Fin.induction with
  | zero =>
    have : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero hkl)
    subst k
    exact .rfl
  | succ j ih =>
    by_cases he : k = j.succ
    · subst k
      exact .rfl
    have hu : k ≤ j.castSucc := by
      change k.val ≤ j.val
      change k.val ≤ j.val + 1 at hkl
      have hn : k.val ≠ j.val + 1 := fun h => he (Fin.ext h)
      omega
    exact (ih hu (fun s hs h' => h s hs (Nat.lt_succ_of_lt h'))).trans
      (intact_adj (h j hu (Nat.lt_succ_self _))).reachable

def band (d : Bool) (k : Fin 21) := if d then 17 ≤ k.val else k.val < 4

def EndRun (a : StrandID n) (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (C : Allocation q n) (d : Bool) := ∀ k, band d k → a.Intact H f ω C k

end StrandID

def HasRun (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) (C : Allocation q n)
    (W : Finset (Cell n)) (J : Fin q → SimpleGraph V) (i : Fin q) (x : V) :=
  ∃ (a : StrandID n) (d : Bool), a.2 ∈ W ∧ a.paint f ω = i ∧ a.EndRun H f ω C d ∧
    (J i).Reachable x (a.vertex f ω (stop d))

lemma HasRun.move (h : HasRun H f ω C W J i x) (hxy : (J i).Reachable y x) :
    HasRun H f ω C W J i y := by
  obtain ⟨a, d, hm, hi, hr, hx⟩ := h
  exact ⟨a, d, hm, hi, hr, hxy.trans hx⟩

lemma HasRun.lower (h : colored H f ω C i ≤ J i) (hm : a.2 ∈ W) (hi : a.paint f ω = i)
    (hk : 4 ≤ k.val) (hs : ∀ s : Fin 21, s.val < k.val → a.Intact H f ω C s) :
    HasRun H f ω C W J i (a.vertex f ω k) := by
  subst i
  exact ⟨a, false, hm, rfl, fun s hb => hs s (lt_of_lt_of_le hb hk),
    ((a.between (k := 0) (l := k) (Nat.zero_le _) (fun s _ hh => hs s hh)).symm.mono h)⟩

lemma HasRun.upper (h : colored H f ω C i ≤ J i) (hm : a.2 ∈ W) (hi : a.paint f ω = i)
    (hk : k.val ≤ 17) (hs : ∀ s : Fin 21, k.val ≤ s.val → a.Intact H f ω C s) :
    HasRun H f ω C W J i (a.vertex f ω k) := by
  subst i
  exact ⟨a, true, hm, rfl, fun s hb => hs s (le_trans hk hb),
    (a.between (k := k) (l := 21) (Nat.le_of_lt_succ k.isLt) (fun s hh _ => hs s hh)).mono h⟩

end LinearArboricity.Dense.Template

/-! A strand used on at most one step can always be followed to one
of its two end matchings. A protected partner there is fully intact. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {a b : StrandID n} {s : Pivot n}
    {Q P W : Finset (Cell n)} {A : Board q n} {k : Layer}
    {F J : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n}

def StrandID.partner (a : StrandID n) (d : Bool) : StrandID n :=
  (a.1, a.2.1, if d then lastRow a.2.1 a.2.2 else rho a.2.1 a.2.2)

omit [Fintype V] [NeZero n] in
lemma StrandID.partner_vertex (a : StrandID n) (d : Bool) :
    (a.partner d).vertex f ω (stop d) = oppositeEnd f ω a.1 a.2.1 a.2.2 d := by
  cases d
  · rfl
  · change f.vertex _ _ _ (column a.2.1 (lastRow a.2.1 a.2.2)) = _
    rw [lastRow, column_row]
    rfl

lemma StrandID.mate (h : Clean H f T I F ω a.1 a.2.1 a.2.2) (d : Bool) :
    Mate a (a.partner d) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro he
    have hh := a.partner_vertex (f := f) (ω := ω) d
    rw [he] at hh
    exact (h.tip (fun _ => (false, 0)) d).ne hh
  · cases d
    · exact Or.inl rfl
    · exact Or.inr rfl

omit [Fintype V] [NeZero n] in
lemma untouched_intact (ha : Available H f ω Q)
    (hn : a.2 ∉ Q) {k : Fin 21} (hk : a.pivot k ∉ A.patch.domain) :
    a.Intact H f ω (A.patch.total f ω) k := by
  refine ⟨ha _ hn, ?_⟩
  rw [Patch.total, if_neg hk]
  rfl

omit [Fintype V] [NeZero n] in
lemma Board.Valid.other (hb : A.Valid H f ω Q W) (ha : Available H f ω Q)
    (hs : s ∈ A.patch.domain) (hq : s.2.2 ∉ Q) {k : Fin 21} (hk : k ≠ s.2.1) :
    s.id.Intact H f ω (A.patch.total f ω) k := by
  refine untouched_intact ha hq (fun he => hk ?_)
  exact congrArg (fun t : Pivot n => t.2.1) (hb.cert.single _ he _ hs rfl hq)

omit [Fintype V] [NeZero n] in
lemma Board.Valid.to_end (hb : A.Valid H f ω Q W) (ha : Available H f ω Q)
    (hn : a.2 ∉ Q) (k : Layer) :
    ∃ d, (colored H f ω (A.patch.total f ω) (a.paint f ω)).Reachable (a.vertex f ω k)
      (a.vertex f ω (stop d)) := by
  by_cases hh : ∀ s : Fin 21, s.val < k.val → a.pivot s ∉ A.patch.domain
  · exact ⟨false, (StrandID.between (k := 0) (l := k) (Nat.zero_le _) (fun s _ hs =>
      untouched_intact ha hn (hh s hs))).symm⟩
  push Not at hh
  obtain ⟨u, hu, he⟩ := hh
  refine ⟨true, StrandID.between (k := k) (l := 21) (Nat.le_of_lt_succ k.isLt) ?_⟩
  intro s hs _
  exact hb.other ha he hn (show s ≠ u by omega)

omit [Fintype V] [NeZero n] in
lemma Board.Valid.guard_intact (hb : A.Valid H f ω Q W) (ha : Available H f ω Q)
    (hg : Guarded Q W A.used a) (hm : Mate a b) (k : Fin 21) :
    b.Intact H f ω (A.patch.total f ω) k := by
  obtain ⟨h₁, h₂⟩ := hg.2 b hm
  have hn := (mem_sdiff.mp h₁).2
  exact untouched_intact ha hn (fun h => h₂ ((hb.cert.used _ h).resolve_left hn))

theorem Board.Valid.guard_run (hb : A.Valid H f ω Q W)
    (hr : Rerouted H f T I F ω m μ δ P g) (hq : P ⊆ Q)
    (hj : colored H f ω (A.patch.total f ω) (a.paint f ω) ≤ J (a.paint f ω))
    (hi : internal H f T I F ω g (a.paint f ω) ≤ J (a.paint f ω))
    (hg : Guarded Q W A.used a) (k : Layer) :
    HasRun H f ω (A.patch.total f ω) W J (a.paint f ω) (a.vertex f ω k) := by
  have ha := hr.available hq
  have hn := (mem_sdiff.mp (hb.cert.tracked _ hg.1)).2
  have hc : Clean H f T I F ω a.1 a.2.1 a.2.2 :=
    clean_of_available (x := a.2) (fun h => hn (hq (hr.covers h))) _
  obtain ⟨d, hd⟩ := hb.to_end ha hn k
  have hm := StrandID.mate hc d
  refine ⟨a.partner d, d, (mem_sdiff.mp (hg.2 _ hm).1).1, rfl,
    fun s _ => hb.guard_intact ha hg hm s, (hd.mono hj).trans ?_⟩
  rw [a.partner_vertex]
  exact (hi (hc.tip g d)).reachable

end LinearArboricity.Dense.Template

/-! Claim on intact runs in components containing a changed edge.
For the auxiliary color one of the two cross strands gives four
steps on its own. For the other changes we use a protected partner. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {a : StrandID n} {s : Pivot n}
    {Q P W : Finset (Cell n)} {A : Board q n} {i : Fin q}
    {F J : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {g : Job n → Label n}
    {C : Allocation q n} {x y : V}

omit [Fintype V] [NeZero n] in
lemma Board.Valid.across_run (hb : A.Valid H f ω Q W) (ha : Available H f ω Q)
    (hj : colored H f ω (A.patch.total f ω) i ≤ J i)
    (h : Across f ω Q A.patch s i) :
    ∃ d, HasRun H f ω (A.patch.total f ω) W J i (s.vertex f ω d) := by
  by_cases hh : 4 ≤ s.2.1.val
  · obtain ⟨t, ht, hq, hk, hi, he⟩ := h false
    refine ⟨false, ?_⟩
    rw [← he]
    refine HasRun.lower (a := t.id) (k := t.2.1.castSucc) hj (hb.cert.marked hb.subset ht) hi
      (by rw [hk]; exact hh) ?_
    intro u hu
    exact hb.other ha ht hq (by change u.val < t.2.1.val at hu; omega)
  · obtain ⟨t, ht, hq, hk, hi, he⟩ := h true
    refine ⟨true, ?_⟩
    rw [← he]
    refine HasRun.upper (a := t.id) (k := t.2.1.succ) hj (hb.cert.marked hb.subset ht) hi
      (by change t.2.1.val + 1 ≤ 17; rw [hk]; omega) ?_
    intro u hu
    exact hb.other ha ht hq (by change t.2.1.val + 1 ≤ u.val at hu; omega)

lemma Board.Valid.witness_run (hb : A.Valid H f ω Q W)
    (hr : Rerouted H f T I F ω m μ δ P g) (hq : P ⊆ Q)
    (hj : colored H f ω (A.patch.total f ω) i ≤ J i)
    (hi : internal H f T I F ω g i ≤ J i) (hs : s ∈ A.patch.domain)
    (he : A.patch.assign s = i) :
    ∃ d, HasRun H f ω (A.patch.total f ω) W J i (s.vertex f ω d) := by
  have hh := hb.cert.witness s hs
  rw [he] at hh
  rcases hh with ⟨d, b, k, hg, hcol, hx⟩ | hac
  · clear he
    subst i
    refine ⟨d, ?_⟩
    rw [← hx]
    exact hb.guard_run hr hq hj hi hg k
  · exact hb.across_run (hr.available hq) hj hac

theorem Board.Valid.changed_run (hb : A.Valid H f ω Q W)
    (hr : Rerouted H f T I F ω m μ δ P g) (hq : P ⊆ Q)
    (hj : colored H f ω (A.patch.total f ω) i ≤ J i)
    (hi : internal H f T I F ω g i ≤ J i)
    (hs : s ∈ A.patch.domain) (he : A.patch.total f ω s = i) (d : Bool) :
    HasRun H f ω (A.patch.total f ω) W J i (s.vertex f ω d) := by
  have he' := he
  rw [Patch.total, if_pos hs] at he'
  obtain ⟨e, h⟩ := hb.witness_run hr hq hj hi hs he'
  by_cases hd : e = d
  · rwa [hd] at h
  have hx : e = !d := by cases e <;> cases d <;> simp_all
  rw [hx] at h
  exact h.move (hj ⟨s, hb.cert.inside _ hs, he, d, rfl, rfl⟩).reachable

end LinearArboricity.Dense.Template
