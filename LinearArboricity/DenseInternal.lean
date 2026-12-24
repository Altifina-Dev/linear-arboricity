import LinearArboricity.DenseLayerJobs

/-! Edges within layers are a matching in every color. All their
endpoints are ordinary in the color assigned to the edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {e e' : Job n} {b b' : Bool}

noncomputable def assignedColor (H : SimpleGraph V) (f : Frame U q n)
    (T I : Fin q → Finset V) (F : Fin q → SimpleGraph V) (ω : Placement n)
    (g : Job n → Label n) (e : Job n) : Fin q :=
  if e ∈ jobs H f T I F ω then replacement f ω g e else original f ω e

lemma Rerouted.ordinary_color (hr : Rerouted H f T I F ω m μ δ P g)
    (he : Eligible H f ω e) (b : Bool) :
    endVertex f ω e b ∉ special U (U \ f.layers) T I F (assignedColor H f T I F ω g e) := by
  unfold assignedColor
  split
  · exact hr.ordinary ‹_› b
  · rename_i hn
    exact fun h => hn (mem_jobs.mpr ⟨he.1, he.2, b, h⟩)

lemma Rerouted.same_vertex (hr : Rerouted H f T I F ω m μ δ P g)
    (he : Eligible H f ω e) (he' : Eligible H f ω e')
    (hx : endVertex f ω e b = endVertex f ω e' b')
    (hc : assignedColor H f T I F ω g e = assignedColor H f T I F ω g e') : e = e' := by
  have hk := origin_layer hx
  have hl := origin_label hx
  unfold assignedColor at hc
  split_ifs at hc with ha hb hb
  · have hh : request ω e b = request ω e' b' := by rw [request, request, hk, hl]
    exact hr.separate e ha e' hb b b' (by rw [hh, (paint_inj hc).2])
  · have hh := (paint_inj hc).1
    rw [hk] at hh
    exact False.elim (target_ne _ hh)
  · have hh := (paint_inj hc).1
    rw [hk] at hh
    exact False.elim (target_ne _ hh.symm)
  · exact oriented_unique he.1 he'.1 hk (paint_inj hc).2 hl

def internal (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n) (i : Fin q) :
    SimpleGraph V where
  Adj x y := ∃ e, Eligible H f ω e ∧ assignedColor H f T I F ω g e = i ∧
    ∃ b, endVertex f ω e b = x ∧ endVertex f ω e (!b) = y
  symm _ _ h := by
    obtain ⟨e, he, hi, b, rfl, rfl⟩ := h
    exact ⟨e, he, hi, !b, rfl, by rw [Bool.not_not]⟩
  loopless x h := by
    obtain ⟨e, he, _, b, hx, hy⟩ := h
    exact (he.adj b).ne (hx.trans hy.symm)

lemma internal_le (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n) (i : Fin q) :
    internal H f T I F ω g i ≤ insideLayer f H := by
  rintro _ _ ⟨e, he, _, b, rfl, rfl⟩
  exact he.adj b

lemma Rerouted.avoids (hr : Rerouted H f T I F ω m μ δ P g)
    {i : Fin q} {x y : V} (h : (internal H f T I F ω g i).Adj x y) :
    x ∉ special U (U \ f.layers) T I F i := by
  obtain ⟨e, he, rfl, b, rfl, _⟩ := h
  exact hr.ordinary_color he b

lemma Rerouted.matching (hr : Rerouted H f T I F ω m μ δ P g) (i : Fin q) (x : V) :
    (internal H f T I F ω g i).degree x ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨e, he, hi, b, hx, rfl⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
  obtain ⟨e', he', hi', b', hx', rfl⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
  have heq := hx.trans hx'.symm
  have hee := hr.same_vertex he he' heq (hi.trans hi'.symm)
  subst e'
  cases b <;> cases b'
  · rfl
  · exact False.elim ((he.adj false).ne heq)
  · exact False.elim ((he.adj true).ne heq)
  · rfl

theorem Rerouted.partition (hr : Rerouted H f T I F ω m μ δ P g)
    (hc : Nat.Coprime n 30) :
    Partitions (insideLayer f H) (internal H f T I F ω g) := by
  refine ⟨fun i => ?_, internal_le _ _ _ _ _ _ _, fun x y => ⟨?_, ?_⟩⟩
  · have hd (x) := hr.matching i x
    have hu (x) := (hd x).trans (by decide : 1 ≤ 2)
    refine ⟨?_, hu⟩
    intro x y hw
    have := saturated hu hw .rfl
    have := hd x
    omega
  · intro h
    obtain ⟨e, he, b, hx, hy⟩ := insideLayer_eligible hc h ω
    refine ⟨assignedColor H f T I F ω g e, ⟨e, he, rfl, b, hx, hy⟩, ?_⟩
    rintro j ⟨e', he', hi, b', hx', hy'⟩
    rw [he.unique hc he' (hx.trans hx'.symm) (hy.trans hy'.symm), hi]
  · rintro ⟨i, hi, _⟩
    exact internal_le _ _ _ _ _ _ _ i hi

end LinearArboricity.Dense.Template
