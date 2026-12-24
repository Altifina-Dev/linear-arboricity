import LinearArboricity.DenseReroute

/-! Every edge inside a physical layer is indexed by exactly one job.
The first label of its original color specifies the end matching. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q m n : ℕ} {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}

lemma place_layer {k l : Layer} {a b : Label n} (h : f.place k a = f.place l b) : k = l :=
  congrArg Prod.fst (f.coords.symm.injective (Subtype.ext h))

lemma origin_layer {e e' : Job n} {b b' : Bool} (h : endVertex f ω e b = endVertex f ω e' b') :
    e.1 = e'.1 := place_layer h

lemma origin_label {e e' : Job n} {b b' : Bool} (h : endVertex f ω e b = endVertex f ω e' b') :
    old e b = old e' b' := by
  have hk := origin_layer h
  unfold endVertex at h
  rw [hk] at h
  exact f.vertex_inj _ _ _ h

lemma paint_inj {j j' : Batch} {c c' : Label n} (h : f.paint ω j c = f.paint ω j' c') :
    j = j' ∧ c = c' := by
  have hh := congrArg (f.placed ω).inks h
  rw [f.placed_paint, f.placed_paint, Prod.mk.injEq] at hh
  exact hh

def sameLayer (f : Frame U q n) (x y : V) : Prop :=
  ∃ k a b, f.place k a = x ∧ f.place k b = y

def insideLayer (f : Frame U q n) (H : SimpleGraph V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ sameLayer f x y
  symm _ _ h := by
    obtain ⟨k, a, b, ha, hb⟩ := h.2
    exact ⟨h.1.symm, k, b, a, hb, ha⟩
  loopless _ h := h.1.ne rfl

lemma insideLayer_le (f : Frame U q n) (H : SimpleGraph V) : insideLayer f H ≤ interior H f.layers := by
  rintro _ _ ⟨h, k, a, b, rfl, rfl⟩
  exact ⟨h, f.place_mem _ _, f.place_mem _ _⟩

variable [NeZero n] {e e' : Job n} {b b' : Bool}

lemma across_unique (hc : Nat.Coprime n 30) (d : Bool) (x y : Label n) :
    ∃! c, across d c x = y := by
  cases d
  · exact rho_unique hc _ _
  · exact sigma_unique hc _ _

def Eligible (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) (e : Job n) : Prop :=
  oriented e ∧ H.Adj (endVertex f ω e false) (endVertex f ω e true)

lemma Eligible.adj (he : Eligible H f ω e) (b : Bool) :
    (insideLayer f H).Adj (endVertex f ω e b) (endVertex f ω e (!b)) := by
  refine ⟨?_, e.1, _, _, rfl, rfl⟩
  cases b
  · exact he.2
  · exact he.2.symm

lemma Eligible.unique (hc : Nat.Coprime n 30) (he : Eligible H f ω e) (he' : Eligible H f ω e')
    (hx : endVertex f ω e b = endVertex f ω e' b')
    (hy : endVertex f ω e (!b) = endVertex f ω e' (!b')) : e = e' := by
  have hk := origin_layer hx
  have hu := origin_label hx
  have hv := origin_label hy
  refine oriented_unique he.1 he'.1 hk ?_ hu
  refine (across_unique hc (side e'.1) (old e' b') (old e' (!b'))).unique ?_ (old_other e' b')
  rw [← hk, ← hu, ← hv]
  exact old_other _ _

lemma eligible_with {k : Layer} {c x y : Label n}
    (hc : across (side k) c x = y)
    (hxy : H.Adj (f.vertex ω (home k) k x) (f.vertex ω (home k) k y)) :
    ∃ e : Job n, Eligible H f ω e ∧ e.1 = k ∧ e.2.1 = c ∧
      ∃ b, old e b = x ∧ old e (!b) = y := by
  let r := Fintype.equivFin (Label n)
  have hn : r x ≠ r y := fun he => hxy.ne (congrArg _ (r.injective he))
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : old (k, c, x) true = y := hc
    refine ⟨(k, c, x), ⟨?_, ?_⟩, rfl, rfl, false, rfl, hh⟩
    · unfold oriented
      rw [hh]
      exact h
    · unfold endVertex
      rw [hh]
      exact hxy
  · have hh : old (k, c, y) true = x := by
      change across (side k) c y = x
      rw [← hc]
      cases side k <;> simp [across]
    refine ⟨(k, c, y), ⟨?_, ?_⟩, rfl, rfl, true, hh, rfl⟩
    · unfold oriented
      rw [hh]
      exact h
    · unfold endVertex
      rw [hh]
      exact hxy.symm

lemma insideLayer_eligible (hc : Nat.Coprime n 30) {x y : V}
    (h : (insideLayer f H).Adj x y) (ω : Placement n) :
    ∃ e, Eligible H f ω e ∧ ∃ b, endVertex f ω e b = x ∧ endVertex f ω e (!b) = y := by
  obtain ⟨hxy, k, a, b, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ := (ω (home k, some k)).surjective a
  obtain ⟨v, rfl⟩ := (ω (home k, some k)).surjective b
  obtain ⟨c, hcol, _⟩ := across_unique hc (side k) u v
  obtain ⟨e, he, hk, _, d, hu, hv⟩ := eligible_with (f := f) (ω := ω) hcol hxy
  exact ⟨e, he, d, by rw [endVertex, hu, hk]; rfl, by rw [endVertex, hv, hk]; rfl⟩

end LinearArboricity.Dense.Template
