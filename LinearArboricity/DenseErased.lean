import LinearArboricity.DensePairChoice

/-! Edges of the end matchings that are present in H and incident with a
special pair. They are indexed once, using an arbitrary order on labels. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

abbrev Job (n : ℕ) := Layer × Label n × Label n

def home (k : Layer) : Batch := ⟨k.val % 11, Nat.mod_lt _ (by decide)⟩
def target (k : Layer) : Batch := if home k = 0 then 1 else 0
noncomputable def direction (k : Layer) (j : Batch) : Bool := parity ((order j).symm k)
noncomputable def side (k : Layer) : Bool := direction k (home k)

lemma target_ne (k : Layer) : target k ≠ home k := by
  unfold target
  split
  · rename_i h
    rw [h]
    decide
  · exact Ne.symm ‹_›

lemma target_internal (k : Layer) :
    (order (target k)).symm k ≠ 0 ∧ (order (target k)).symm k ≠ 21 := by
  rw [← not_or, ← position_end]
  exact fun h => target_ne k (Fin.ext h.symm)

lemma home_stop (k : Layer) : layer (home k) (stop (side k)) = k := by
  have he : stop (side k) = (order (home k)).symm k := by
    unfold side direction
    rcases (position_end (home k) k).mp rfl with h | h <;> rw [h] <;> rfl
  rw [he]
  exact (order (home k)).apply_symm_apply _

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
  {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {μ : ℝ} {f : Frame U q n} {ω : Placement n}

noncomputable def old (e : Job n) (b : Bool) : Label n :=
  if b then across (side e.1) e.2.1 e.2.2 else e.2.2

omit [NeZero n] in
lemma old_other (e : Job n) (b : Bool) :
    across (side e.1) e.2.1 (old e b) = old e (!b) := by
  cases b <;> cases hs : side e.1 <;> simp [old, hs, across]

noncomputable def endVertex (f : Frame U q n) (ω : Placement n) (e : Job n) (b : Bool) : V :=
  f.vertex ω (home e.1) e.1 (old e b)

noncomputable def original (f : Frame U q n) (ω : Placement n) (e : Job n) : Fin q :=
  f.paint ω (home e.1) e.2.1

def oriented (e : Job n) : Prop :=
  Fintype.equivFin _ (old e false) < Fintype.equivFin _ (old e true)

def Erased (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (e : Job n) : Prop :=
  oriented e ∧ H.Adj (endVertex f ω e false) (endVertex f ω e true) ∧
    ∃ b, endVertex f ω e b ∈ special U (U \ f.layers) T I F (original f ω e)

noncomputable def jobs (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) : Finset (Job n) :=
  univ.filter (Erased H f T I F ω)

@[simp] lemma mem_jobs {e : Job n} :
    e ∈ jobs H f T I F ω ↔ Erased H f T I F ω e := by simp [jobs]

noncomputable def translate (ω : Placement n) (k : Layer) : Equiv.Perm (Label n) :=
  (ω (home k, some k)).trans (ω (target k, some k)).symm

noncomputable def request (ω : Placement n) (e : Job n) (b : Bool) : Line n :=
  (some (direction e.1 (target e.1)), translate ω e.1 (old e b))

omit [NeZero n] [Fintype V] in
lemma request_vertex (f : Frame U q n) (ω : Placement n) (e : Job n) (b : Bool) :
    f.vertex ω (target e.1) e.1 (request ω e b).2 = endVertex f ω e b := by
  simp [request, translate, endVertex, Frame.vertex]

omit [NeZero n] in
lemma tag_entry (d : Bool) (x c : Label n) : tag d c (axis false (some d, x) c) = x := by
  cases d <;> simp [tag, axis]

lemma Erased.mark {e : Job n} (he : Erased H f T I F ω e) (b : Bool) :
    e.2.1 ∈ initialMarks H f T I F ω (home e.1) (some (side e.1), old e b) := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hc
  change Clean H f T I F ω (home e.1) e.2.1 _ at hc
  have h1 := hc.1 (stop (side e.1))
  have h2 := (hc.2.2 (side e.1)).1
  have hp (d : Bool) : parity (stop d) = d := by cases d <;> rfl
  simp only [hp, tag_entry, home_stop] at h1
  simp only [tag_entry, home_stop, old_other] at h2
  obtain ⟨d, hd⟩ := he.2.2
  have : d = b ∨ d = !b := by cases d <;> cases b <;> decide
  rcases this with rfl | rfl
  · exact h1 hd
  · exact h2 hd

lemma oriented_unique {e f : Job n} (he : oriented e) (hf : oriented f)
    (hk : e.1 = f.1) (hc : e.2.1 = f.2.1) {b d : Bool} (hx : old e b = old f d) : e = f := by
  have ho : old e (!b) = old f (!d) := by rw [← old_other, ← old_other, hk, hc, hx]
  unfold oriented at he hf
  cases b <;> cases d
  · exact Prod.ext hk (Prod.ext hc hx)
  · change old e true = old f false at ho
    rw [hx, ho] at he
    exact False.elim (he.not_ge hf.le)
  · change old e false = old f true at ho
    rw [hx, ho] at he
    exact False.elim (he.not_ge hf.le)
  · exact Prod.ext hk (Prod.ext hc ho)

end LinearArboricity.Dense.Template
