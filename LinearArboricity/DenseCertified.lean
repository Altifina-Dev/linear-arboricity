import LinearArboricity.DenseGrants

/-! Witnesses for changed edges. An edge either meets a guarded
strand or has its two ends on the two cross strands, each changed
on just this step. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {i : Fin q} {x : V} {s : Pivot n}
    {Q P R : Finset (Cell n)} {L J : Finset (StrandID n)} {X Y : Patch q n}

def Leads (f : Frame U q n) (ω : Placement n) (Q P : Finset (Cell n))
    (L : Finset (StrandID n)) (x : V) (i : Fin q) :=
  ∃ (a : StrandID n) (k : Layer), Guarded Q P L a ∧
    f.paint ω a.1 a.2.1 = i ∧ strand f ω a.1 a.2.1 a.2.2 k = x

def Across (f : Frame U q n) (ω : Placement n) (Q : Finset (Cell n))
    (X : Patch q n) (s : Pivot n) (i : Fin q) :=
  ∀ d, ∃ t ∈ X.domain, t.2.2 ∉ Q ∧ t.2.1 = s.2.1 ∧ t.paint f ω = i ∧
    t.vertex f ω d = s.vertex f ω d

def Witnessed (f : Frame U q n) (ω : Placement n) (Q P : Finset (Cell n))
    (L : Finset (StrandID n)) (X : Patch q n) (s : Pivot n) (i : Fin q) :=
  (∃ d, Leads f ω Q P L (s.vertex f ω d) i) ∨ Across f ω Q X s i

lemma Witnessed.extend (h : Witnessed f ω Q P L X s i) (hx : X.domain ⊆ Y.domain)
    (hp : ∀ a, Guarded Q P L a → Guarded Q R J a) : Witnessed f ω Q R J Y s i := by
  rcases h with ⟨d, a, k, ha, hi, he⟩ | h
  · exact Or.inl ⟨d, a, k, hp _ ha, hi, he⟩
  refine Or.inr fun d => ?_
  obtain ⟨t, ht, hh⟩ := h d
  exact ⟨t, hx ht, hh⟩

def Single (Q : Finset (Cell n)) (X : Patch q n) :=
  ∀ s ∈ X.domain, ∀ t ∈ X.domain, s.id = t.id → s.2.2 ∉ Q → s = t

structure Certified (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (Q P : Finset (Cell n)) (L : Finset (StrandID n)) (X : Patch q n) : Prop where
  tracked : Tracked Q P L
  inside : ∀ s ∈ X.domain, s.present H f ω
  used : ∀ s ∈ X.domain, s.2.2 ∈ Q ∨ s.id ∈ L
  single : Single Q X
  changes : ∀ s ∈ X.domain, X.assign s ≠ s.paint f ω
  witness : ∀ s ∈ X.domain, Witnessed f ω Q P L X s (X.assign s)

lemma Certified.empty (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (Q : Finset (Cell n)) :
    Certified H f ω Q Q ∅ (Patch.empty f ω) := by
  constructor <;> simp [Tracked, Single, Patch.empty]

lemma Certified.extend (h : Certified H f ω Q P L X) {G : Grant n}
    (hg : G.Valid R) (hq : Q ⊆ P) (hd : Disjoint R P) :
    Certified H f ω Q (P ∪ R) (L ∪ G.use) X := by
  refine ⟨hg.track h.tracked hq hd, h.inside, ?_, h.single, h.changes, ?_⟩
  · intro s hs
    exact (h.used _ hs).imp_right (mem_union_left _)
  · intro s hs
    exact (h.witness _ hs).extend (Subset.refl _) (fun _ => hg.old hd)

lemma Certified.marked (h : Certified H f ω Q P L X) (hq : Q ⊆ P) (hs : s ∈ X.domain) :
    s.2.2 ∈ P :=
  (h.used _ hs).elim (fun h => hq h) (fun hi => (mem_sdiff.mp (h.tracked _ hi)).1)

def Compatible (Q : Finset (Cell n)) (X Y : Patch q n) :=
  ∀ s ∈ X.domain, ∀ t ∈ Y.domain, s.id = t.id → s.2.2 ∈ Q ∧ s ≠ t

lemma Compatible.disjoint (h : Compatible Q X Y) : Disjoint X.domain Y.domain :=
  disjoint_left.mpr fun _ hs ht => (h _ hs _ ht rfl).2 rfl

lemma Compatible.single (h : Compatible Q X Y) (hx : Single Q X) (hy : Single Q Y) :
    Single Q (X.add Y) := by
  intro s hs t ht he hn
  rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
  · exact hx _ hs _ ht he hn
  · exact False.elim (hn (h _ hs _ ht he).1)
  · have hh : t.id.2 ∈ Q := (h _ ht _ hs he.symm).1
    rw [← he] at hh
    exact False.elim (hn hh)
  · exact hy _ hs _ ht he hn

lemma Certified.add (hx : Certified H f ω Q P L X) (hy : Certified H f ω Q P L Y)
    (h : Compatible Q X Y) : Certified H f ω Q P L (X.add Y) := by
  refine ⟨hx.tracked, fun s hs => (mem_union.mp hs).elim (hx.inside s) (hy.inside s),
    fun s hs => (mem_union.mp hs).elim (hx.used s) (hy.used s), h.single hx.single hy.single,
    ?_, ?_⟩
  · intro s hs
    rcases mem_union.mp hs with hs | hs
    · rw [Patch.add_left hs]
      exact hx.changes s hs
    rw [Patch.add_right h.disjoint hs]
    exact hy.changes s hs
  · intro s hs
    rcases mem_union.mp hs with hs | hs
    · rw [Patch.add_left hs]
      exact (hx.witness _ hs).extend subset_union_left (fun _ hh => hh)
    rw [Patch.add_right h.disjoint hs]
    exact (hy.witness _ hs).extend subset_union_right (fun _ hh => hh)

end LinearArboricity.Dense.Template
