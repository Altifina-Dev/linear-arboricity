import LinearArboricity.DenseTripleChoice

/-! Reserve the vertices of all triples one at a time. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {E : Type*} {n : ℕ} {B : Finset E} {R : E → Finset (Ink n)}
  {P Q : Finset (Cell n)} {t u w : ℕ} {ω : Placement n} {e : E} {z : Label n}
  {a : E → Label n}

structure Reserved (B : Finset E) (R : E → Finset (Ink n)) (ω : Placement n)
    (Q P : Finset (Cell n)) (t : ℕ) (a : E → Label n) : Prop where
  extends_marks : Q ⊆ P
  total : P.card ≤ Q.card + 3 * B.card
  cap : ∀ l, (slice P l).card ≤ t + 2 + 3 * fixedCount B R l
  chosen : ∀ e ∈ B, ∀ i ∈ R e, reserved ω (a e) i ∈ P \ Q
  separate : ∀ e ∈ B, ∀ f ∈ B, ∀ i ∈ R e, ∀ j ∈ R f,
    reserved ω (a e) i = reserved ω (a f) j → e = f

variable [NeZero n]

lemma Reserved.insert (h : Reserved B R ω Q P t a) (he : e ∉ B)
    (hD : (R e).card ≤ 3) (hz : Free P t ω (R e) z) :
    Reserved (insert e B) R ω Q (P ∪ (R e).image (reserved ω z)) t (Function.update a e z) := by
  have hp : P ⊆ P ∪ (R e).image (reserved ω z) := subset_union_left
  have hn (i) (hi : i ∈ R e) : reserved ω z i ∉ P := (allowed (hz i hi)).1
  have hg (f) (hf : f ∈ B) : Function.update a e z f = a f :=
    Function.update_of_ne (show f ≠ e from fun heq => he (heq ▸ hf)) _ _
  refine ⟨h.extends_marks.trans hp, ?_, free_cap he hD hz h.cap, ?_, ?_⟩
  · rw [card_insert_of_notMem he]
    refine (card_union_le _ _).trans ((Nat.add_le_add h.total (card_image_le.trans hD)).trans ?_)
    omega
  · intro f hf i hi
    rcases mem_insert.mp hf with hfe | hf'
    · subst f
      rw [Function.update_self]
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ hi),
        fun hh => hn i hi (h.extends_marks hh)⟩
    · rw [hg f hf']
      exact sdiff_subset_sdiff hp (Subset.refl _) (h.chosen f hf' i hi)
  · intro f hf k hk i hi j hj
    rcases mem_insert.mp hf with hfe | hf' <;> rcases mem_insert.mp hk with hke | hk'
    · exact fun _ => hfe.trans hke.symm
    · subst f
      rw [Function.update_self, hg k hk']
      exact fun heq => False.elim (hn i hi (heq.symm ▸ (mem_sdiff.mp (h.chosen k hk' j hj)).1))
    · subst k
      rw [Function.update_self, hg f hf']
      exact fun heq => False.elim (hn j hj (heq ▸ (mem_sdiff.mp (h.chosen f hf' i hi)).1))
    · rw [hg f hf', hg k hk']
      exact h.separate f hf' k hk' i hi j hj

theorem reserve_triples (ω : Placement n) (ht : 0 < t) (hQ : ∀ l, (slice Q l).card ≤ t)
    (hs : Q.card + 3 * B.card ≤ u * t)
    (hc : ∀ l, fixedCount B R l ≤ w) (hR : ∀ e ∈ B, (R e).card ≤ 3)
    (hw : 3 * (t + 2 + 3 * w + 2 * u) < 2 * n) :
    ∃ P a, Reserved B R ω Q P t a := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨Q, fun _ => (false, 0), Subset.refl _, by simp, ?_, by simp, by simp⟩
    intro l
    exact (hQ l).trans (by omega)
  | @insert e B he ih =>
    rw [card_insert_of_notMem he] at hs
    have hc' (l) := (fixedCount_mono (subset_insert e B) R l).trans (hc l)
    obtain ⟨P, a, ha⟩ := ih (by omega) hc' (fun f hf => hR _ (mem_insert_of_mem hf))
    have hD := hR e (mem_insert_self _ _)
    obtain ⟨z, hz⟩ := free_exists ω ht (P := P) (u := u) (w := w)
      (by have := ha.total; omega)
      (fun l => (ha.cap l).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc' l)) _))
      hw hD
    exact ⟨_, _, ha.insert he hD hz⟩

end LinearArboricity.Dense.Template
