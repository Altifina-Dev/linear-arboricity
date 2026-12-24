import LinearArboricity.DensePhysical

/-! Claim 5.2 of v44. The complete graph on the 22 layers is partitioned
into connected linear forests. Each spans the vertex set. -/

open scoped Classical

namespace LinearArboricity.Dense.Template

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private lemma cross_unique {k l : Layer} (h : k ≠ l) (a b : Label n) :
    ∃! i : Ink n, (path i).Adj (k, a) (l, b) := by
  let j : Batch := ⟨(k.val + l.val) % 22 / 2, by omega⟩
  let c := if ((order j).symm k).val % 2 = 0 then color a b else color b a
  refine ⟨(j, c), (cross_adj h j c a b).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨j', c'⟩ hh
  obtain ⟨he, he'⟩ := (cross_adj h j' c' a b).mp hh
  have hj : j = j' := Fin.ext he
  subst j'
  exact Prod.ext rfl he'

private lemma inside_unique (hc : Nat.Coprime n 30) {a b : Label n} (hne : a ≠ b) (k : Layer) :
    ∃! i : Ink n, (path i).Adj (k, a) (k, b) := by
  let j : Batch := ⟨k.val % 11, Nat.mod_lt _ (by decide)⟩
  have hbatch (j' : Batch) (c' : Label n) (h : (path (j', c')).Adj (k, a) (k, b)) :
      j = j' := by
    apply Fin.ext
    apply (position_end j' k).mpr
    exact ((internal_adj hne j' c').mp h).imp And.left And.left
  rcases (position_end j k).mp rfl with he | he
  · obtain ⟨c, h, hu⟩ := rho_unique hc a b
    refine ⟨(j, c), (internal_adj hne j c).mpr (.inl ⟨he, h⟩), ?_⟩
    rintro ⟨j', c'⟩ hh
    have := hbatch j' c' hh
    subst j'
    have hh' := (internal_adj hne j c').mp hh
    rw [he] at hh'
    exact Prod.ext rfl (hu _ (hh'.resolve_right (by simp)).2)
  · obtain ⟨c, h, hu⟩ := sigma_unique hc a b
    refine ⟨(j, c), (internal_adj hne j c).mpr (.inr ⟨he, h⟩), ?_⟩
    rintro ⟨j', c'⟩ hh
    have := hbatch j' c' hh
    subst j'
    have hh' := (internal_adj hne j c').mp hh
    rw [he] at hh'
    exact Prod.ext rfl (hu _ (hh'.resolve_left (by simp)).2)

theorem unique_color (hc : Nat.Coprime n 30) {v w : Point n} (hne : v ≠ w) :
    ∃! i : Ink n, (path i).Adj v w := by
  obtain ⟨k, a⟩ := v
  obtain ⟨l, b⟩ := w
  by_cases h : k = l
  · subst l
    exact inside_unique hc (fun e => hne (Prod.ext rfl e)) k
  · exact cross_unique h a b

noncomputable def index (n : ℕ) [NeZero n] : Fin (11 * (2 * n)) ≃ Ink n :=
  Fintype.equivOfCardEq (by simp [Ink, Batch, Label, ZMod.card])

/-- The colors have their original batch and label, reindexed by Fin for
compatibility with the partition API. -/
theorem hamilton_partition (hc : Nat.Coprime n 30) :
    Partitions (⊤ : SimpleGraph (Point n)) (fun i => path (index n i)) ∧
    ∀ i, (path (index n i)).Connected := by
  refine ⟨⟨fun i => path_linear hc _, fun _ => le_top, ?_⟩, fun _ => path_connected hc _⟩
  intro v w
  constructor
  · intro h
    obtain ⟨c, hcol, hu⟩ := unique_color hc h.ne
    refine ⟨(index n).symm c, by simpa only [Equiv.apply_symm_apply], ?_⟩
    intro i hi
    apply (index n).injective
    rw [Equiv.apply_symm_apply]
    exact hu _ hi
  · rintro ⟨i, hi, _⟩
    exact hi.ne

end LinearArboricity.Dense.Template
