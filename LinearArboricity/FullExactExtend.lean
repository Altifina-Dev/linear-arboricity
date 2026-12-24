import LinearArboricity.FullExactMissed

/-! The matching on precisely the allowed labels can also be presented
in the existing stage interface. The extra labels have no selected
triples. The bounds on all token controls stay unchanged. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {Q : I → SimpleGraph Y}

variable {m : ℕ} {a' : Fin m → I} {l' r' : Fin m → Y}
    {f : V → Bool} {P : Finset (Link V n)} {g : Fin n → Fin m}

omit [Fintype V] in
lemma missed_tokens_eq (S : Finset V) (f : V → Bool) (P : Finset (Link V n)) :
    (((S.image (Sum.inr : V → Point V n)).filter (free f)) \ P.biUnion vertices).card =
      (more P f S).card := by
  rw [← card_image_of_injective (more P f S) (Sum.inr_injective (α := Fin n))]
  congr 1
  ext y
  cases y with
  | inl j => simp
  | inr x =>
    simp only [mem_sdiff,mem_filter,free_end,mem_image,Sum.inr.injEq,exists_eq_right,
      more,leftOver]
    tauto

omit [Fintype V] in
lemma renumber_control (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V)
    (a : Fin n → I) (l r : Fin n → Y) (a' : Fin m → I) (l' r' : Fin m → Y)
    (f : V → Bool) (P : Finset (Link V n)) (g : Fin n → Fin m)
    (i : I) (z : ↥(verts (T i).J) ⊕ (Fin k × ↥(verts (T i).J)) ⊕ (Fin k × Bool)) :
    (activeControls (controls T R a' l' r') f ⟨i,.inr z⟩ \
      (renumber g P).biUnion vertices).card =
    (activeControls (controls T R a l r) f ⟨i,.inr z⟩ \ P.biUnion vertices).card := by
  rcases z with v|⟨c,u⟩|⟨c,w⟩ <;>
    simp only [activeControls,controls,missed_tokens_eq,more,renumber_left]

omit [Fintype V] [Fintype Y] in
lemma renumber_remainder (T : I → Payment.Task Y k)
    (R : I → Fin k → Y → Finset V) (i : I) :
    remainder T (renumber g P) R i = remainder T P R i := by
  have he : first (renumber g P) R i = first P R i :=
    funext fun _ ↦ renumber_first _ _ _
  rw [remainder,remainder,he]

/-- View the strict choice in a larger label space. No join or mark
changes. Only the unused labels are added. -/
theorem FilteredMatching.extend (h : FilteredMatching T M R d q t Q a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (fil : LabelFilter T M R d Q)
    (h' : Lists (eligible T M R d) a' l' r') (e : Reindex a l r a' l' r' g) :
    StageMatching T M R d q t a' l' r' f (renumber g P) := by
  have hp := e.retain h.subset
  refine ⟨h',h.toMarkedInputs,hp,renumber_matched e.inj h.matching,?_,?_⟩
  · rw [renumber_links]
    exact h.linear
  rintro ⟨i,u|z⟩
  · rw [missed_labels_eq]
    have hu := h'.skipped_le b hp (free_le _ _ _ _) i u
    rw [renumber_remainder] at hu
    refine le_trans (Nat.cast_le.mpr hu) ((h.local_loss fil s i u u.property).trans ?_)
    change 3*q/height d ≤ 2*(2*q)/height d
    exact div_le_div_of_nonneg_right (by linarith only [s.low,s.positive]) s.pos.le
  · rw [renumber_control T R a l r a' l' r' f P g i z]
    exact h.missed ⟨i,.inr z⟩

theorem FilteredMatching.stage [Fintype I] (h : FilteredMatching T M R d q t Q a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (fil : LabelFilter T M R d Q) :
    ∃ (m : ℕ) (a' : Fin m → I) (l' r' : Fin m → Y) (g : Fin n → Fin m),
      Reindex a l r a' l' r' g ∧ StageMatching T M R d q t a' l' r' f (renumber g P) := by
  obtain ⟨m,a',l',r',h'⟩ := labels (eligible T M R d)
  obtain ⟨g,e⟩ := h.toLists.reindex h' fil.sub
  exact ⟨m,a',l',r',g,e,h.extend b s fil h' e⟩

end LinearArboricity.Cycles.StageRanks
