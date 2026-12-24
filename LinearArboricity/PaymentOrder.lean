import LinearArboricity.PaymentDensity

/-! The two orientations of the coarse remainder. After the last
split the kernel counts come from the corresponding branch, and
the complement counts come from the two fixed forward flags. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


open Potential

lemma last_branch {q l n : ℕ} {m : ℝ} {S : Finset V} {o : V → V → Bool}
    {L' M' : SimpleGraph V} {ks : List ℕ} {T E R : Finset (Sym2 V)}
    {C J : Type*} {μ : J → V → ℝ} {w : J → ℝ} {cat : Finset V → V → V → C}
    {F : Fin ks.length → Finset (Sym2 V)}
    (h : Splitting.History G H S d m a o cat μ w L M X l q ks n T E L' M' Y R F)
    (he : E = T ∩ kernelSet H S) :
    Branch G H M' S Y d n (l+ks.length) m a o R (R ∩ kernelSet H S) := by
  induction h with
  | stop _ _ h _ =>
    rw [he] at h
    exact h
  | @step L M X l k u ks s T E P B Z L' M' X' R J _ _ _ div _ _ ih =>
    rw [List.length_cons,show l + (ks.length + 1) = l + 1 + ks.length by omega]
    exact ih (by rw [he,← inter_assoc,inter_eq_left.mpr ((div.counts false).subset.trans
      sdiff_subset)])

variable {b : Setup V} {x : V}

noncomputable def inner (b : Setup V) := b.R ∩ kernelSet b.H b.S

lemma inner_rows (hX : X ⊆ ball b.G x (radius b.d)) :
    CoverRows (portion b.H (inner b)) X (outBound b.d b.ks.length b.n) := by
  have hh : b.H ≤ b.G \ (b.L₀ ⊔ b.M₀) := by
    rw [b.prepared.bundle.cover]
    exact le_sup_left
  have hb := last_branch b.ready.history (by
    symm
    refine inter_eq_right.mpr ?_
    intro e he
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp he).1)))
  rw [zero_add] at hb
  let T := portion b.H (inner b)
  refine ⟨ahead T X (b.a x),?_,?_⟩
  · intro v hv
    let row := rows b.G b.H b.d b.a (inner b) (x,v)
    have hu : (ahead T X (b.a x) v).image (fun y => s(v,y)) ⊆ row := by
      intro e he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨ha,lt⟩ := mem_filter.mp hy
      obtain ⟨ha,hv'⟩ := mem_inter.mp ha
      have ha' := (mem_neighborFinset _ _ _).mp ha
      letI : DecidableEq (Sym2 V) := rankDec
      exact mem_inter.mpr ⟨mem_out.mpr ⟨hX hv,y,hX hv',ha'.1,lt,rfl⟩,ha'.2⟩
    have hu' := card_le_card hu
    rw [card_image_of_injective] at hu'
    · exact (Nat.cast_le.mpr hu').trans (hb.orient _)
    · intro y z hyz
      rcases Sym2.eq_iff.mp hyz with h|h
      · exact h.2
      · exact h.2.trans h.1
  · intro u hu v hv he
    have hn : b.a x u ≠ b.a x v := fun h =>
      he.ne (b.opening.ranks.distinct x u (hX hu) v (hX hv) h)
    rcases lt_or_gt_of_ne hn with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,hv⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he.symm,hu⟩,h⟩)

lemma outer_rows (b : Setup V) (X : Finset V) :
    CoverRows (portion b.H (b.R \ inner b)) X (3/L2 b.d * b.n + 16) := by
  let T := portion b.H (b.R \ inner b)
  have ho := b.opening.order
  have hh := Coarse.ready_front b.ready b.prepared b.identity
    (by have := b.identity; have := b.transfer.cover.degree; omega) ho
  refine ⟨ahead T univ b.rank,?_,?_⟩
  · intro v _
    by_cases hn : v ∈ b.S
    · have he : ahead T univ b.rank v = ∅ := by
        ext u
        exact iff_of_false (fun hu => (not_lt_of_ge (ho.last u (mem_univ _) v hn))
          (mem_filter.mp hu).2) (notMem_empty _)
      rw [he,card_empty,Nat.cast_zero]
      have hp : (0:ℝ) < L2 b.d := exp_pos _
      positivity
    · exact hh.1 v hn
  · intro u _ v _ he
    have hn : b.rank u ≠ b.rank v := by
      intro hl
      have hu : u ∈ b.S := by
        by_contra ht
        exact he.ne (ho.strict u (mem_univ _) ht v (mem_univ _) hl)
      have hv : v ∈ b.S := by
        by_contra ht
        exact he.symm.ne (ho.strict v (mem_univ _) ht u (mem_univ _) hl.symm)
      obtain ⟨ha,hb⟩ := mem_sdiff.mp he.2
      exact hb (mem_inter.mpr ⟨ha,mem_kernelSet.mpr ⟨he.1,hu,hv⟩⟩)
    rcases lt_or_gt_of_ne hn with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,
        mem_univ _⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he.symm,
        mem_univ _⟩,h⟩)

lemma remainder_rows (hX : X ⊆ ball b.G x (radius b.d)) :
    CoverRows b.remainder X (outBound b.d b.ks.length b.n + (3/L2 b.d * b.n + 16)) := by
  refine ((inner_rows hX).union (outer_rows b X)).sub ?_
  intro u v he
  by_cases hm : s(u,v) ∈ inner b
  · exact Or.inl ⟨he.1,hm⟩
  · exact Or.inr ⟨he.1,mem_sdiff.mpr ⟨he.2,hm⟩⟩

end LinearArboricity.Payment.Prime
