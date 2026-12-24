import LinearArboricity.Critical

/-! A local version of the Moore bound. Two choices at each forward
step give disjoint sets of possible destinations. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation
open Terminal.Directions Potential

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {U X : Finset V}
    {d g n : ℕ} {x y : V}

theorem expand (hg : Girth G g) (ht : ∀ v ∈ U, 3 ≤ degIn G U v)
    (hn : 2 * n ≤ g) (hy : y ∈ U) (ha : G.Adj y x) :
    2 ^ n ≤ (labels G U n x y).card := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,.nil,le_rfl,by simp [ha.ne.symm]⟩⟩
  | succ n ih =>
    let T := G.neighborFinset y ∩ U
    have hc : 3 ≤ T.card := ht y hy
    have hh : 1 < (T.erase x).card := by rw [card_erase_eq_ite]; split <;> omega
    obtain ⟨u,hu,v,hv,he⟩ := one_lt_card.mp hh
    obtain ⟨hu',hu⟩ := mem_erase.mp hu
    obtain ⟨hv',hv⟩ := mem_erase.mp hv
    have au := (mem_neighborFinset _ _ _).mp (mem_inter.mp hu).1
    have av := (mem_neighborFinset _ _ _).mp (mem_inter.mp hv).1
    have hd := hg.disjoint (S := U) (n := n) (by omega) au av he
    have hs : labels G U n y u ∪ labels G U n y v ⊆ labels G U (n+1) x y :=
      union_subset (hg.forward (by omega) ha au hu'.symm) (hg.forward (by omega) ha av hv'.symm)
    apply le_trans _ (card_le_card hs)
    rw [card_union_of_disjoint hd,pow_succ,mul_two]
    exact Nat.add_le_add (ih (by omega) (mem_inter.mp hu).2 au.symm)
      (ih (by omega) (mem_inter.mp hv).2 av.symm)

theorem sparse_order (hg : Girth G g) (hn : 2*n ≤ g) (hu : U.card < 2 ^ n) :
    ∃ r : V → ℕ, (∀ x ∈ U, ∀ y ∈ U, r x = r y → x = y) ∧
      ∀ x ∈ U, (ahead G U r x).card ≤ 2 := by
  obtain ⟨r,hr,hf⟩ := sparse_orientation G U 3 (by
    intro X hx he
    by_contra! h
    have hc (v : V) (hv : v ∈ X) : 3 ≤ degIn G X v := by exact_mod_cast h v hv
    obtain ⟨y,hy⟩ := he
    have hpos : 0 < (G.neighborFinset y ∩ X).card := lt_of_lt_of_le (by decide : 0 < 3) (hc y hy)
    obtain ⟨x,hx'⟩ := card_pos.mp hpos
    have ha := (mem_neighborFinset _ _ _).mp (mem_inter.mp hx').1
    have ht := expand hg hc hn hy ha
    exact hu.not_ge (ht.trans (card_le_card ((filter_subset _ _).trans hx))))
  refine ⟨r,hr,fun x hx => ?_⟩
  have hh : (ahead G U r x).card < 3 := by exact_mod_cast hf x hx
  omega

end LinearArboricity.Separation

/-! Local sparsity in the three rounds. Each internal edge can be
charged to a critical pair or to a forward neighbor in the sparse
order. We may choose either endpoint when both are available. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation
open Terminal.Directions Potential

universe u

variable {V : Type u} [Fintype V] {G H F : SimpleGraph V} {U X S : Finset V}
    {r : V → ℕ} {a : ℝ} {d g n : ℕ} {x y : V}

def plain (G F : SimpleGraph V) (U X : Finset V) (r : V → ℕ) (g : ℕ) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ marked F U X r g x y ∧ ¬ marked F U X r g y x
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless _ h := h.1.ne rfl

theorem plain_girth (hk : Kernel H univ U r a)
    (hi : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → F.Adj x y) (X : Finset V) (g : ℕ) :
    Girth (plain G F U X r g) g := by
  have hh : Separated (plain G F U X r g) F U X r g := by
    intro x
    have hc : critical (plain G F U X r g) F U X r g x = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun y hy =>
        ((mem_neighborFinset _ _ _).mp (mem_filter.mp hy).1).2.1 (mem_filter.mp hy).2
    rw [hc,card_empty]
    decide
  exact hh.girth hk (fun x hx y hy ha => hi x hx y hy ha.1)

theorem local_count (G : SimpleGraph V) (S : Finset V) (A : V → Finset V)
    (hc : ∀ x ∈ S, (A x).card ≤ 4)
    (he : ∀ x ∈ S, ∀ y ∈ S, G.Adj y x → x ∈ A y ∨ y ∈ A x) :
    ∑ x ∈ S, degIn G S x ≤ 8 * S.card := by
  let c (x y : V) := if y ∈ A x then 1 else (0 : ℕ)
  have ht (x : V) (hx : x ∈ S) : ∑ y ∈ S, c x y ≤ 4 := by
    unfold c
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card (show (S.filter fun y => y ∈ A x) ⊆ A x
      from fun _ hy => (mem_filter.mp hy).2)).trans (hc x hx)
  have hh : ∑ x ∈ S, ∑ y ∈ S, c x y ≤ 4 * S.card :=
    (sum_le_sum ht).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (c x y + c y x) := by
      refine sum_le_sum fun x hx => ?_
      rw [degIn_as_sum]
      refine sum_le_sum fun y hy => ?_
      split
      · rcases he x hx y hy ‹_› with ha|ha <;> simp [c,ha]
      · exact Nat.zero_le _
    _ = (∑ x ∈ S, ∑ y ∈ S, c x y) + ∑ y ∈ S, ∑ x ∈ S, c x y := by
      simp only [sum_add_distrib]
    _ ≤ _ := by
      rw [sum_comm (f := fun y x => c x y)]
      omega

theorem sparse_positions (hk : Kernel H univ U r a)
    (hi : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → F.Adj x y)
    (hc : ∀ v, (critical G F U X r g v).card ≤ 2)
    (hn : 2*n ≤ g) (hs : S.card < 2 ^ n) : ∑ x ∈ S, degIn G S x ≤ 8 * S.card := by
  let D := plain G F U X r g
  obtain ⟨f,he,hf⟩ := sparse_order (plain_girth hk hi X g) hn hs
  apply local_count G S (fun x => critical G F U X r g x ∪ ahead D S f x)
  · intro x hx
    exact (card_union_le _ _).trans (Nat.add_le_add (hc x) (hf x hx))
  intro x hx y hy ha
  by_cases hu : marked F U X r g y x
  · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha,hu⟩))
  by_cases hv : marked F U X r g x y
  · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha.symm,hv⟩))
  have hd : D.Adj y x := ⟨ha,hu,hv⟩
  rcases lt_or_gt_of_ne (show f y ≠ f x from fun hh => ha.ne (he y hy x hx hh)) with hh|hh
  · exact Or.inl (mem_union_right _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hd,hx⟩,hh⟩))
  · exact Or.inr (mem_union_right _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hd.symm,hy⟩,hh⟩))

end LinearArboricity.Separation
