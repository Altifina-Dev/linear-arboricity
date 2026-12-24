import LinearArboricity.CoverChain

/-! Vizing's theorem. In a hypothetical counterexample keep rotating
the uncolored edge around x. Each previously moved color, except the last,
has its other Kempe-chain endpoint at a previously colored neighbor of x.
This forces the next color to be new. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Cover
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {F : Fin (d+1) → SimpleGraph V} {x y : V} {i k : Fin (d+1)} {P : Finset (Fin (d+1))}

structure Fan (F : Fin (d+1) → SimpleGraph V) (x y : V) (i k : Fin (d+1))
    (P : Finset (Fin (d+1))) : Prop where
  center : (F i).degree x = 0
  last : k ∈ P → (F k).degree y = 0
  anchor : ∀ j ∈ P, j ≠ k → ∃ a ∈ P, ∃ z, (F a).Adj x z ∧
      (F j).degree z = 0 ∧ (F i ⊔ F j).Reachable x z

lemma Fan.step (f : Fan F x y i k P) (p : Proper (eraseEdge G x y) F) (e : G.Adj x y)
    (hd : ∀ v, G.degree v ≤ d) (hn : ¬ Colorable G (d+1)) :
    ∃ j ∉ P, ∃ z, G.Adj x z ∧ ∃ R, Proper (eraseEdge G x z) R ∧
      Fan R x z i j (insert j P) := by
  have he := degree_addEdge_right e.ne (eraseEdge_missing G x y)
  rw [add_eraseEdge e] at he
  obtain ⟨j, hj, hjy⟩ := p.spare (x := y) (by have := hd y; omega) k
  have hjP : j ∉ P := by
    intro h
    obtain ⟨a, _, z, ha, hz, hr⟩ := f.anchor j h hj
    have e' := p.other f.center hjy hz e.ne ha.ne (p.chain e hn f.center hjy) hr
    exact eraseEdge_missing G x y (p.part.2.1 a (e'.symm ▸ ha))
  have hjx : 0 < (F j).degree x := Nat.pos_of_ne_zero fun h => hn (p.finish e h hjy)
  have hij : i ≠ j := by rintro rfl; exact hjx.ne' f.center
  obtain ⟨z, hz⟩ := ((F j).degree_pos_iff_exists_adj _).mp hjx
  obtain ⟨R, hp, h0, h1, hR⟩ := p.rotate e hjy hz
  refine ⟨j, hjP, z, eraseEdge_le _ _ _ (p.part.2.1 j hz), R, hp,
    ⟨by rw [hR i hij, f.center], fun _ => h0, ?_⟩⟩
  intro b hb hbj
  have hb' := (mem_insert.mp hb).resolve_left hbj
  by_cases hbk : b = k
  · subst b
    refine ⟨j, mem_insert_self _ _, y, h1, ?_, ?_⟩
    · rw [hR k hbj]
      exact f.last hb'
    · rw [hR i hij, hR k hbj]
      exact p.chain e hn f.center (f.last hb')
  · obtain ⟨a, ha, w, hw, hw', hr⟩ := f.anchor b hb' hbk
    refine ⟨a, mem_insert_of_mem ha, w, ?_⟩
    rw [hR a (fun h => hjP (h ▸ ha)), hR b hbj, hR i hij]
    exact ⟨hw, hw', hr⟩

lemma Fan.length (f : Fan F x y i k P) (p : Proper (eraseEdge G x y) F) (e : G.Adj x y)
    (hd : ∀ v, G.degree v ≤ d) (hn : ¬ Colorable G (d+1)) (n : ℕ) :
    P.card + n ≤ d+1 := by
  induction n generalizing F y k P with
  | zero => simpa using card_le_univ P
  | succ n ih =>
    obtain ⟨j, hj, z, he, R, hp, hf⟩ := f.step p e hd hn
    have := ih hf hp he
    rw [card_insert_of_notMem hj] at this
    omega

attribute [local instance 2500] adjDec

theorem vizing (hd : ∀ v, G.degree v ≤ d) : Colorable G (d+1) := by
  suffices ∀ n : ℕ, ∀ H : SimpleGraph V, H.edgeFinset.card < n →
      (∀ v, H.degree v ≤ d) → Colorable H (d+1) from
    this _ G (Nat.lt_succ_self _) hd
  intro n
  induction n with
  | zero => intro H hn; omega
  | succ n ih =>
    intro H hn hh
    by_cases h : ∃ x y, H.Adj x y
    · obtain ⟨x, y, he⟩ := h
      have hlt : eraseEdge H x y < H :=
        lt_of_le_not_ge (eraseEdge_le _ _ _) (fun h => eraseEdge_missing _ _ _ (h he))
      have hc := card_lt_card (edgeFinset_strict_mono hlt)
      obtain ⟨F, p⟩ := ih (eraseEdge H x y) (by omega)
        (fun v => (degree_le_of_le (eraseEdge_le _ _ _)).trans (hh v))
      have he' := degree_addEdge_left he.ne (eraseEdge_missing H x y)
      rw [add_eraseEdge he] at he'
      obtain ⟨i, _, hi⟩ := p.spare (x := x) (by have := hh x; omega) 0
      have f : Fan F x y i i ∅ :=
        ⟨hi, by simp, fun _ hj => (notMem_empty _ hj).elim⟩
      by_contra hb
      have := f.length p he hh hb (d+2)
      omega
    · have h0 : ∀ _i : Fin (d+1), ∀ v : V, (⊥ : SimpleGraph V).degree v ≤ 1 := by
        intro i v
        rw [← card_neighborFinset_eq_degree]
        have he : (⊥ : SimpleGraph V).neighborFinset v = ∅ := by ext; simp
        rw [he, card_empty]; decide
      refine ⟨fun _ => ⊥, ⟨⟨fun i => matching_forest (h0 i), fun _ => bot_le,
        fun x y => ?_⟩, h0⟩⟩
      exact ⟨fun he => (h ⟨x, y, he⟩).elim, fun ⟨_, he, _⟩ => he.elim⟩

/-- Receiver selection in §8.1 of v44. -/
theorem initial {A : Finset (Finset V)} (hd : Large d) (hreg : G.IsRegularOfDegree d)
    (ha : ExteriorFamily A d) : ∃ B N X, Initial G A d B N X := by
  obtain ⟨F, hp⟩ := vizing (G := G) (d := d) (fun v => (hreg v).le)
  exact initial_of_proper hd hreg ha hp.part hp.degree

end LinearArboricity.Cover
