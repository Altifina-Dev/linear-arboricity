import LinearArboricity.PaymentLedger

/-! Initial partition into real groups, uncolored expanders, and the
receiver. The only coarse transfers are from the kernel of H. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {d q r n t i : ℕ} {w K D θ ρ : ℝ} {M G J H L M₀ : SimpleGraph V}
    {X Y S Z : Finset V} {U : Finset (Finset V)} {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {L' M' : SimpleGraph V} {a : V → V → ℕ} {rank : V → ℕ} {o : V → V → Bool}
    {R : Finset (Sym2 V)} {E : Fin ks.length → Finset (Sym2 V)}

lemma coarse_sub {m : ℝ} {k l : ℕ} {T A : Finset (Sym2 V)}
    {C : Type*} {I : Type*} {μ : I → V → ℝ} {W : I → ℝ}
    {cat : Finset V → V → V → C}
    (h : Splitting.History G H S d m a o cat μ W L M Z l k ks n T A L' M' X R E) :
    L' ⊔ M' ≤ L ⊔ M ⊔ H := by
  induction h with
  | stop => exact le_sup_left
  | step _ b _ div _ _ ih =>
    refine ih.trans (sup_le ?_ le_sup_right)
    intro x y he
    rcases (div.added s(x,y)).mp he with ho|hm
    · exact Or.inl ho
    obtain ⟨z,_,he⟩ := mem_image.mp hm
    have hh := b.kernel (div.kernel z.property)
    rw [he] at hh
    exact Or.inr (mem_kernelSet.mp hh).1

lemma coarse_untouched (h : ReadyGroups G L M₀ H U P S Z q d ks n a rank o L' M' X R E)
    (hb : Body.Prepared G L M₀ H P d ρ θ) (J : ↥P) (u v : V)
    (he : J.val.Adj u v) : ¬(L' ⊔ M').Adj u v := by
  intro hh
  rcases coarse_sub h.history hh with hr | hr
  · exact (hb.bundle.family.sub _ J.property he).2 hr
  · exact hb.bundle.apart _ J.property _ _ hr he

omit [Fintype V] in
lemma portion_count {e : Sym2 V} (he : e ∈ H.edgeSet) (R : Finset (Sym2 V)) :
    count (portion H R) e = tick (e ∈ R) := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  have hh : H.Adj x y := he
  simp [count,tick,portion,hh]

omit [Fintype V] in
lemma portion_zero {e : Sym2 V} (he : e ∉ H.edgeSet) (R : Finset (Sym2 V)) :
    count (portion H R) e = 0 := count_zero.mpr fun h => he (edgeSet_mono (portion_sub _ _) h)

lemma family_count {e : Sym2 V} (h : Body.Family G d P) :
    ∑ j : ↥P, count j.val e = count (aggregate P) e := by
  have hh : Apart (fun j : ↥P => j.val) univ :=
    fun i _ j _ u v ha hb => Subtype.ext (h.unique _ i.property _ j.property u v ha hb)
  have he : joined (fun j : ↥P => j.val) univ = aggregate P := by
    ext x y
    simp [joined, aggregate]
  rw [← he,apart_exact hh]

theorem initial_ledger (h : ReadyGroups G L M₀ H U P S Z q d ks n a rank o L' M' X R E)
    (hb : Body.Prepared G L M₀ H P d ρ θ) :
    Ledger G (L' ⊔ M') (portion H R) (fun j => portion H (E j))
      (fun j : ↥P => j.val) (fun _ _ => ⊥) 0 := by
  refine ⟨?_,by simp [prior]⟩
  intro e
  have hp : pending ks 0 = univ := by ext; simp [pending]
  have hz : processed (fun _ _ => ⊥ : Colors V ks) 0 e = 0 := by simp [processed, prior]
  rw [hp,hz,add_zero,family_count hb.bundle.family]
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  by_cases he : s(x,y) ∈ H.edgeSet
  · have hn : s(x,y) ∉ (aggregate P).edgeSet := by
      rintro ⟨J,hj,ha⟩
      exact hb.bundle.apart _ hj _ _ he ha
    simp_rw [portion_count he, count_zero.mpr hn, add_zero]
    exact h.unique _
  simp_rw [portion_zero he, sum_const_zero, add_zero]
  by_cases ha : s(x,y) ∈ (aggregate P).edgeSet
  · have hg := hb.bundle.family.le (show (aggregate P).Adj x y from ha)
    have hn : s(x,y) ∉ (L' ⊔ M').edgeSet := by
      intro hh
      rcases coarse_sub h.history (show (L' ⊔ M').Adj x y from hh) with hh'|hh'
      · exact hg.2 hh'
      · exact he hh'
    rw [count_eq.mpr (show s(x,y) ∈ G.edgeSet from hg.1),count_zero.mpr hn,count_eq.mpr ha]
  rw [count_zero.mpr ha, add_zero]
  by_cases hg : s(x,y) ∈ G.edgeSet
  · have hh : (L ⊔ M₀).Adj x y := by
      by_contra hn
      have hw : (G \ (L ⊔ M₀)).Adj x y := ⟨hg,hn⟩
      rw [hb.bundle.cover] at hw
      exact hw.elim he ha
    have hu := h.history.final.2.2.2 hh
    exact (count_eq.mpr hg).trans (count_eq.mpr hu).symm
  · exact (count_zero.mpr hg).trans
      (count_zero.mpr fun hh => hg (edgeSet_mono h.receiver.sub hh)).symm

end LinearArboricity.Payment
