import LinearArboricity.WaitingDanger

/-! A selected link assignment ensures the passage-segment
bound for all large-hub ordinary passages simultaneously. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sequence Directions

universe u

variable {V I : Type u} {A : Type*} {G : SimpleGraph V} {h m L D d : ℕ}
    {R : I → Finset (Sym2 V)} {large : V → Prop} {rule : Continuation V A}
    {p : V → A → ℝ} {δ N : ℝ} {x : V → A}

lemma short_of_avoid (hex : ∀ P : Sequence G, Danger large R h m P → ¬ P.passage rule x)
    {Q : Sequence G} (hl : Q.len ≤ m) (hp : Q.passage rule x)
    (hu : ∀ i, 0 < i → i < Q.len → large (Q.atV i)) (i : I) :
    Passage large (R i) h Q rule x := by
  refine ⟨hp,hu,?_⟩
  intro j k hj hk he he'
  by_contra! h'
  have hs : Danger large R h m (Q.segment j (k+1) hk) := by
    refine ⟨h'.le, (Nat.sub_le _ _).trans (Nat.le_trans hk hl),?_,.inr ⟨i,he,?_⟩⟩
    · intro a ha ha'
      change a < k+1-j at ha'
      exact hu (j+a) (by omega) (by omega)
    · rw [Trace.segment_edge]
      change Q.edge (j+(k+1-j-1)) ∈ R i
      rwa [show j+(k+1-j-1)=k by omega]
  exact hex _ hs (segment_pass hp hk)

variable [Fintype V] [Fintype I] [Fintype A]
    {T : I → SegmentTest V h} {a : I → Sym2 V → V}

theorem choose_links (hp : ∀ v c, 0 ≤ p v c) (ht : ∀ v, ∑ c, p v c = 1)
    (hδ : 0 ≤ δ) (hδ' : 64*δ ≤ 1) (hr : ∀ v, large v → rare rule p δ v)
    (hg : ∀ v, ∀ q : G.Walk v v,
      q.IsCycle → 100 * (↑(10*h : ℕ) : ℝ) * Real.log d < q.length)
    (hs : 2*h ≤ d^3) (hh : 1 ≤ h) (hd : 1 ≤ Real.log d) (hh' : h ≤ m)
    (hD : ∀ v, G.degree v ≤ D)
    (ho : ∀ i, Oriented large (R i) (T i) (a i))
    (hf : ∀ e, (univ.filter fun i => e ∈ R i).card ≤ L)
    (hN : ∀ v, ((univ.filter fun i => v ∈ (T i).starts).card : ℝ) ≤ N)
    (hN' : 1 ≤ N)
    (budget : (1+(m:ℝ)) *
      (2*(m*((m+1)*(D:ℝ)))*↑(L*(2*h)+1 : ℕ)*δ^(2*h) + N*(2^h*(64*δ)^((h+3)/4))) ≤ 1/4) :
    ∃ x, 0 < weight p x ∧ (∀ i, ¬ (T i).crowded G rule x) ∧
      (∀ P : Sequence G, Danger large R h m P → ¬ P.passage rule x) ∧
      (∀ P : Sequence G, P.len ≤ m → P.passage rule x →
        (∀ i, 0 < i → i < P.len → large (P.atV i)) →
        ∀ j, Passage large (R j) h P rule x) := by
  have hg' : Girth G (8*h) := by
    intro v q hq
    have hu := hg v q hq
    have hh := mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 100 * (↑(10*h : ℕ) : ℝ))
    push_cast at hh hu
    exact_mod_cast (show (8:ℝ)*h < q.length by
      linarith only [hh,hu,Nat.cast_nonneg (α := ℝ) h])
  have ret := (danger_family (m := m) hg' hh ho hf).returns hD hp
    (fun i => danger_rare hh (rep_bad i) hr)
  obtain ⟨x,hx,he,ht'⟩ := links ret hp ht hδ hδ'
    (fun i v hv => hr v ((ho i).starts v hv)) hg hs hh hd (Nat.cast_le.mpr hh')
    hN (by positivity) hN' budget
  have hu (P : Sequence G) (hP : Danger large R h m P) : ¬ P.passage rule x :=
    rep_all (fun _ hp => hp.2.1) he hP
  exact ⟨x,hx,ht',hu,fun _ => short_of_avoid hu⟩

end LinearArboricity.Terminal
