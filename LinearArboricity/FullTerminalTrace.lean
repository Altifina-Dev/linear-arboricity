import LinearArboricity.FullTerminalCost

/-! The bad events of §9.3.6 are cylinders specifying one value
of each sign they use. Multiplicities from oriented cycles and
choices of base are included in the bound. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling Sequence Directions Board

universe u

variable {V F : Type u} [Fintype F] [Fintype V] {G : SimpleGraph V}
    {B : Board G F} {l d K N : ℕ}

omit [Fintype V] [Fintype F] in
lemma Index.cylinder (i : Index B l N) (x : F → Bool) :
    i.bad x ↔ ∀ f ∈ i.reads, x f = i.property.choose f := by
  constructor
  · intro hx f hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact (hx j (mem_range.mp hj)).trans (i.property.choose_spec j (mem_range.mp hj)).symm
  · intro he
    exact (i.depends x _ he).mpr i.property.choose_spec

omit [Fintype F] in
lemma arrows_count (B : Board G F) (f : F) :
    (arrows B f).card ≤ 2*(G.edgeFinset.filter fun e => B.sign e = f).card := by
  let T (e : Sym2 V) := ({e.out,e.out.swap} : Finset (V × V))
  have hs : arrows B f ⊆ (G.edgeFinset.filter fun e => B.sign e = f).biUnion T := by
    rintro ⟨x,y⟩ h
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h
    refine mem_biUnion.mpr ⟨s(x,y),mem_filter.mpr ⟨mem_edgeFinset.mpr ha,hb⟩,?_⟩
    have hh : s((s(x,y)).out.1,(s(x,y)).out.2) = s(x,y) := Quot.out_eq _
    rcases Sym2.eq_iff.mp hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact mem_insert.mpr (.inl (Prod.ext h₁.symm h₂.symm))
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext h₂.symm h₁.symm)))
  rw [mul_comm]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ 2 (fun _ _ => card_le_two))

theorem trace (hd : 2 ≤ d) (hk : 600*(1+7*((K+12:ℕ):ℝ)) ≤ log d)
    (hl : 0 < l) (hg : Girth G (4*l))
    (hf : ∀ f, (G.edgeFinset.filter fun e => B.sign e = f).card ≤ d^K)
    (hm : ∀ P : Sequence G, P.len = l → ∀ x c, B.runs x c P P.len →
      3 * log d ^ 3 < ((seen (B.label P) l).card:ℝ)) :
    ∃ (I : Type u) (_ : Fintype I) (T : I → Finset F) (z : I → F → Bool),
      (∀ i, (T i).card ≤ d^(K+12)) ∧
      (∀ x : F → Bool, (∀ i, ¬ ∀ f ∈ T i, x f = z i f) → ∀ c v,
        ∀ p : (B.graph x c).Walk v v, p.IsCycle → (d:ℝ)*log d^10 < p.length) ∧
      ∀ f, ∑ i with f ∈ T i, mean (weight fair) (event fun x => ∀ a ∈ T i, x a = z i a) ≤
        exp (-(2/3)*log d^3) := by
  obtain ⟨hN,hD⟩ := trace_counts hd K
  have hh : 1 ≤ log d := by linarith only [hk,Nat.cast_nonneg (α := ℝ) (K+12)]
  have ht := Nat.floor_pos.mpr (one_le_pow₀ hh (n := 3))
  have hm' : Many B l ⌊log d^3⌋₊ (cycleBound d) := by
    refine of_block fun P hp x c hr => ?_
    have he := Nat.floor_le (pow_nonneg (zero_le_one.trans hh) 3)
    exact_mod_cast (show 3*(⌊log d^3⌋₊:ℝ) < ((seen (B.label P) l).card:ℝ) by
      linarith only [he,hm _ hp x c hr])
  let I := Index B l (cycleBound d)
  refine ⟨I,inferInstance,Index.reads,fun i => i.property.choose,
    fun i => i.size.2.trans ((Nat.le_succ _).trans hN),?_,?_⟩
  · intro x hx c v p hp
    exact (Nat.floor_lt (by positivity : 0 ≤ (d:ℝ)*log d^10)).mp
      (long_cycle hg (N := cycleBound d) (fun i hi => hx i ((i.cylinder x).mp hi)) c v p hp)
  · intro f
    obtain ⟨C⟩ := serial (B := B) (D := 2*d^K)
      (fun f => (arrows_count B f).trans (Nat.mul_le_mul_left _ (hf f)))
    refine le_trans ?_ (cost_floor hN hD hd hk)
    refine Trace.charge (P := Index.path) (c := Index.clr) (f := f) C hg hl ht
      ?_ ?_ ?_ hm' ?_ ?_ ?_
    · intro i _
      have hh := i.cycle.1
      exact ⟨by omega,by omega,i.cycle.2.1⟩
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun i _ => i.cycle.2.2
    · exact fun i _ x h => (i.cylinder x).mpr h
    · exact fun i _ => ⟨i.property.choose,fun _ _ => rfl⟩
    · exact fun i _ j _ => Index.eq i j

end LinearArboricity.Terminal.Trace
