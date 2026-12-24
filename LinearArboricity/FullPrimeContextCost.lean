import LinearArboricity.FullPrimeContextPrepare
import LinearArboricity.FullPrimeContextSeparate

/-! Proposition 9.3 at cost two. Keep both window lengths, one for
selecting the last transfer and one for the stated conclusion. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Separation Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {σ : Spec V} {S : Bag V} {P : J → Bag V}

def FinalGroups (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (p k : ℕ) (σ : Spec V) (S : Bag V) :=
  ∃ (J : Type u) (_ : Fintype J) (T U : SimpleGraph V) (Y : Finset V) (s : ℝ)
      (F : J → SimpleGraph V) (P : J → Bag V),
    Books G H L M X A μ N s T U Y F ∧ Fintype.card J * 2 = k ∧ s + 2/log p^3 ≤ 1/log p ∧
    Distribution S P ∧ Reserve σ P F 2 ∧
    (∀ j, Directions.Girth (F j) (Free.girth (p-2))) ∧
    (∀ j, Sequence.Windows (F j) (clean F Y) (Free.window (p-2)) 5) ∧
    (∀ j, Directions.Girth (F j) (Free.girth p)) ∧
    ∀ j, Sequence.Windows (F j) (clean F Y) (Free.window p) 5

theorem to_groups (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Context G H L M X A μ N d p k η a)
    (hp : Transfer.Large r p)
    (hwin : 1000 ≤ Free.window (p-2)) (hgir : Free.girth (p-2) ≤ Free.girth p)
    (hs : s + 2/log p^3 ≤ 1/log p)
    (hc : Fintype.card J * (2^l*2) = k)
    (hy : Recent G Z 3)
    (ha : ∀ j, F j ≤ E j)
    (hg : ∀ j, Separated (F j) (E j) univ W (fun _ => 0) (Free.girth p))
    (hP : Distribution S P) (hR : Reserve σ P F (2^l*2))
    (hf : ∀ j v, (F j).degree v ≤ 2*(2^l*2)) :
    FinalGroups G H L M X A μ N p k σ S := by
  induction l generalizing J with
  | zero =>
    simp only [pow_zero,one_mul] at hc hf hR
    have hw (n : ℕ) (hn : 1000 ≤ n) (j : J) :
        Sequence.Windows (F j) (clean F (W ∪ Z)) n 5 := by
      intro x y q hq hl
      have hh := (hg j).clean_window hy (by decide) ((b.sub j).trans h.ranks.sub)
        (clean_here F _ j) hq (by rw [hl]; exact hn)
      rwa [hl] at hh
    have hg' (j : J) := (hg j).girth (full_kernel (E j)) (fun _ _ _ _ he => ha j he)
    exact ⟨J,inferInstance,T,U,W ∪ Z,s,F,P,b,hc,hs,hP,hR,
      fun j v q hq => hgir.trans_lt (hg' j v q hq),hw _ hwin,hg',hw _ (Free.window_le hp).1⟩
  | succ l ih =>
    rw [pow_succ',mul_assoc] at hc
    have hh (j v) : (F j).degree v ≤ 2*(2*(2^l*2)) := by
      simpa only [pow_succ' (2:ℕ) l,mul_assoc] using hf j v
    choose C hC hC' using fun j => plain (hh j) (by positivity)
    rw [pow_succ',mul_assoc] at hR
    obtain ⟨P',hP',hR'⟩ := hR.branch (C := C) (Q := F) hP (fun _ => le_rfl)
      (fun j i => (hC' j i).2) hC
    refine ih (b.bisect hC) (E := fun j => E j.1) ?_ ?_ ?_ hP' hR' ?_
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc]
      exact hc
    · exact fun j => (hC' j.1 j.2).1.trans (ha j.1)
    · exact fun j => (hg j.1).mono (hC' j.1 j.2).1
    · exact fun j => (hC' j.1 j.2).2


theorem local_two (b : Books G H L M X A μ N s T U W F)
    (h : Context G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : Transfer.r0*12+1 ≤ r)
    (hwin : 1000 ≤ Free.window (p-2)) (hgir : Free.girth (p-2) ≤ Free.girth p)
    (hz : z = 8*(2^l*2)) (hn : 100 ≤ 2^l*2) (hl : 20000 ≤ log z)
    (hc : Fintype.card J * z = k)
    (hP : Distribution S P) (ht : ∀ j, Ready σ (P j) (F j) (E j) W p z)
    (hs : s + 2/log p^3 + 2/log p^3 + 2/log p^3 + 2/log p^3 ≤ 1/log p) :
    FinalGroups G H L M X A μ N p k σ S := by
  let t : ℕ := 2^l*2
  have hn' : 100 ≤ t := hn
  have hz' : z = 2*(2*(2*t)) := by change z = 8*t at hz; omega
  have hr' := (by decide : 6 ≤ Transfer.r0*12+1).trans hr
  choose f hf using fun j => (ht j).few.schedule hl
  have hb : Books G H L M X A μ N s T U (W ∪ ∅) F := by simpa using b
  rw [hz'] at hc
  have hf' (j) : Track (F j) (E j) (F j) W p z (f j) (2*(2*(2*t))) 0 :=
    by rw [← hz']; exact hf j
  obtain ⟨T1,U1,Z1,F1,P1,hP1,b1,hc1,hz1,hf1⟩ :=
    local_advance_first hb h hd hp hr' (i := 0) (n := 2*(2*t)) (by simpa using hz') (by omega) hc hf' (Recent.zero G)
      hP (fun j => (ht j).small) (by rw [← hz']; exact fun j => (ht j).space)
  obtain ⟨T2,U2,Z2,F2,P2,hP2,hR2,b2,hc2,hz2,hf2⟩ :=
    local_advance b1 h hd hp hr' (i := 1) (n := 2*t) (by simpa using hz') (by omega) hc1 (fun j => (hf1 j).1) hz1 hP1
      (fun j => (hf1 j).2)
  obtain ⟨T3,U3,Z3,F3,P3,hP3,hR3,b3,hc3,hz3,hf3⟩ :=
    local_advance b2 h hd hp hr' (i := 2) (n := t) (by norm_num; omega) (by omega) hc2 hf2 hz2 hP2 hR2
  exact to_groups b3 h hp hwin hgir hs hc3 hz3
    (fun j => (hf3 j).sub.trans (hf3 j).few.1)
    (fun j => (hf3 j).done) hP3 hR3
    (fun j => (hf3 j).degree)

def FinalSplits (D : ℕ) (ε : ℝ) :=
  ∀ {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {η : ℝ} {σ : Spec V} {S : Bag V},
    D ≤ p → η ≤ ε → Context G H L M X A μ N d p k η a →
    (∀ v, H.degree v + (row σ S v).card ≤ 2*k) → Small σ S (η^4*p+100) →
    FinalGroups G H L M X A μ N p k σ S

theorem final_groups : ∃ (D : ℕ) (ε : ℝ), 0 < ε ∧ FinalSplits.{u} D ε := by
  obtain ⟨z,l,hz,hn,hl,hz',hz''⟩ := separator_exists
  obtain ⟨d₀,hd₀⟩ := Transfer.eventually_large 6
  obtain ⟨d₁,hd₁⟩ := Transfer.eventually_large (Transfer.r0*12+1)
  obtain ⟨d₂,hd₂⟩ := Pool.eventually_large
  obtain ⟨d₃,hd₃⟩ := Scale.eventually_growth (40*(20*Transfer.r0+1000))
  obtain ⟨d₄,hd₄⟩ := exists_nat_gt (exp (100000*(z:ℝ)))
  have hzpos : 0 < (z:ℝ) := zero_lt_one.trans_le hz'
  refine ⟨max (d₀+2) (max d₁ (max d₂ (max d₃ d₄))),1/(8192*z),by positivity,?_⟩
  intro V _ I _ d p k G H L M X A a μ N η σ S hD he h hrow hS
  have hp := hd₁ p (by omega)
  have hd := hd₀ d ((by omega : d₀ ≤ p).trans h.scale)
  have ht : 100000*(z:ℝ) ≤ log p := (Real.le_log_iff_exp_le hp.cover.pos).mpr
    (hd₄.le.trans (Nat.cast_le.mpr (by omega)))
  obtain ⟨J,inst,F,E,T,U,W,s,P,hP,hc,b,hf,hs⟩ := local_prepare h (hd₂ p (by omega)) hp (hd₃ p (by omega))
    (by unfold Transfer.r0; decide) hd hz' hz'' ht (by
      have hh : 1/(8192*(z:ℝ)) * 2 = 1/(4096*z) := by field_simp; ring
      linarith only [he,hh]) hrow hS
  have hw : 1 ≤ p-2 := by have := hp.cover.degree; omega
  have ha := Real.log_le_log (by exact_mod_cast hw : (0:ℝ) < (↑(p-2:ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hl' : 0 ≤ log (↑(p-2:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast hw)
  exact local_two b h hd hp le_rfl (Free.window_le (hd₀ (p-2) (by omega))).1
    (Nat.ceil_mono (pow_le_pow_left₀ hl' ha 30)) hz hn hl hc hP hf hs


end LinearArboricity.Payment.Prime.Marked
