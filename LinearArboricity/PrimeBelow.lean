import LinearArboricity.PrimeAdvance

/-! After separation, ordinary directed splits preserve all required path and cycle bounds. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

lemma plain (hd : ∀ v, H.degree v ≤ 2*(2*n)) (hn : 0 < n) :
    ∃ B : Bool → SimpleGraph V,
      (∀ e, Payment.count H e = Payment.count (B false) e + Payment.count (B true) e) ∧
      ∀ j, B j ≤ H ∧ ∀ v, (B j).degree v ≤ 2*n := by
  obtain ⟨C,hC,hc,hc'⟩ := fraction hd (by omega) (show n ≤ 2*n by omega)
  refine ⟨fun j => if j then C else H \ C,fun e => (count_split hC e).symm,?_⟩
  rintro (_|_)
  · refine ⟨sdiff_le,fun v => ?_⟩
    rw [show 2*n-n = n by omega] at hc'
    convert hc' v using 2
  · exact ⟨hC,hc⟩

theorem Books.descend (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : Transfer.r0*12+1 ≤ r)
    (hs : s + 2/log p^3 ≤ 1/log p)
    (hc : Fintype.card J * (2^l*2) = k)
    (hy : Recent G Z 3)
    (ha : ∀ j, F j ≤ E j)
    (hg : ∀ j, Separated (F j) (E j) univ W (fun _ => 0) (Free.girth p))
    (hf : ∀ j v, (F j).degree v ≤ 2*(2^l*2)) :
    Nonempty (Output G H L M X A μ N p k 1) := by
  induction l generalizing J with
  | zero =>
    simp only [pow_zero,one_mul] at hc hf
    apply b.finish h hd hp hr hc hs _ hf
    · intro j x y q hq hl
      have hh := (hg j).clean_window hy (by decide) ((b.sub j).trans h.ranks.sub)
        (clean_here F _ j) hq (by rw [hl]; exact (Free.window_le hp).1)
      rwa [hl] at hh
    · exact fun j => (hg j).girth (full_kernel (E j)) (fun _ _ _ _ he => ha j he)
  | succ l ih =>
    rw [pow_succ',mul_assoc] at hc
    have hh (j v) : (F j).degree v ≤ 2*(2*(2^l*2)) := by
      simpa only [pow_succ' (2:ℕ) l,mul_assoc] using hf j v
    choose C hC hC' using fun j => plain (hh j) (by positivity)
    apply ih (b.bisect hC) (E := fun j => E j.1)
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc]
      exact hc
    · exact fun j => (hC' j.1 j.2).1.trans (ha j.1)
    · exact fun j => (hg j.1).mono (hC' j.1 j.2).1
    · exact fun j => (hC' j.1 j.2).2

end LinearArboricity.Payment.Prime
