import LinearArboricity.KernelGain

/-! The two blocked-neighbor estimates, for kernel and nonkernel
edges, have the same additive allowance in a split. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel
open Potential Splitting

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

open Real

variable {δ : ℝ}

open Payment.Coarse

variable {P₀ : Finset (SimpleGraph V)} {W : SimpleGraph V} {ε : ℝ}

theorem Bound.inner (h : Steady G H N U X d (2*k) l m δ a o T E)
    (r : Ranks G H d a) (hn : N ≤ G)
    (hel : Eligible G N P d) (hz : Round G N P (fun _ : Empty => fun _ => 0) ∅ d B)
    (hb : Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
      (girth d) l m ((2*k:ℕ):ℝ) (1/2) (Y ∩ E) j)
    (hw : 0 < log d) (hs : Bound H E X d (2*k) l ε) (hk : log d^2 ≤ (k:ℝ)) :
    Bound H (Y ∩ E) (X ∪ Transfer.blocked N B) d k (l+1) ε := by
  intro x
  have hh := hs x
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  have hh' : k/(log d)^2 ≥ (1:ℝ) := by
    exact (one_le_div (by positivity)).mpr hk
  have hu := kernel_gain h r hn hel hz hb x
  rw [Splitting.toll_step]
  simp only [div_eq_mul_inv] at hh hh' hu ⊢
  linarith only [hh,hh',hu]

variable {f₀ : V → ℕ}

theorem Bound.outer (h : Steady G H N U X d (2*k) l m δ a o T E)
    (r : Ranks G H d a) (hn : N ≤ G)
    (hel : Eligible G N P d) (hz : Round G N P (fun _ : Empty => fun _ => 0) ∅ d B)
    (hb : Body.Bundle W d P₀ H) (ht : T ⊆ edgeList W)
    (ha : Allocated T E (B.image Subtype.val) o (tagCat P₀ (flags f₀) X) (1/2) Y j k)
    (hw : 0 < log d) (hs : Bound H (T \ E) X d (2*k) l ε) (hk : log d^2 ≤ (k:ℝ)) :
    Bound H (Y \ (Y ∩ E)) (X ∪ Transfer.blocked N B) d k (l+1) ε := by
  intro x
  have hh := hs x
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  have hh' : k/(log d)^2 ≥ (1:ℝ) := (one_le_div (by positivity)).mpr hk
  have hu := outside_step hb ht h.directed ha x
  rw [show share (1/2) j = 1/2 by cases j <;> norm_num [share,Sampling.coin]] at hu
  have hv := hz.neighbors hel hn ((portion_sub H (Y \ (Y ∩ E))).trans r.sub) x
  have hv' : (degIn (portion H (Y \ (Y ∩ E))) (Transfer.blocked N B) x:ℝ) ≤ 4 :=
    by exact_mod_cast hv
  rw [Splitting.toll_step]
  apply (Waiting.degIn_union _ _ _ _).trans
  simp only [div_eq_mul_inv] at hh hh' hu ⊢
  linarith only [hh,hh',hu,hv']

end LinearArboricity.Channel
