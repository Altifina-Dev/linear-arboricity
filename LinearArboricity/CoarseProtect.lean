import LinearArboricity.MoreMeasures
import LinearArboricity.HistoryEdges
import LinearArboricity.MergingAndStages

/-! The tests needed throughout the coarse splits can be protected
together. The exterior sets and the expander neighborhoods have
total overlap at most d⁴. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Protect

universe u

variable {V : Type u} [Fintype V] {A : Finset (Finset V)} {P : Finset (SimpleGraph V)}
    {G H : SimpleGraph V} {d q K : ℕ} {θ : ℝ} {ks : List ℕ} {s : ℕ}

abbrev Tests {V : Type u} (A : Finset (Finset V)) (P : Finset (SimpleGraph V)) :=
  ↥A ⊕ (↥P × V)

noncomputable def test (A : Finset (Finset V)) (P : Finset (SimpleGraph V)) :
    Tests A P → V → ℝ :=
  Sum.elim (exterior A) (neighborhoods (fun i : ↥P => i.val))

noncomputable def limit (d : ℕ) (D : SimpleGraph V) (x : V) :=
  max (log d ^ 12) (D.degree x : ℝ)

noncomputable def ceiling (A : Finset (Finset V)) (P : Finset (SimpleGraph V)) (d : ℕ) :
    Tests A P → ℝ :=
  Sum.elim (exteriorSize A) (Function.uncurry (fun i : ↥P => limit d i.val))

theorem protect_all (hd : Sampling.Large θ d)
    (ha : ExteriorFamily A d) (hb : Body.Family G d P) (hg : Body.Bounded G d) :
    Measures (test A P) (ceiling A P d) 4 d := by
  have hh : log d^12 ≤ (d : ℝ) ^ (0.04 : ℝ) :=
    (pow_le_pow_right₀ (by linarith only [hd.log_bound] : 1 ≤ log d)
      (by decide : 12 ≤ 201)).trans hd.tests
  have hn : ∀ v, ∑ i : ↥P, i.val.degree v ≤ d ^ 1 := by
    intro v
    rw [pow_one]
    change ∑ i ∈ P.attach, i.val.degree v ≤ d
    rw [Finset.sum_attach P (fun D => D.degree v), ← hb.degree]
    exact (degree_le_of_le hb.le).trans (hg v).le
  have hn' := protect_neighbors (F := fun i : ↥P => i.val)
    (R := fun i v => limit d i.val v) (fun _ _ => le_max_right _ _)
      (fun _ _ => le_max_left _ _) hn
  exact (exterior_measures ha hh).combine hn' (by have := hd.degree; omega)

theorem loss_factor (hd : Transfer.Large K d) (he : d = 2*q+1)
    (sched : Stage.Schedule (Stage.minimum d) q ks s) :
    (ks.length : ℝ) * (2 / log d ^ 3) ≤ 8 / log d^2 := by
  have hp := hd.pos
  have ht := hd.cover.degree
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl := Real.log_le_log hq (show (q : ℝ) ≤ d by exact_mod_cast (show q ≤ d by omega))
  have hs : (ks.length : ℝ) ≤ 4 * log d := by linarith only [sched.length,hl]
  rw [← mul_div_assoc,show log d ^ 3 = log d * log d ^ 2 by ring,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (sq_nonneg _)

end LinearArboricity.Protect

/-! Blocked neighbors and the exterior constraints after the entire
coarse phase. The bound concerns only newly blocked vertices and
leaves room for later transfers. -/

namespace LinearArboricity.Splitting
open Potential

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

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

variable {A : Finset (SimpleGraph V)} {D W : SimpleGraph V} {v : V}
    {junk : Finset V → V → V → Bool × Bool}

variable {L' N' : SimpleGraph V} {X' : Finset V} {R : Finset (Sym2 V)}
    {F : Fin ks.length → Finset (Sym2 V)}

variable {S : Finset (Finset V)} {q : ℕ}

omit [Fintype C] in
theorem History.increment (h : History G H U d m a o cat (test S A) (Protect.ceiling S A d)
    L N X l q ks s T E L' N' X' R F) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (sched : Stage.Schedule (Stage.minimum d) q ks s) (j : Tests S A) :
    ∑ v ∈ X' \ X, test S A j v ≤ 8 / log d ^ 2 * Protect.ceiling S A d j := by
  have hh := h.loss j
  have hx := h.final.2.1
  have hp : 0 ≤ Protect.ceiling S A d j := by
    rcases j with i | ⟨i,x⟩
    · exact Nat.cast_nonneg _
    · exact le_max_of_le_right (Nat.cast_nonneg _)
  rw [← sum_sdiff (f := test S A j) hx] at hh
  have hw := mul_le_mul_of_nonneg_right (loss_factor hd he sched) hp
  rw [mul_assoc] at hw
  linarith only [hh,hw]

omit [Fintype C] in
theorem History.preserves (h : History G H U d m a o cat (test S A) (Protect.ceiling S A d)
    L N X l q ks s T E L' N' X' R F) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (sched : Stage.Schedule (Stage.minimum d) q ks s) (hi : Cover.Initial G S d L N X) :
    Cycles.Preserved L N (L' ⊔ N') X X' S := by
  refine ⟨h.final.2.1,fun _ _ ha hx => (h.units hi.matching hx ha).2,
    fun _ _ => h.unchanged,?_⟩
  intro W hw
  have hh := h.increment hd he sched (.inl ⟨W,hw⟩)
  change ∑ v ∈ X' \ X, indicator W v ≤ 8 / log d ^ 2 * W.card at hh
  rw [indicator_sum] at hh
  have hp := hd.pos
  have hn : 8 / log d ^ 2 ≤ 1 / 20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hd.log]
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg W.card)])

omit [Fintype C] in
theorem History.neighborhood (h : History G H U d m a o cat (test S A) (Protect.ceiling S A d)
    L N X l q ks s T E L' N' X' R F) (hd : Transfer.Large K d) (he : d = 2*q+1)
    (sched : Stage.Schedule (Stage.minimum d) q ks s) (hj : D ∈ A) (x : V) :
    (degIn D (X' \ X) x : ℝ) ≤ 8 / log d ^ 2 * Protect.limit d D x := by
  have hh := h.increment hd he sched (.inr (⟨D,hj⟩,x))
  exact (neighbor_sum (fun i : ↥A => i.val) ⟨D,hj⟩ x _).symm.trans_le hh

end LinearArboricity.Splitting
