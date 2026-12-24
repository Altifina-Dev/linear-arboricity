import LinearArboricity.CutTransferMarkBranch
import LinearArboricity.CutTransferPhysical

/-!
Production of the two sets of weighted rows from the §9 tests, §10
cancellations, initial marks and unmatched ends. The same proof works
for any chosen index type of the tokens, including a common index type
for every color and expander.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Body Scale Sampling LocalLemma Join

variable {V A U X : Type*} [Fintype V] [Fintype A] [Fintype X]
    {J : SimpleGraph V} {B : Finset V} {d : ℕ} {t K h : ℝ} {M : B → ℕ}
    {W : B → A → ℝ} {T : B → Finset U} {R : B → Finset X}

structure Steps (J : SimpleGraph V) (T : B → Finset U) (W : B → A → ℝ)
    (M : B → ℕ) (R : B → Finset X) (f : X → Bool) (d : ℕ) (K t h : ℝ) : Prop where
  branch : Branch W (L3 d^9) t (testRange J d t)
    (fun v ↦ share d J v) (fun v ↦ (M v : ℝ)/2) (4/K)
  marks : Passed R W (L3 d^9) t (tau d) (2*tau d) (testRange J d t) f
  edits : Marked M R T f (fun u ↦ univ.filter fun v ↦ W v u ≠ 0) d t h

omit [Fintype X] in
lemma Steps.prepared {f : X → Bool} (a : ∀ v ∈ B, 0 < share d J v)
    (hs : Steps J T W M R f d K t h)
    (w : Bounds W (L3 d^9) t) (hk : L3 d^45 ≤ K)
    (g : Growth 60000000 d) (hd : Ready d) (hh : L3 d^60 ≤ h)
    (ha : Columns W (fun v ↦ share d J v) (L2 d^12 * (1/L4 d))) :
    Prepared J d t T a W := by
  exact (hs.branch.raw w hk g hd ha a).prepare hs.edits (mark_scale g hh) w
    (fun _ _ h ↦ mem_filter.mpr ⟨mem_univ _,h⟩) hs.marks

omit [Fintype V] in
lemma mark_cost (c : Cells R) (w : Bounds W (L3 d^9) t) (g : Growth 60000000 d) (n : ℕ) :
    (∑ i ∈ range n, ∑ u ∈ vectors W t (i+1),
      √(mean (weight (fun _ : X ↦ coin (tau d)))
        (fun x ↦ if Failed (L3 d^9) t (i+1) u (shift R (tau d) (2*tau d) x)
          then 1 else 0))) ≤ exp (-(√t/(2*(L3 d^9)^22))) := by
  have sc := mark_scale g (le_refl (L3 d^60))
  have hs : 18*(4/(2*tau d)^2) ≤ (L3 d^9)^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) sc.limits.cost
    have hp := sc.limits.pos
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hp.le (by linarith only [hp]) _)
  exact (c.independent sc.limits.pos.le sc.low).cost w hs n

omit [Fintype V] in
lemma mark_column (c : Cells R) (w : Bounds W (L3 d^9) t) (g : Growth 60000000 d) (u : A) :
    mean (weight (fun _ : X ↦ coin (tau d)))
      (fun x ↦ if 1/(L3 d^9)^4 < |∑ v, W v u * centered R (tau d) x v| then 1 else 0) ≤
        2 * exp (-(t/(2*(L3 d^9)^10))) := by
  have sc := mark_scale g (le_refl (L3 d^60))
  have hr := w.pos
  have ht := w.time
  have he : (1/(L3 d^9)^4)^2/(2*((L3 d^9)^2/t)) = t/(2*(L3 d^9)^10) := by
    field_simp
  rw [← he]
  exact (c.independent sc.limits.pos.le sc.low).tail (by positivity) (by positivity)
    (column_sq w u)

end LinearArboricity.Cut.Draw

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V C I X : Type*} [Fintype V] [Fintype C] [Fintype I] {U : C → Type*} [∀ j, Fintype (U j)]
    {J Q P : I → SimpleGraph V} {A B : I → Finset V}
    {d : ℕ} {k t K h : ℝ} {b : ∀ j, U j → Bool} {loc : ∀ j, U j → V}
    {c : ∀ j, U j → I} {p : ∀ j, U j → U j}
    {M : I → C → V → ℕ} {R : I → C → V → Finset X} {f : X → Bool}

structure StagePorts (J Q : I → SimpleGraph V) (A B : I → Finset V)
    (c : ∀ j, U j → I) (b : ∀ j, U j → Bool) (loc : ∀ j, U j → V)
    (M : I → C → V → ℕ) (R : I → C → V → Finset X) (f : X → Bool)
    (d : ℕ) (K t h : ℝ) : Prop where
  sites : ∀ i j, Located (atLabel c loc i j) (groupSide c b i j) (A i) (B i)
  left : ∀ i j, Steps (J i) (rows (atLabel c loc i j) (A i))
    (array (Q i) (A i) (B i) (share d (J i)) t)
    (fun v ↦ M i j v) (fun v ↦ R i j v) f d K t h
  right : ∀ i j, Steps (J i) (rows (atLabel c loc i j) (B i))
    (transpose (array (Q i) (A i) (B i) (share d (J i)) t))
    (fun v ↦ M i j v) (fun v ↦ R i j v) f d K t h

omit [Fintype C] [Fintype I] in
lemma StagePorts.color (z : StagePorts J Q A B c b loc M R f d K t h)
    (g : Growth 60000000 d) (hd : Ready d) (hK : L3 d^45 ≤ K) (hh : L3 d^60 ≤ h)
    (i : I) (j : C) (a : PoolStart (J i) (Q i) (A i) (B i) d t) :
    ColorData c b loc i j a := by
  refine ⟨z.sites i j, (z.left i j).prepared a.left a.bounds hK g hd hh ?_,
    (z.right i j).prepared a.right a.dual hK g hd hh ?_⟩
  · exact panel_columns _ a.close.right (fun u ↦ ⟨u,rfl⟩)
  · exact panel_columns _ a.close.left (fun u ↦ ⟨u,rfl⟩)

theorem replace_stage (hp : ∀ j, Pairing (p j)) (he : ∀ j, BalancedPorts (c j) (b j))
    (g : Growth 60000000 d) (g' : Growth 3000 d) (hd : Ready d) (hi : Fintype.card C ≤ d)
    (ht : 0 < t) (hk : k ≤ 2*t) (hk' : 0 ≤ k) (ht' : L4 d ≤ t)
    (hK : L3 d^45 ≤ K) (hh : L3 d^60 ≤ h)
    (a : ∀ i, Expander (J i) d) (hb : ∀ i, Bounded (J i) d)
    (hl : ∀ i, A i ⊆ verts (J i)) (hr : ∀ i, B i ⊆ verts (J i))
    (s : ∀ i, PoolStart (J i) (Q i) (A i) (B i) d t)
    (z : StagePorts J Q A B c b loc M R f d K t h)
    (m : Coincidences c loc Q d k)
    (pay : ∀ i, Payment (Q i) (P i))
    (hu : ∀ i l u v, (Q i).Adj u v → (Q l).Adj u v → i = l) :
    ∃ q, Replacement p q c b loc P :=
  replace_graph hp he g g' hd hi ht hk hk' ht' a hb hl hr s
    (fun i j ↦ z.color g hd hK hh i j (s i)) m pay hu

end LinearArboricity.Cut.Draw
