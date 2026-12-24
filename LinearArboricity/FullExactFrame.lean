import LinearArboricity.FullExactExtend
import LinearArboricity.CutTransferMatchExits

/-! The simultaneous choice at the frame of a paid stage. The input
budget for further events is unchanged. The final specialization uses
that budget for all required exit, window and total port tests. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Frame

open Body Scale Waiting Cycles.StageRanks Cut Cut.Draw

universe u

variable {V Y : Type u} [Fintype V] [Fintype Y] {d n z r : ℕ} {s C ι : ℝ}
    {M L : SimpleGraph Y} {X W : Finset Y} {U : Finset (Finset Y)} {P : Finset (SimpleGraph Y)}
    {ks : List ℕ} {i last : Fin ks.length} {Q : Fin ks.length → SimpleGraph Y → SimpleGraph Y}
    {D : ↥P → SimpleGraph Y} {m : ↥P → Fin ks.length → Y → ℕ} {b : ↥P → Y → ℕ}
    {T : ↥P → Payment.Task Y (ks.get i)} {ε K : ℝ}
    {p : ∀ j, Plan (T j)} {x : Job p → Y × Y}
    {F : SimpleGraph V} {R : ↥P → Fin (ks.get i) → Y → Finset V}

def FilterReady (d : ℕ) := Classical.choose (filtered_stage_matching.{u}) ≤ height d

theorem eventually_filter_ready : ∃ D : ℕ, ∀ d ≥ D, FilterReady.{u} d := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Classical.choose filtered_stage_matching.{u})
  obtain ⟨D,hD⟩ := eventually_growth (N+5000)
  refine ⟨D,fun d hd ↦ ?_⟩
  have g := hD d hd
  have he : N ≤ base d := by
    have hh := g.log_log
    push_cast at hh
    linarith only [hh,Nat.cast_nonneg (α := ℝ) N]
  have hl : base d ≤ L3 d := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hh := le_self_pow₀ g.base_one (by decide : 3 ≠ 0)
    exact le_trans (by linarith only [hh] : base d ≤ base d^3 + 1)
      (Real.add_one_le_exp _)
  have hn := g.base_one.trans hl
  have hp : 1 ≤ Cycles.StageRanks.height d := Real.one_le_rpow (le_trans (by norm_num : (1:ℝ) ≤ 2)
    ((g.one 4).trans (Nat.le_ceil _))) (by norm_num : (0:ℝ) ≤ 1/200)
  refine hN.le.trans (he.trans (hl.trans ?_))
  apply le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) (zero_le_one.trans hp)
  rw [Cycles.StageRanks.height,← Real.rpow_mul_natCast (by unfold L4; positivity : 0 ≤ L4 d),
    show (1:ℝ)/200 * (200:ℕ) = 1 by norm_num,Real.rpow_one]
  exact (pow_le_pow_right₀ hn (by omega : 200 ≤ N+5000)).trans g.three_le

variable (h : Frame d n z s C ι L W X P ks i last Q D m b T)
    (pay : Chosen T d r (Waiting.budget n ks i) (Pool.time (tau d) n ks i) ε K ι X M U p x)
    (sites : Sites F R) (cnt : ∀ j c v, (R j c v).card = Job.tokens p x j c v)
    {E : ↥P → SimpleGraph Y} (fil : LabelFilter T F R d E)

include h pay sites cnt fil

theorem match_filtered (g : Growth 60000000 d) (g' : Growth 3000 d) (hh : FilterReady.{u} d)
    {Z : Type u} [Fintype Z] (tasks : Z → Cut.Draw.Task V)
    (e : Checked tasks (tau d) (width d) (width d*togetherCost d/2)) :
    ∃ (a : ℕ) (j : Fin a → ↥P) (u v : Fin a → Y) (f : V → Bool)
      (B : Finset (Cycles.Nibble.Link V a)),
      FilteredMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) E j u v f B ∧
      ∀ z, (tasks z).good f := by
  refine Classical.choose_spec filtered_stage_matching.{u} d _ _ _ g hh h.rank_size ↥P V Y T F R Z
    tasks (h.post_payment pay sites cnt) E fil (fun j v ↦ ?_) (h.pool_start g') e
  have hc : ((T j).Q.degree v : ℝ) ≤ 2 * Pool.time (tau d) n ks i := h.degree j true v
  linarith only [hc,h.time.2]

set_option maxHeartbeats 600000 in
theorem match_filtered_all (g : Growth 60000000 d) (g' : Growth 3000 d) (hh : FilterReady.{u} d)
    {Z' : Type u} [Fintype Z'] {A : Z' → Finset (Sym2 V)} {Z : Y → Finset (Sym2 V)}
    (ex : ExitTests F A d) (wi : WindowTests F Z d (ks.get i)) :
    ∃ (a : ℕ) (j : Fin a → ↥P) (u v : Fin a → Y) (f : V → Bool)
      (B : Finset (Cycles.Nibble.Link V a)),
      FilteredMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) E j u v f B ∧
      Sums T R (X ∪ Job.blocked M x) d (Pool.time (tau d) n ks i) f ∧
      (∀ e, tau d^2 * d / L2 d ^ 230 / 2 ≤ ((markedPairs (A e) f).card:ℝ)) ∧
      ∀ w, ((markedPairs (Z w) f).card:ℝ) ≤ 4*tau d^2*(ks.get i) := by
  have st := h.rank_size
  have ha := h.post_payment pay sites cnt
  have ht := (le_self_pow₀ h.large.one (by decide : 10 ≠ 0)).trans h.time.1
  have hs := ha.sum_checked st (X ∪ Job.blocked M x) ht (fun j v ↦ h.degree j true v)
  have hc := ((hs.join (ex.checked sites.mate st)).join (wi.checked sites.mate st)).weaken
    le_rfl (fees st)
  obtain ⟨a,j,u,v,f,B,hb,hf⟩ := h.match_filtered pay sites cnt fil g g' hh _ hc
  exact ⟨a,j,u,v,f,B,hb,⟨fun z ↦ hf (.inl (.inl z))⟩,
    fun e ↦ ex.retained e (hf (.inl (.inr e))),fun w ↦ wi.selected w (hf (.inr w))⟩

theorem match_filtered_exits (g : Growth 60000000 d) (g' : Growth 3000 d) (hh : FilterReady.{u} d)
    {A : Finset ↥P → Prop} {Z : Sym2 V → Prop} {H : Sym2 V → Finset (Sym2 Y)}
    (ex : ExitSupply F R Z A d) (wi : FixedWindows F R Z H d) :
    ∃ (a : ℕ) (j : Fin a → ↥P) (u v : Fin a → Y) (f : V → Bool)
      (B : Finset (Cycles.Nibble.Link V a)),
      FilteredMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) E j u v f B ∧
      Sums T R (X ∪ Job.blocked M x) d (Pool.time (tau d) n ks i) f ∧
      (∀ c (S : Finset ↥P), S.Nonempty → A S →
        tau d^2 * d / L2 d ^ 230 / 2 ≤ ((markedPairs (exits F R Z c S) f).card:ℝ)) ∧
      ∀ w, ((markedPairs (windowsAt F R Z H w) f).card:ℝ) ≤ 4*tau d^2*(ks.get i) := by
  obtain ⟨Y₀,he,h₀⟩ := ex.sample (h.post_payment pay sites cnt) h.rank_size
  obtain ⟨a,j,u,v,f,B,h₁,h₂,h₃,h₄⟩ :=
    h.match_filtered_all pay sites cnt fil g g' hh he (wi.tests sites h.large)
  exact ⟨a,j,u,v,f,B,h₁,h₂,h₀ f _ h₃,h₄⟩

end LinearArboricity.Payment.Frame
