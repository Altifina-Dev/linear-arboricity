import LinearArboricity.CutTransferFrame
import LinearArboricity.CutTransferOutcomes

/-!
The choices of marks, triples and final edges at an actual stage.
The external pairing records connections of the old paths after
contracting the selected joins.
-/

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

open Cut.Join

theorem eventually_adequate : ∃ D : ℕ, ∀ d ≥ D, Adequate.{u} d := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Classical.choose stage_matching.{u})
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
    {a : ℕ} {j : Fin a → ↥P} {u v : Fin a → Y} {f : V → Bool}
    {B : Finset (Cycles.Nibble.Link V a)}
    (hm : StageMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) j u v f B)

include h pay sites cnt hm

lemma balanced (c : Fin (ks.get i)) : BalancedPorts (labelOf B R c) (sideOf T B R c) := by
  refine hm.balanced (h.post_payment pay sites cnt) c (fun j ↦ ?_)
  simpa only [cnt] using pay.equal j c

theorem reroute {S : ℝ} (g : Growth 60000000 d) (g' : Growth 3000 d) (hs : L3 d^45 ≤ S)
    (w : SplitTests T d S (Pool.time (tau d) n ks i))
    {A : ∀ c, Port B R c → Port B R c} (hp : ∀ c, Pairing (A c)) :
    ∃ B', Replacement A B' (labelOf B R) (sideOf T B R) (siteOf B R) (Job.unused p x) := by
  have hh := hm.outcomes (h.post_payment pay sites cnt) h.rank_size h.pool_time.1 w cnt
  have ht := (le_self_pow₀ h.large.one (by decide : 10 ≠ 0)).trans h.time.1
  refine pay.rejoin hh hp (h.balanced pay sites cnt hm) g g' h.upper h.positive h.pool_time.2 ht hs ?_
    (h.pool_start g') ?_
  · apply le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) h.rank_size.pos.le
    rw [h.rank_size.height_power,← pow_mul]
    exact (pow_le_pow_right₀ (by linarith only [h.rank_size.three] : 1 ≤ L3 d)
      (by decide : 60 * 200 ≤ 60000000)).trans g.three_le
  · intro j l y v he hf
    have hl := (h.shape j).pool he
    have hr := (h.shape l).pool hf
    rw [h.body] at hl hr
    exact Subtype.ext (h.family.unique _ j.property _ l.property y v hl hr)

end LinearArboricity.Payment.Frame
