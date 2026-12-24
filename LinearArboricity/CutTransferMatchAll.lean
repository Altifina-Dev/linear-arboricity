import LinearArboricity.CutTransferPortCounts
import LinearArboricity.CutTestPortPathFamily

/-!
All mark, exit, window and rank matching tests at a stage of the
waiting state, with their common choice of random bits.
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

lemma fees {k : ℕ} {q : ℝ} (h : StageSize d k q) :
    (n0 d:ℝ)^3 * togetherCost d + togetherCost d +
      (n0 d:ℝ)^3 * togetherCost d ≤ width d*togetherCost d/2 := by
  have hn := h.large.bounds.large
  have ht : 1 ≤ (n0 d:ℝ)^3 := one_le_pow₀ (by linarith only [hn])
  have hh : 6 ≤ (n0 d:ℝ)^3 :=
    (by norm_num : (6:ℝ) ≤ 32^3).trans (pow_le_pow_left₀ (by norm_num) hn _)
  have he : 6 * (n0 d:ℝ)^3 ≤ width d := by
    rw [width,show 6=3+3 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hp : 0 ≤ togetherCost d := by unfold togetherCost; positivity
  linarith only [mul_le_mul_of_nonneg_right he hp,mul_le_mul_of_nonneg_right ht hp]

variable (h : Frame d n z s C ι L W X P ks i last Q D m b T)
    (pay : Chosen T d r (Waiting.budget n ks i) (Pool.time (tau d) n ks i) ε K ι X M U p x)
    (sites : Sites F R) (cnt : ∀ j c v, (R j c v).card = Job.tokens p x j c v)

include h pay sites cnt

set_option maxHeartbeats 600000 in
theorem match_all (g : Growth 60000000 d) (g' : Growth 3000 d) (hh : Adequate.{u} d)
    {E : Type u} [Fintype E] {A : E → Finset (Sym2 V)} {Z : Y → Finset (Sym2 V)}
    (ex : ExitTests F A d) (wi : WindowTests F Z d (ks.get i)) :
    ∃ (a : ℕ) (j : Fin a → ↥P) (u v : Fin a → Y) (f : V → Bool)
      (B : Finset (Cycles.Nibble.Link V a)),
      StageMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) j u v f B ∧
      Sums T R (X ∪ Job.blocked M x) d (Pool.time (tau d) n ks i) f ∧
      (∀ e, tau d^2 * d / L2 d ^ 230 / 2 ≤ ((markedPairs (A e) f).card:ℝ)) ∧
      ∀ w, ((markedPairs (Z w) f).card:ℝ) ≤ 4*tau d^2*(ks.get i) := by
  have st := h.rank_size
  have ha := h.post_payment pay sites cnt
  have ht := (le_self_pow₀ h.large.one (by decide : 10 ≠ 0)).trans h.time.1
  have hs := ha.sum_checked st (X ∪ Job.blocked M x) ht (fun j v ↦ h.degree j true v)
  have hc := ((hs.join (ex.checked sites.mate st)).join (wi.checked sites.mate st)).weaken
    le_rfl (fees st)
  obtain ⟨a,j,u,v,f,B,hb,hf⟩ := h.match_stage pay sites cnt g g' hh _ hc
  exact ⟨a,j,u,v,f,B,hb,⟨fun z ↦ hf (.inl (.inl z))⟩,
    fun e ↦ ex.retained e (hf (.inl (.inr e))),fun w ↦ wi.selected w (hf (.inr w))⟩

end LinearArboricity.Payment.Frame
