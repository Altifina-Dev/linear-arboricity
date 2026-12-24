import LinearArboricity.CutTransferStageMatching
import LinearArboricity.PaymentStage

/-!
Applying the stage matching at a waiting state and a chosen set of
payments. The matching uses the paid multiplicities and the free graph
of that waiting state.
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

def Adequate (d : ℕ) := Classical.choose (stage_matching.{u}) ≤ height d

variable (h : Frame d n z s C ι L W X P ks i last Q D m b T)
include h

lemma split_cost : Stage.Split (Stage.minimum d) (Waiting.budget n ks i) (ks.get i) := by
  have hh := Pool.schedule_drop h.schedule i.val
  change Stage.Schedule _ (Waiting.budget n ks i) _ _ at hh
  rw [List.drop_eq_getElem_cons i.isLt] at hh
  cases hh with
  | step hk _ => exact hk

lemma rank_size : StageSize d (ks.get i) (Waiting.budget n ks i) := by
  have hh := h.split_cost
  refine ⟨h.large,hh.minimum,h.upper,?_,?_⟩
  · have := hh.upper
    exact_mod_cast (show ks.get i ≤ Waiting.budget n ks i by omega)
  · exact_mod_cast hh.lower.le

lemma pool_time :
    (Waiting.budget n ks i : ℝ) ≤ 4 * Pool.time (tau d) n ks i ∧
    (ks.get i : ℝ) ≤ 2 * Pool.time (tau d) n ks i := by
  have hh := (Pool.target_bounds (Pool.schedule_drop h.schedule i.val)
    (Pool.drop_nonempty i) h.large.tau.1 h.large.tau.2).2.1
  change (Waiting.budget n ks i : ℝ) / 4 ≤ Pool.time (tau d) n ks i at hh
  have he : 2 * (ks.get i : ℝ) ≤ Waiting.budget n ks i := by exact_mod_cast h.split_cost.upper
  constructor <;> linarith only [hh,he]

lemma pool_start (g : Growth 3000 d) (j : ↥P) :
    PoolStart (T j).J (T j).Q (T j).A (T j).B d (Pool.time (tau d) n ks i) := by
  rw [h.body,h.reserve]
  have hs : L4 d ≤ Pool.time (tau d) n ks i :=
    (le_self_pow₀ h.large.one (by decide : 10 ≠ 0)).trans h.time.1
  exact Cut.pool_start h.pools g h.large.regular i hs (h.family.expander _ j.property)
    j.property (h.disjoint j) (h.union j) (h.left j)

variable (pay : Chosen T d r (Waiting.budget n ks i) (Pool.time (tau d) n ks i) ε K ι X M U p x)
    (sites : Sites F R) (cnt : ∀ j c v, (R j c v).card = Job.tokens p x j c v)
include pay sites cnt

lemma post_payment : Post T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) := by
  refine post sites pay cnt (fun j v ↦ ?_) (fun j c v hh ↦ ?_)
  · rw [h.free_edges,h.body]
    exact estimate h.large h.schedule h.pools j.property (h.tags j) (h.state j) v
  · exact by_contra fun hn ↦ (h.supported.outside j v hn c).not_gt hh

theorem match_stage (g : Growth 60000000 d) (g' : Growth 3000 d) (hh : Adequate.{u} d)
    {Z : Type u} [Fintype Z] (tasks : Z → Cut.Draw.Task V)
    (e : Checked tasks (tau d) (width d) (width d*togetherCost d/2)) :
    ∃ (a : ℕ) (j : Fin a → ↥P) (u v : Fin a → Y) (f : V → Bool)
      (B : Finset (Cycles.Nibble.Link V a)),
      StageMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) j u v f B ∧
      ∀ z, (tasks z).good f := by
  refine Classical.choose_spec stage_matching.{u} d _ _ _ g hh h.rank_size ↥P V Y T F R Z
    tasks (h.post_payment pay sites cnt) (fun j v ↦ ?_) (h.pool_start g') e
  have hc : ((T j).Q.degree v : ℝ) ≤ 2 * Pool.time (tau d) n ks i := h.degree j true v
  linarith only [hc,h.time.2]

end LinearArboricity.Payment.Frame
