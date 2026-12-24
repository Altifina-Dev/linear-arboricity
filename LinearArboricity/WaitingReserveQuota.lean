import LinearArboricity.WaitingScoreBody

/-! Capacities at the ordinary vertices between activation and
cost two. The true slot of an inactive vertex is unused. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project

variable {V U I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {T : Finset V} {p : V → V → Bool} {D : Input V I U}

noncomputable def quota (T : Finset V) (c : ℕ) (a : V × Bool) :=
  if a.1 ∈ T then c else if a.2 then 0 else 2*c

def Within (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool) (c : ℕ) :=
  ∀ a, (usedAt G T p a).card + (D.used T a).card ≤ quota T c a

lemma Within.fits (h : Within D G T p 2) : D.FitsIn G T p := by
  intro a
  simpa only [quota,slots,show 2*2=4 by decide] using h a

omit [Fintype V] in
lemma quota_half {c : ℕ} (hc : 2 ∣ c) (T : Finset V) (a : V × Bool) :
    2 * quota T (c/2) a = quota T c a := by
  unfold quota
  split
  · omega
  · split <;> omega

end LinearArboricity.Terminal.Project
