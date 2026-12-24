import LinearArboricity.CutTransferMatchAll
import LinearArboricity.CutTestPortSample
import LinearArboricity.CutTestPortWindows

/-!
The common choice for (T1)–(T6), the matching and the resulting
controls. Only the connected cases of (T5) are tested. The input
supply of exits can be taken from the terminal statement after
payments, before the choice of marks.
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

variable (h : Frame d n z s C ι L W X P ks i last Q D m b T)
    (pay : Chosen T d r (Waiting.budget n ks i) (Pool.time (tau d) n ks i) ε K ι X M U p x)
    (sites : Sites F R) (cnt : ∀ j c v, (R j c v).card = Job.tokens p x j c v)

include h pay sites cnt


theorem match_exits (g : Growth 60000000 d) (g' : Growth 3000 d) (hh : Adequate.{u} d)
    {A : Finset ↥P → Prop} {Z : Sym2 V → Prop} {H : Sym2 V → Finset (Sym2 Y)}
    (ex : ExitSupply F R Z A d) (wi : FixedWindows F R Z H d) :
    ∃ (a : ℕ) (j : Fin a → ↥P) (u v : Fin a → Y) (f : V → Bool)
      (B : Finset (Cycles.Nibble.Link V a)),
      StageMatching T F R d (Waiting.budget n ks i) (Pool.time (tau d) n ks i) j u v f B ∧
      Sums T R (X ∪ Job.blocked M x) d (Pool.time (tau d) n ks i) f ∧
      (∀ c (S : Finset ↥P), S.Nonempty → A S →
        tau d^2 * d / L2 d ^ 230 / 2 ≤ ((markedPairs (exits F R Z c S) f).card:ℝ)) ∧
      ∀ w, ((markedPairs (windowsAt F R Z H w) f).card:ℝ) ≤ 4*tau d^2*(ks.get i) := by
  obtain ⟨Y₀,he,h₀⟩ := ex.sample (h.post_payment pay sites cnt) h.rank_size
  obtain ⟨a,j,u,v,f,B,h₁,h₂,h₃,h₄⟩ :=
    h.match_all pay sites cnt g g' hh he (wi.tests sites h.large)
  exact ⟨a,j,u,v,f,B,h₁,h₂,h₀ f _ h₃,h₄⟩

end LinearArboricity.Payment.Frame
