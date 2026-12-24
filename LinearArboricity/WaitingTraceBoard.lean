import LinearArboricity.WaitingTraceMix

/-! Determinism of a monochromatic trace with a given initial edge.
All choices needed for the exposed prefix are already revealed. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sequence Directions

variable {V F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {l t a b : ℕ} {x y : F → Bool} {c : Bool}

structure Board (G : SimpleGraph V) (F : Type*) where
  sign : Sym2 V → F
  need : Bool → Sym2 V → Bool
  next : ∀ (x : F → Bool) (c : Bool) (u v w z),
    G.Adj u v → G.Adj v w → G.Adj v z → w ≠ u → z ≠ u →
    x (sign s(u,v)) = need c s(u,v) → x (sign s(v,w)) = need c s(v,w) →
    x (sign s(v,z)) = need c s(v,z) → w = z

namespace Board

variable {B : Board G F}

def label (B : Board G F) (P : Sequence G) (i : ℕ) := B.sign (P.edge i)

def runs (B : Board G F) (x : F → Bool) (c : Bool) (P : Sequence G) (a : ℕ) :=
  ∀ i, i < a → x (B.label P i) = B.need c (P.edge i)

lemma prior (hw : Window (B.label P) P.len l t a b)
    (hx : B.runs (mix (newSigns (B.label P) a b) x y) c P P.len) :
    B.runs x c P a := by
  intro i hi
  have hn : B.label P i ∉ newSigns (B.label P) a b :=
    fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_range.mpr hi))
  have hs := hw.order
  have ht := hw.last
  simpa only [mix,if_neg hn] using hx i (by omega)

lemma forward {i : ℕ} (h : 2 < P.len) (hi : 0 < i) (hi' : i < P.len) :
    P.atV (i+1) ≠ P.atV (i-1) := by
  intro he
  by_cases h' : i+1 < P.len
  · have := P.simple (i+1) (i-1) (by omega) h' (by omega) he
    omega
  · have := P.simple (i-1) (i+1) (by omega) (by omega) hi' he.symm
    omega

lemma agreed (hp : B.runs x c P a) (hq : B.runs x c Q a) (hl : P.len = Q.len)
    (hn : 2 < P.len) (ha : a ≤ P.len) (he : P.atV 0 = Q.atV 0)
    (he' : P.atV 1 = Q.atV 1) : ∀ i, i ≤ a → P.atV i = Q.atV i := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact he
    | succ i =>
      by_cases hi : i = 0
      · exact hi ▸ he'
      have h1 := ih i (by omega) (by omega)
      have h2 := ih (i-1) (by omega) (by omega)
      have h3 := Q.adj i (by omega)
      have h4 := forward (P := Q) (i := i) (by omega) (by omega) (by omega)
      have h5 := hq i hj
      unfold label edge at h5
      rw [← h1] at h3 h5
      rw [← h2] at h4
      have h6 := P.adj (i-1) (by omega)
      have h7 := hp (i-1) (by omega)
      unfold label edge at h7
      rw [show i-1+1=i by omega] at h6 h7
      exact B.next x c _ _ _ _ h6 (P.adj i (by omega)) h3
        (forward hn (by omega) (by omega)) h4 h7 (hp i hj) h5

end Board
end LinearArboricity.Terminal.Trace
