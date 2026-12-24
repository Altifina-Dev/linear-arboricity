import LinearArboricity.TagChoose
import LinearArboricity.NestedLevel

/-! A simultaneous directed split with all four tests and the small-family
tests. The charge is integral, including when a hub has an odd number of tags. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment Signs Balance

universe u

variable {V J I E R W : Type u} [Fintype V] [Fintype J] [Fintype I]
    [Fintype E] [Fintype R] [Fintype W]
    {T : J → I → V → Finset E} {s t : E → R} {u : R → W} {p : W → I}
    {hub : R → Option J} {f : E → ℝ} {d K n : ℕ} {D : J → Task V K} {q r k : ℝ}

structure Panel (T : J → I → V → Finset E) (s t : E → R) (u : R → W) (p : W → I)
    (hub : R → Option J) (f : E → ℝ) : Prop where
  unique : Distinct T
  marked : ∀ j i v e, e ∈ T j i v → ∃ b, hub (ends s t e b) = some j
  group : ∀ j i v e, e ∈ T j i v → p (u (s e)) = i
  expander : ∀ j i, ∃ U : Finset R, U.card ≤ 3 ∧ ∀ v e, e ∈ T j i v → ∃ b, ends s t e b ∈ U
  vertex : ∀ i v, ∃ U : Finset R, U.card ≤ 3 ∧ ∀ j e, e ∈ T j i v → ∃ b, ends s t e b ∈ U
  half : ∀ j i v e, e ∈ T j i v → f e = 1/2
  range : ∀ e, 0 ≤ f e ∧ f e ≤ 1
  same : ∀ e, p (u (s e)) = p (u (t e))

omit [Fintype W] [Fintype R] [Fintype E] in
theorem Panel.incidence {A : Type*} {name : E → A} (h : Panel T s t u p hub f)
    (hs : Separate (tags T) name (p ∘ u ∘ s)) :
    Incidence (ends s t) (tags T) hub T name := by
  refine ⟨h.unique,Subset.rfl,?_,?_,h.expander,h.vertex⟩
  · intro e he
    obtain ⟨j,i,v,he⟩ := mem_tags.mp he
    obtain ⟨b,hb⟩ := h.marked _ _ _ _ he
    exact ⟨b,by simp [hb]⟩
  · intro j i v e he l a g hg h'
    exact (h.group j i v e he).symm.trans ((hs e (mem_tags.mpr ⟨j,i,v,he⟩)
      g (mem_tags.mpr ⟨j,l,a,hg⟩) h').trans (h.group _ _ _ _ hg))

def Fee (s t : E → R) (hub : R → Option J) (d : ℕ) (B : R → ℤ) :=
  ∀ j, ∀ T : Finset E, (∀ e b, hub (ends s t e b) = some j → e ∈ T) →
    ∀ U : Finset R, (∀ v, hub v = some j ↔ v ∈ U) →
      ∑ v ∈ U, (B v : ℝ) ≤ (⌈((T.card : ℝ) + 2*U.card) / (↑(d^3):ℝ)⌉₊ : ℝ)

theorem Panel.choose (h : Panel T s t u p hub f)
    (hz : Subjects D d q r) (hk : 1 ≤ k) (hc : Fintype.card I * k = K)
    (X : Finset V) (hr : Room T D k)
    (hw : ∀ i j, ∑ v, ((T j i v).card : ℝ) ≤ 4*k*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) :
    ∃ (name : E → Axis E R W) (bit : E → Bool) (x : Axis E R W → Bool)
        (z : E → ℤ) (B : R → ℤ),
      LevelTests D d q r k X T name bit x ∧
      Families T name bit (fun j => Body.weight d (D j).J) k 12 n x ∧
      TwoLevels s t u f hub (fun v => (B v : ℝ)) z ∧
      (∀ e ∈ tags T, z e = 1 ↔ x (name e) = bit e) ∧ (∀ v, 0 ≤ B v) ∧ Fee s t hub d B := by
  have hp : 0 < d := by exact_mod_cast hz.large.regular.dpos
  obtain ⟨nm,b,hi,hs,hh⟩ := nested_level p h.same h.range hub
    (pow_pos hp 3) (tags T) (fun e he => by
      obtain ⟨j,i,v,hy⟩ := mem_tags.mp he
      exact h.half j i v e hy)
  obtain ⟨x,hx,hy⟩ := (h.incidence hs).choose hi hz hk hc b X hr hw hn
  obtain ⟨z,B,hz,hb,hn,hi,hf⟩ := hh x
  choose c hc using hi
  rw [show B = fun v => (c v : ℝ) from funext hc] at hz hn hf
  exact ⟨_,_,_,_,c,hx,hy,hz,hb,fun v => Int.cast_nonneg.mp (hn v),hf⟩

end LinearArboricity.Fragments
