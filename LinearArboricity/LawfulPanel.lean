import LinearArboricity.Panel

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

theorem Panel.random (h : Panel T s t u p hub f)
    (hz : Subjects D d q r) (hk : 1 ≤ k) (hc : Fintype.card I * k = K)
    (X : Finset V) (hr : Room T D k)
    (hw : ∀ i j, ∑ v, ((T j i v).card : ℝ) ≤ 4*k*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) :
    ∃ (name : E → Axis E R W) (bit : E → Bool) (x : Axis E R W → Bool)
        (z : E → ℤ) (B : R → ℤ),
      Law T name k K (fun _ => 12) (8*↑(d^3)) ∧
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
  have hz0 := hz
  have hi0 := hi
  obtain ⟨z,B,hz,hb,hn,hi,hf⟩ := hh x
  choose c hc' using hi
  rw [show B = fun v => (c v : ℝ) from funext hc'] at hz hn hf
  have hp' : 0 < (K:ℝ) :=
    (pow_pos hz0.large.pos _).trans_le ((Stage.minimum_bound d).trans (Nat.cast_le.mpr hz0.minimum))
  exact ⟨nm,b,x,z,c,(h.incidence hs).law hi0 hk hc hp' hr.fits,hx,hy,hz,hb,
    fun v => Int.cast_nonneg.mp (hn v),hf⟩

end LinearArboricity.Fragments
