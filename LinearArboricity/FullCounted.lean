import LinearArboricity.FullBindDecide

/-! Defects in a prescribed split, Proposition 9.2(4).
A fixed expander has one hub in each group. Its charge for defects is
the indicator of membership in the set of permitted hubs. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open Payment Scale

variable {P : Point I V J → Prop} {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}
    {M : Finset (Sym2 V)}

def Counted (P : Point I V J → Prop) (l : Labels U J I V) (w : U → Bool)
    (D : J → Task V K) (k d : ℕ) :=
  ∀ j, ∃ f : I → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ 4*baseMass d (D j).J ∧
    ((univ.filter (fun i => P (port i j))).card:ℝ) ≤
      100 * K * Body.weight d (D j).J / ((d:ℝ)*k) + 1 ∧
    ∀ i, HubSplit (skew l j i) (skew (l.branch w) j (i,true))
      (skew (l.branch w) j (i,false)) (f i) (if P (port i j) then 1 else 0)

lemma level_bound {r d : ℝ} (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) = K) :
    100 * Fintype.card I * r / d + 1 = 100 * (K:ℝ) * r / (d*k) + 1 := by
  have hp : (k:ℝ) ≠ 0 := by linarith
  rw [← hc,show 100 * (Fintype.card I * (k:ℝ)) * r = 100 * Fintype.card I * r * k by ring,
    mul_div_mul_right _ _ hp]

omit [Fintype J] in
lemma Counted.costs {w : U → Bool} (h : Counted P l w D k d)
    (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) = K) : Costs l w D d := by
  intro j
  obtain ⟨f,hf,hs,hh,hi⟩ := h j
  refine ⟨f,fun i => if P (port i j) then 1 else 0,hf,?_,hs,?_,hi⟩
  · intro i
    dsimp only
    split <;> norm_num
  · rw [level_bound hk hc]
    rw [card_filter,Nat.cast_sum] at hh
    simpa using hh

end LinearArboricity.Channel.Turn
