import LinearArboricity.WaitingBounds

/-! Degree estimate for the graph Rᵢ(J) of v44 §8.5. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Waiting

open Body Pool Scale Stage

universe u

variable {V : Type u} [Fintype V] {d r q : ℕ} {ks : List ℕ}
    {J U : SimpleGraph V} {P : Finset (SimpleGraph V)} {W : Finset V}
    {Q : Fin ks.length → SimpleGraph V → SimpleGraph V}
    {m : Fin ks.length → V → ℕ} {b : V → ℕ} {i last : Fin ks.length}

lemma pool_apart (hQ : Pools P d W (time (tau d) r ks) last Q) (hj : J ∈ P)
    (i : Fin ks.length) : Apart (fun j => Q j J) (waiting i) :=
  fun a _ c _ => hQ.unique a c J hj

lemma init (hQ : Pools P d W (time (tau d) r ks) last Q) (hj : J ∈ P)
    (h : Tagged J d r ks m b) : State J (fun j => Q j J) m b 0 J :=
  h.initial fun j => hQ.sub j J hj

theorem estimate (hd : Pool.Large d) (hs : Schedule (Stage.minimum d) q ks r)
    (hQ : Pools P d W (time (tau d) r ks) last Q) (hj : J ∈ P)
    (t : Tagged J d r ks m b) (h : State J (fun j => Q j J) m b i.val U) (v : V) :
    |((free U (fun j => Q j J) i).degree v : ℝ) -
        2 * (1 - tau d) * ks.get i * share d J v| ≤
      2 * L4 d ^ (-(3 : ℝ) / 4) * budget r ks i := by
  by_cases hv : v ∈ verts J
  · have h1 := (h.error t v).trans (tag_error hd hs i)
    have h2 := pool_error hd r (fun j => Q j J) i (share d J v) v
      (fun j => hQ.degree j J hj v hv)
    have he := congrArg (fun n : ℕ => (n : ℝ)) (h.free_degree (pool_apart hQ hj i) v)
    simp only [Nat.cast_add, Nat.cast_sum] at he
    rw [abs_le] at h1 h2 ⊢
    have hh := slack_estimate hd (budget r ks i)
    constructor <;> linarith only [he, h1.1, h1.2, h2.1, h2.2, hh]
  · have hl : free U (fun j => Q j J) i ≤ J := fun _ _ e => h.sub e.1
    have h0 := degree_out hv
    have hr : (free U (fun j => Q j J) i).degree v = 0 :=
      Nat.eq_zero_of_le_zero ((degree_le_of_le hl).trans h0.le)
    simp only [hr, share, h0, Nat.cast_zero, zero_div, mul_zero, sub_zero, abs_zero]
    have := hd.pos
    positivity

end LinearArboricity.Waiting
