import LinearArboricity.BodyBundle

/-! The neighborhood in the last assertion of the bipartite expanders lemma.
Distance at most r is expressed by the existence of a walk of length at most r. -/

open Finset SimpleGraph Real LinearArboricity.Scale
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {d : ℕ}

noncomputable def ball (G : SimpleGraph V) (x : V) (r : ℕ) :=
  univ.filter (fun y => ∃ p : G.Walk x y, p.length ≤ r)

noncomputable def radius (d : ℕ) := ⌈(log d)^32⌉₊

lemma ball_le (h : ∀ v, G.degree v ≤ d) (r : ℕ) (x : V) :
    (ball G x r).card ≤ (d+1)^r := by
  induction r generalizing x with
  | zero =>
    rw [pow_zero]
    refine le_trans (card_le_card (show ball G x 0 ⊆ {x} from ?_)) (card_singleton x).le
    intro y hy
    obtain ⟨p, hp⟩ := (mem_filter.mp hy).2
    cases p with
    | nil => exact mem_singleton_self _
    | cons e p => simp at hp
  | succ r ih =>
    let S := insert x (G.neighborFinset x)
    have hS : S.card ≤ d+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (h x) 1)
    have hb : ball G x (r+1) ⊆ S.biUnion (fun v => ball G v r) := by
      intro y hy
      obtain ⟨p, hp⟩ := (mem_filter.mp hy).2
      cases p with
      | nil =>
        exact mem_biUnion.mpr ⟨x, mem_insert_self _ _,
          mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩⟩
      | cons e p =>
        exact mem_biUnion.mpr ⟨_, mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr e),
          mem_filter.mpr ⟨mem_univ _, p, by simpa using hp⟩⟩
    refine le_trans (card_le_card hb) (le_trans card_biUnion_le ?_)
    refine le_trans (sum_le_sum (s := S) (fun v _ => ih v)) ?_
    rw [sum_const, smul_eq_mul, pow_succ']
    exact Nat.mul_le_mul_right _ hS

lemma radius_le (h : Growth 33 d) (hr : Ready d) : (d + 1)^radius d ≤ n0 d := by
  have hd := hr.dpos
  have hd' : 2 ≤ d := by exact_mod_cast (show 1 < (d : ℝ) from h.degree)
  have he : d + 1 ≤ d ^ 2 := by nlinarith
  refine le_trans (Nat.pow_le_pow_left he (radius d)) ?_
  rw [← pow_mul]
  have hx : (radius d : ℝ) ≤ 2 * log d ^ 32 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ log d ^ 32 by positivity)
    unfold radius
    linarith only [hc, one_le_pow₀ h.log_degree.le (n := 32)]
  have hs : (↑(d ^ (2 * radius d)) : ℝ) ≤ exp (L2 d ^ 2000) := by
    rw [Nat.cast_pow, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    have hl := mul_le_mul_of_nonneg_right hx (show 0 ≤ log d by linarith only [h.log_degree])
    have ha := mul_le_mul_of_nonneg_right (show 4 ≤ L2 d by linarith only [hr.scale]) hr.pos.le
    have hb := pow_le_pow_right₀ hr.one (show 2 ≤ 2000 by decide)
    linarith only [hl, ha, h.log_le, hb]
  exact_mod_cast hs.trans (Nat.le_ceil _)

lemma LocalSparse.on_ball (s : LocalSparse H d) (hg : ∀ v, G.degree v ≤ d)
    (h : Growth 33 d) (hr : Ready d) (x : V) {U : Finset V}
    (hu : U ⊆ ball G x (radius d)) (hn : U.Nonempty) :
    ∃ v ∈ U, (degIn H U v : ℝ) < cutoff d :=
  s U hn ((card_le_card hu).trans ((ball_le hg _ _).trans (radius_le h hr)))

end LinearArboricity.Body
