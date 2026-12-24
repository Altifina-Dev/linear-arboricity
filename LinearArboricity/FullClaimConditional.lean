import LinearArboricity.CutTransferRankMark

/-! Conditional weighted degrees in the triple hypergraph. Conditioning
does nothing at a label. At a token it fixes precisely the token's
own bit and leaves every other marking choice independent. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {n : ℕ}

noncomputable def givenFree (p : ℝ) (y : Point V n) (f : (V → Bool) → ℝ) :=
  let w := weight (fun _ : V => coin p)
  mean w (fun x => if free x y then f x else 0) /
    mean w (fun x => if free x y then 1 else 0)

noncomputable def actualDegree (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
    (y : Point V n) (x : V → Bool) :=
  ∑ e ∈ star (retain A x) y, w e

lemma free_probability (p : ℝ) (y : Point V n) :
    mean (weight (fun _ : V => coin p)) (fun x => if free x y then 1 else 0) =
      Sum.elim (fun _ => 1) (fun _ => 1-p) y := by
  cases y with
  | inl j =>
    have he (x : V → Bool) : free x (.inl j : Point V n) := by simp [free]
    simp only [he,if_true,Sum.elim_inl]
    exact mean_const (weight_sum (fun _ => coin_sum _)) _
  | inr v =>
    have he (x : V → Bool) : free x (.inr v : Point V n) ↔ x v = false := by simp [free]
    simp_rw [he]
    rw [mean_coordinate (p := fun _ : V => coin p) (fun _ => coin_sum _) v
      (fun a => if a = false then 1 else 0)]
    simp [mean,coin]

lemma givenFree_transform (A : Fin n → SimpleGraph V) (w : Link V n → ℝ)
    (y : Point V n) {p : ℝ} (hp : p < 1) (F : ℝ → ℝ) :
    givenFree p y (fun x => F (actualDegree A w y x)) =
      mean (weight (fun _ : V => coin p)) (fun x => F (score A w y x)) := by
  unfold givenFree
  dsimp only
  rw [free_probability]
  cases y with
  | inl j =>
    have he (x : V → Bool) : free x (.inl j : Point V n) := by simp [free]
    simp only [he,if_true,Sum.elim_inl,div_one,score_eq A w (he _),actualDegree]
  | inr v =>
    let W := weight (fun _ : V => coin p)
    let G (x : V → Bool) := F (score A w (.inr v) x)
    have h₁ (x : V → Bool) :
        (if free x (.inr v : Point V n) then F (actualDegree A w (.inr v) x) else 0) =
          if x v = false then G x else 0 := by
      have hh : free x (.inr v : Point V n) ↔ x v = false := by simp [free]
      split
      · rename_i hx
        rw [if_pos (hh.mp hx)]
        exact (congrArg F (score_eq A w hx)).symm
      · rename_i hx
        rw [if_neg (mt hh.mpr hx)]
    have hg (x y : V → Bool) : G (mix {v} x y) = G x := by
      refine congrArg F (score_reads _ _ _ _ _ ?_)
      intro u hu
      obtain ⟨e,_,he⟩ := mem_biUnion.mp hu
      have hn : u ≠ v := fun h => (depends_mem.mp he).2 (congrArg Sum.inr h)
      simp [mix,hn]
    simp_rw [h₁]
    change mean W (fun x => if x v = false then G x else 0) / (1-p) = mean W G
    rw [div_eq_iff (sub_pos.mpr hp).ne',← mean_mul]
    rw [← mean_mix (p := fun _ : V => coin p) (fun _ => coin_sum _) {v}
      (fun x => if x v = false then G x else 0)]
    refine congrArg (mean W) (funext fun x => ?_)
    simp only [hg,show ∀ y, mix {v} x y v = y v from by simp [mix]]
    rw [mean_coordinate (p := fun _ : V => coin p) (fun _ => coin_sum _) v
      (fun a => if a = false then G x else 0)]
    simp [mean,coin,mul_comm]

end LinearArboricity.Cycles.StageRanks
