import LinearArboricity.FullTerminalExample

/-! A counterexample at arbitrarily large degrees to interpreting
the two appearances of K in Lemma 9.15 as one fixed exponent. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.FixedExponent
open LocalLemma Sampling Directions Sequence Signs Links Multi

variable {m : ℕ}

def straight (m : ℕ) : Continuation (Point m) Unit where
  link v _ x y := ∃ i : Fin m, ∃ t : ℕ, t < 5 ∧ node i (t+1) = v ∧
    ((node i t = x ∧ node i (t+2) = y) ∨ (node i t = y ∧ node i (t+2) = x))
  sym := by
    rintro v _ x y ⟨i,t,ht,hv,h⟩
    exact ⟨i,t,ht,hv,h.symm⟩
  unique := by
    rintro v _ x y z ⟨i,t,ht,hv,hy⟩ ⟨j,u,hu,hw,hz⟩
    obtain ⟨h0,h1⟩ := (node_eq (by omega) (by omega)).mp (hv.trans hw.symm)
    have htu : t = u := by omega
    subst u
    rcases hy with ⟨ha,rfl⟩ | ⟨rfl,ha⟩ <;> rcases hz with ⟨hb,rfl⟩ | ⟨rfl,hb⟩
    all_goals
      obtain ⟨h2,h3⟩ := (node_eq (by omega) (by omega)).mp (ha.trans hb.symm)
      have hij : i = j := by by_contra hn; simp only [hn,or_false] at h1 h3; omega
      subst j
      first | rfl | omega

lemma travels (a : Index m) (x) : (path a).passage (straight m) x := by
  intro i hi hu
  change i < 4 at hu
  refine ⟨a.1,a.2.val+i-1,by omega,?_,Or.inl ⟨?_,?_⟩⟩
  all_goals simp only [turn,Bool.false_eq_true,if_false,path]; congr 1; omega

noncomputable local instance (priority := 2500) pointChoice : DecidableEq (Point m) :=
  fun _ _ => Classical.propDecidable _

lemma through (a : Index m) : none ∈ (path a).inside := by
  refine mem_image.mpr ⟨3-a.2.val,mem_Ioo.mpr ⟨by omega,?_⟩,?_⟩
  · change 3-a.2.val < 4
    omega
  · simp [path,node,show a.2.val+(3-a.2.val)=3 by omega]

lemma identifies (b : Bool) : Function.Injective (fun a : Index m => (path a).turn b 0) := by
  intro i j he
  cases b <;> simp only [turn,Bool.false_eq_true,if_false,if_true,path,Nat.sub_zero] at he
  all_goals
    obtain ⟨hu,hv⟩ := (node_eq (by omega) (by omega)).mp he
    exact Prod.ext (hv.resolve_left (by omega)) (Fin.ext (by omega))

lemma distinct (m : ℕ) : Separate (path (m := m)) := by
  intro i j _ h
  exact identifies false (h 0 (Nat.zero_le _))

lemma choices (m : ℕ) : EndChoices (path (m := m)) 1 := by
  intro b x y
  by_cases hh : ∃ a : Index m, (path a).turn b 0 = x
  · obtain ⟨a,rfl⟩ := hh
    refine ⟨{((path a).turn b ((path a).len-1), (path a).turn b (path a).len)},
      by simp,fun i hi _ => ?_⟩
    rw [identifies b hi]
    simp
  · refine ⟨∅,by simp,fun i hi _ => (hh ⟨i,hi⟩).elim⟩

def law (m : ℕ) (_ : Point m) (_ : Unit) : ℝ := 1

lemma one_rare (v : Point m) : rare (straight m) (law m) 1 v := by
  intro u w
  simp only [mean,Fintype.sum_unique,law,one_mul]
  unfold event
  split_ifs <;> norm_num

lemma ends_rare (i : Index m) (b : Bool) :
    (2:ℝ)/2 ≤ (((path i).tailPath b 2).filter (rare (straight m) (law m) 1)).card := by
  have hh : ((path i).tailPath b 2).Nonempty :=
    ⟨_,mem_image.mpr ⟨3,mem_Ioo.mpr ⟨by change 4-2 < 3; decide,by change 3 < 4; decide⟩,rfl⟩⟩
  rw [filter_true_of_mem (fun v _ => one_rare v)]
  norm_num
  exact hh

theorem counterexample (m : ℕ) (hm : 2 ≤ m) :
    let d := (2*m:ℕ)
    let P := path (m := m)
    (∀ v, (Signs.degree (ends m) univ v : ℝ) ≤ (d:ℝ)^((1:ℝ))) ∧
    Above (ends m) univ (2*2) ∧
    (∀ i, 2*2 ≤ (P i).len ∧ ((P i).len:ℝ) ≤ (d:ℝ)^((1:ℝ))) ∧
    Separate P ∧ EndChoices P 1 ∧
    (∀ v a, 0 ≤ law m v a) ∧ (∀ v, ∑ a, law m v a = 1) ∧
    (∀ i b, (2:ℝ)/2 ≤ (((P i).tailPath b 2).filter (rare (straight m) (law m) 1)).card) ∧
    (d:ℝ)^((1:ℝ))*1*(1:ℝ)^((2:ℝ)/2) <
      ∑ i with none ∈ (P i).inside, mean (weight (law m)) (event ((P i).passage (straight m))) := by
  dsimp only
  simp only [Real.rpow_one,Real.one_rpow,mul_one]
  refine ⟨fun v => Nat.cast_le.mpr (degree_bound v),forest _ _,fun i =>
    ⟨le_rfl,Nat.cast_le.mpr (by change 4 ≤ 2*m; omega)⟩,distinct _,choices _,
    by simp [law],by simp [law],ends_rare,?_⟩
  rw [filter_true_of_mem (fun i _ => through i)]
  have he (i : Index m) : mean (weight (law m)) (event ((path i).passage (straight m))) = 1 := by
    have hh : event ((path i).passage (straight m)) = fun _ => 1 := by
      ext x
      exact if_pos (travels i x)
    rw [hh]
    exact mean_const (weight_sum (by simp [law])) _
  simp only [he,sum_const,card_univ,Index,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 2*m < m*3 by omega)

end LinearArboricity.Terminal.FixedExponent
