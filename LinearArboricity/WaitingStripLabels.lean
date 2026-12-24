import LinearArboricity.WaitingSignProduct

/-! Give each stripped trail one independent sign. Reversing any
subfamily leaves all sums unchanged. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {P : V → Prop}

lemma reverse_sum (g : Ends E V) (c : Ends E Bool) (v : V) (e : E) (x y : Bool) :
    contribution g c v e (x == y) = contribution g c v e x * value y := by
  simp only [contribution,val_eq,add_mul]
  split_ifs <;> ring

structure StripLabels (g : Ends E V) (c : Ends E Bool) (U : Finset E)
    (r : ℕ) (Q : E → Finset E) (s : E → Bool) : Prop where
  mem : ∀ e ∈ U, e ∈ Q e
  small : ∀ e ∈ U, (Q e).card ≤ 2*r
  total : ∀ (x : Finset E → Bool) v,
    ∑ e ∈ U, contribution g c v e (s e == x (Q e)) = 0

lemma Strips.labels (h : Strips g c r S R) :
    ∃ Q s, StripLabels g c (S \ R) r Q s := by
  induction h with
  | stop =>
    refine ⟨fun _ => ∅,fun _ => true,?_,?_,?_⟩ <;> simp
  | @take S R X hx hr _ _ hb h ih =>
    obtain ⟨Q,s,hq⟩ := ih
    obtain ⟨f,hf⟩ := hb
    let T := (S \ X) \ R
    let Q' := fun e => if e ∈ X then X else Q e
    let f' := fun e => if e ∈ X then f e else s e
    have hu : S \ R = X ∪ T := by
      ext e
      by_cases he : e ∈ X
      · have hn : e ∉ R := fun h' => (mem_sdiff.mp (h.sub h')).2 he
        simp [he,hx he,hn]
      · simp [he,T]
    have hd : Disjoint X T :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_sdiff.mp h').1).2 h
    rw [hu]
    refine ⟨Q',f',?_,?_,?_⟩
    · intro e he
      rcases mem_union.mp he with he|he
      · simpa only [Q',if_pos he] using he
      · simpa only [Q',if_neg (disjoint_right.mp hd he)] using hq.mem _ he
    · intro e he
      rcases mem_union.mp he with he|he
      · simpa only [Q',if_pos he] using hr
      · simpa only [Q',if_neg (disjoint_right.mp hd he)] using hq.small _ he
    · intro x v
      rw [sum_union hd]
      have h1 : ∑ e ∈ X, contribution g c v e (f' e == x (Q' e)) =
          (∑ e ∈ X, contribution g c v e (f e)) * value (x X) := by
        rw [sum_mul]
        exact sum_congr rfl fun e he => by simp only [f',Q',if_pos he,reverse_sum]
      rw [h1,hf,zero_mul,zero_add]
      refine Eq.trans (sum_congr rfl ?_) (hq.total x v)
      exact fun _ he => by simp only [f',Q',if_neg (disjoint_right.mp hd he)]

theorem signed_prepare [Fintype V] (r : ℕ) {hub : V → Prop}
    (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0) :
    ∃ F R a Q t, ∃ f : E → Bool, Prepared g c S r F R a ∧
      StripLabels g c (S \ (F ∪ R)) r Q t ∧
      ∀ v, hub v → ∑ e ∈ F ∪ R, contribution g c v e (f e) = 0 := by
  obtain ⟨F,b,hf⟩ := span g S ∅ univ (by simp)
  obtain ⟨R,hr,hred⟩ := strip g c r (S \ F)
  have hd : Disjoint F (S \ F) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hd' := hd.mono_right hr.sub
  obtain ⟨a,ha⟩ := charges hred hd' (b := b) fun e he f hf' => hf.unique e he f hf'
  have hu : F ∪ (S \ F) = S := by
    ext e
    by_cases h : e ∈ F
    · simp [h,hf.subset h]
    · simp [h]
  have hp : Prepared g c S r F R a := by
    refine ⟨hf.subset,hd',hr,hred,ha,
      fun _ => preserve hf (hr.sub.trans sdiff_subset),?_,?_,girth _ _ _⟩
    · intro v h
      exact hr.parity hd (by rwa [hu])
    · rw [prod_union hd',hr.factor,← prod_union hd,hu]
  obtain ⟨Q,t,ht⟩ := hr.labels
  obtain ⟨f,hs⟩ := hp.second_all (P := fun v => ¬ hub v) (s := s) hf
    (fun v hv => h v (not_not.mp hv))
  refine ⟨F,R,a,Q,t,f,hp,?_,fun v hv => hs v (not_not.mpr hv)⟩
  rwa [show S \ (F ∪ R) = (S \ F) \ R by ext e; simp; tauto]

end LinearArboricity.Terminal.Links
