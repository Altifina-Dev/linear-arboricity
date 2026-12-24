import LinearArboricity.PrimeHalveGraph

/-! A sign has at most twelve tags of any one expander. It can
only occur in one sheet, and all tags of that expander in the
sheet terminate either at its hub or at the free vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Project.Level
open Signs Splitting Links Fragments

universe u

variable {V I J W : Type u} [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    {D : Input (W × V) I (J × W)} {L : W → SimpleGraph V} {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {c k d : ℕ}

variable {tags : J → W → V → Finset I} {large : J → Prop}
    {place : I → (W × V) × Bool} {f : I → Bool}

omit [Fintype I] in
lemma assigned (hu : Distinct tags)
    (hp : ∀ j i v a, a ∈ tags j i v → (place a).1 = (i,v))
    (large : J → Prop) (f : I → Bool) (a : I) (u : J × W)
    (ha : (prepare tags large place f).node a = some u) : u.2 = (place a).1.1 := by
  obtain ⟨v,hv⟩ := bundle_mem.mp (chosen_mem ((chosen_at_iff (large := large)
    (f := f) hu).mp ha)).2
  exact (congrArg Prod.fst (hp _ _ _ a hv)).symm

lemma balanced (hu : Distinct tags) (large : J → Prop)
    (place : I → (W × V) × Bool) (f : I → Bool) (u : J × W) :
    ∑ i ∈ atHub (prepare tags large place f).node u, value ((prepare tags large place f).side i) = 0 := by
  simp only [prepare,chosen_hub hu]
  by_cases h : large u.1
  · simp [chosen,h]
  · exact (chosen_active _ _ _ _ h).balanced

variable {R : Type u} {name : Inputs D L T p c → R} {bit : Inputs D L T p c → Bool}
    (δ : Decision (ends D L T p c) (polarity D L T p c) univ hub free (d^3) name bit)

include δ in
omit [Fintype J] in
lemma same_group (hs : ∀ i u, D.node i = some u → u.2 = (D.place i).1.1)
    {e a : I} (he : name (label D L T p c e) = name (label D L T p c a)) :
    (D.place e).1.1 = (D.place a).1.1 := by
  let u := fun v : Node V J W => decide (group v = (D.place a).1.1)
  have hh := δ.same u (fun e _ => by unfold u; rw [group_eq hs e]) _ (mem_univ _) _
    (mem_univ _) he
  change decide ((D.place e).1.1 = (D.place a).1.1) =
    decide ((D.place a).1.1 = (D.place a).1.1) at hh
  simpa using hh

include δ in
theorem law [Fintype R] (he : D = prepare tags large place f) (hu : Distinct tags)
    (hp : ∀ j i v a, a ∈ tags j i v → (place a).1 = (i,v))
    (hs : ∀ i v, ∑ j, ((tags j i v).card : ℝ) ≤ 2*c)
    (hk : Fintype.card W * c = k) (hk' : 0 < k) :
    Law tags (name ∘ label D L T p c) c k (fun _ => 12) (8*(d:ℝ)^3) := by
  let g := fun i b => ends D L T p c (label D L T p c i) b
  have ha : Influence g univ hub (d^3) (name ∘ label D L T p c) :=
    δ.toInfluence.pull (label D L T p c) id (fun _ _ => mem_univ _) (by intros; rfl)
      (by intros; rfl)
  have hc : 1 ≤ (c:ℝ) := by
    have hn : c ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hk
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [← Nat.cast_pow]
  refine Incidence.law (g := g) (S := univ) (hub := hub) ?_ ha hc
    (by exact_mod_cast hk) (by exact_mod_cast hk') hs
  have hb : ∀ i u, D.node i = some u → u.2 = (D.place i).1.1 := by
    rw [he]
    exact assigned hu hp _ _
  refine ⟨hu,subset_univ _,?_,?_,?_,?_⟩
  · intro e _
    refine ⟨true,?_⟩
    cases h : outlet D e <;> simp [g,label,ends,h,hub]
  · intro j i v e he' r u a ha' hn
    have hh := same_group δ hb (e := e) (a := a) hn
    rw [he] at hh
    change (place e).1.1 = (place a).1.1 at hh
    rw [hp _ _ _ _ he',hp _ _ _ _ ha'] at hh
    exact hh
  · intro j i
    refine ⟨{.inr (.inl (j,i)),.inr (.inr i)},(card_insert_le _ _).trans
      (by simp),?_⟩
    intro v e huv
    refine ⟨true,?_⟩
    change (Sum.inr (outlet D e) : Node V J W) ∈ _
    rw [he]
    cases h : (prepare tags large place f).node e with
    | none =>
      simp [outlet,h]
      exact congrArg Prod.fst (hp _ _ _ _ huv)
    | some a =>
      have hh := chosen_mem ((chosen_at_iff (large := large) (f := f) hu).mp h)
      have hr := bundle_unique hu hh.2 (bundle_mem.mpr ⟨v,huv⟩)
      have h' : a = (j,i) := Prod.ext hr.1 hr.2
      simp [outlet,h,h']
  · intro i v
    refine ⟨{.inl ((i,v),true),.inl ((i,v),false)},(card_insert_le _ _).trans
      (by simp),?_⟩
    intro j e huv
    refine ⟨false,?_⟩
    change (Sum.inl (site T (D.place e)) : Node V J W) ∈ _
    rw [he]
    change (Sum.inl (site T (place e)) : Node V J W) ∈ _
    simp only [site,hp _ _ _ _ huv]
    cases h : (place e).2 <;> by_cases ht : (i,v) ∈ T <;> simp [ht]

end LinearArboricity.Terminal.Project.Level
