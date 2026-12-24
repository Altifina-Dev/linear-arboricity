import LinearArboricity.CutTransferOrientation
import LinearArboricity.CutTransferAssignPool

/-! Simultaneous port matching in all colors of one bipartite expander. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Join

open Assign

variable {C J : Type*} [Fintype C] [Fintype J] {U : C → Type*} [∀ j, Fintype (U j)]
    {p : ∀ j, U j → U j} {b f : ∀ j, U j → Bool}
    {G : Finset (Σ j, U j) → Prop} {tag : Finset (Σ j, U j) → J}

abbrev Sets (b f : ∀ j, U j → Bool) (z : C × Bool) := ↥(heads (b z.1) (f z.1) z.2)
abbrev Bijections (b f : ∀ j, U j → Bool) :=
  ∀ j v, heads (b j) (f j) v ≃ tails (b j) (f j) v

noncomputable def pair (j : C) (x y : U j) : Finset (Σ j, U j) := {⟨j,x⟩,⟨j,y⟩}

noncomputable def offerPairs (e : Bijections b f) (a : Offer (Sets b f)) :=
  pair a.1.1 (a.2.1:U a.1.1) (e a.1.1 a.1.2 a.2.2)

def Physical (G : Finset (Σ j, U j) → Prop) (tag : Finset (Σ j, U j) → J)
    (r : ∀ j, U j → U j) :=
  (∀ j x, G (pair j x (r j x))) ∧
  ∀ j x k y, tag (pair j x (r j x)) = tag (pair k y (r k y)) →
      pair j x (r j x) = pair k y (r k y)

def Allocates (b f : ∀ j, U j → Bool) (G : Finset (Σ j, U j) → Prop)
    (tag : Finset (Σ j, U j) → J) :=
  ∀ e : Bijections b f, ∃ F : ∀ z, Sets b f z → Sets b f z → Prop,
    (∀ z, Solves (F z)) ∧ (∀ z x y, F z x y → G (offerPairs e ⟨z,x,y⟩)) ∧
    ∀ z x y z' x' y', F z x y → F z' x' y' →
      tag (offerPairs e ⟨z,x,y⟩) = tag (offerPairs e ⟨z',x',y'⟩) →
        (⟨z,x,y⟩ : Offer (Sets b f)) = ⟨z',x',y'⟩

omit [Fintype C] [Fintype J] in
theorem all_colors (hp : ∀ j, Pairing (p j)) (hb : ∀ j, EqualSides (b j))
    (hf : ∀ j, Oriented (p j) (b j) (f j)) (h : Allocates b f G tag) :
    ∃ r : ∀ j, U j → U j, Physical G tag r ∧
      ∀ j, Pairing (r j) ∧ (∀ x, b j (r j x) ≠ b j x) ∧ ∀ x y, Linked (p j) (r j) x y := by
  choose e he using fun j ↦ one_color (hp j) (hb j) (hf j)
  obtain ⟨F,hF,hg,hu⟩ := h e
  have hh (j) := he j (fun v ↦ F (j,v)) (fun v ↦ hF (j,v))
  unfold Solution at hh
  choose r hr hs hl hm using hh
  have hr' (j) (x : U j) : ∃ a : Offer (Sets b f), F a.1 a.2.1 a.2.2 ∧
      pair j x (r j x) = offerPairs e a := by
    have aux (u : U j) (hf' : f j u = true) :
        ∃ a : Offer (Sets b f), F a.1 a.2.1 a.2.2 ∧ pair j u (r j u) = offerPairs e a := by
      let v := b j u
      let i : heads (b j) (f j) v := ⟨u,heads_mem.mpr ⟨hf',rfl⟩⟩
      obtain ⟨y,hy,hxy⟩ := hm j v i
      exact ⟨⟨(j,v),i,y⟩,hy,congrArg (pair j u) hxy⟩
    by_cases h : f j x = true
    · exact aux x h
    have h₁ : ∃ i v, f j i = true ∧ r j i = v ∧ v = x := by
      let v := !b j x
      let z : tails (b j) (f j) v := ⟨x,by simp [v,h]⟩
      have ht (a : heads (b j) (f j) v) : ∃ a', F (j,v) a a' ∧ r j a = e j v a' :=
        hm j v a
      have hsur : Function.Surjective (fun a : heads (b j) (f j) v ↦
          Classical.choose (ht a)) := by
        apply Finite.injective_iff_surjective.mp
        intro a b hab
        apply Subtype.ext
        apply (hr j).inverse.injective
        exact (Classical.choose_spec (ht a)).2.trans
          ((congrArg (fun u ↦ (e j v u:U j)) hab).trans (Classical.choose_spec (ht b)).2.symm)
      obtain ⟨a,ha⟩ := hsur ((e j v).symm z)
      have hd := (Classical.choose_spec (ht a)).2
      dsimp only at ha
      rw [ha,Equiv.apply_symm_apply] at hd
      exact ⟨a,x,(heads_mem.mp a.property).1,hd,rfl⟩
    obtain ⟨u,_,hf',hu,rfl⟩ := h₁
    obtain ⟨a,hF,ha⟩ := aux u hf'
    rw [← hu,(hr j).inverse]
    exact ⟨a,hF,by rw [← ha,pair,pair,pair_comm]⟩
  refine ⟨r,⟨?_,?_⟩,fun j ↦ ⟨hr j,hs j,hl j⟩⟩
  · intro j x
    obtain ⟨⟨z,u,v⟩,ha,h₁⟩ := hr' j x
    rw [h₁]
    exact hg z u v ha
  · intro j x k y he
    obtain ⟨⟨z,u,v⟩,ha,h₁⟩ := hr' j x
    obtain ⟨⟨z',u',v'⟩,hb,h₂⟩ := hr' k y
    rw [h₁,h₂] at he ⊢
    exact congrArg (offerPairs e) (hu _ _ _ _ _ _ ha hb he)

end LinearArboricity.Cut.Join

/-! Combining the weighted port bounds with simultaneous assignments across colors. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Join

open Assign

variable {C J : Type*} [Fintype C] [Fintype J] {U : C → Type*} [∀ j, Fintype (U j)]
    {p : ∀ j, U j → U j} {b f : ∀ j, U j → Bool}
    {G : Finset (Σ j, U j) → Prop} {tag : Finset (Σ j, U j) → J}

open Body Scale

variable {d : ℕ} {k t : ℝ} {M N : Type*}

omit [Fintype C] in
theorem four_pairs {A : Type*} (S : Finset A) (color : A → C)
    (hc : ((S.image color).card : ℝ) ≤ 11 * tau d^2 * k)
    (hp : ∀ j, (S.filter fun a ↦ color a = j).card ≤ 4) :
    (S.card : ℝ) ≤ 44 * tau d^2 * k := by
  have he : S ⊆ (S.image color).biUnion fun j ↦ S.filter fun a ↦ color a = j := by
    exact fun a ha ↦ mem_biUnion.mpr ⟨_,mem_image_of_mem color ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hh : S.card ≤ (S.image color).card * 4 := by
    refine (card_le_card he).trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum (fun j _ ↦ hp j)).trans (by simp)
  have ha := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at ha
  linarith only [ha,hc]

structure PoolInstance (b f : ∀ j, U j → Bool) (G : Finset (Σ j, U j) → Prop)
    (tag : Finset (Σ j, U j) → J) (e : Bijections b f)
    (d : ℕ) (k t : ℝ) (M N : Type*) where
  rate : C × Bool → ℝ
  left : ∀ z, Side M (Sets b f z)
  right : ∀ z, Side N (Sets b f z)
  W : C × Bool → M → N → ℝ
  min : ∀ i, tau d ≤ rate i
  lm : ∀ i x, (left i).mass x = 1/rate i
  rm : ∀ i x, (right i).mass x = 1/rate i
  bal : ∀ i, Balanced (W i) (left i) (right i) (2/L3 d^18)
  cuts : ∀ i, Expands (W i) (left i) (right i) (1/L2 d^2100/200)
  pos : ∀ i u v, 0 ≤ W i u v
  bound : ∀ i u v, W i u v ≤ L2 d^24/t
  allowed : ∀ z x y, 0 < W z ((left z).row x) ((right z).row y) →
    G (offerPairs e ⟨z,x,y⟩)
  few : ∀ j,
    let S := univ.filter fun p : Offer (Sets b f) ↦
      tag (offerPairs e p) = j ∧ 0 < W p.1 ((left p.1).row p.2.1) ((right p.1).row p.2.2)
    ((S.image fun p ↦ p.1.1).card : ℝ) ≤ 11*tau d^2*k ∧
      ∀ a, (S.filter fun p ↦ p.1.1 = a).card ≤ 4

theorem allocate (g : Growth 60000000 d) (hd : Ready d)
    (hi : Fintype.card C ≤ d) (hn : ∀ z, Fintype.card (Sets b f z) ≤ 2*n0 d)
    (ht : 0 < t) (hk : k ≤ 2*t)
    (a : ∀ e, Nonempty (PoolInstance b f G tag e d k t M N)) :
    Allocates b f G tag := by
  intro e
  obtain ⟨A⟩ := a e
  have he : Fintype.card (C × Bool) ≤ 2*d := by simp; omega
  obtain ⟨F,hF,hg,hu⟩ := assign_pool (tag := fun p ↦ tag (offerPairs e p)) g hd he hn ht hk
    A.min A.lm A.rm A.bal A.cuts A.pos A.bound (fun j ↦
      four_pairs _ (fun p ↦ p.1.1) (A.few j).1 (A.few j).2)
  exact ⟨F,hF,fun z x y h ↦ A.allowed _ _ _ (hg z x y h),hu⟩

end LinearArboricity.Cut.Join

/-! Replacing every abstract pair by a distinct available edge of its own pool. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Join

open Body Scale

variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J] {U : C → Type*} [∀ j, Fintype (U j)]
    {p : ∀ j, U j → U j} {c : ∀ j, U j → I} {b : ∀ j, U j → Bool}

omit [Fintype I] in
theorem side_count {Z : Type*} [Fintype Z] (c : Z → I) (b : Z → Bool) (i : I) (v : Bool) :
    (side (fun x : ports c i ↦ b x) v).card = (onSide c b i v).card := by
  let S := side (fun x : ports c i ↦ b x) v
  have he : S.image Subtype.val = onSide c b i v := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,mem_ports.mp z.property,
        (side_mem (b := fun y : ports c i ↦ b y) (u := z)).mp hz⟩
    · intro h
      obtain ⟨_,hc,hb⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨x,mem_ports.mpr hc⟩,side_mem.mpr hb,rfl⟩
  exact (card_image_of_injective S Subtype.val_injective).symm.trans (congrArg Finset.card he)

abbrev Group (c : ∀ j, U j → I) (i : I) (j : C) := ↥(ports (c j) i)
abbrev groupSide (c : ∀ j, U j → I) (b : ∀ j, U j → Bool) (i : I) (j : C) (x : Group c i j) :=
  b j x

variable {G : ∀ i, Finset (Σ j, Group c i j) → Prop}
    {tag : ∀ i, Finset (Σ j, Group c i j) → J} {M N : I → Type*}
    {d : ℕ} {k t : ℝ}

theorem replace_pools (hp : ∀ j, Pairing (p j))
    (he : ∀ j, BalancedPorts (c j) (b j))
    (g : Growth 60000000 d) (hd : Ready d)
    (hi : Fintype.card C ≤ d) (ht : 0 < t) (hk : k ≤ 2*t)
    (h : ∀ i, ∀ P : LocalPairs c i, (∀ j, Pairing (P j)) →
      ∃ f : ∀ j, Group c i j → Bool, (∀ j, Oriented (P j) (groupSide c b i j) (f j)) ∧
        (∀ z, Fintype.card (Sets (groupSide c b i) f z) ≤ 2*n0 d) ∧
        ∀ e, Nonempty (PoolInstance (groupSide c b i) f (G i) (tag i) e d k t (M i) (N i))) :
    ∃ q : ∀ j, U j → U j,
      (∀ j, Abstract (q j) (c j) (b j) ∧ ∀ x y, c j x = c j y → Linked (p j) (q j) x y) ∧
      ∀ i, ∃ R : LocalPairs c i, Physical (G i) (tag i) R ∧
        ∀ j (x : ports (c j) i), q j x = (R j x : U j) := by
  have hb (i : I) (j : C) : EqualSides (groupSide c b i j) := by
    unfold EqualSides groupSide
    rw [side_count,side_count]
    exact he j i
  have hh : Joins c b (fun i ↦ Physical (G i) (tag i)) := by
    intro i P hP
    obtain ⟨f,hf,hn,ha⟩ := h i P hP
    exact all_colors hP (hb i) hf (allocate g hd hi hn ht hk ha)
  obtain ⟨q,hq,hq'⟩ := replace_all hp he hh univ
  exact ⟨q,hq,fun i ↦ hq' i (mem_univ _)⟩

end LinearArboricity.Cut.Join
