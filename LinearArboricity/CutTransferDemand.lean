import LinearArboricity.CutTransferLocated

/-!
For a fixed color, each potential pair of ports corresponds to exactly
one offer. Recording the two sides in order identifies the pool edge.
-/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Join Body Scale Assign

variable {V C : Type*} [Fintype V] [Fintype C] {U : C → Type*} [∀ j, Fintype (U j)]
    {A B : Finset V} {D : A → B → ℝ} {d : ℕ} {k : ℝ} {b f : ∀ j, U j → Bool}
    {loc : ∀ j, U j → V} {e : Bijections b f}

noncomputable def edge (loc : ∀ j, U j → V) (b : ∀ j, U j → Bool) (S : Finset (Σ j, U j)) :
    Finset V × Finset V :=
  ((S.filter fun a ↦ b a.1 a.2 = true).image fun a ↦ loc a.1 a.2,
    (S.filter fun a ↦ b a.1 a.2 = false).image fun a ↦ loc a.1 a.2)

noncomputable def first (e : Bijections b f) (p : Offer (Sets b f)) : U p.1.1 :=
  if p.1.2 then p.2.1 else e p.1.1 p.1.2 p.2.2

noncomputable def last (e : Bijections b f) (p : Offer (Sets b f)) : U p.1.1 :=
  if p.1.2 then e p.1.1 p.1.2 p.2.2 else p.2.1

noncomputable def portsAt (loc : ∀ j, U j → V) (j : C) (v : V) :=
  univ.filter (fun a : Σ j, U j ↦ a.1 = j ∧ loc a.1 a.2 = v)

noncomputable def ends (e : Bijections b f) (p : Offer (Sets b f)) :
    (Σ j, U j) × (Σ j, U j) :=
  (⟨p.1.1,first e p⟩,⟨p.1.1,last e p⟩)

omit [Fintype C] in
lemma first_side (e : Bijections b f) (p : Offer (Sets b f)) :
    b p.1.1 (first e p) = true ∧ b p.1.1 (last e p) = false := by
  obtain ⟨⟨j,z⟩,x,y⟩ := p
  cases z <;> simp [first,last,(heads_mem.mp x.property).2,(tails_mem.mp (e j _ y).property).2]

omit [Fintype C] in
lemma ends_injective (e : Bijections b f) : Function.Injective (ends e) := by
  rintro ⟨⟨j,z⟩,x,y⟩ ⟨⟨i,w⟩,a,c⟩ h
  have hj : j = i := congrArg (fun p ↦ p.1.1) h
  subst i
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have he : z = w := by
    have hu : f j (first e ⟨(j,z),x,y⟩) = z := by
      cases z <;> simp [first,(heads_mem.mp x.property).1,(tails_mem.mp (e j _ y).property).1]
    have hv : f j (first e ⟨(j,w),a,c⟩) = w := by
      cases w <;> simp [first,(heads_mem.mp a.property).1,(tails_mem.mp (e j _ c).property).1]
    exact hu.symm.trans ((congrArg (fun p ↦ f p.1 p.2) h₁).trans hv)
  subst w
  have hh : x = a ∧ y = c := by
    cases z
    · simp only [ends,first,last,Bool.false_eq_true,↓reduceIte,Sigma.mk.injEq,heq_eq_eq,
        true_and,Subtype.val_inj] at h₁ h₂
      exact ⟨h₂,(e j false).injective h₁⟩
    · simp only [ends,first,last,↓reduceIte,Sigma.mk.injEq,heq_eq_eq,true_and,
        Subtype.val_inj] at h₁ h₂
      exact ⟨h₁,(e j true).injective h₂⟩
  rw [hh.1,hh.2]

omit [Fintype V] [Fintype C] in
lemma edge_offered (loc : ∀ j, U j → V) (e : Bijections b f) (p : Offer (Sets b f)) :
    edge loc b (offerPairs e p) = ({loc p.1.1 (first e p)},{loc p.1.1 (last e p)}) := by
  obtain ⟨⟨j,z⟩,x,y⟩ := p
  cases z <;> simp [edge,offerPairs,Join.pair,first,last,filter_insert,filter_singleton,
    (heads_mem.mp x.property).2,(tails_mem.mp (e j _ y).property).2]

omit [Fintype V] in
lemma portsAt_card {j : C} (a : Located (loc j) (b j) A B) (v : V) : (portsAt loc j v).card ≤ 2 := by
  let S := univ.filter fun u ↦ loc j u = v
  have hh : portsAt loc j v ⊆ S.image (Sigma.mk j) := by
    rintro ⟨i,u⟩ h
    obtain ⟨_,he,hv⟩ := mem_filter.mp h
    change i = j at he
    subst i
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  exact ((card_le_card hh).trans card_image_le).trans (a.bound v)

omit [Fintype V] in
theorem per_color (a : ∀ j, Located (loc j) (b j) A B)
    (e : Bijections b f) (u v : V) (S : Finset (Offer (Sets b f)))
    (hs : ∀ p ∈ S, edge loc b (offerPairs e p) = ({u},{v})) (j : C) :
    (S.filter fun p ↦ p.1.1 = j).card ≤ 4 := by
  let P := S.filter fun p ↦ p.1.1 = j
  have hh : P.image (ends e) ⊆ portsAt loc j u ×ˢ portsAt loc j v := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have he := hs p h₁
    simp only [edge_offered,Prod.mk.injEq,singleton_inj] at he
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₂,he.1⟩,mem_filter.mpr ⟨mem_univ _,h₂,he.2⟩⟩
  rw [← card_image_of_injective P (ends_injective e)]
  refine (card_le_card hh).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (portsAt_card (a j) u) (portsAt_card (a j) v)

end LinearArboricity.Cut.Draw

/-!
Using the per-edge bound in (M4) after deleting payments from the pool.
-/

namespace LinearArboricity.Cut.Draw

open Join Body Scale Assign

variable {V C : Type*} [Fintype V] [Fintype C] {U : C → Type*} [∀ j, Fintype (U j)]
    {A B : Finset V} {D : A → B → ℝ} {d : ℕ} {k : ℝ} {b f : ∀ j, U j → Bool}
    {loc : ∀ j, U j → V} {e : Bijections b f}

def Demand (loc : ∀ j, U j → V) (D : A → B → ℝ) (d : ℕ) (k : ℝ) :=
  ∀ u v, 0 < pad D u v →
    ((univ.filter fun j ↦ (∃ x, loc j x = u) ∧ (∃ y, loc j y = v)).card : ℝ) ≤
      11 * tau d^2 * k

def Available (loc : ∀ j, U j → V) (b : ∀ j, U j → Bool) (D : A → B → ℝ)
    (S : Finset (Σ j, U j)) :=
  ∃ u v, edge loc b S = ({u},{v}) ∧ 0 < pad D u v

omit [Fintype V] [Fintype C] in
lemma positive (loc : ∀ j, U j → V) (D : A → B → ℝ) (e : Bijections b f) (p : Offer (Sets b f)) :
    direction D p.1.2 (loc p.1.1 p.2.1) (loc p.1.1 (e p.1.1 p.1.2 p.2.2)) =
      pad D (loc p.1.1 (first e p)) (loc p.1.1 (last e p)) := by
  obtain ⟨⟨j,z⟩,x,y⟩ := p
  cases z <;> rfl

omit [Fintype V] in
lemma Demand.few (a : ∀ j, Located (loc j) (b j) A B) (h : Demand loc D d k)
    (hk : 0 ≤ k) (e : Bijections b f) (w : Finset V × Finset V)
    (S : Finset (Offer (Sets b f))) (hs : ∀ p ∈ S, edge loc b (offerPairs e p) = w ∧
      0 < direction D p.1.2 (loc p.1.1 p.2.1) (loc p.1.1 (e p.1.1 p.1.2 p.2.2))) :
    ((S.image fun p ↦ p.1.1).card : ℝ) ≤ 11 * tau d^2 * k ∧
    ∀ j, (S.filter fun p ↦ p.1.1 = j).card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp only [image_empty,filter_empty,card_empty,Nat.cast_zero]
    exact ⟨by positivity,by simp⟩
  obtain ⟨hw,hp'⟩ := hs p hp
  rw [positive] at hp'
  rw [edge_offered] at hw
  subst w
  refine ⟨le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h _ _ hp'),
    per_color a e _ _ _ (fun u hu ↦ (hs u hu).1)⟩
  intro j hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  have he := (hs q hq).1
  simp only [edge_offered,Prod.mk.injEq,singleton_inj] at he
  exact mem_filter.mpr ⟨mem_univ _,⟨_,he.1⟩,⟨_,he.2⟩⟩

end LinearArboricity.Cut.Draw

/-!
Deriving the weighted assignment instance from the unoriented ports.
The only incidence bound across colors is (M4).
-/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Join Body Scale Assign

variable {V C : Type*} [Fintype V] [Fintype C] {U : C → Type*} [∀ j, Fintype (U j)]
    {A B : Finset V} {J Q : SimpleGraph V} {D : A → B → ℝ} {d : ℕ} {k t : ℝ}
    {b f : ∀ j, U j → Bool} {loc : ∀ j, U j → V} {e : Bijections b f}
    {H : PoolData J Q A B d t D} {p : ∀ j, U j → U j}

lemma PoolData.entries (H : PoolData J Q A B d t D) (a : Expander J d) (x : A) (y : B) :
    array Q A B (share d J) t x y ≤ L2 d ^ 24 / t := by
  have hp := H.ready.pos
  have hm := pow_pos hp 12
  have ht := H.start.bounds.time
  have hu := H.start.left _ x.property
  have hv := H.start.right _ y.property
  unfold array
  split
  · rw [div_le_div_iff₀ (by positivity) ht]
    have h := mul_le_mul ((div_le_iff₀ hm).mp (a.share_le H.ready (H.left x.property)))
      ((div_le_iff₀ hm).mp (a.share_le H.ready (H.right y.property))) zero_le_one (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h ht.le]
  · positivity

lemma PoolData.range (H : PoolData J Q A B d t D) (a : Expander J d) (z : Bool) (x y : V) :
    0 ≤ direction D z x y ∧ direction D z x y ≤ L2 d^24/t := by
  have ht := H.start.bounds.time
  have hp := H.ready.pos
  have hh (u v) : 0 ≤ pad D u v ∧ pad D u v ≤ L2 d^24/t := by
    unfold pad
    split
    · split
      · exact ⟨H.unpaid.nonneg _ _,(H.unpaid.sub _ _).trans (H.entries a _ _)⟩
      · exact ⟨le_rfl,by positivity⟩
    · exact ⟨le_rfl,by positivity⟩
  cases z
  · exact hh y x
  · exact hh x y

omit [Fintype C] in
lemma Fits.size {j : C} (h : Fits H (loc j) (b j)) (a : Expander J d)
    (g : U j → Bool) (z : Bool) : Fintype.card ↥(heads (b j) g z) ≤ 2*n0 d := by
  rw [Fintype.card_coe]
  have hs : ∀ u ∈ heads (b j) g z, loc j u ∈ verts J := by
    intro u _
    cases hu : b j u
    · exact H.right ((h.right u).mpr hu)
    · exact H.left ((h.left u).mpr hu)
  rw [card_eq_sum_card_fiberwise hs]
  refine le_trans (sum_le_sum (fun v _ ↦ (card_le_card (filter_subset_filter _
    (subset_univ (heads (b j) g z)))).trans (h.bound v))) ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ a.size

omit [Fintype C] [Fintype V] in
lemma offer_allowed (D : A → B → ℝ) (loc : ∀ j, U j → V) (e : Bijections b f)
    (p : Offer (Sets b f))
    (h : 0 < direction D p.1.2 (loc p.1.1 p.2.1) (loc p.1.1 (e p.1.1 p.1.2 p.2.2))) :
    Available loc b D (offerPairs e p) := by
  rw [positive] at h
  exact ⟨_,_,edge_offered _ _ _,h⟩

theorem choose_instance (a : Expander J d) (h : ∀ j, Fits H (loc j) (b j))
    (hd : Demand loc D d k) (hk : 0 ≤ k) (hp : ∀ j, Pairing (p j)) :
    ∃ f : ∀ j, U j → Bool, (∀ j, Oriented (p j) (b j) (f j)) ∧
      (∀ z, Fintype.card (Sets b f z) ≤ 2*n0 d) ∧
      ∀ e, Nonempty (PoolInstance b f (Available loc b D) (edge loc b) e d k t V V) := by
  choose f σ hs hf ht hr using fun j ↦ (h j).orient (hp j)
  refine ⟨f,hf,fun z ↦ (h z.1).size a _ _,fun e ↦ ?_⟩
  let L (z : C × Bool) := physical (loc z.1) (fun u : Sets b f z ↦ (u:U z.1)) (hs z.1)
  let R (z : C × Bool) := physical (loc z.1) (fun u ↦ (e z.1 z.2 u:U z.1)) (hs z.1)
  refine ⟨⟨fun z ↦ σ z.1,L,R,fun z ↦ direction D z.2,fun z ↦ ht z.1,fun _ _ ↦ rfl,fun _ _ ↦ rfl,
    fun z ↦ (hr z.1 z.2 (e z.1 z.2)).1,fun z ↦ (hr z.1 z.2 (e z.1 z.2)).2,
    fun z u v ↦ (H.range a z.2 u v).1,fun z u v ↦ (H.range a z.2 u v).2,
    fun z x y ↦ offer_allowed D loc e ⟨z,x,y⟩,?_⟩⟩
  intro w
  refine hd.few (fun j ↦ (h j).toLocated) hk e w _ ?_
  intro x hx
  simp only [mem_filter] at hx
  exact hx.2

end LinearArboricity.Cut.Draw

/-!
Iterate over the bipartite expanders. Each original port carries a location,
a color and an expander label. The final statement compares actual locations.
-/

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {U : C → Type*} [∀ j, Fintype (U j)]
    {J Q : I → SimpleGraph V} {A B : I → Finset V} {D : ∀ i, A i → B i → ℝ}
    {d : ℕ} {k t : ℝ} {b : ∀ j, U j → Bool} {loc : ∀ j, U j → V}
    {c : ∀ j, U j → I} {p : ∀ j, U j → U j}

abbrev atLabel (c : ∀ j, U j → I) (loc : ∀ j, U j → V) (i : I) (j : C) (x : Group c i j) :=
  loc j x

theorem replace (hp : ∀ j, Pairing (p j)) (he : ∀ j, BalancedPorts (c j) (b j))
    (g : Growth 60000000 d) (hd : Ready d) (hi : Fintype.card C ≤ d)
    (ht : 0 < t) (hk : k ≤ 2*t) (hk' : 0 ≤ k)
    (a : ∀ i, Expander (J i) d) (H : ∀ i, PoolData (J i) (Q i) (A i) (B i) d t (D i))
    (h : ∀ i j, Fits (H i) (atLabel c loc i j) (groupSide c b i j))
    (m : ∀ i, Demand (atLabel c loc i) (D i) d k) :
    ∃ q : ∀ j, U j → U j,
      (∀ j, Abstract (q j) (c j) (b j) ∧ ∀ x y, c j x = c j y → Linked (p j) (q j) x y) ∧
      ∀ i, ∃ R : LocalPairs c i, Physical (Available (atLabel c loc i) (groupSide c b i) (D i))
        (edge (atLabel c loc i) (groupSide c b i)) R ∧
        ∀ j (x : ports (c j) i), q j x = (R j x : U j) :=
  replace_pools (M := fun _ ↦ V) (N := fun _ ↦ V) hp he g hd hi ht hk
    (fun i _ hP ↦ choose_instance (a i) (h i) (m i) hk' hP)

end LinearArboricity.Cut.Draw
