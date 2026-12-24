import LinearArboricity.CutTransferDemand

/-!
Physical pool edges, on the original vertices. Each directed edge has at
most one occurrence. Reversing an edge corresponds to exchanging its two
ports by the final pairing.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V C : Type*} [Fintype V] [Fintype C] {U : C → Type*} [∀ j, Fintype (U j)]
    {A B : Finset V} {P : SimpleGraph V} {D : A → B → ℝ}
    {b : ∀ j, U j → Bool} {loc : ∀ j, U j → V} {q : ∀ j, U j → U j}

def Supported (D : A → B → ℝ) (P : SimpleGraph V) :=
  ∀ u v, 0 < pad D u v → P.Adj u v

def UniqueEdges (loc : ∀ j, U j → V) (q : ∀ j, U j → U j) :=
  ∀ j x k y, loc j x = loc k y → loc j (q j x) = loc k (q k y) →
    (⟨j,x⟩ : Σ j, U j) = ⟨k,y⟩

omit [Fintype V] [Fintype C] [∀ j, Fintype (U j)] in
lemma edge_pair (loc : ∀ j, U j → V) {j : C} {x y : U j} (h : b j y ≠ b j x) :
    edge loc b (Join.pair j x y) = if b j x then
      ({loc j x},{loc j y}) else ({loc j y},{loc j x}) := by
  cases h₁ : b j x <;> cases h₂ : b j y <;>
    simp_all [edge,Join.pair,filter_insert,filter_singleton]

omit [Fintype V] [Fintype C] [∀ j, Fintype (U j)] in
lemma Available.adj {j : C} {x y : U j} (h : Available loc b D (Join.pair j x y))
    (hf : b j y ≠ b j x) (hp : Supported D P) : P.Adj (loc j x) (loc j y) := by
  obtain ⟨u,v,he,hu⟩ := h
  rw [edge_pair _ hf] at he
  split at he
  · simp only [Prod.mk.injEq,singleton_inj] at he
    rw [he.1,he.2]
    exact hp u v hu
  · simp only [Prod.mk.injEq,singleton_inj] at he
    rw [he.1,he.2]
    exact (hp u v hu).symm

omit [Fintype V] [Fintype C] in
lemma distinct (h : Physical (Available loc b D) (edge loc b) q)
    (a : ∀ j, Located (loc j) (b j) A B) (hf : ∀ j x, b j (q j x) ≠ b j x) :
    UniqueEdges loc q := by
  intro j x k y h₁ h₂
  have hb : b j x = b k y := by
    have hh : b j x = true ↔ b k y = true := by
      rw [← (a j).left,h₁,(a k).left]
    exact Bool.eq_iff_iff.mpr hh
  have he := h.2 j x k y (by rw [edge_pair _ (hf j x),edge_pair _ (hf k y),hb,h₁,h₂])
  have hm : (⟨j,x⟩ : Σ j, U j) ∈ Join.pair k y (q k y) := by rw [← he]; simp [Join.pair]
  rw [Join.pair,mem_insert,mem_singleton] at hm
  exact hm.resolve_right fun hh ↦ hf k y ((congrArg (fun z ↦ b z.1 z.2) hh).symm.trans hb)

end LinearArboricity.Cut.Draw

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {U : C → Type*} [∀ j, Fintype (U j)]
    {J Q P : I → SimpleGraph V} {A B : I → Finset V} {D : ∀ i, A i → B i → ℝ}
    {d : ℕ} {k t : ℝ} {b : ∀ j, U j → Bool} {loc : ∀ j, U j → V}
    {c : ∀ j, U j → I} {p q : ∀ j, U j → U j}

structure Replacement (p q : ∀ j, U j → U j) (c : ∀ j, U j → I) (b : ∀ j, U j → Bool)
    (loc : ∀ j, U j → V) (P : I → SimpleGraph V) : Prop where
  pair : ∀ j, Abstract (q j) (c j) (b j)
  circuit : ∀ j x y, c j x = c j y → Linked (p j) (q j) x y
  edges : ∀ j x, (P (c j x)).Adj (loc j x) (loc j (q j x))
  unique : UniqueEdges loc q

omit [Fintype V] [Fintype C] [Fintype I] in
lemma realize (hq : ∀ j, Abstract (q j) (c j) (b j) ∧ ∀ x y, c j x = c j y → Linked (p j) (q j) x y)
    (hr : ∀ i, ∃ R : LocalPairs c i, Physical (Available (atLabel c loc i) (groupSide c b i) (D i))
        (edge (atLabel c loc i) (groupSide c b i)) R ∧
        ∀ j (x : ports (c j) i), q j x = (R j x : U j))
    (h : ∀ i j, Located (atLabel c loc i j) (groupSide c b i j) (A i) (B i))
    (hp : ∀ i, Supported (D i) (P i))
    (hd : ∀ i k u v, (P i).Adj u v → (P k).Adj u v → i = k) :
    Replacement p q c b loc P := by
  choose R hR he using hr
  have hf i j (x : Group c i j) : groupSide c b i j (R i j x) ≠ groupSide c b i j x := by
    unfold groupSide
    rw [← he]
    exact (hq j).1.side x
  have ha (j) (x : U j) : (P (c j x)).Adj (loc j x) (loc j (q j x)) := by
    let i := c j x
    let z : Group c i j := ⟨x,mem_ports.mpr rfl⟩
    have hh := ((hR i).1 j z).adj (hf i j z) (hp i)
    change (P i).Adj (loc j x) (loc j (q j z))
    rw [he]
    exact hh
  refine ⟨fun j ↦ (hq j).1,fun j ↦ (hq j).2,ha,?_⟩
  intro j x k y h₁ h₂
  have h₃ := ha k y
  rw [← h₁,← h₂] at h₃
  have hi := hd _ _ _ _ (ha j x) h₃
  let i := c j x
  let u : Group c i j := ⟨x,mem_ports.mpr rfl⟩
  let v : Group c i k := ⟨y,mem_ports.mpr hi.symm⟩
  have h₄ : atLabel c loc i j (R i j u) = atLabel c loc i k (R i k v) := by
    unfold atLabel
    rw [← he,← he]
    exact h₂
  have hh := distinct (hR i) (h i) (hf i) j u k v h₁ h₄
  exact congrArg (fun z : Σ j, Group c i j ↦ (⟨z.1,z.2⟩ : Σ j, U j)) hh

theorem replacement (hp : ∀ j, Pairing (p j)) (he : ∀ j, BalancedPorts (c j) (b j))
    (g : Growth 60000000 d) (hd : Ready d) (hi : Fintype.card C ≤ d)
    (ht : 0 < t) (hk : k ≤ 2*t) (hk' : 0 ≤ k)
    (a : ∀ i, Expander (J i) d) (H : ∀ i, PoolData (J i) (Q i) (A i) (B i) d t (D i))
    (h : ∀ i j, Fits (H i) (atLabel c loc i j) (groupSide c b i j))
    (m : ∀ i, Demand (atLabel c loc i) (D i) d k)
    (hs : ∀ i, Supported (D i) (P i))
    (hu : ∀ i l u v, (P i).Adj u v → (P l).Adj u v → i = l) :
    ∃ q, Replacement p q c b loc P := by
  obtain ⟨q,hq,hr⟩ := replace hp he g hd hi ht hk hk' a H h m
  exact ⟨q,realize hq hr (fun i j ↦ (h i j).toLocated) hs hu⟩

end LinearArboricity.Cut.Draw

/-!
Deleting edges used for payments. At most one incident edge is removed at
every vertex, so the two weighted arrays differ in at most one entry per row.
-/

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V : Type*} [Fintype V] {A B : Finset V} {J Q P : SimpleGraph V} {d : ℕ} {t : ℝ}

structure Payment (Q P : SimpleGraph V) : Prop where
  sub : P ≤ Q
  lost : ∀ u, (Q.neighborFinset u \ P.neighborFinset u).card ≤ 1

omit [Fintype V] in
lemma supported (P : SimpleGraph V) (A B : Finset V) (w : V → ℝ) (t : ℝ) :
    Supported (array P A B w t) P := by
  intro u v h
  unfold pad array at h
  split_ifs at h <;> first | assumption | exact False.elim (lt_irrefl _ h)

lemma Payment.changed (h : Payment Q P) {r : V → ℝ} (u : A) (v : B)
    (e : array P A B r t u v ≠ array Q A B r t u v) : Q.Adj u v ∧ ¬ P.Adj u v := by
  by_cases hp : P.Adj u v
  · exact False.elim (e (by simp [array,hp,h.sub hp]))
  by_cases hq : Q.Adj u v
  · exact ⟨hq,hp⟩
  exact False.elim (e (by simp [array,hp,hq]))

lemma Payment.row (h : Payment Q P) (u : V) (S : Finset ↥B)
    (a : ∀ v ∈ S, Q.Adj u v ∧ ¬ P.Adj u v) : S.card ≤ 1 := by
  rw [← card_image_of_injective S Subtype.val_injective]
  refine (card_le_card ?_).trans (h.lost u)
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  simpa only [mem_sdiff,mem_neighborFinset] using a v hv

lemma Payment.unpaid (h : Payment Q P) (a : PoolStart J Q A B d t) :
    Unpaid (array Q A B (share d J) t) (array P A B (share d J) t) := by
  refine ⟨fun u v ↦ ?_,fun u v ↦ ?_,fun u ↦ ?_,fun v ↦ ?_⟩
  · have ht := a.bounds.time
    have hu := a.left _ u.property
    have hv := a.right _ v.property
    unfold array
    split <;> positivity
  · by_cases hp : P.Adj u v
    · simp [array,hp,h.sub hp]
    · rw [array,if_neg hp]
      exact a.bounds.nonneg _ _
  · exact h.row u _ fun v hv ↦ h.changed u v (mem_filter.mp hv).2
  · refine h.row v _ fun u hu ↦ ?_
    obtain ⟨h₁,h₂⟩ := h.changed u v (mem_filter.mp hu).2
    exact ⟨h₁.symm,fun he ↦ h₂ he.symm⟩

lemma Payment.data (h : Payment Q P) (a : PoolStart J Q A B d t)
    (g : Growth 3000 d) (hd : Ready d) (ht : L4 d ≤ t) (hb : Bounded J d)
    (ha : A ⊆ verts J) (hb' : B ⊆ verts J) :
    PoolData J Q A B d t (array P A B (share d J) t) :=
  ⟨a,g,hd,ht,hb,ha,hb',h.unpaid a⟩

end LinearArboricity.Cut.Draw

/-!
A graph formulation with the post-matching multiplicity bound. This
uses no information about the lengths of the outside paths.
-/

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {U : C → Type*} [∀ j, Fintype (U j)]
    {J Q P : I → SimpleGraph V} {A B : I → Finset V}
    {d : ℕ} {k t : ℝ} {b : ∀ j, U j → Bool} {loc : ∀ j, U j → V}
    {c : ∀ j, U j → I} {p : ∀ j, U j → U j}

structure ColorData (c : ∀ j, U j → I) (b : ∀ j, U j → Bool) (loc : ∀ j, U j → V)
    (i : I) (j : C) (a : PoolStart (J i) (Q i) (A i) (B i) d t) : Prop
    extends Located (atLabel c loc i j) (groupSide c b i j) (A i) (B i) where
  first : Prepared (J i) d t (rows (atLabel c loc i j) (A i)) a.left
    (array (Q i) (A i) (B i) (share d (J i)) t)
  second : Prepared (J i) d t (rows (atLabel c loc i j) (B i)) a.right
    (transpose (array (Q i) (A i) (B i) (share d (J i)) t))

def Coincidences (c : ∀ j, U j → I) (loc : ∀ j, U j → V) (Q : I → SimpleGraph V)
    (d : ℕ) (k : ℝ) :=
  ∀ i u v, (Q i).Adj u v →
    ((univ.filter fun j ↦ (∃ x : Group c i j, loc j x = u) ∧ (∃ y : Group c i j, loc j y = v)).card
      : ℝ) ≤ 11 * tau d^2 * k

theorem replace_graph (hp : ∀ j, Pairing (p j)) (he : ∀ j, BalancedPorts (c j) (b j))
    (g : Growth 60000000 d) (g' : Growth 3000 d) (hd : Ready d) (hi : Fintype.card C ≤ d)
    (ht : 0 < t) (hk : k ≤ 2*t) (hk' : 0 ≤ k) (ht' : L4 d ≤ t)
    (a : ∀ i, Expander (J i) d) (hb : ∀ i, Bounded (J i) d)
    (hl : ∀ i, A i ⊆ verts (J i)) (hr : ∀ i, B i ⊆ verts (J i))
    (s : ∀ i, PoolStart (J i) (Q i) (A i) (B i) d t)
    (h : ∀ i j, ColorData c b loc i j (s i))
    (m : Coincidences c loc Q d k)
    (pay : ∀ i, Payment (Q i) (P i))
    (hu : ∀ i l u v, (Q i).Adj u v → (Q l).Adj u v → i = l) :
    ∃ q, Replacement p q c b loc P := by
  have H i := (pay i).data (s i) g' hd ht' (hb i) (hl i) (hr i)
  have hs i := supported (P i) (A i) (B i) (share d (J i)) t
  exact replacement hp he g hd hi ht hk hk' a H
    (fun i j ↦ ⟨(h i j).toLocated,(h i j).first,(h i j).second⟩)
    (fun i u v h ↦ m i u v ((pay i).sub (hs i u v h))) hs
    (fun i l u v x y ↦ hu i l u v ((pay i).sub x) ((pay l).sub y))

end LinearArboricity.Cut.Draw
