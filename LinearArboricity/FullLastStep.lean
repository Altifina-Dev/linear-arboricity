import LinearArboricity.FullLastCarry
import LinearArboricity.RoundThree

/-! Scheduling the next real pairs jointly with all the ordinary
tests and retaining sockets by parent. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]
    {σ : Spec V} {S : Bag V} {R : I → Bag V}

open Separation

namespace RoundBoard

variable {R : I → V → Finset V} {Z : Finset V}

set_option maxHeartbeats 800000 in
theorem step_marked (h : Course b i s A D n)
    (p : RoundBoard b i s A D n (2*k) r z m I U)
    (hfit : SocketRoom σ S p.graph (marks p.labels) (2*k))
    (he : 2^r*(2*k) = b.ks.get i) (hs : Payment.sep b.w i.val ≤ 4*(2*k))
    (ha : ∀ j, Request (p.graph j) (R j) (2*k))
    (hc : Turn.Choice p.labels p.graph R (2*k) b.d p.X (fun j => Body.weight b.d (D j).J)) :
    ∃ (q : RoundBoard b i s A D n k (r+1) (z+1) (m+1) (I × Bool) U) (Y : Finset V),
      SocketRoom σ S q.graph (marks q.labels) k ∧ q.X = p.X ∪ Y ∧ Recent b.G Y 1 ∧ (∀ v, degIn b.G Y v ≤ 4) ∧
      ∀ j u, q.graph (j,u) ≤ p.graph j ∧
        ∀ x, ((q.graph (j,u)).neighborFinset x ∩ R j x).card ≤ 1 := by
  have a := p.asks ha
  have s₀ := s.subjects h.matches_task
  have ht := (separation_cost (b := b) (i := i) hs).2
  have hk : 1 ≤ ((2*k:ℕ):ℝ) := le_trans (by norm_num) ht
  have hr := (stages_depth he (show 0 < 2*k by exact_mod_cast hk)).2.2.2
  have ht' := p.tests.book.protect s₀ hr h.source
  have hp := (b.measures h.watch).combine ht' (by exact_mod_cast h.transfer.two)
  have hw (j : b.BodyID) : 0 ≤ Body.weight b.d (D j).J :=
    (div_nonneg b.large.regular.dpos.le (pow_nonneg b.large.regular.pos.le 24)).trans
      ((s₀.sites j).expander.lower b.large.regular)
  obtain ⟨E,B,P,hel,hp',hx,hb,hμ,hdeg,hy,hP⟩ :=
    Turn.transfer a hc h.transfer hw b.opening.ranks.degree p.sub
      (fun j j' e he hf => p.exposed.unique j j' e ((p.mem j e).mp he) ((p.mem j' e).mp hf))
      (fun j e he => p.exposed.free j e ((p.mem j e).mp he)) p.exposed.receiver hp
  have hr' := p.capacity.room p.tests.book
  have hs' := h.source
  obtain ⟨f,hf,htest,hcost⟩ := Turn.decide_all a hP s₀ hk p.tests.book.cost p.X hr'
    (fun g j => p.tests.book.mass s₀ hr j g (hs'.union j) (hs'.apart j)
      (hs'.balanced j) (hs'.size j)) h.range
  let T := Turn.child p.T (B.image Subtype.val) f
  let w : U → Bool := fun u => f (.inl u)
  have hd : ∀ j, Balance.Divide (p.T j \ B.image Subtype.val) (fun u => T (j,u)) :=
    Turn.child_divide _ _ _
  have hu : ∀ e ∈ E, ∃ j, e ∈ p.T j := fun e he =>
    (hp' e he).imp fun j hj => (p.mem j e).mp hj
  have hex := p.exposed.advance hel hu hx hb (fun a => hμ (Sum.inl a)) hd
  have hv : Turn.Capacity (p.labels.branch w) (fun j => portion b.H (T j)) k :=
    Turn.Exact.room (G := b.H) (T := p.T) hf a
  have htmp : (p.X ∪ Transfer.blocked p.N B) \ p.X = Transfer.blocked p.N B := by
    ext x
    have hh : x ∈ p.X → x ∉ Transfer.blocked p.N B := fun hy => disjoint_left.mp hb hy
    simp only [mem_sdiff,mem_union]
    tauto
  have hrec := Turn.Checks.advance (Y := p.X ∪ Transfer.blocked p.N B)
    p.tests s₀ hs' htest hv subset_union_left (fun j g => by
      rw [htmp]
      exact hμ (Sum.inr (j,g)))
  have hc' := p.expenses.advance hcost b.large.regular.dpos
    (by exact_mod_cast (Payment.dyadic b.w i.val).pos)
    (by exact_mod_cast hs) hk p.tests.book.cost
  have hsub (j : I × Bool) : T j ⊆ p.T j.1 :=
    fun e he => (mem_sdiff.mp ((hd j.1 e j.2).mp he).1).1
  let q : RoundBoard b i s A D n k (r+1) (z+1) (m+1) (I × Bool) U :=
    ⟨_,_,_,T,p.o ∘ Prod.fst,p.labels.branch w,hex,hv,hc',hrec,
    fun j x y hxy => p.directed j.1 x y (hsub j hxy),
    fun j => (hsub j).trans (p.real j.1),p.left,p.right⟩
  have hs (j : I × Bool) : q.graph j ≤ p.graph j.1 :=
    fun _ _ hxy => ⟨hxy.1,hsub j hxy.2⟩
  refine ⟨q,_,p.descend q hfit hs w rfl,rfl,hy,hdeg,?_⟩
  intro j u
  exact ⟨fun _ _ hxy => ⟨hxy.1,hsub (j,u) hxy.2⟩,
    Turn.Exact.deals (G := b.H) (T := p.T) hf a j u⟩

variable {G F : I → SimpleGraph V} {Y : Finset V} {f : I → V → Fin 3}

theorem Scheduled.advance_marked (h : Course b i s A D n)
    {p : RoundBoard b i s A D n (2*k) r z m I U}
    (a : Scheduled p G F Z Y f) (hn : n = ⌊L2 b.d^25⌋₊)
    (he : 2^r*(2*k) = b.ks.get i) (hs : Payment.sep b.w i.val = 2^m*(2*k))
    (hm : m < 3) (hfit : SocketRoom σ S p.graph (marks p.labels) (2*k)) :
    ∃ (q : RoundBoard b i s A D n k (r+1) (z+1) (m+1) (I × Bool) U) (Y' : Finset V),
      SocketRoom σ S q.graph (marks q.labels) k ∧
      Scheduled q (G ∘ Prod.fst) (F ∘ Prod.fst) Z Y' (f ∘ Prod.fst) := by
  let C := fun j => pairs (G j) (F j) b.S Z b.rank (girth b.d)
  let t : Fin 3 := ⟨m,hm⟩
  let R := fun j => request (p.graph j) (C j) (f j) t
  have ha (j) : Request (p.graph j) (R j) (2*k) :=
    (a.schedule j).request _ (i := t) hs
  have hb : Payment.sep b.w i.val ≤ 4*(2*k) :=
    hs.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m ≤ 2 by omega)))
  obtain ⟨q,W,hqfit,hx,hw,hv,hq⟩ := step_marked h p hfit he hb ha (a.choice h hn he hb hm ha)
  refine ⟨q,Y ∪ W,hqfit,?_,?_,fun j => a.inside j.1,fun j => a.few j.1,fun j => a.schedule j.1,
    fun j => (hq j.1 j.2).1.trans (a.child j.1),?_,?_⟩
  · rw [hx,a.current,union_assoc]
  · intro x
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans ((Nat.add_le_add (a.recent x) (hw x)).trans_eq (by ring))
  · rintro ⟨j,u⟩ v hv'
    rcases (show v.val < m ∨ v = t by
      by_cases h : v.val < m
      · exact Or.inl h
      · exact Or.inr (Fin.ext (show v.val = m by omega))) with ht|rfl
    · intro x hf
      refine (card_le_card ?_).trans (a.deals j v ht x hf)
      intro y hy
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((hq j u).1
        ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)),(mem_inter.mp hy).2⟩
    exact request_deals (C := C j) (i := t) (f := f j)
      (fun x => (card_le_card (pair_sub _ _ _ _ _ _ _)).trans (a.few j x))
      (hq j u).1 (hq j u).2
  rintro ⟨j,u⟩ x
  rw [hx]
  have hdeg (L N : SimpleGraph V) (hs : L ≤ N) (S : Finset V) :
      degIn L S x ≤ degIn N S x := by
    refine card_le_card ?_
    intro y hy
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)),(mem_inter.mp hy).2⟩
  have hz := (hdeg _ _ (hq j u).1 p.X).trans (a.blocked j x)
  have ht := (hdeg _ _ (q.sub (j,u)) W).trans (hv x)
  unfold degIn at *
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans ((Nat.add_le_add hz ht).trans_eq (by ring))

end RoundBoard

end LinearArboricity.Channel
