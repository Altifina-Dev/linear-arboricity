import LinearArboricity.RoundStep
import LinearArboricity.FullBindRoom
import LinearArboricity.FullBindDecide
import LinearArboricity.FullBindTransfer
import LinearArboricity.FullWireConnect

/-! Move the selected edges first, and then choose all signs
in one experiment. The same marks pay for every tag test. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard

variable {R : I → V → Finset V}

open Sockets

set_option maxHeartbeats 1500000 in
theorem tied_step (h : Course b i s A D n)
    (p : RoundBoard b i s A D n (2*k) r z m I U)
    (he : 2^r*(2*k) = b.ks.get i) (hs : Payment.sep b.w i.val ≤ 4*(2*k))
    (ha : ∀ j, Request (p.graph j) (R j) (2*k))
    {σ : Spec V} {T₀ : I → Bag V}
    (hclear : ∀ i j e, e ∈ T₀ i → e ∉ (p.graph j).edgeSet)
    (hrow : ∀ i x, (row σ (T₀ i) x).card ≤ 2)
    (hcol : ∀ i c, (col σ (T₀ i) c).card ≤ 2)
    (hfill : ∀ i x, (row σ (T₀ i) x).card ≤ Turn.gaps p.labels p.graph (2*k) i x)
    (hc : ∀ g : Wiring I V (2*k), Bonds g p.labels p.graph →
      Bind.Choice g p.labels p.graph R b.d p.X (fun j => Body.weight b.d (D j).J)) :
    ∃ (q : RoundBoard b i s A D n k (r+1) (z+1) (m+1) (I × Bool) U) (Y : Finset V),
      q.X = p.X ∪ Y ∧ Recent b.G Y 1 ∧ (∀ v, degIn b.G Y v ≤ 4) ∧
      (∀ j u, q.graph (j,u) ≤ p.graph j ∧
        ∀ x, ((q.graph (j,u)).neighborFinset x ∩ R j x).card ≤ 1) ∧
      ∃ α : I → Dir V, (∀ j b, Separate σ (Balance.piece (T₀ j) (α j) b)) ∧
        ∀ j x b, (q.graph (j,b)).degree x + (Turn.rows q.labels (j,b) x).card +
          (row σ (Balance.piece (T₀ j) (α j) b) x).card ≤ 2*k := by
  obtain ⟨g,bonds,wire⟩ := Sockets.connect hclear hrow hcol hfill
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
    Bind.transfer a (hc g bonds) h.transfer hw b.opening.ranks.degree p.sub
      (fun j j' e he hf => p.exposed.unique j j' e ((p.mem j e).mp he) ((p.mem j' e).mp hf))
      (fun j e he => p.exposed.free j e ((p.mem j e).mp he)) p.exposed.receiver hp
  have hr' := p.capacity.room p.tests.book
  have hs' := h.source
  obtain ⟨f,hfix,htest,hcost⟩ := Bind.decide_all bonds a hP s₀ hk p.tests.book.cost p.X hr'
    (fun g j => p.tests.book.mass s₀ hr j g (hs'.union j) (hs'.apart j)
      (hs'.balanced j) (hs'.size j)) h.range
  have hf := hfix.exact bonds
  obtain ⟨α,hα,hf'⟩ := wire f (hfix.sum bonds (by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact hp' _ v.property))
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
  refine ⟨⟨_,_,_,T,p.o ∘ Prod.fst,p.labels.branch w,hex,hv,hc',hrec,
    fun j x y hxy => p.directed j.1 x y (hsub j hxy),
    fun j => (hsub j).trans (p.real j.1),p.left,p.right⟩,_,rfl,hy,hdeg,?_,α,hα,?_⟩
  · intro j u
    exact ⟨fun _ _ hxy => ⟨hxy.1,hsub (j,u) hxy.2⟩,
      Turn.Exact.deals (G := b.H) (T := p.T) hf a j u⟩
  intro j x v
  exact (Nat.add_le_add_left (hf' j x v) _).trans
    (Bind.room (G := b.H) (T := p.T) hf a (j,v) x)

end RoundBoard

end LinearArboricity.Channel
