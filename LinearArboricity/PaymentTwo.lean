import LinearArboricity.PaymentQuality

/-! Two power-of-two applications give exactly the specified
number of remainder colors. Keeping zero colors in the first
application is allowed when the cost is already dyadic. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}

variable {D n : ℕ} {ε : ℝ}

structure Painted (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (p n : ℕ) (K : ℝ) where
  B : SimpleGraph V
  U : SimpleGraph V
  Z : Finset V
  F : Fin n → SimpleGraph V
  receiver : Transfer.Receiver G B U Z
  grows : X ⊆ Z
  mono : L ⊔ M ≤ B ⊔ U
  previous : Loss X Z A (2*K/log p)
  account : ∀ e : Sym2 V, count (L ⊔ M) e + count H e =
    count (B ⊔ U) e + ∑ j, count (F j) e
  quality : ∀ j, Quality p Z (F j)

theorem paint (f : Procedure.{u} D ε K)
    (hd : D ≤ p) (hε : η ≤ ε) (hη : 1 / (log p)^((1:ℝ)/16) ≤ η)
    (hK : K / log p ≤ η/2) (hK' : K / log p ≤ 1/200)
    (hp : Pool.Large p) (hs : p ≤ d) (he : p = 2*n+2)
    (hk : ∃ t : ℕ, k = 2^t) (hn : 2*k ≤ n) (hn' : n < 3*k)
    (hc : Transfer.Receiver G L M X) (hr : Ranks G H p a)
    (hu : ∀ u v, H.Adj u v → ¬(L ⊔ M).Adj u v)
    (hh : ∀ v, H.degree v ≤ 2*n)
    (hb : ∀ v, (degIn H X v:ℝ) ≤ η*p/2) (ha : Watch d 6 A) :
    Nonempty (Painted G H L M X A p n K) := by
  obtain ⟨E,hE,h₁,h₂⟩ := fraction hh (by omega) (by omega : k ≤ n)
  have he' : ∀ v, H.degree v ≤ p := fun v => (hh v).trans (by omega)
  have hm := neighborhood hp he'
  have hi : Input G E L M X A (near H) (fun _ => p) d p k η a := by
    refine ⟨hs,hk,by omega,by omega,hη,hc,ranks_sub hr hE,
      fun u v h => hu u v (hE h),h₁,fun v => ?_,ha,hm⟩
    refine (Nat.cast_le.mpr (degree_sub hE X v)).trans ((hb v).trans ?_)
    linarith only [hb v,Nat.cast_nonneg (α := ℝ) (degIn H X v)]
  obtain ⟨c⟩ := f hd hε hi
  let t := n-2*k
  let l := k-t
  have ht : t+l = k := by unfold l t; omega
  have ht' : t+2*k = n := by unfold t; omega
  let e : Fin t ⊕ Fin l ≃ Fin k := Fintype.equivOfCardEq (by simp [ht])
  let J := c.second e H
  have hj : J ≤ H := c.second_le e hE
  have ho : ∃ t : ℕ, 2*k = 2^t := by
    obtain ⟨m,hm⟩ := hk
    exact ⟨m+1,by rw [hm,pow_succ']⟩
  have hi' : Input G J c.B c.U c.Z A (Protect.exterior (older (c.kept e)))
      (Protect.exteriorSize (older (c.kept e))) d p (2*k) η a := by
    refine ⟨hs,ho,by omega,by omega,hη,c.receiver,ranks_sub hr hj,c.still_free e hE hu,
      c.second_degree e h₂ (by omega), add_blocked hb c.measures hK hj,
      ha,watch_rings hp (by omega) (fun j => c.degree _) (fun j => c.girth _)⟩
  obtain ⟨b⟩ := f hd hε hi'
  let u : Fin t ⊕ Fin (2*k) ≃ Fin n := Fintype.equivOfCardEq (by simp [ht'])
  let F := Sum.elim (c.kept e) b.F
  refine ⟨⟨b.B,b.U,b.Z,F ∘ u.symm,b.receiver,c.grows.trans b.grows,
    c.extends_receiver.trans b.extends_receiver,?_,?_,?_⟩⟩
  · exact (c.previous.follow b.previous).relax (Subset.refl _) (by ring_nf; try exact le_rfl)
  · intro x
    have hc' := c.carry e hE hu x
    have hb' := b.account x
    rw [← Equiv.sum_comp u (fun j => count ((F ∘ u.symm) j) x),Fintype.sum_sum_type]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,F,Sum.elim_inl,Sum.elim_inr]
    unfold J at hb'
    omega
  · intro j
    simp only [Function.comp_apply]
    cases (u.symm j) with
    | inl a => exact c.retained hp hK' e b a
    | inr a => exact b.final hp a

end LinearArboricity.Payment.Prime
