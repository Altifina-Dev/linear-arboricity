import LinearArboricity.FullLineAdvance
import LinearArboricity.FullCoarseReady
import LinearArboricity.SharpHigh

/-! Socket counts through the directed stages. The eight-place
allowance remains valid at every halving. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

variable {σ : Spec V} {u₀ : Dir V} {S : Bag V} {R : I → Bag V} {δ : ℝ}

structure Carried (σ : Spec V) (w : Dir V) (S : Bag V) (R : I → Bag V)
    (p : Board b i s A D n k r y I U) : Prop where
  distribution : Distribution S R
  safe : Safe σ w R p.labels p.T p.o k

structure Broad (σ : Spec V) (w : Dir V) (S : Bag V) (R : I → Bag V)
    (p : Board b i s A D n k r y I U) (δ : ℝ) : Prop extends Carried σ w S R p where
  size : ∀ j, Sockets.Small σ (R j) (δ*k+8)

omit [Fintype V] in
theorem sizes_half {Z : Bag V} {z : Dir V} (h : Sockets.Small σ Z (δ*(2*k:ℕ)+8))
    (he : Evenly σ Z u₀ (1/2) z) (j : Bool) :
    Sockets.Small σ (Balance.piece Z z j) (δ*k+8) := by
  refine (he.small h (by norm_num) j).weaken ?_
  rw [show Potential.share (1/2) j = 1/2 by cases j <;> norm_num [Potential.share,Sampling.coin]]
  push_cast
  linarith

theorem Broad.divide (h : Course b i s A D n) {p : Board b i s A D n (2*k) r r I U}
    (sock : Broad σ u₀ S R p δ) (b₀ : Sharp p) (a : High p) (he : 2^r*(2*k) = b.ks.get i) (hk : Splitting.target b.d ≤ k) :
    ∃ p' : Board b i s A D n k (r+1) (r+1) (I × Bool) U, ∃ R', Broad σ u₀ S R' p' δ ∧ Sharp p' ∧ High p' := by
  have ht := cycle_cost b
  have hh := (target_size b.d).1.pos.trans_le hk
  obtain ⟨hu,_,hj,hr⟩ := stages_depth he (by omega)
  have hc := (stages_toll hj i).2
  have hcy := ht.2.1.trans (Nat.cast_le.mpr (hk.trans
    (show k ≤ 2*k by omega)))
  let E := fun j => p.T j ∩ kernelSet b.H b.S
  have ha := fun j => (a j).main.active b.large b.transfer hc hj hcy hu
  simp only [Nat.cast_mul,Nat.cast_ofNat] at ha
  let c := tagCat b.P (flags b.rank) p.X
  obtain ⟨P,B,Y,w,z,heven,hsafe,hel,hp,hx,hb,hμ,hn,hz,hy⟩ :=
    Line.advance (E := E) sock.safe b₀.data h.source (s.subjects h.matches_task) hh hr h.range
      (fun j => (a j).main.set) p.directed (fun j => (a j).main.kernel)
      b.opening.ranks h.transfer h.walk le_rfl ht.1 p.exposed.receiver ha
      p.exposed.unique (b.measures h.watch) (fun _ => c)
  have hs : ∀ e ∈ P, ∃ j, e ∈ p.T j := by
    intro e he
    obtain ⟨j,hj⟩ := hp e he
    exact ⟨j,(a j).main.set hj⟩
  have hx' := p.exposed.advance hel hs hx hb hμ hz.divides
  have hm : p.N ≤ b.G := le_sup_right.trans p.exposed.receiver.sub
  have hB : Round b.G p.N P (fun _ : Empty => fun _ => 0) ∅ b.d B :=
    ⟨hn,fun e => e.elim,by simp⟩
  have child := fun j u => (a j).child b.opening.ranks b.large b.transfer hj hcy
    (mul_nonneg (by norm_num) b.scales.iota_pos.le) (hc.trans (by norm_num))
    hm hel hB b.prepared.bundle (ht.2.2.trans (Nat.cast_le.mpr hk))
    (hz.edges j u) (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hz.preserved j u)
  exact ⟨⟨_,_,_,Y,p.o ∘ Prod.fst,p.labels.branch w,hx',loosen hy,
    fun j => (child j.1 j.2).main.directed,fun j => (child j.1 j.2).real,p.left,p.right⟩,
    children R z,
    ⟨⟨sock.distribution.map (Y := fun j => Balance.piece (R j) (z j))
      (fun j => distribute _ _),hsafe⟩,
      fun j => sizes_half (sock.size j.1) (heven j.1) j.2⟩,
    hy.tests.blocked,fun j => child j.1 j.2⟩

theorem Broad.run (h : Course b i s A D n) {p : Board b i s A D n (b.ks.get i) 0 0 I U}
    (sock : Broad σ u₀ S R p δ) (b₀ : Sharp p) (a : High p) (hk : Splitting.target b.d ≤ k) (he : 2^r*k = b.ks.get i) :
    ∃ (J : Type u) (_ : Fintype J) (p' : Board b i s A D n k r r J U), ∃ R', Broad σ u₀ S R' p' δ ∧ Sharp p' ∧ High p' := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at he
    subst k
    exact ⟨I,_,p,R,sock,b₀,a⟩
  | succ r ih =>
    rw [pow_succ,mul_assoc] at he
    obtain ⟨J,inst,p',R',sock',b',a'⟩ := ih (by omega) he
    obtain ⟨z,hz⟩ := sock'.divide h b' a' he hk
    exact ⟨J × Bool,inferInstance,z,hz⟩


end LinearArboricity.Sockets.Line
