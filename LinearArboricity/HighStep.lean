import LinearArboricity.CourseLimits

/-! All groups at a common cost are divided in the same transfer. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem High.divide (h : Course b i s A D n) {p : Board b i s A D n (2*k) r r I U}
    (a : High p) (he : 2^r*(2*k) = b.ks.get i) (hk : Splitting.target b.d ≤ k) :
    ∃ p' : Board b i s A D n k (r+1) (r+1) (I × Bool) U, High p' := by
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
  obtain ⟨P,B,Y,w,hel,hp,hx,hb,hμ,hn,hz,hy⟩ :=
    p.data.advance (E := E) h.source (s.subjects h.matches_task) hh hr h.range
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
  exact ⟨⟨_,_,_,Y,p.o ∘ Prod.fst,p.labels.branch w,hx',hy,
    fun j => (child j.1 j.2).main.directed,fun j => (child j.1 j.2).real,p.left,p.right⟩,
    fun j => child j.1 j.2⟩

end LinearArboricity.Channel
