import LinearArboricity.MiddleRun

/-! The terminal tests need a strict margin for the blocked mass.
Start at half the blocking allowance and retain the same incremental
bounds as before. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

def Sharp (p : Board b i s A D n k r y I U) :=
  Waste D (number p.labels) k b.d p.X (toll b.d (Waiting.iota b.w/2) r)

theorem Sharp.data {p : Board b i s A D n k r y I U} (h : Sharp p) :
    Data D (fun j => b.tags j i) b.d n (b.quota i) (b.time i) p.labels k r p.X
      (Waiting.iota b.w/2) p.T p.o :=
  ⟨p.data.fits,p.data.account,p.data.tests.book,p.data.tests.families,h⟩

theorem loosen {l : Labels U b.BodyID I V} {T : I → Finset (Sym2 V)}
    {o : I → V → V → Bool} {X : Finset V}
    (h : Data D (fun j => b.tags j i) b.d n (b.quota i) (b.time i) l k r X
      (Waiting.iota b.w/2) T o) :
    Data D (fun j => b.tags j i) b.d n (b.quota i) (b.time i) l k r X
      (Waiting.iota b.w) T o := by
  refine ⟨h.fits,h.account,h.tests.book,h.tests.families,fun j a => (h.tests.blocked j a).trans ?_⟩
  apply mul_le_mul_of_nonneg_right
  · exact add_le_add_right (by linarith only [b.scales.iota_pos]) _
  · unfold Body.weight Body.share
    have hh : (1:ℝ) ≤ b.d := b.transfer.one
    exact sum_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh)

theorem Sharp.divide (h : Course b i s A D n) {p : Board b i s A D n (2*k) r r I U}
    (b₀ : Sharp p) (a : High p) (he : 2^r*(2*k) = b.ks.get i) (hk : Splitting.target b.d ≤ k) :
    ∃ p' : Board b i s A D n k (r+1) (r+1) (I × Bool) U, Sharp p' ∧ High p' := by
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
    b₀.data.advance (E := E) h.source (s.subjects h.matches_task) hh hr h.range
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
    hy.tests.blocked,fun j => child j.1 j.2⟩

theorem Sharp.run (h : Course b i s A D n) {p : Board b i s A D n (b.ks.get i) 0 0 I U}
    (b₀ : Sharp p) (a : High p) (hk : Splitting.target b.d ≤ k) (he : 2^r*k = b.ks.get i) :
    ∃ (J : Type u) (_ : Fintype J) (p' : Board b i s A D n k r r J U), Sharp p' ∧ High p' := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at he
    subst k
    exact ⟨I,_,p,b₀,a⟩
  | succ r ih =>
    rw [pow_succ,mul_assoc] at he
    obtain ⟨J,inst,p',b',a'⟩ := ih (by omega) he
    obtain ⟨z,hz⟩ := b'.divide h a' he hk
    exact ⟨J × Bool,inferInstance,z,hz⟩

end LinearArboricity.Channel
