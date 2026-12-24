import LinearArboricity.RoundReach
import LinearArboricity.PrimeFlatDown

/-! The ordinary stage from its first group to the activation cost. -/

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

open LinearArboricity.Terminal.Directions LinearArboricity.Terminal.Links

theorem activation (s : Position b i.val) {A : Finset (Finset V)} (ha : Watch b.d 5 A)
    (hw : LargeWalk b.d) :
    let n := ⌊L2 b.d^25⌋₊
    let k := dyadicBelow (log b.w)
    ∃ (D : b.Tasks i) (r z : ℕ) (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : RoundBoard b i s A D n k r z 3 I U),
      Course b i s A D n ∧ 2^r*k = b.ks.get i ∧ z ≤ r ∧
        (∀ j, Girth (p.graph j) (blockSize b.d 1000)) ∧ p.Clean := by
  obtain ⟨D,r,y,I,U,_,_,p,F,h,a,hm,he,hy⟩ := to_separation s ha hw
  obtain ⟨l,hl⟩ := levels b i
  obtain ⟨q,hq,hg,he'⟩ := reach h a hm rfl rfl he hl
  have hk : 0 < dyadicBelow (log b.w) := pow_pos (by decide : 0 < 2) _
  obtain ⟨J,W,fJ,fW,t,ht,_,hg'⟩ :=
    down h q hq he' (q.cardinal he' (by positivity)) (even_cost b) hk hg
  exact ⟨D,_,_,J,W,fJ,fW,t,h,by rwa [pow_add,mul_assoc],by omega,hg',ht⟩

end RoundBoard

end LinearArboricity.Channel
