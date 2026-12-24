import LinearArboricity.PrimeFlatLevel
import LinearArboricity.WaitingHalveDivide

/-! No change in the receiver or blocked vertices during a level
without prescriptions. Separation and girth pass to each child. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.RoundBoard
open Payment Fragments Scale Splitting Transfer Potential Separation
open Terminal.Directions Terminal.Links

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n z l m : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem flat (h : Course b i s A D n) (p : RoundBoard b i s A D n (2*k) r z m I U)
    (hp : p.Clean) (he : 2^r*(2*k) = b.ks.get i) (hi : Fintype.card I = 2^r)
    (hk : 2 ∣ k) (hk' : 0 < k)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) :
    ∃ p' : RoundBoard b i s A D n k (r+1) z m (I × Bool) U,
      p'.Clean ∧ ∀ j, Girth (p'.graph j) (blockSize b.d 1000) := by
  have hr := (stages_depth he (by positivity)).2.2.2
  have hu : Fintype.card I * (2*k) = b.ks.get i := by rwa [hi]
  obtain ⟨w,F,hd,hf,hc,ha,ht⟩ :=
    Flat.advance (H := p.graph) (s.subjects h.matches_task) h.source p.tests
      p.capacity p.expenses hr h.range hk hu
  let Y := fun j : I × Bool => edgeList (F j.1 j.2)
  have hs (j : I) : Balance.Divide (p.T j) (fun u => Y (j,u)) := by
    rw [← p.edges]
    exact Channel.divide hd hf j
  have hy (j : I × Bool) : Y j ⊆ p.T j.1 := fun e he => ((hs j.1 e j.2).mp he).1
  have hv (j : I × Bool) : portion b.H (Y j) = F j.1 j.2 := by
    apply le_antisymm
    · exact fun _ _ he => mem_list.mp he.2
    · exact fun _ _ he => ⟨(hf _ _ he).1,mem_list.mpr he⟩
  let p' : RoundBoard b i s A D n k (r+1) z m (I × Bool) U :=
    ⟨p.L,p.N,p.X,Y,fun j => p.o j.1,p.labels.branch w,p.exposed.static hs,
      fun j v => (Nat.add_le_add_right (degree_le_of_le (v := v) (hv j).le) _).trans
        (hc j v),ha,ht,fun j => (p.directed _).sub (hy j),
      fun j => (hy j).trans (p.real _),p.left,p.right⟩
  have hn (j : I × Bool) : p'.graph j ≤ p.graph j.1 := (hv j).le.trans (hf _ _)
  obtain ⟨F₀,Z,B,hx,hy',hz⟩ := hp
  exact ⟨p',⟨fun j => F₀ j.1,Z,B,hx,hy',fun j => (hz _).mono (hn j)⟩,
    fun j => Terminal.Project.girth_le (hg _) (hn j)⟩

end LinearArboricity.Channel.RoundBoard
