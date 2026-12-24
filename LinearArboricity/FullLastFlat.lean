import LinearArboricity.FullLastCarry
import LinearArboricity.PrimeFlatDown

/-! Carry the assignment of unused socket positions until the
subdivision at the activation cost. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]
    {σ : Spec V} {S : Bag V} {R : I → Bag V}

namespace RoundBoard

open Terminal.Directions Terminal.Links
variable {l : ℕ}

theorem flat_marked (h : Course b i s A D n) (p : RoundBoard b i s A D n (2*k) r z m I U)
    (hfit : SocketRoom σ S p.graph (marks p.labels) (2*k))
    (hp : p.Clean) (he : 2^r*(2*k) = b.ks.get i) (hi : Fintype.card I = 2^r)
    (hk : 2 ∣ k) (hk' : 0 < k)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) :
    ∃ p' : RoundBoard b i s A D n k (r+1) z m (I × Bool) U,
      SocketRoom σ S p'.graph (marks p'.labels) k ∧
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
  exact ⟨p',p.descend p' hfit hn w rfl,⟨fun j => F₀ j.1,Z,B,hx,hy',fun j => (hz _).mono (hn j)⟩,
    fun j => Terminal.Project.girth_le (hg _) (hn j)⟩

theorem down_marked (h : Course b i s A D n) (p : RoundBoard b i s A D n (2^l*k) r z 3 I U)
    (hfit : SocketRoom σ S p.graph (marks p.labels) (2^l*k))
    (hp : p.Clean) (he : 2^r*(2^l*k) = b.ks.get i) (hi : Fintype.card I = 2^r)
    (hk : 2 ∣ k) (hk' : 0 < k)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) :
    ∃ (J W : Type u) (_ : Fintype J) (_ : Fintype W)
      (p' : RoundBoard b i s A D n k (r+l) z 3 J W),
      SocketRoom σ S p'.graph (marks p'.labels) k ∧
      p'.Clean ∧ Fintype.card J = 2^(r+l) ∧ ∀ j, Girth (p'.graph j) (blockSize b.d 1000) := by
  induction l generalizing k with
  | zero =>
    revert hg hfit hp p
    rw [pow_zero,one_mul,Nat.add_zero]
    intro p hfit hp hg
    exact ⟨I,U,inferInstance,inferInstance,p,hfit,hp,hi,hg⟩
  | succ l ih =>
    rw [pow_succ,Nat.mul_assoc (2^l)] at he
    revert hg hfit hp p
    rw [pow_succ,Nat.mul_assoc (2^l)]
    intro p hfit hp hg
    obtain ⟨J,W,fJ,fW,p',hfit',hp',hi',hg'⟩ := ih p hfit hp he (dvd_mul_right _ _) (by positivity) hg
    have hu : 2^(r+l)*(2*k) = b.ks.get i := by
      rwa [pow_add,mul_assoc]
    obtain ⟨p'',hfit'',hp'',hg''⟩ := flat_marked h p' hfit' hp' hu hi' hk hk' hg'
    rw [← Nat.add_assoc]
    refine ⟨J × Bool,W,inferInstance,inferInstance,p'',hfit'',hp'',?_,hg''⟩
    rw [Fintype.card_prod,Fintype.card_bool,hi',pow_succ]

end RoundBoard

end LinearArboricity.Channel
