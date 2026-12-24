import LinearArboricity.FullExactScales
import LinearArboricity.FullBuildFinal

/-! The marked regular construction with strict selection at every
ordinary stage. The division theorem is an explicit input. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets

open Payment

universe u

attribute [local instance 2500] regularDec

private theorem exact_initial {V : Type u} [Fintype V] {G E : SimpleGraph V} {σ : Spec V}
    {q d : ℕ} {A : Finset (Finset V)} {δ : ℝ} (hd : Cover.Large d)
    (hg : G.IsRegularOfDegree d) (he : d = 2*q+1) (ha : ExteriorFamily A d)
    (hm : Cycles.Detach.Marked G E σ.site σ.cls d δ) :
    ∃ B N X R, R ≤ E ∧ E \ R ≤ B ⊔ N ∧ Cover.Initial G A d B N X ∧
      Cover.Initial (G \ R) A d B N X ∧
      ∀ v, ((G \ R) \ (B ⊔ N)).degree v + (row σ R.edgeFinset v).card ≤ 2*q := by
  obtain ⟨B,N,X,hi,hi',room⟩ := FullInitial.choose (σ := σ) hd hg he ha hm.subset
    (fun e he ↦ hm.designated e (mem_edgeFinset.mpr he))
  refine ⟨B,N,X,E \ (B ⊔ N),sdiff_le,?_,hi,hi',fun v ↦ ?_⟩
  · intro v z h
    by_contra hn
    exact h.2 ⟨h.1,hn⟩
  · convert room v using 1
    congr 4 <;> exact Subsingleton.elim _ _

open Splitting Potential Signs Scale

set_option maxHeartbeats 800000 in
theorem regular_exact (main : CompleteMain.{u}) (prime : Prime.Marked.Splits.{u}) :
    Cycles.Detach.RegularConstruction.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨w,δ,hδ,D,hD⟩ := uniform_exact main prime ht ht' hp hp'
  refine ⟨δ/3,by positivity,D,?_⟩
  intro q hq V _ _ G A hg hy ha E x cl hm
  let d := 2*q+1
  have he : d = 2*q+1 := rfl
  have h := hD d hq
  let σ : Spec V := ⟨x,cl⟩
  obtain ⟨B,N,X,R,hr,kept,hi,hi',room⟩ := exact_initial (σ := σ) h.cover hg he ha hm
  have sub : G \ R ≤ G := sdiff_le
  have small := h.small (σ := σ) hδ he hm hr
  obtain ⟨ks,r,hk,plan⟩ := Stage.start h.scale.growth he
  obtain ⟨P,H,_,b,_,pools⟩ := Body.Ratio.bodies h.body hp ht (by linarith only [ht']) hg hi hy R
  have hs := Sockets.start h.pool (fun v ↦ (degree_le_of_le sub).trans (hg v).le) b
  obtain ⟨U,a,f,ho⟩ := Sockets.opening sub hg hi hi' b h.pool h.first he hs
  obtain ⟨a₀,o,L,M,Z,T,F,u₀,S,Y,joint,series,rt,hy'⟩ :=
    ambient_groups h.sample h.first he ha hi' b plan ho h.walk h.pool sub hg hi room small
  have ready := joint.ready sub b
  have ho₀ := rerank sub hg hi b h.pool h.first he hs joint.ranks ho
  obtain ⟨last,Q,hlast,hQ⟩ := pools h.pool plan he hk Z
  let data : Setup V := ⟨G\R,A,d,q,θ,ρ,B,N,X,H,P,U,a₀,f,o,ks,r,L,M,Z,T,F,Q,last,w,100000,
    he,G,sub,hg,hi,ha,hi',b,ho₀,plan,ready,hQ,hlast,h.bound.scales,by norm_num,
    h.cost,h.pool,h.second,h.sample⟩
  have disj : ∀ i, ∀ e ∈ Y i, e ∉ (G \ R).edgeSet := by
    intro i e he
    rw [edgeSet_sdiff,Set.mem_diff]
    exact fun h ↦ h.2 (mem_edgeFinset.mp (series.sub (some i) he))
  have out : Cycles.MarkedOutput σ R.edgeFinset (G \ R) A q d θ B N X ks r :=
    h.bound.result data rfl rfl rfl rfl rfl h.walk h.last series rt hy' disj
  exact ⟨R,out.host (E := E) ht ht' h.scale h.power he hg ha plan hi' hr kept⟩

end LinearArboricity.Sockets
