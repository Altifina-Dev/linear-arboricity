import LinearArboricity.FullDetachBuild
import LinearArboricity.FullCubeCompletion

/-! Theorem 4.2 from the marked regular construction, with the original
class codes and fresh vertices indexed by detached edges. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V W : Type u} [Fintype V] [Fintype W]
    {G E R : SimpleGraph V} {H : SimpleGraph W} {g : V ↪ W}
    {x : Sym2 V → V} {cl : Sym2 V → Sym2 V} {A : Finset (Finset V)}
    {θ ρ ε : ℝ} {d n q : ℕ}

lemma empty_lists [IsEmpty V] (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (A : Finset (Finset V)) (d k : ℕ) (θ : ℝ) :
    WithLists G E x cl A d (k+1) θ := by
  let R : SimpleGraph V := ⊥
  let g := Function.Embedding.refl V
  let Z : SimpleGraph (V ⊕ Edge R) := ⊥
  have empty (e : Edge R) : False := isEmptyElim (x e)
  letI : IsEmpty (V ⊕ Edge R) := ⟨by rintro (v|e); exact isEmptyElim v; exact empty e⟩
  let T : Fin 0 → SimpleGraph (V ⊕ Edge R) := Fin.elim0
  have hT : Budget T d θ := by
    exact ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i,fun v ↦ isEmptyElim v⟩
  refine ⟨R,V,inferInstance,g,G,fun _ ↦ Z,0,Z,Z,0,T,
    bot_le,fun _ _ h ↦ h,?_,?_,fun a ↦ isEmptyElim a,fun e ↦ (empty e).elim,?_⟩
  · refine ⟨fun a ↦ isEmptyElim a,fun _ a ↦ isEmptyElim a,fun a ↦ isEmptyElim a,
      ⟨fun {a} ↦ isEmptyElim a,fun a ↦ isEmptyElim a⟩,by simp,
      Set.disjoint_left.mpr (fun {a} ↦ isEmptyElim a),fun a ↦ isEmptyElim a,?_,
      fun _ _ a ↦ isEmptyElim a,hT,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
      fun _ _ a ↦ isEmptyElim a⟩
    intro X _
    have hX : X = ∅ := eq_empty_iff_forall_notMem.mpr fun a ↦ isEmptyElim a
    simp [hX]
  · exact ⟨T,⟨fun {i} ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun _ _ a ↦ isEmptyElim a⟩,
      fun i ↦ Fin.elim0 i⟩
  · exact fun _ e ↦ (empty e).elim

theorem list_host_of_regular (run : RegularConstruction.{u}) : ListHostTheorem.{u} := by
  intro θ ρ ht ht' hr hr'
  obtain ⟨ε,he,D,hD⟩ := run θ ρ ht ht' hr hr'
  obtain ⟨K,hK⟩ := exists_nat_gt (128 / ρ^2)
  refine ⟨ε,he,max D K,?_⟩
  intro k hk V fV G E x cl A a
  cases isEmpty_or_nonempty V with
  | inl h => exact empty_lists _ _ _ _ _ _ _ _
  | inr h =>
    obtain ⟨hd,hk'⟩ := max_le_iff.mp hk
    have hh : 128 ≤ ρ^2 * ((2*k+1:ℕ) : ℝ) := by
      rw [mul_comm,← div_le_iff₀ (sq_pos_of_pos hr)]
      exact hK.le.trans (by exact_mod_cast hk')
    obtain ⟨W,fW,nW,_,_,H,_,_,_,hh,⟨g⟩,_,hs⟩ :=
      Cube.regular a.1 hh hr (by linarith only [ht']) a.2.1
    have hg : G ≤ H.comap g.toEmbedding := fun _ _ h ↦ g.map_rel_iff.mpr h
    obtain ⟨y,c,hc,hy,heq⟩ := a.2.2.2.map he g.toEmbedding hg
    obtain ⟨K,F,r,B,M,n,T,p,t⟩ := hD k hd H _ hh hs
      (a.2.2.1.map g.toEmbedding) _ y c hc
    obtain ⟨R,hR,rfl⟩ := pullback g.toEmbedding t.subset
    obtain ⟨F',r',B',M',n',T',u⟩ := t.make ht' hg hR hy heq
    exact ⟨R,W,fW,g.toEmbedding,H,F',r',B',M',n',T',u⟩

end LinearArboricity.Cycles.Detach
