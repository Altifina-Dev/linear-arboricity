import LinearArboricity.PaymentSites

/-! Claim 11.7 counts all colors in which the ends of an edge are
the ends of a real path. Include permanent ends and tokens assigned
to other expanders. Each isolated vertex has two separate ends. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment.Ends
open Cycles.StageRanks

universe u

variable {V : Type u} [Fintype V] {k : ℕ} {F : Fin k → SimpleGraph V}
    {c : Fin k} {u v : V} {x : Tip F}

noncomputable def allAt (F : Fin k → SimpleGraph V) (_ : Unit) (c : Fin k) (v : V) :
    Finset (Tip F) :=
  univ.image fun i : Fin (2 - (F c).degree v) => (⟨c,v,i⟩ : Tip F)

lemma mem_allAt : x ∈ allAt F () c v ↔ x.1 = c ∧ x.2.1 = v := by
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨rfl,rfl⟩
  · rcases x with ⟨j,u,i⟩
    rintro ⟨rfl,rfl⟩
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma all_sites (hf : ∀ c v, (F c).degree v ≤ 2) :
    Sites (mates F) (allAt F) := by
  refine ⟨fun x => (degree hf x).le,fun _ _ _ x _ =>
    ((mates F).degree_pos_iff_mem_support _).mp (by rw [degree hf]; decide),?_,?_⟩
  · intro i j v
    exact card_image_le.trans (by simp)
  · intro i j v l m u x hx hy
    obtain ⟨a,b⟩ := mem_allAt.mp hx
    obtain ⟨c,d⟩ := mem_allAt.mp hy
    exact ⟨Subsingleton.elim _ _,a.symm.trans c,b.symm.trans d⟩

noncomputable def pathColors (F : Fin k → SimpleGraph V) (u v : V) :=
  clashes (mates F) (allAt F) () u v

lemma mem_pathColors (hne : u ≠ v) :
    c ∈ pathColors F u v ↔
      ∃ p : (F c).Walk u v, p.IsPath ∧ (F c).degree u ≤ 1 ∧ (F c).degree v ≤ 1 := by
  constructor
  · intro hc
    obtain ⟨x,hx,y,hy,he⟩ := (mem_filter.mp hc).2
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp⟩ := (show (F c).Reachable u v from he.2.2).exists_isPath
    have := a.isLt
    have := b.isLt
    exact ⟨p,hp,by omega,by omega⟩
  · rintro ⟨p,_,hu,hv⟩
    let x : Tip F := ⟨c,u,⟨0,by omega⟩⟩
    let y : Tip F := ⟨c,v,⟨0,by omega⟩⟩
    refine mem_filter.mpr ⟨mem_univ _,x,mem_allAt.mpr ⟨rfl,rfl⟩,y,
      mem_allAt.mpr ⟨rfl,rfl⟩,?_,rfl,⟨p⟩⟩
    exact fun h => hne (congrArg (fun z : Tip F => z.2.1) h)

variable {I : Type*} {R : I → Fin k → V → Finset (Tip F)}

lemma token_subset (hp : ∀ i c v, ∀ x ∈ R i c v, x.1 = c ∧ x.2.1 = v)
    (i : I) (u v : V) : clashes (mates F) R i u v ⊆ pathColors F u v := by
  intro c hc
  obtain ⟨x,hx,y,hy,he⟩ := (mem_filter.mp hc).2
  exact mem_filter.mpr ⟨mem_univ _,x,mem_allAt.mpr (hp i c u _ hx),
    y,mem_allAt.mpr (hp i c v _ hy),he⟩

lemma many_paths (hf : ∀ c v, (F c).degree v ≤ 2) [NeZero k]
    {D : ℝ} (hD : 0 < D) (u : V) :
    ((univ.filter fun v => (k:ℝ)/D < (pathColors F u v).card).card : ℝ) ≤ 2 * D := by
  simpa only [crowded,Fintype.card_fin,pathColors] using
    (all_sites hf).crowded_bound hD () u

end LinearArboricity.Payment.Ends
