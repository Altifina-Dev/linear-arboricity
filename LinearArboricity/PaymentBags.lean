import LinearArboricity.PaymentCycles

/-! The selected windows lie in different path components of a
color. Old cycles are watched by taking their whole vertex sets. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

namespace Clean

variable {G : SimpleGraph V} {d m : ℕ} {F : Fin m → SimpleGraph V}
    {k : Fin m} {X Y : Finset V}

def Ring (G : SimpleGraph V) (X : Finset V) :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ X = pathEnds p.edges.toFinset

def Patch (F : Fin m → SimpleGraph V) (d : ℕ) (k : Fin m) (X : Finset V) :=
  ∃ (e : Sym2 (Ends.Tip F)), e ∈ (Ends.mates F).edgeFinset ∧ Ends.Long F d e ∧
    (∃ x ∈ e, x.1 = k) ∧ X = pathEnds (Ends.piece F d e)

noncomputable def rings (G : SimpleGraph V) := univ.filter (Ring G)
noncomputable def patches (F : Fin m → SimpleGraph V) (d : ℕ) (k : Fin m) :=
  univ.filter (Patch F d k)

noncomputable def witness (F : Fin m → SimpleGraph V) (d : ℕ) :=
  univ.biUnion fun k => rings (F k) ∪ patches F d k

lemma Ring.mem (h : Ring (F k) X) (d : ℕ) : X ∈ witness F d :=
  mem_biUnion.mpr ⟨k,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma Patch.mem (h : Patch F d k X) : X ∈ witness F d :=
  mem_biUnion.mpr ⟨k,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

omit [Fintype V] in
lemma on_walk (p : G.Walk u v) (x : V) (hx : x ∈ pathEnds p.edges.toFinset) :
    x ∈ p.support := by
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  have hh := List.mem_toFinset.mp he
  induction e using Sym2.inductionOn with
  | _ y z =>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges hh
    · exact p.snd_mem_support_of_mem_edges hh

lemma walk_sub (p : G.Walk u v) : p.edges.toFinset ⊆ G.edgeFinset :=
  fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))

lemma Ring.unique (h : Ring G X) (hd : ∀ v, G.degree v ≤ 2) (h' : Ring G Y)
    (hx : v ∈ X) (hy : v ∈ Y) : X = Y := by
  obtain ⟨_,p,hp,rfl⟩ := h
  obtain ⟨_,q,hq,rfl⟩ := h'
  have hv := on_walk p v hx
  have hv' := on_walk q v hy
  congr 1
  ext e
  simp only [List.mem_toFinset]
  exact ⟨fun he => cycle_subset_cycle hd hq hv' hv he,fun he => cycle_subset_cycle hd hp hv hv' he⟩

lemma Patch.unique (h : Patch F d k X) (hd : ∀ k v, (F k).degree v ≤ 2)
    (h' : Patch F d k Y) (hx : v ∈ X) (hy : v ∈ Y) : X = Y := by
  obtain ⟨e,he,hl,⟨x,h₁,hk⟩,rfl⟩ := h
  obtain ⟨a,ha,hm,⟨y,h₂,hj⟩,rfl⟩ := h'
  obtain ⟨_,_,p,hp,_,_,hp'⟩ := (Ends.chosen hl).walk he h₁ hk
  obtain ⟨_,_,q,hq,_,_,hq'⟩ := (Ends.chosen hm).walk ha h₂ hj
  rw [hp'] at hx
  rw [hq'] at hy
  rw [Ends.same hd he ha h₁ h₂ hk hj
    ((hp.trans (Ends.reach_path p hx)).trans (hq.trans (Ends.reach_path q hy)).symm)]

lemma Ring.size (h : Ring G X) (hd : ∀ v, G.degree v ≤ 2) (hl : Pool.Large d)
    (hg : Terminal.Directions.Girth G (Terminal.Free.target d)) :
    log d ^ 12 ≤ (X.card:ℝ) := by
  obtain ⟨_,p,hp,rfl⟩ := h
  refine enough hd (walk_sub p) ((scale hl).1.trans (Nat.cast_le.mpr ?_))
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges]
  have := (cycle_size hl hg hp).1
  omega

lemma Patch.size (h : Patch F d k X) (hd : ∀ v, (F k).degree v ≤ 2)
    (hl : Pool.Large d) : log d ^ 12 ≤ (X.card:ℝ) := by
  obtain ⟨e,he,hh,⟨x,hx,hk⟩,rfl⟩ := h
  obtain ⟨_,_,p,_,hp,ht,hs⟩ := (Ends.chosen hh).walk he hx hk
  rw [hs]
  refine enough hd (walk_sub p) ?_
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges,ht]
  exact (scale hl).1

lemma witness_size (hd : ∀ k v, (F k).degree v ≤ 2) (hl : Pool.Large d)
    (hg : ∀ k, Terminal.Directions.Girth (F k) (Terminal.Free.target d)) (hx : X ∈ witness F d) :
    log d ^ 12 ≤ (X.card:ℝ) := by
  obtain ⟨k,_,hx⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hx with hx | hx
  · exact Ring.size (mem_filter.mp hx).2 (hd k) hl (hg k)
  · exact Patch.size (mem_filter.mp hx).2 (hd k) hl

lemma witness_load (hd : ∀ k v, (F k).degree v ≤ 2) (d : ℕ) (v : V) :
    ((witness F d).filter fun X => v ∈ X).card ≤ m*2 := by
  let B (k : Fin m) := (rings (F k) ∪ patches F d k).filter fun X => v ∈ X
  have hh (k : Fin m) : (B k).card ≤ 2 := by
    have hr : ((rings (F k)).filter fun X => v ∈ X).card ≤ 1 := by
      refine card_le_one.mpr fun X hx Y hy => ?_
      obtain ⟨hx,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy,h₂⟩ := mem_filter.mp hy
      exact Ring.unique (mem_filter.mp hx).2 (hd k) (mem_filter.mp hy).2 h₁ h₂
    have hp : ((patches F d k).filter fun X => v ∈ X).card ≤ 1 := by
      refine card_le_one.mpr fun X hx Y hy => ?_
      obtain ⟨hx,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy,h₂⟩ := mem_filter.mp hy
      exact Patch.unique (mem_filter.mp hx).2 hd (mem_filter.mp hy).2 h₁ h₂
    unfold B
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add hr hp)
  have he : (witness F d).filter (fun X => v ∈ X) ⊆ univ.biUnion B := by
    intro X hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hx,hv⟩⟩
  exact (card_le_card he).trans ((card_biUnion_le_card_mul _ _ _
    (fun k _ => hh k)).trans (by simp))

end Clean
end LinearArboricity.Payment
