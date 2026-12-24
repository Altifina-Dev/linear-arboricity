import LinearArboricity.FullOrderedIntervals

/-! Reading the block certificate as a single decreasing list of the
positive support. Each full interval is consecutive in this list. -/

open Finset
open scoped Classical

namespace LinearArboricity.Protect

universe u

variable {V : Type u} {S R : Finset V} {n : ℕ} {μ : V → ℝ} {bs : List (Finset V)}

private lemma list_in_order (μ : V → ℝ) (S : Finset V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧ l.Pairwise (fun x y => μ y ≤ μ x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,hmax⟩ := exists_max_image S μ h
      obtain ⟨l,hd,he,hp⟩ := ih (S.erase x) (erase_ssubset hx)
      have hl (y) : y ∈ l ↔ y ∈ S.erase x := by rw [← he,List.mem_toFinset]
      refine ⟨x :: l,List.nodup_cons.mpr ⟨by rw [hl]; simp,hd⟩,?_,?_⟩
      · rw [List.toFinset_cons,he,insert_erase hx]
      · exact List.pairwise_cons.mpr
          ⟨fun y hy => hmax y (mem_erase.mp ((hl y).mp hy)).2,hp⟩
    · exact ⟨[],by simp,by simp [not_nonempty_iff_eq_empty.mp h],by simp⟩

theorem Descending.expand (h : Descending μ n S bs R) :
    ∃ (parts : List (List V)) (suffix : List V),
      parts.map List.toFinset = bs ∧ suffix.toFinset = R ∧
      (∀ B ∈ parts, B.length = n) ∧ suffix.length < n ∧
      (parts.flatten ++ suffix).Nodup ∧ (parts.flatten ++ suffix).toFinset = S ∧
      (parts.flatten ++ suffix).Pairwise (fun x y => μ y ≤ μ x) := by
  induction h with
  | @short S hs =>
    obtain ⟨l,hd,he,hp⟩ := list_in_order μ S
    refine ⟨[],l,rfl,he,by simp,?_,hd,he,hp⟩
    rw [← List.toFinset_card_of_nodup hd,he]
    exact hs
  | @take S B R bs hb hc hh _ ih =>
    obtain ⟨l,hd,he,hp⟩ := list_in_order μ B
    obtain ⟨parts,suffix,hparts,hs,hw,hl,hn,hu,ho⟩ := ih
    have hm (x) : x ∈ l ↔ x ∈ B := by rw [← he,List.mem_toFinset]
    have hm' (x) : x ∈ parts.flatten ++ suffix ↔ x ∈ S \ B := by
      rw [← hu,List.mem_toFinset]
    refine ⟨l :: parts,suffix,?_,hs,?_,hl,?_⟩
    · simp [he,hparts]
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · rw [← List.toFinset_card_of_nodup hd,he,hc]
      · exact hw _ hA
    rw [List.flatten_cons,List.append_assoc]
    refine ⟨List.nodup_append.mpr ⟨hd,hn,?_⟩,?_,
      List.pairwise_append.mpr ⟨hp,ho,fun x hx y hy => hh x ((hm x).mp hx) y ((hm' y).mp hy)⟩⟩
    · intro x hx y hy hxy
      subst y
      exact (mem_sdiff.mp ((hm' x).mp hy)).2 ((hm x).mp hx)
    · rw [List.toFinset_append,he,hu,union_sdiff_of_subset hb]

open Transfer

/-- Only the short suffix is left untested. All full blocks are
members of the common family and obey the ordinary mass estimate. -/
theorem OrderedIntervals.list [Fintype V] {I : Type*} {ν : I → V → ℝ}
    {d K : ℕ} {T : Finset (Finset V)} (h : OrderedIntervals ν d K T) (i : I) :
    ∃ (parts : List (List V)) (suffix : List V),
      (parts.flatten ++ suffix).Nodup ∧
      (parts.flatten ++ suffix).toFinset = points (ν i) ∧
      (parts.flatten ++ suffix).Pairwise (fun x y => ν i y ≤ ν i x) ∧
      (∀ B ∈ parts, B.length = width d ∧ B.toFinset ∈ T) ∧
      suffix.length < width d ∧
      Blocks (ν i) (width d) (points (ν i)) (parts.map List.toFinset).toFinset := by
  obtain ⟨P,hP,hb⟩ := h.cover i
  obtain ⟨bs,R,he,ho⟩ := hb.order
  obtain ⟨parts,suffix,hl,_,hw,hs,hn,hu,hp⟩ := ho.expand
  refine ⟨parts,suffix,hn,hu,hp,fun B hm => ⟨hw _ hm,hP ?_⟩,hs,?_⟩
  · rw [← he,← hl,List.mem_toFinset]
    exact List.mem_map.mpr ⟨B,hm,rfl⟩
  · rw [hl,he]
    exact hb.toBlocks

end LinearArboricity.Protect
