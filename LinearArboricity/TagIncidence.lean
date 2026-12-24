import LinearArboricity.TagCount

/-! The two incidence constructions have a common set of requirements. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w z a

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z} {W : Type a}
    [Fintype V] [Fintype I] [Fintype J] [Fintype W]
    {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {k K b N : ℝ} {cap : J → ℝ}

open Signs

variable {X Y : Type*} {g : Ends E X} {hub : X → Option Y} {m : ℕ} {S : Finset E}

structure Incidence (g : Ends E X) (S : Finset E) (hub : X → Option Y)
    (T : J → I → V → Finset E) (name : E → W) : Prop where
  unique : Distinct T
  inside : tags T ⊆ S
  marked : ∀ e ∈ tags T, ∃ d, (hub (g e d)).isSome
  group : ∀ j i v e, e ∈ T j i v → ∀ r u f, f ∈ T j r u → name e = name f → i = r
  expander : ∀ j i, ∃ U : Finset X, U.card ≤ 3 ∧ ∀ v e, e ∈ T j i v → ∃ d, g e d ∈ U
  vertex : ∀ i v, ∃ U : Finset X, U.card ≤ 3 ∧ ∀ j e, e ∈ T j i v → ∃ d, g e d ∈ U

omit [Fintype W] in
theorem Incidence.each (h : Incidence g S hub T name) (a : Influence g S hub m name)
    (j : J) (w : W) : ∑ i, ∑ v, (uses T name j i v w : ℝ) ≤ 12 := by
  rw [h.unique.each]
  let A := (tagsAt T j).filter fun e => name e = w
  suffices A.card ≤ 12 by exact_mod_cast this
  rcases A.eq_empty_or_nonempty with he|⟨e,he⟩
  · simp [he]
  obtain ⟨he,hw⟩ := mem_filter.mp he
  obtain ⟨i,v,hv⟩ := mem_tagsAt.mp he
  obtain ⟨U,hu,hU⟩ := h.expander j i
  have hs : A ⊆ S := by
    intro f hf
    exact h.inside (mem_tags.mpr ⟨j,mem_tagsAt.mp (mem_filter.mp hf).1⟩)
  have he (f) (hf : f ∈ A) : ∃ d, g f d ∈ U := by
    obtain ⟨hf,hw'⟩ := mem_filter.mp hf
    obtain ⟨r,u,hu'⟩ := mem_tagsAt.mp hf
    obtain rfl := h.group j i v e hv r u f hu' (hw.trans hw'.symm)
    exact hU _ _ hu'
  have hg := a.few w A hs U he
  rw [filter_true_of_mem (s := A) (fun f hf => (mem_filter.mp hf).2)] at hg
  exact hg.trans (Nat.mul_le_mul_left 4 hu)

omit [Fintype W] in
theorem Incidence.limited (h : Incidence g S hub T name) (a : Influence g S hub m name) :
    Limited T name 12 := by
  intro i v w
  rw [h.unique.vertex]
  obtain ⟨U,hu,hU⟩ := h.vertex i v
  let A := univ.biUnion (fun j => T j i v)
  have hs : A ⊆ S := by
    intro f hf
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
    exact h.inside (mem_tags.mpr ⟨j,i,v,hj⟩)
  have he (f) (hf : f ∈ A) : ∃ d, g f d ∈ U := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
    exact hU _ _ hj
  have hi := (a.few w A hs U he).trans (Nat.mul_le_mul_left 4 hu)
  exact_mod_cast (show (A.filter fun f => name f = w).card ≤ 12 from hi)

omit [Fintype W] in
theorem Incidence.law (h : Incidence g S hub T name) (a : Influence g S hub m name)
    (hk : 1 ≤ k) (hc : Fintype.card I * k = K) (hp : 0 < K)
    (hr : ∀ i v, ∑ j, ((T j i v).card : ℝ) ≤ 2*k) :
    Law T name k K (fun _ => 12) (8*m) := by
  refine ⟨hk,hc,hp,fun _ => by norm_num,hr,h.each a,?_⟩
  intro w
  rw [h.unique.total]
  exact_mod_cast a.all w _ h.inside h.marked

end LinearArboricity.Fragments
