import LinearArboricity.HubConverse

/-! The two children of every current leaf can be added simultaneously.
The additional charge is exactly the sum of the charges of the level. -/

open Finset
open scoped Classical

namespace LinearArboricity.Payment

variable {I F : Type*} [Fintype I] [Fintype F] {f : I → ℝ} {S : Finset I}
    {a b c m D : ℝ} {n : ℕ}

theorem HubSplit.parent {x : ℝ} (h : HubSplit a b c m D) (hx : a ≤ x) :
    HubSplit x b c m D := by
  obtain ⟨l,r,q,hq,hl,hr,hb,hc⟩ := h.split
  exact ⟨l,r,q,hq,hl.trans hx,hr,hb,hc⟩

omit [Fintype I] in
theorem Trace.grow (h : Trace f S a n m D) (g : I × Bool → ℝ) (u v : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, v i ≤ 2)
    (hs : ∀ i, HubSplit (f i) |g (i,true)| |g (i,false)| (u i) (v i)) :
    Trace g (S ×ˢ univ) a (n+1) (m + ∑ i ∈ S, u i) (D + ∑ i ∈ S, v i) := by
  induction h with
  | leaf i hi =>
    have hh := Trace.step (Trace.leaf (f := g) (i,true) le_rfl) (Trace.leaf (i,false) le_rfl)
      (by simp) ((hs i).parent ((le_abs_self _).trans hi)) (hu i) (hv i)
    have he : ({i} : Finset I) ×ˢ univ = {(i,true)} ∪ {(i,false)} := by
      ext ⟨j,b⟩
      cases b <;> simp
    rw [he]
    simp at hh ⊢
    convert hh using 2
    congr 1
    exact Subsingleton.elim _ _
  | @step A B a b c m D ml mr Dl Dr n hl hr hd hp hm hD il ir =>
    have he : (A ∪ B) ×ˢ (univ : Finset Bool) = (A ×ˢ univ) ∪ (B ×ˢ univ) := by
      ext ⟨i,b⟩
      simp
    have hh : Disjoint (A ×ˢ (univ : Finset Bool)) (B ×ˢ univ) := by
      refine disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp hd (mem_product.mp hx).1 (mem_product.mp hy).1
    rw [he,sum_union hd,sum_union hd]
    convert Trace.step il ir hh hp hm hD using 1 <;> first | ring1 | (congr 2; exact Subsingleton.elim _ _)

omit [Fintype F] [Fintype I] in
theorem Trace.relabel (h : Trace f S a n m D) (e : I ↪ F) (z : F → ℝ)
    (hz : ∀ i, |z (e i)| ≤ |f i|) :
    Trace z (S.image e) a n m D := by
  induction h with
  | leaf i hi =>
    rw [image_singleton]
    exact .leaf _ ((hz i).trans hi)
  | step _ _ hd hp hm hD il ir =>
    rw [image_union]
    apply Trace.step il ir _ hp hm hD
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hji⟩ := mem_image.mp hy
    obtain rfl := e.injective hji
    exact disjoint_left.mp hd hi hj

end LinearArboricity.Payment
