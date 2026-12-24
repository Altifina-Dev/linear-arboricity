import LinearArboricity.CutTransferKit

/-! Choosing the switch settings after the return permutation is known. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

open Zones Quad

variable {U : Type*} {E : U → U → Prop} {ζ t : ℝ} {T : Zone ζ → Finset U} {k : ℕ}

namespace Kit

variable (d : Kit E T k)

def mate (s : Fin k → Bool) (i : Fin k) (j : Fin (d.dim i)) :=
  d.output i (wrap (d.two i) (shift (s i) j.val))

theorem route (p : Perm (Fin (k+1))) :
    ∃ s : Fin k → Bool, ∀ f : U → Bool,
      (∀ j, f (d.source j) = f (d.dest j)) →
      (∀ i j, f (d.input i j) = f (d.mate s i j)) →
      (∀ j, f (d.stop j) = f (d.start (p j))) →
      ∀ j, f (d.source j) = f (d.start 0) := by
  obtain ⟨s,hs⟩ := settings p
  refine ⟨s, fun f hw hm hp ↦ ?_⟩
  let g (j : Fin (k+1)) := f (d.source (hub d.two j))
  let b (i : Fin (k+1)) := f (d.start i)
  have he (j) : g j = f (d.port (exitAt d.two j)) :=
    (hw _).trans (congrArg (fun z ↦ f (d.port z)) (wire_hub d.two j))
  have hl : g (Fin.last k) = b (p 0) := by
    rw [he,exitAt_last]
    exact hp 0
  have hf (i : Fin k) : g i.castSucc = f (d.input i (first d.two i)) := by
    rw [he,exitAt_cast]
    rfl
  have hb (i : Fin k) : b i.succ = f (d.input i (second d.two i)) :=
    (hw (.inl i.succ)).trans (congrArg (fun z ↦ f (d.port z)) (wire_leaf d.two i))
  have hu (i : Fin k) : f (d.output i (second d.two i)) = b (p i.succ) :=
    (hw (.inr ⟨i,second d.two i⟩)).trans
      ((congrArg (fun z ↦ f (d.port z)) (wire_second d.two i)).trans (hp _))
  have hq (i : Fin k) :
      Transfers (s i) (g i.castSucc) (b i.succ) (g i.succ) (b (p i.succ)) ∧
        ∀ j, f (d.output i j) = g i.succ ∨ f (d.output i j) = b (p i.succ) := by
    have hh := turn (d.two i) (d.cell i).even (s i) (fun j ↦ f (d.output i j))
      ((hf i).trans (hm i _)) ((hb i).trans (hm i _)) (fun j hj ↦
        (hw (.inr ⟨i,j⟩)).trans
          ((congrArg (fun z ↦ f (d.port z)) (wire_rest d.two i j hj)).trans (hm i j)))
    rw [wrap_small (d.two i) (show 0 < d.dim i by have := d.two i; omega),
      wrap_small (d.two i) (show 1 < d.dim i from d.two i)] at hh
    rw [← hu]
    exact hh
  obtain ⟨hb',hg'⟩ := hs b g rfl hl (fun i ↦ (hq i).1)
  rintro (j | ⟨i,j⟩)
  · exact hb' j
  · exact (hq i).2 j |>.elim (fun h ↦ h.trans (hg' _)) (fun h ↦ h.trans (hb' _))

end Kit
end LinearArboricity.Cut.Router
