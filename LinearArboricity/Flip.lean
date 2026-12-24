import LinearArboricity.SignPlan
import Mathlib.Tactic.Ring

/-! Any collection of pieces can be reversed independently. We recover
one sign function on the original edge names. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {V : Type u} {E : Type v} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {x : V} {p : List (Signed E)} {cs : List (List (Signed E))}

def flip (b : Bool) (p : List (Signed E)) : List (Signed E) :=
  p.map fun a => (a.1,b == a.2)

lemma val_flip (b d : Bool) : value (b == d) = value b * value d := val_eq _ _

@[simp] theorem project_flip (b : Bool) (p : List (Signed E)) :
    project (flip b p) = project p := by simp [project,flip,Function.comp_def]

@[simp] theorem project_append (p r : List (Signed E)) :
    project (p ++ r) = project p ++ project r := by simp [project]

theorem total_append (g : Ends E V) (c : Ends E Bool) (x : V) (p r : List (Signed E)) :
    total g c x (p ++ r) = total g c x p + total g c x r := by simp [total]

theorem total_flip (g : Ends E V) (c : Ends E Bool) (x : V) (b : Bool) (p : List (Signed E)) :
    total g c x (flip b p) = value b * total g c x p := by
  induction p with
  | nil => simp [flip,total]
  | cons a p ih =>
    change contribution g c x a.1.1 (b == a.2) + total g c x (flip b p) =
      value b * (contribution g c x a.1.1 a.2 + total g c x p)
    rw [ih,mul_add,add_left_inj]
    unfold contribution
    rw [val_flip]
    split_ifs <;> ring

theorem decode (h : (project p).Nodup) :
    ∃ f : E → Bool, ∀ a ∈ p, f a.1.1 = a.2 := by
  induction p with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons a p ih =>
    change (a.1.1 :: project p).Nodup at h
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp h
    obtain ⟨f,hf⟩ := ih hp
    refine ⟨fun e => if e = a.1.1 then a.2 else f e, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · have hne : d.1.1 ≠ a.1.1 := fun he => ha (List.mem_map.mpr ⟨d,hd,he⟩)
      simp [hne,hf d hd]

theorem decode_sum (h : (project p).Nodup) (hs : (project p).toFinset = S)
    (g : Ends E V) (c : Ends E Bool) :
    ∃ f : E → Bool, (∀ a ∈ p, f a.1.1 = a.2) ∧
      ∀ x, ∑ e ∈ S, contribution g c x e (f e) = total g c x p := by
  obtain ⟨f,hf⟩ := decode h
  refine ⟨f,hf,fun x => ?_⟩
  rw [← hs,List.sum_toFinset _ h,project,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun a ha => by simp [hf a ha]

end LinearArboricity.Signs
