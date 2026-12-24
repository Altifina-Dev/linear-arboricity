import LinearArboricity.Critical
import LinearArboricity.WaitingLocal

/-! Four consecutive edges give a clean edge before any new blocking.
We work with the list of actual path edges throughout. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {G H F : SimpleGraph V} {U X Y : Finset V}
    {r : V → ℕ} {n g : ℕ} {x y z : V}

omit [Fintype V] in
theorem segment (p : G.Walk x y) (h : n ≤ p.length) :
    ∃ z, ∃ a : G.Walk x z, ∃ b : G.Walk z y, a.length = n ∧ a.append b = p := by
  induction n generalizing x with
  | zero => exact ⟨x,.nil,p,rfl,rfl⟩
  | succ n ih =>
    cases p with
    | nil => simp at h
    | cons h' p =>
      obtain ⟨z,a,b,he,rfl⟩ := ih p (by simpa using h)
      exact ⟨z,a.cons h',b,by simp [he],rfl⟩

noncomputable def count (S : Finset (Sym2 V)) (p : G.Walk x y) :=
  (p.edges.filter (· ∈ S)).length

omit [Fintype V] in
theorem count_append (S : Finset (Sym2 V)) (p : G.Walk x y) (q : G.Walk y z) :
    count S (p.append q) = count S p + count S q := by
  simp [count]

def Covers (G : SimpleGraph V) (X : Finset V) (S : Finset (Sym2 V)) :=
  ∀ x y, G.Adj x y → x ∉ X → y ∉ X → s(x,y) ∈ S

variable {S : Finset (Sym2 V)}

omit [Fintype V] in
theorem count_pos {p : G.Walk x y} {e : Sym2 V} (he : e ∈ p.edges) (hs : e ∈ S) :
    0 < count S p := by
  apply List.length_pos_of_mem (a := e)
  exact List.mem_filter.mpr ⟨he,decide_eq_true hs⟩

theorem Separated.segment (h : Separated G F U X r g) (hs : Covers G X S)
    {p : G.Walk x y} (hp : p.IsPath) (hl : p.length = 4) : 0 < count S p := by
  cases p with
  | nil => simp at hl
  | cons h₁ q =>
    cases q with
    | nil => simp at hl
    | cons h₂ q =>
      cases q with
      | nil => simp at hl
      | cons h₃ q =>
        cases q with
        | nil => simp at hl
        | cons h₄ q =>
          have hn := hp.support_nodup
          rw [Walk.support_cons,Walk.support_cons,Walk.support_cons,Walk.support_cons,
            Walk.support_eq_cons q] at hn
          simp only [List.nodup_cons,List.mem_cons,not_or] at hn
          rcases h.four h₁ h₂ h₃ h₄ hn.1.2.1 hn.2.1.2.1 hn.2.2.1.2.1 with h|h|h|h
          · exact count_pos (by simp) (hs _ _ h₁ h.1 h.2)
          · exact count_pos (by simp) (hs _ _ h₂ h.1 h.2)
          · exact count_pos (by simp) (hs _ _ h₃ h.1 h.2)
          · exact count_pos (by simp) (hs _ _ h₄ h.1 h.2)

theorem Separated.clean (h : Separated G F U X r g) (hs : Covers G X S)
    {p : G.Walk x y} (hp : p.IsPath) : p.length ≤ 4 * count S p + 3 := by
  suffices hh : ∀ n : ℕ, ∀ {x : V} (p : G.Walk x y), p.IsPath → p.length ≤ n →
      p.length ≤ 4 * count S p + 3 from hh _ _ hp le_rfl
  intro n
  induction n with
  | zero => intro x p _ hl; omega
  | succ n ih =>
    intro x p hp hl
    by_cases hn : 4 ≤ p.length
    · obtain ⟨z,a,b,he,rfl⟩ := Separation.segment p hn
      have ha := h.segment hs hp.of_append_left he
      rw [Walk.length_append] at hl ⊢
      have hb := ih b hp.of_append_right (by omega)
      rw [count_append]
      omega
    · omega

end LinearArboricity.Separation
