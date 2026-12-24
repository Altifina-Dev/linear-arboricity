import LinearArboricity.Basic

/-! Loop erasure for the signed walk in §3. Every removed portion is a
closed walk. No retained piece leaves a state more than once. -/

namespace LinearArboricity.Signs

universe u v
variable {X : Type u} {A : Type v}

inductive Chain (s t : A → X) : X → List A → X → Prop where
  | nil (x : X) : Chain s t x [] x
  | cons {a : A} {l : List A} {x : X} (h : Chain s t (t a) l x) :
    Chain s t (s a) (a :: l) x

variable {s t : A → X} {x y z : X} {l r : List A}

theorem Chain.cut (h : Chain s t x l y) (hz : z ∈ l.map s) :
    ∃ p q, l = p ++ q ∧ Chain s t x p z ∧ Chain s t z q y ∧ z ∉ p.map s := by
  induction h with
  | nil => simp at hz
  | @cons a l y h ih =>
    by_cases he : z = s a
    · subst z
      exact ⟨[], _, rfl, .nil _, .cons h, by simp⟩
    obtain ⟨p,q,heq,hp,hq,hn⟩ := ih ((List.mem_cons.mp hz).resolve_left he)
    exact ⟨a :: p, q, by simp [heq], .cons hp, hq, by simp [he,hn]⟩

def Circuit (s t : A → X) (p : List A) : Prop :=
  p ≠ [] ∧ (p.map s).Nodup ∧ ∃ x, Chain s t x p x

theorem Chain.erase (h : Chain s t x l y) :
    ∃ (p : List A) (cs : List (List A)), Chain s t x p y ∧ (p.map s).Nodup ∧
      (∀ r ∈ cs, Circuit s t r) ∧ l.Perm (p ++ cs.flatten) := by
  induction h with
  | nil => exact ⟨[], [], .nil _, by simp⟩
  | @cons a l y h ih =>
    obtain ⟨p,cs,hp,hn,hc,he⟩ := ih
    by_cases hz : s a ∈ p.map s
    · obtain ⟨u,v,rfl,hu,hv,hs⟩ := hp.cut hz
      rw [List.map_append, List.nodup_append] at hn
      refine ⟨v,(a :: u) :: cs,hv,hn.2.1,?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨by simp, List.nodup_cons.mpr ⟨hs,hn.1⟩, _, .cons hu⟩
        · exact hc _ hr
      · refine (he.cons a).trans ?_
        rw [List.flatten_cons, ← List.append_assoc]
        exact (List.perm_append_comm (l₁ := a :: u) (l₂ := v)).append_right _
    · exact ⟨a :: p,cs,.cons hp,List.nodup_cons.mpr ⟨hz,hn⟩,hc,he.cons a⟩

end LinearArboricity.Signs
