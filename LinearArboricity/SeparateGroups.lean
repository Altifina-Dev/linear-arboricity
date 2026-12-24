import LinearArboricity.Influence

/-! A coordinate acts in only one group. This remains true when the
whole level is cut in one pass. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w z

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z}
    {S : Finset E} {g : Ends E V} {c : Ends E Bool}
    {m : ℕ} {hub : V → Option J} {name : E → I}
    {L : List (List (Signed E))} {C : Finset (Signed E)}
    {n : E → Signed E} {b : E → Bool}

theorem chain_constant {A X : Type*} {s t : A → X} {x y : X} {p : List A}
    (h : Chain s t x p y) (f : X → I) (hf : ∀ a ∈ p, f (s a) = f (t a)) :
    ∀ a ∈ p, f (s a) = f x := by
  induction h with
  | nil => simp
  | @cons a p _ h ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · rfl
    · exact (ih (fun _ ha => hf _ (List.mem_cons_of_mem _ ha)) d hd).trans
        (hf _ List.mem_cons_self).symm

def Separate (S : Finset E) (name : E → I) (u : E → J) :=
  ∀ e ∈ S, ∀ f ∈ S, name e = name f → u e = u f

theorem Signals.group_id (h : Signals g c S hub m L C n b)
    (u : V → I) (ha : ∀ e ∈ S, u (g e false) = u (g e true)) :
    Separate S n (fun e => u (g e false)) := by
  have he (e) (he : e ∈ S) : u (g e false) = u (tail g (n e).1) := by
    obtain ⟨d,hz⟩ := h.names.finds e he
    obtain ⟨q,hq,hq'⟩ := List.mem_flatten.mp hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have hn := piece_mem hq'
    have hh : ((e,d),b e) ∈ p := by
      rw [← piece_fst C p]
      exact List.mem_map.mpr ⟨_,hq',rfl⟩
    obtain ⟨x,hx⟩ := (h.pieces.closed p hp).2.2
    have hc := chain_constant hx (u ∘ Prod.fst) (by
      intro a ha'
      have hi : a.1.1 ∈ S := by
        rw [← h.pieces.covers]
        exact List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨a,List.mem_flatten.mpr ⟨p,hp,ha'⟩,rfl⟩)
      change u (g _ a.1.2) = u (g _ (!a.1.2))
      cases hd : a.1.2
      · exact ha _ hi
      · exact (ha _ hi).symm)
    have hw : u (g e false) = u (g e d) := by
      cases d
      · rfl
      · exact ha e he
    exact hw.trans ((hc _ hh).trans (hc _ hn).symm)
  intro e he' f hf h'
  dsimp only
  rw [he e he',he f hf,h']

end LinearArboricity.Fragments
