import LinearArboricity.WaitingZonePass

/-! Cover all ordinary edges of a fragment by a bounded number
of passages, through the large hubs only. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence

universe u

variable {V J : Type u} {E I A : Type*} [Fintype E] {G : SimpleGraph V} {g : Ends I E}
    {π : Continuation V A} {x : V → A} {m h s : ℕ} {e : E}
    {T U : Finset I} {K X : Finset E} {edge : E → Sym2 V}
    {large : V → Prop} {R : J → Finset (Sym2 V)}

def Valid (large : V → Prop) (π : Continuation V A) (x : V → A) (m : ℕ)
    (P : Sequence G) :=
  P.len ≤ m ∧ P.passage π x ∧ ∀ i, 0 < i → i < P.len → large (P.atV i)

lemma Valid.all {P : Sequence G} (hp : Valid large π x m P)
    (hx : ∀ Q : Sequence G, Danger large R h m Q → ¬ Q.passage π x)
    (j : J) : Passage large (R j) h P π x :=
  short_of_avoid hx hp.1 hp.2.1 hp.2.2 j

theorem cover_all (hg : Girth G (10*h)) (hπ : ∀ u v, ¬π.link v (x v) u u)
    (hx : ∀ Q : Sequence G, Danger large R h m Q → ¬ Q.passage π x)
    (hal : Aligned G g (piece g T e \ U) edge π x large)
    (hm : 2 < m) (hk : (zone g T e).card < m)
    (ho : ∀ f ∈ X, edge f ∈ G.edgeSet)
    (hs : (piece g T e ∩ U).card ≤ s) :
    ∃ B : Finset (Sequence G), B.card ≤ 2*s+1 ∧ (∀ P ∈ B, Valid large π x m P) ∧
      ∀ f ∈ zone g T e, f ∈ X → ∃ P ∈ B, P.hit (edge f) := by
  let W := piece g T e \ U
  have hw (i) (hi : i ∈ W) (b) : g i b ∈ zone g T e :=
    mem_insert_of_mem (node (mem_sdiff.mp hi).1 b)
  have he (u) : ∃ B : Finset (Sequence G), B.card ≤ 1 ∧ (∀ P ∈ B, Valid large π x m P) ∧
      ∀ f ∈ zone g W u, f ∈ X → ∃ P ∈ B, P.hit (edge f) := by
    by_cases h : ∃ f ∈ zone g W u, f ∈ X
    · obtain ⟨f,hf,ho'⟩ := h
      obtain ⟨P,hP,hp,ht,hu⟩ := cover_zone hg hπ hx hal hw hm hk (ho f ho')
      refine ⟨{P},by simp,?_,?_⟩
      · intro Q hQ
        rw [mem_singleton.mp hQ]
        exact ⟨hP,hp,ht⟩
      · intro k hk _
        rw [(zone_mem.mp hf).zone_eq] at hk
        exact ⟨P,mem_singleton_self _,hu k hk⟩
    · exact ⟨∅,by simp,by simp,fun f hf hx => False.elim (h ⟨f,hf,hx⟩)⟩
  choose B hb hv hc using he
  let S := seeds g T U e
  refine ⟨S.biUnion B,?_,?_,?_⟩
  · have hh := sum_le_sum (s := S) fun u _ => hb u
    rw [sum_const,smul_eq_mul,mul_one] at hh
    exact card_biUnion_le.trans (hh.trans ((seeds_size _ _ _ _).trans (by omega)))
  · intro P hp
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hp
    exact hv u _ hu
  · intro f hf ho
    obtain ⟨u,hu,hh⟩ := mem_biUnion.mp (seeds_cover g T U e hf)
    obtain ⟨P,hP,hf⟩ := hc u f hh ho
    exact ⟨P,mem_biUnion.mpr ⟨u,hu,hP⟩,hf⟩

end LinearArboricity.Terminal.Links
