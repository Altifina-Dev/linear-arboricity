import LinearArboricity.WaitingSequenceList

/-! The two real-edge exclusions in §9.3.4. The number of possible
destinations is bounded by the size of the radius-ℓ ball. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling Sequence Directions

variable {V A : Type*} [Fintype V] {G : SimpleGraph V} {l m : ℕ}

def close (l m : ℕ) (P : Sequence G) :=
  16*l ≤ P.len ∧ P.len ≤ m ∧ ∃ q : G.Walk (P.atV 0) (P.atV P.len), q.length ≤ l

lemma close_collection (hg : Girth G (16*l)) (hl : 0 < l) (hd : ∀ v, G.degree v ≤ 4) :
    Collection (G := G) (rep (m := m) (bad := close l m)) (8*l) m (5^l) := by
  refine ⟨by rwa [show 2*(8*l) = 16*l by omega],by omega,?_,
    fun i => (rep_bad i).2.1,rep_eq,?_⟩
  · intro i
    rw [show 2*(8*l) = 16*l by omega]
    exact (rep_bad i).1
  · intro b u v
    refine ⟨Body.ball G u l, Body.ball_le hd _ _,?_⟩
    intro i he _
    subst u
    obtain ⟨_,_,p,hp⟩ := rep_bad i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases b
    · exact ⟨p,hp⟩
    · change ∃ p : G.Walk ((rep i).atV (rep i).len)
        ((rep i).atV ((rep i).len - (rep i).len)), p.length ≤ l
      rw [Nat.sub_self]
      exact ⟨p.reverse,by rwa [Walk.length_reverse]⟩

variable [Fintype A] {p : V → A → ℝ} {π : Continuation V A}

theorem exclude (hg : Girth G (16*l)) (hl : 0 < l) (hd : ∀ v, G.degree v ≤ 4)
    (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hr : ∀ P : Sequence G, close l m P → ∀ b,
      4*l ≤ ((P.tailPath b (8*l)).filter (rare π p (1/2))).card)
    (hu : (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4) :
    ∃ x, 0 < weight p x ∧ ∀ P : Sequence G, close l m P → ¬ P.passage π x := by
  obtain ⟨x,hx,he⟩ := (close_collection (m := m) hg hl hd).avoid hd hp ht
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (fun i => hr _ (rep_bad i))
    (by push_cast; exact hu)
  exact ⟨x,hx,fun _ => rep_all (fun _ h => h.2.1) he⟩

end LinearArboricity.Terminal
