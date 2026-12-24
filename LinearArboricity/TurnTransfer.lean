import LinearArboricity.TurnRoute

/-! Hit every component with many clean candidates. The same
transfer also protects the tag and stage measures. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {S : Finset (Dart I V U J k)} {i : I} {x y : V} {j : J}
    {X : Finset V} {e : Sym2 V}

open Transfer Protect

variable {d K : ℕ} {w : J → ℝ} {M : Finset (Sym2 V)}
    {G L N : SimpleGraph V} {A : Type*} [Fintype A] {μ : A → V → ℝ} {ν : A → ℝ}

def Choice (l : Labels U J I V) (H : I → SimpleGraph V) (R : I → V → Finset V)
    (k d : ℕ) (X : Finset V) (w : J → ℝ) :=
  ∀ z : Cell l H R k, (d^r0)^12 ≤ (targets X z).card ∨ (d:ℝ)/100 ≤ ∑ j ∈ ports z, w j

set_option maxHeartbeats 800000 in
theorem transfer (s : Suitable l H R o k) (h : Choice l H R k d X w)
    (hd : Large K d) (hw : ∀ j, 0 ≤ w j)
    (hg : ∀ v, G.degree v ≤ d) (hs : ∀ i, H i ≤ G)
    (hu : ∀ i j e, e ∈ (H i).edgeSet → e ∈ (H j).edgeSet → i = j)
    (ht : ∀ i, ∀ e ∈ (H i).edgeSet, e ∉ (L ⊔ N).edgeSet)
    (hr : Transfer.Receiver G L N X) (hm : Measures μ ν K d) :
    ∃ (E : Finset (Sym2 V)) (B : Finset ↥E) (P : Point I V J → Prop),
      Eligible G N E d ∧ (∀ e ∈ E, ∃ i, e ∈ (H i).edgeSet) ∧
      Transfer.Receiver G (enlarge L N B) (remain N B) (X ∪ Transfer.blocked N B) ∧
      Disjoint X (Transfer.blocked N B) ∧
      (∀ a, ∑ v ∈ Transfer.blocked N B, μ a v ≤ 2/Real.log d ^ 3 * ν a) ∧
      (∀ v, degIn G (Transfer.blocked N B) v ≤ 4) ∧
      Recent G (Transfer.blocked N B) 1 ∧ Route l H R k (B.image Subtype.val) d w P := by
  let Z := {z : Cell l H R k // (d^r0)^12 ≤ (targets X z).card}
  let T (z : Z) := targets X z.val
  let E := univ.biUnion T
  have ha (e) (he : e ∈ E) : (∃ i, e ∈ (H i).edgeSet) ∧ ∀ x ∈ e, x ∉ X := by
    obtain ⟨z,_,he⟩ := mem_biUnion.mp he
    have hh := hits z.val (X := X) he
    exact ⟨⟨_,hh.1⟩,hh.2.1⟩
  have hel : Eligible G N E d := by
    refine ⟨hg,hr.matching,?_,?_,?_⟩
    · intro e he
      obtain ⟨i,hi⟩ := (ha e he).1
      exact edgeSet_mono (hs i) hi
    · exact fun e he x hx => (hr.clear x).mpr ((ha e he).2 x hx)
    · intro e he hn
      obtain ⟨i,hi⟩ := (ha e he).1
      exact ht i e hi (edgeSet_mono (show N ≤ L ⊔ N from le_sup_right) hn)
  obtain ⟨B,hx,hb,hμ,hz,_,hn,hg'⟩ := hit_components (A := T) hd hr hel hm
    (fun z e he => mem_biUnion.mpr ⟨z,mem_univ _,he⟩) (fun z => z.property)
    (fun z t _ he hf => Subtype.ext (shared_target (z := z.val) (w := t.val)
      (X := X) hu he hf))
  have hs' (z : Cell l H R k) :
      (∃ e ∈ B.image Subtype.val, Incident (ends l R k) z.val.2 (center z.val.1 e)) ∨
      (d:ℝ)/100 ≤ ∑ j ∈ ports z, w j := by
    rcases h z with hh|hh
    · obtain ⟨e,he,hf⟩ := hz ⟨z,hh⟩
      exact Or.inl ⟨_,mem_image_of_mem _ he,(hits z (X := X) hf).2.2⟩
    exact Or.inr hh
  obtain ⟨P,hP⟩ := routes s hd.cover.pos hw hs'
  exact ⟨E,B,P,hel,fun e he => (ha e he).1,hx,hb,hμ,hn,hg',hP⟩

end LinearArboricity.Channel.Turn
