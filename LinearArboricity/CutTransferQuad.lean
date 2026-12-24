import LinearArboricity.CutTransferTheta

/-! A short cycle of length divisible by four in a dense bipartite graph. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

theorem layer_circuit {P : List U} (hs : ∀ x y, R x y → R y x)
    (hc : ∀ x y, R x y → c x ≠ c y) (hw : Wave R c S A H d) (hdr : d < r)
    (h : Circuit R (A ∪ ahead R S A H) x P)
    (hl : 3 ≤ P.length) (hu : P.length ≤ 2*r) (ho : P.length % 2 = 1) :
    Found R S r := by
  let D := ahead R S A H
  have hw' := hw.advance hs hc
  have other {a b} (ha : a ∈ D) (hb : b ∈ A ∪ D) (hr : R a b) : b ∈ A :=
    (mem_union.mp hb).resolve_right fun h ↦ hc a b hr (hw'.pure a ha b h)
  have pick {x P} (h : Circuit R (A ∪ D) x P) (hx : x ∈ A)
      (hl : 3 ≤ P.length) (hu : P.length ≤ 2*r) (ho : P.length % 2 = 1) : Found R S r := by
    obtain _ | ⟨u, _ | ⟨y, P⟩⟩ := P
    · simp at hl
    · simp at hl
    have hu' : u ∈ D := (mem_union.mp (h.inside u (by simp))).resolve_left fun h' ↦
      hc x u (List.isChain_cons_cons.mp h.chain).1 (hw.pure x hx u h')
    have hy := other hu' (h.inside y (by simp))
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h.chain).2).1
    have hyx : y ≠ x := fun he ↦ (List.nodup_cons.mp h.distinct).1 (by simp [he])
    obtain ⟨Q,hQ,hH,hL,hO,hC⟩ := hw.joined y hy x hx hyx
    have hd : Disjoint (A ∪ D) H :=
      disjoint_union_left.mpr ⟨hw.disjoint, hw'.disjoint.mono_right subset_union_right⟩
    simp only [List.length_cons] at hu ho
    exact theta hs (union_subset hw.current hw'.current) hw.earlier hd h
      ⟨Q,hQ,hH,by omega,hO,hC⟩ (by omega) (by omega)
  rcases mem_union.mp (h.inside x (by simp)) with hx | hx
  · exact pick h hx hl hu ho
  · cases P with
    | nil => simp at hl
    | cons y P =>
      have hy := other hx (h.inside y (by simp)) (List.isChain_cons_cons.mp h.chain).1
      exact pick h.rotate hy (by simpa using hl) (by simpa using hu) (by simpa using ho)

theorem find_quad (hs : ∀ x y, R x y → R y x) (hc : ∀ x y, R x y → c x ≠ c y)
    (hn : S.card < 2^r) (he : 144*S.card < edges R S S) : Found R S r := by
  obtain ⟨T,ht,hp,hd⟩ := prune (k := 72) hs he
  obtain ⟨d,hdr,A,H,hw,ha⟩ := dense_layers hs hc ((card_le_card ht).trans_lt hn) hp
    (by decide : 0 < 12) hd
  let D := ahead R T A H
  have hh : 2*6*(A ∪ D).card < edges R (A ∪ D) (A ∪ D) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_union_le _ _)) (lt_of_lt_of_le ha ?_)
    exact edges_mono (fun _ _ _ _ h ↦ h) subset_union_left subset_union_right
  obtain ⟨B,hB,hb,hb'⟩ := prune hs hh
  have ht' := union_subset hw.current (hw.advance hs hc).current
  obtain ⟨x,P,h,hl,hu,ho⟩ := short hs hc
    ((card_le_card ((hB.trans ht').trans ht)).trans_lt hn) hb hb'
  obtain ⟨y,Q,hq,hl',hr⟩ := layer_circuit hs hc hw hdr
    (x := x) (P := P) ⟨h.distinct, fun a ha ↦ hB (h.inside a ha), h.chain⟩ hl hu ho
  exact ⟨y, Q, ⟨hq.distinct, fun a ha ↦ ht (hq.inside a ha), hq.chain⟩, hl', hr⟩

end LinearArboricity.Cut.Quad
