import LinearArboricity.WaitingTraceFixed

/-! Sum over the polynomially many codes for a given initial fragment. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling Sequence Directions Board

variable {V F I : Type*} [Fintype F] {G : SimpleGraph V} {P : I → Sequence G}
    {B : Board G F} {D l t N : ℕ} {f : F}
    {E : I → (F → Bool) → Prop} {S : Finset I} {c : I → Bool}

theorem first_edge (C : Serial B D) (hg : Girth G (4*l)) (hl : 0 < l) (ht : 0 < t)
    (hlen : ∀ i ∈ S, 2*l ≤ (P i).len ∧ 2 < (P i).len ∧ (P i).len ≤ N)
    (hf : ∀ i ∈ S, B.label (P i) 0 = f)
    (hc : ∀ i ∈ S, (P i).atV (P i).len = (P i).atV 0)
    (hm : ∀ i ∈ S, ∀ j, j+l ≤ (P i).len →
      3*t < (chunk (B.label (P i)) j l).card)
    (hr : ∀ i ∈ S, ∀ x, E i x → B.runs x (c i) (P i) (P i).len)
    (hi : ∀ i ∈ S, ∀ j ∈ S, c i = c j → (P i).len = (P j).len →
      (∀ k, k ≤ (P i).len → (P i).atV k = (P j).atV k) → i = j) :
    ∑ i ∈ S, mean (weight fair) (event (E i)) ≤
      2*((N : ℝ)+1)^4*((D : ℝ)+1)^2 * (1/2)^t := by
  let T := range (N+1) ×ˢ range (N+1) ×ˢ range (N+1) ×ˢ range (N+1) ×ˢ
    range (D+1) ×ˢ range (D+1) ×ˢ (univ : Finset Bool)
  let U : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool → I → Prop :=
    fun ⟨n,a,b,r,u,v,d⟩ i => matchCode B C (P i) (c i) f l t n a b r u v d
  refine le_trans (slice (S := S) (E := E) T U (w := (1/2)^t) ?_ ?_) ?_
  · intro i h
    obtain ⟨hn,hn',hn''⟩ := hlen i h
    obtain ⟨a,b,r,hp⟩ := plan hl ht hn hn' (hc i h) (hm i h)
    refine ⟨((P i).len,a,b,r,C.read (P i) 0,C.target (P i) b,c i),
      ?_,hp,rfl,hf i h,rfl,rfl,rfl⟩
    have hu := C.small (P := P i) (i := 0) (by omega)
    have hv : C.target (P i) b ≤ D := by
      unfold Serial.target
      split
      · exact C.small (by assumption)
      · exact Nat.zero_le _
    have ha := hp.win.order
    have hb := hp.win.last
    have hr := hp.early
    simp only [T,mem_product,mem_range,mem_univ]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
  · rintro ⟨n,a,b,r,u,v,d⟩ _
    refine fixed_sum (P := P) (C := C) (c := c) (f := f) (t := t) (n := n)
      (a := a) (b := b) (r := r) (u := u) (v := v) (d := d) hg ?_ ?_ ?_
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun i h => hr i (mem_filter.mp h).1
    · exact fun i h j h' => hi i (mem_filter.mp h).1 j (mem_filter.mp h').1
  · simp only [T,card_product,card_range,card_univ,Fintype.card_bool]
    push_cast
    exact le_of_eq (by ring)

end LinearArboricity.Terminal.Trace
