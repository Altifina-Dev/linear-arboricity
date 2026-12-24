import LinearArboricity.WaitingSeatProject

/-! Second transfer and prescribed pairings on the expanded graph. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Free.Slots

variable {V W I : Type*} [Fintype W] [Fintype V] [Fintype I] {G H M : SimpleGraph V}
    {L : SimpleGraph W} {s : Sym2 W → Bool} {T : Finset W} {X : Finset V}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {φ : Sym2 W → Sym2 V}
    {μ : I → V → ℝ} {R : I → ℝ}

structure Transferred (G H M : SimpleGraph V) (X : Finset V) (S : Finset (Sym2 V))
    (μ : I → V → ℝ) (R : I → ℝ) (d : ℕ) (B : Finset ↥S) : Prop where
  receiver : Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B)
  fresh : Disjoint X (blocked M B)
  loss : ∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/log d^3 * R j
  degree : ∀ v, (moved B).degree v ≤ 1
  neighbors : ∀ v, degIn G (blocked M B) v ≤ 4
  ball : ∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4
  survives : Transfer.Eligible G (remain M B) (Sequence.survives S (blocked M B)) d

lemma numerical (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K) :
    let m := d^(r0*12)
    2*blockSize d 500 ≤ m ∧ 2*m+1 ≤ d^K ∧ (m:ℝ) = Transfer.scale d ^ 12 := by
  let m := d^(r0*12)
  have ht := hd.cover.degree
  have hp : 0 < d := by omega
  have hm : 0 < m := pow_pos hp _
  refine ⟨?_,?_,?_⟩
  · have hh := blockSize_degree hd (by decide : 500 ≤ 1000)
    refine le_trans ?_ (Nat.pow_le_pow_right hp (by decide : 2 ≤ r0*12))
    rw [sq]
    exact Nat.mul_le_mul (by omega) hh
  · refine le_trans ?_ (Nat.pow_le_pow_right hp (show r0*12+1 ≤ K by omega))
    rw [pow_succ d (r0*12)]
    change 2*m+1 ≤ m*d
    have := Nat.mul_le_mul_left m ht
    omega
  · rw [Transfer.scale,← pow_mul]
    exact Nat.cast_pow _ _

theorem second (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (W' : Free.Slots L s) (hdeg : ∀ v, L.degree v ≤ 4)
    (hg : Girth L (blockSize d 1000)) (hr : Sparse L T (blockSize d 500))
    (hi : Set.InjOn φ L.edgeSet) (hw : Windows L (eligible L φ S) (blockSize d 500) 10) :
    ∃ B y, Transferred G H M X S μ R d B ∧ (∀ v ∈ T, y v = false) ∧
      Clear (after L φ B) ((W'.restrict (after_le L φ B)).rule le_rfl) y
        (blockSize d 500) (d^(r0*12)) ∧
      ∀ Q : Sequence (after L φ B), Q.len = d^(r0*12) →
        ¬ Q.passage ((W'.restrict (after_le L φ B)).rule le_rfl) y := by
  have hl := (length_estimates hd (by decide : 1 ≤ 500)).2.2
  obtain ⟨hs,hm,hm'⟩ := numerical hd hk
  have ht : (log d)^3 ≤ (blockSize d 500:ℝ) := (Nat.le_ceil _).trans
    ((trace_length hd).trans (blockSize_low hd (by decide)))
  have hb := Free.passage_budget hd (by omega) hm ht
  have hg' : Girth L (16*blockSize d 500) := by
    have hh := blockSize_gap hd (by decide : 500 < 1000)
    exact fun v q hq => lt_of_le_of_lt (by omega) (hg v q hq)
  obtain ⟨y,hy,hc⟩ := W'.pair_retained hg' (by omega) hdeg hr hb
  have hh (P : Sequence L) (hp : P.len = d^(r0*12)) (hx : P.passage (W'.rule le_rfl) y) :
      Transfer.scale d ^ 12 / 20 ≤ (eligibleEnds (eligible L φ S) P).card :=
    hw.enough (by omega) hs hm' _ hp (hc.open_ends hx (by omega) hp.le)
  have htest := project (projectMap S hi)
    (trail_tests (K := K) hm'.le (by omega) hh)
  obtain ⟨B,hb,hb',hs',hbreak,hh',hv,hball⟩ := Free.break_many hd hrec he htest hμ
  exact ⟨B,y,⟨hb,hb',hs',hh',hv,hball,Free.remaining he hb⟩,hy,
    open_after hc (after_le L φ B) (projected_removal hi B hbreak)⟩

end LinearArboricity.Terminal.Project
