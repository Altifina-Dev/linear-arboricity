import LinearArboricity.FullPrimeSeats

/-! Rounding a constant fraction at both copies, with a distinguished
bin of critical positions at each of them. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w z : Dir V}

variable {F : SimpleGraph V} {C : V → Finset V}

lemma portion (ho : DirectedSet F.edgeFinset o) (hq : Seats σ S w F.edgeFinset o k)
    (C : V → Finset V) {α : ℝ} (ha : 0 ≤ α ∧ α ≤ 1) :
    ∃ b z, Evenly σ S w α z ∧
      (∀ x i, Balance.Fair (category F.edgeFinset ∅ o (flagAt C) x i true)
        (fun _ => α) b) ∧
      ∀ j, piece F b j ≤ F ∧ DirectedSet (piece F b j).edgeFinset o ∧
        ∀ n : ℕ, (n : ℝ) = share α j * k →
          Seats σ (Balance.piece S z j) w (piece F b j).edgeFinset o n := by
  obtain ⟨b,z,_,hz,hf,hc⟩ := Sockets.split σ S w F.edgeFinset (code ∅ o (flagAt C))
    Prod.fst (f := fun _ => α) (fun _ _ => ha) ha
  refine ⟨b,z,hz,?_,fun j => ?_⟩
  · intro x i
    have hh := hf i (x,some true)
    have h := code_other (c := flagAt C) (o := o) (i := i) (x := x) (p := true)
      (T := F.edgeFinset) (E := ∅) (M := ∅) (by simp)
    rw [sdiff_empty] at h
    rwa [← h]
  · have hs : piece F b j ≤ F := by
      intro x y he
      have hh : s(x,y) ∈ (piece F b j).edgeFinset := mem_edgeFinset.mpr he
      rw [piece_set] at hh
      exact mem_edgeFinset.mp (mem_filter.mp hh).1
    refine ⟨hs,ho.sub (fun _ he => mem_edgeFinset.mpr
      (edgeSet_mono hs (mem_edgeFinset.mp he))),fun n hn x i => ?_⟩
    rw [piece_set,occupied,Balance.piece_fiber,atRow_piece]
    apply hc i x j n
    change Balance.target (occupied F.edgeFinset o x i) (fun _ => α) j +
      share α j * (atRow σ S w x i).card ≤ (n:ℝ)
    rw [Balance.target_const (α := α) (fun _ _ => rfl),← mul_add,← Nat.cast_add,hn]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq x i)) (Balance.share_pos ha j)

structure Bins (σ : Spec V) (S : Bag V) (w : Dir V)
    (F : SimpleGraph V) (C : V → Finset V) (o : V → V → Bool) (k n : ℕ) : Prop where
  graph : Binned F C o k n
  quota : Seats σ S w F.edgeFinset o k
  site : ∀ x i, (atRow σ S w x i).card ≤ n
  cls : ∀ c i, (atCol σ S w c i).card ≤ n

lemma Bins.beginning (ho : DirectedSet F.edgeFinset o) (hq : Seats σ S w F.edgeFinset o k)
    (hs : Small σ S n) (h : ∀ x, (C x).card ≤ n) : Bins σ S w F C o k n :=
  ⟨Binned.beginning ho hq.quota h,hq,
    fun x _ => (card_le_card (filter_subset _ _)).trans (Nat.cast_le.mp (hs.site x)),
    fun c _ => (card_le_card (filter_subset _ _)).trans (Nat.cast_le.mp (hs.cls c))⟩

lemma Bins.endpoints (h : Bins σ S w F C o k 1) : Small σ S 2 := by
  constructor
  · intro x
    have he : (row σ S x).card ≤ 2 := by
      rw [← Balance.piece_count (row σ S x) w]
      exact Nat.add_le_add (h.site x false) (h.site x true)
    exact_mod_cast he
  · intro c
    have he : (col σ S c).card ≤ 2 := by
      rw [← Balance.piece_count (col σ S c) w]
      exact Nat.add_le_add (h.cls c false) (h.cls c true)
    exact_mod_cast he

omit [Fintype V] in
lemma halve_bound {E : Bag V} (h : Balance.Fair E (fun _ => 1/2) z)
    (he : E.card ≤ 2*n) (j : Bool) : (Balance.piece E z j).card ≤ n := by
  apply h.capacity
  rw [Balance.target_const (α := 1/2) (fun _ _ => rfl),halves]
  have hh : (E.card : ℝ) ≤ 2*n := by exact_mod_cast he
  linarith

lemma Bins.split (h : Bins σ S w F C o (2*k) (2*n)) :
    ∃ (B : Bool → SimpleGraph V) (z : Dir V),
      (∀ e, Payment.count F e = Payment.count (B false) e + Payment.count (B true) e) ∧
      ∀ j, B j ≤ F ∧ Bins σ (Balance.piece S z j) w (B j) C o k n := by
  obtain ⟨b,z,hz,hf,hc⟩ := portion h.graph.directed h.quota C (α := 1/2) (by norm_num)
  refine ⟨piece F b,z,piece_count F b,fun j => ?_⟩
  obtain ⟨hs,ho,hq⟩ := hc j
  have ha := hq k (by rw [halves]; push_cast; ring)
  refine ⟨hs,⟨⟨ho,ha.quota,?_⟩,ha,?_,?_⟩⟩
  · intro x i
    rw [piece_set]
    have hh := piece_other (c := flagAt C) (o := o) (i := i) (x := x) (p := true)
      (T := F.edgeFinset) (E := ∅) (M := ∅) (b := b) (j := j) (by simp)
    rw [sdiff_empty] at hh
    rw [hh]
    exact halve_bound (hf x i) (h.graph.bound x i) j
  · intro x i
    rw [atRow_piece]
    exact halve_bound (hz.site x i) (h.site x i) j
  · intro c i
    rw [atCol_piece]
    exact halve_bound (hz.cls c i) (h.cls c i) j

end LinearArboricity.Payment.Prime.Marked
