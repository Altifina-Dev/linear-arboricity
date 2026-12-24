import LinearArboricity.FullLineRoom
import LinearArboricity.FullLineBins

/-! Child capacities with prescribed vacancies. The old arc name
carries weight one half at every socket. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Potential

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable {l : Labels U J I V}
    {T E S : I → Bag V} {M : Bag V} {σ : Spec V} {u₀ : Dir V}
    {o : I → V → V → Bool} {c : I → V → V → C}
    {k : ℕ} {f : I → Sym2 V → ℝ} {z : Arc V I U → ℤ}
    {D : Node (V ⊕ Sym2 V) J I (Option (Option C)) → ℤ}

def RoomFor (σ : Spec V) (w : Dir V) (S : I → Bag V)
    (l : Labels U J I V) (T : I → Bag V) (o : I → V → V → Bool) (k : ℕ) :=
  ∀ i v b, (occupied (T i) (o i) v b).card + (atRow σ (S i) w v b).card +
    (stripe l i v b).card ≤ k

omit [Fintype C] [Fintype J] [Fintype I] [Fintype V] in
theorem RoomFor.fits (h : RoomFor σ u₀ S l T o k) : Fits l T o k := by
  intro i v b
  have := h i v b
  omega

omit [Fintype I] [Fintype V] in
theorem half {i : I} (hd : ∀ i, Disjoint (T i) (S i))
    (hs : ∀ i, E i ⊆ T i) (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i))
    (e : Sym2 V) (he : e ∈ S i) :
    f i e = 1/2 :=
  (hf i).other _ (fun h => disjoint_right.mp (hd i) he (hs i h))

omit [Fintype V] in
theorem fair_const {A : Bag V} {g : Sym2 V → ℝ} {w : Dir V}
    (h : Fair A g w) (hc : ∀ e ∈ A, g e = 1/2) :
    Fair A (fun _ => 1/2) w := by
  intro i
  have hh := h i
  rw [target_const hc] at hh
  rwa [target_const (α := 1/2) (fun _ _ => rfl)]

omit [Fintype C] [Fintype J] in
theorem Plan.evenly (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i)) (hs : ∀ i, E i ⊆ T i)
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i)) (i : I) :
    Evenly σ (S i) u₀ (1/2) (pick z i) := by
  constructor
  · intro v b
    have hh := h.fair i (.inl v) b none
    rw [socket_at] at hh
    exact fair_const hh fun e he =>
      half hd hs hf e (mem_filter.mp (mem_filter.mp he).1).1
  · intro x b
    have hh := h.fair i (.inr x) (!b) none
    rw [socket_cls] at hh
    exact fair_const hh fun e he =>
      half hd hs hf e (mem_filter.mp (mem_filter.mp he).1).1

omit [Fintype C] [Fintype J] in
theorem Plan.bound (h : Plan l (site σ u₀ S E o c) (active S T M) f z D)
    (hd : ∀ i, Disjoint (T i) (S i)) (hs : ∀ i, E i ⊆ T i)
    (hq : RoomFor σ u₀ S l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i)) (i : I) (v : V) (b d : Bool) :
    (occupied (piece (T i \ M) (pick z i) d) (o i) v b).card +
      (piece (atRow σ (S i) u₀ v b) (pick z i) d).card +
      (piece (stripe l i v b) (Channel.mark z) d).card ≤ k := by
  have hw := h.capacity i v b d (k := k)
  rw [piece_fiber,union_at E M σ u₀ o c hd] at hw
  have ha := apart M σ u₀ o hd i b v
  have he (A B : Bag V) (hab : Disjoint A B) :
      (piece (A ∪ B) (pick z i) d).card =
      (piece A (pick z i) d).card + (piece B (pick z i) d).card := by
    rw [piece,filter_union,card_union_of_disjoint
      (hab.mono (filter_subset _ _) (filter_subset _ _))]
    rfl
  rw [he _ _ ha,target_union ha] at hw
  have hh : occupied (piece (T i \ M) (pick z i) d) (o i) v b =
      piece (occupied (T i) (o i) v b \ M) (pick z i) d :=
    (piece_fiber _ _ _ _ _).trans (congrArg (fun Z => piece Z (pick z i) d)
      (occupied_sdiff (T i) M (o i) v b))
  rw [hh]
  apply hw
  rw [target_const (X := atRow σ (S i) u₀ v b) (α := 1/2)
    (fun e he => half hd hs hf e (mem_filter.mp (mem_filter.mp he).1).1)]
  obtain ⟨t,ht,ht'⟩ := (hf i).totals v b
  have hc : ∀ e ∈ occupied (T i) (o i) v b, e ∉ occupied (E i) (o i) v b → f i e = 1/2 :=
    fun e he hm => (hf i).other _ (fun hE =>
      hm (mem_occupied.mpr ⟨hE,(mem_occupied.mp he).2⟩))
  have hg := target_capacity (occupied_sub (hs i)) ht (by norm_num) hc ht' d
  rw [show share (1/2) d = 1/2 by cases d <;> norm_num [share,Sampling.coin]] at hg
  have hh : ((occupied (T i) (o i) v b).card : ℝ) + (atRow σ (S i) u₀ v b).card + (stripe l i v b).card ≤ 2*k := by
    exact_mod_cast hq i v b
  rw [show share (1/2) d = 1/2 by cases d <;> norm_num [share,Sampling.coin]]
  linarith only [hg,hh]


end LinearArboricity.Sockets.Line
