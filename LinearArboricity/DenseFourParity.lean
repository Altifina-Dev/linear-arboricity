import LinearArboricity.DenseFourAct

/-! A color has exactly two odd vertices, the two prescribed ends.
They stay together in any component. In the proof of the three-strand
join this replaces closing the path with a formal edge. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {W P : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C : Allocation q n} {μ δ : ℝ} {p : Fin q → V → V} {x y : V}

structure Thin (G : SimpleGraph V) (E : Finset V) : Prop where
  two : E.card = 2
  degree : ∀ x, G.degree x ≤ 2
  odd : ∀ x, G.degree x % 2 = if x ∈ E then 1 else 0

lemma FixedDegrees.thin (h : FixedDegrees H f T I F ω g C)
    (hp : Prepared H U T I p m n μ f F) (hr : Rerouted H f T I F ω m μ δ P g)
    (i : Fin q) : Thin (joined H f T I F ω g C i) (T i) := by
  refine ⟨hp.one i, ?_, ?_⟩
  · intro x
    have hh := h.balance hp hr i x
    split at hh <;> omega
  · intro x
    have hh := h.balance hp hr i x
    unfold weight at hh
    by_cases hx : x ∈ U <;> by_cases ht : x ∈ T i <;> by_cases hi : x ∈ I i <;>
      simp [hx, ht, hi] at hh ⊢ <;> omega

variable {E S : Finset V} {G K : SimpleGraph V}

lemma cut_zero (h : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) : cutSize G S = 0 := by
  unfold cutSize
  refine sum_eq_zero fun x hx => card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr ?_)
  exact fun y hy => h x hx y ((G.mem_neighborFinset x y).mp hy)

lemma cut_single (h : G.Adj x y) (hx : x ∈ S) (hy : y ∉ S)
    (he : ∀ a ∈ S, ∀ b, G.Adj a b → b ∉ S → a = x ∧ b = y) : cutSize G S = 1 := by
  have hh : G.neighborFinset x \ S = {y} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hy⟩, ?_⟩
    intro b hb
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
    exact (he _ hx b ((G.mem_neighborFinset _ _).mp hb) hn).2
  unfold cutSize
  rw [sum_eq_single_of_mem x hx, hh, card_singleton]
  intro a ha hn
  refine card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr ?_)
  intro b hb
  exact of_not_not fun h' => hn (he _ ha _ ((G.mem_neighborFinset _ _).mp hb) h').1

namespace Thin

variable (h : Thin G E)
include h

lemma cut (S : Finset V) : cutSize G S % 2 = (S ∩ E).card % 2 := by
  have hs : 2 * (G.induce (S : Set V)).edgeFinset.card + cutSize G S = ∑ x ∈ S, G.degree x := by
    rw [← sum_degIn_eq_twice_edges, cutSize, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => degIn_add_out _ _ _
  have hh := parity_sum S (a := fun x => G.degree x) (b := fun x => if x ∈ E then 1 else 0)
    (by intro x _; dsimp only; rw [h.odd]; split <;> decide)
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one] at hh
  change (∑ x ∈ S, G.degree x) % 2 = _ at hh
  omega

lemma uniform (hs : cutSize G S = 0) (hx : x ∈ E) (hy : y ∈ E) (ha : x ∈ S) : y ∈ S := by
  have hh := h.cut S
  have he : (S ∩ E).card ≤ 2 := (card_le_card inter_subset_right).trans h.two.le
  have hn : 0 < (S ∩ E).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨ha, hx⟩⟩
  have hu : E = S ∩ E := (eq_of_subset_of_card_le inter_subset_right
    (show E.card ≤ (S ∩ E).card by rw [h.two]; omega)).symm
  exact (mem_inter.mp (hu ▸ hy : y ∈ S ∩ E)).1

lemma ends (hx : x ∈ E) (hy : y ∈ E) : G.Reachable x y := by
  let S := univ.filter (G.Reachable x)
  have hc : cutSize G S = 0 := cut_zero fun a ha b hb =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans hb.reachable⟩
  exact (mem_filter.mp (h.uniform hc hx hy (mem_filter.mpr ⟨mem_univ _, .rfl⟩))).2

lemma not_single (hu : ∀ x ∈ E, ∀ y ∈ E, x ∈ S → y ∈ S) : cutSize G S ≠ 1 := by
  intro hc
  have hh := h.cut S
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (S ∩ E).card by omega)
  obtain ⟨hx, hx'⟩ := mem_inter.mp hx
  have hs : E ⊆ S := fun y hy => hu _ hx' _ hy hx
  rw [inter_eq_right.mpr hs, h.two] at hh
  omega

lemma two_neighbors (hx : G.Adj x y) {z : V} (hz : G.Adj x z) (hne : y ≠ z) :
    x ∉ E ∧ ∀ v, G.Adj x v → v = y ∨ v = z := by
  have hm : ({y,z} : Finset V) ⊆ G.neighborFinset x := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_insert.mp hv with rfl | hv
    · exact hx
    · rwa [mem_singleton.mp hv]
  have hc : ({y,z} : Finset V).card = 2 := by simp [hne]
  have he : ({y,z} : Finset V) = G.neighborFinset x :=
    eq_of_subset_of_card_le hm ((h.degree x).trans hc.ge)
  have hd : G.degree x = 2 := (congrArg card he.symm).trans hc
  refine ⟨fun hh => ?_, fun v hv => ?_⟩
  · have := h.odd x
    rw [hd, if_pos hh] at this
    contradiction
  · have hh := (G.mem_neighborFinset _ _).mpr hv
    rwa [← he, mem_insert, mem_singleton] at hh

end Thin

end LinearArboricity.Dense.Template

/-! Disjoint four-edge segments in a graph of maximum degree two.
Internal vertices cannot have any neighbors off their segment. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {α : Type*} {G K : SimpleGraph V}
    {E : Finset V} {R : Finset α} {v : α → Fin 5 → V}
    {x y : V} {a b : α} {i j : Fin 5}

def Mid (v : α → Fin 5 → V) (a : α) (x : V) :=
  ∃ k, k ≠ 0 ∧ k ≠ 4 ∧ v a k = x

def Inner (R : Finset α) (v : α → Fin 5 → V) (x : V) :=
  ∃ a ∈ R, Mid v a x

structure Segments (G : SimpleGraph V) (E : Finset V) (R : Finset α)
    (v : α → Fin 5 → V) : Prop where
  thin : Thin G E
  separate : ∀ a b i j, v a i = v b j → a = b ∧ i = j
  paths : ∀ a ∈ R, ∀ k : Fin 4, G.Adj (v a k.castSucc) (v a k.succ)

def Stable (G K : SimpleGraph V) (R : Finset α) (v : α → Fin 5 → V) :=
  ∀ x y, ¬Inner R v x → ¬Inner R v y → G.Adj x y → K.Adj x y

namespace Segments

variable (h : Segments G E R v)
include h

lemma reach (ha : a ∈ R) (i j : Fin 5) : G.Reachable (v a i) (v a j) := by
  have hh (k : Fin 5) : G.Reachable (v a 0) (v a k) := by
    induction k using Fin.induction with
    | zero => exact .rfl
    | succ k ih => exact ih.trans (h.paths a ha k).reachable
  exact (hh i).symm.trans (hh j)

lemma ends (a : α) : ¬Inner R v (v a 0) ∧ ¬Inner R v (v a 4) := by
  constructor
  · rintro ⟨b, _, k, hk, _, he⟩
    exact hk (h.separate _ _ _ _ he).2
  · rintro ⟨b, _, k, _, hk, he⟩
    exact hk (h.separate _ _ _ _ he).2

lemma neighbors (ha : a ∈ R) (hm : Mid v a x) : x ∉ E ∧
    ∀ y, G.Adj x y → Mid v a y ∨
      (y = v a 0 ∧ x = v a 1) ∨ (y = v a 4 ∧ x = v a 3) := by
  obtain ⟨k, hk, hk', rfl⟩ := hm
  let l : Fin 4 := ⟨k.val - 1, by omega⟩
  let r : Fin 4 := ⟨k.val, by omega⟩
  have hl : G.Adj (v a k) (v a l.castSucc) := by
    have hh := (h.paths a ha l).symm
    rwa [show l.succ = k from Fin.ext (by change k.val - 1 + 1 = k.val; omega)] at hh
  have hr : G.Adj (v a k) (v a r.succ) := h.paths a ha r
  have hn : v a l.castSucc ≠ v a r.succ := by
    intro he
    have hh : k.val - 1 = k.val + 1 := congrArg Fin.val (h.separate _ _ _ _ he).2
    omega
  obtain ⟨ht, hh⟩ := h.thin.two_neighbors hl hr hn
  refine ⟨ht, ?_⟩
  intro y hy
  rcases hh y hy with rfl | rfl
  · by_cases he : k = 1
    · subst k
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl ⟨l.castSucc, ne_of_apply_ne Fin.val
      (show k.val - 1 ≠ 0 by omega), ne_of_apply_ne Fin.val (show k.val - 1 ≠ 4 by omega), rfl⟩
  · by_cases he : k = 3
    · subst k
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    exact Or.inl ⟨r.succ, ne_of_apply_ne Fin.val
      (show k.val + 1 ≠ 0 by omega), ne_of_apply_ne Fin.val (show k.val + 1 ≠ 4 by omega), rfl⟩

lemma ordinary (hx : x ∈ E) : ¬Inner R v x := by
  rintro ⟨a, ha, hm⟩
  exact (h.neighbors ha hm).1 hx

/-- If only one segment lies in this old component, its ends
remain connected. Otherwise the intersection of two components,
with all segment interiors removed, would have a one-edge cut. -/
lemma around (hk : Thin K E) (ho : Stable G K R v)
    (ha : a ∈ R) (hout : ∀ b ∈ R, G.Reachable (v a 0) (v b 0) → b = a) :
    K.Reachable (v a 0) (v a 4) := by
  by_contra hn
  let S := univ.filter (fun x => G.Reachable (v a 0) x ∧ K.Reachable (v a 0) x ∧ ¬Inner R v x)
  have he (x) : x ∈ S ↔ G.Reachable (v a 0) x ∧ K.Reachable (v a 0) x ∧ ¬Inner R v x := by
    simp [S]
  have hu : ∀ x ∈ E, ∀ y ∈ E, x ∈ S → y ∈ S := by
    intro x hx y hy hs
    obtain ⟨hg, hq, _⟩ := (he x).mp hs
    exact (he y).mpr ⟨hg.trans (h.thin.ends hx hy), hq.trans (hk.ends hx hy), h.ordinary hy⟩
  have hx : v a 0 ∈ S := (he _).mpr ⟨.rfl, .rfl, (h.ends a).1⟩
  have hy : v a 1 ∉ S := fun hs =>
    ((he _).mp hs).2.2 ⟨a, ha, 1, by decide, by decide, rfl⟩
  apply h.thin.not_single hu
  refine cut_single (h.paths a ha 0) hx hy ?_
  intro x hs y had hns
  obtain ⟨hg, hq, hnx⟩ := (he x).mp hs
  have hm : Inner R v y := by
    by_contra hm
    exact hns ((he _).mpr ⟨hg.trans had.reachable, hq.trans (ho _ _ hnx hm had).reachable, hm⟩)
  obtain ⟨b, hb, hm⟩ := hm
  have ⟨k, _, _, hky⟩ := hm
  have hba := hout b hb ((hg.trans had.reachable).trans (hky ▸ h.reach hb k 0))
  subst b
  rcases (h.neighbors hb hm).2 x had.symm with h' | h' | ⟨rfl, _⟩
  · exact (hnx ⟨a, ha, h'⟩).elim
  · exact h'
  · exact (hn hq).elim

/-- Contract the interior of each old segment to its left endpoint
and replace its last edge by a walk joining both endpoints. -/
lemma forward (ho : Stable G K R v)
    (hr : ∀ a ∈ R, K.Reachable (v a 0) (v a 4))
    (hxy : G.Reachable x y) (hx : ¬Inner R v x) (hy : ¬Inner R v y) : K.Reachable x y := by
  let φ : V → V := fun x => if hm : Inner R v x then v hm.choose 0 else x
  have out (x) (hx : ¬Inner R v x) : φ x = x := dif_neg hx
  have mid (x a) (ha : a ∈ R) (hx : Mid v a x) : φ x = v a 0 := by
    have hm : Inner R v x := ⟨a, ha, hx⟩
    have ⟨i, _, _, hi⟩ := hm.choose_spec.2
    have ⟨j, _, _, hj⟩ := hx
    exact (dif_pos hm).trans (congrArg (fun r => v r 0) (h.separate _ _ i j (hi.trans hj.symm)).1)
  have inside (x y) (hx : Inner R v x) (he : G.Adj x y) : K.Reachable (φ x) (φ y) := by
    obtain ⟨a, ha, hm⟩ := hx
    rw [mid x a ha hm]
    rcases (h.neighbors ha hm).2 y he with h' | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [mid y a ha h']
    · rw [out _ (h.ends a).1]
    · rw [out _ (h.ends a).2]
      exact hr _ ha
  have edge (x y) (he : G.Adj x y) : K.Reachable (φ x) (φ y) := by
    by_cases hxi : Inner R v x
    · exact inside x y hxi he
    by_cases hyi : Inner R v y
    · exact (inside y x hyi he.symm).symm
    rw [out _ hxi, out _ hyi]
    exact (ho _ _ hxi hyi he).reachable
  rw [← out x hx, ← out y hy]
  clear hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => exact .rfl
  | @tail a b _ hab ih => exact ih.trans (edge a b hab)

/-- Each new interior vertex has access to a nonisolated stable
vertex, by always walking towards the left. -/
lemma back (hb : ∀ a ∈ R, ∀ k : Fin 4,
    ∃ b ∈ R, K.Adj (v a k.succ) (v b k.castSucc)) (hx : Inner R v x) :
    ∃ y, ¬Inner R v y ∧ 0 < G.degree y ∧ K.Reachable x y := by
  obtain ⟨a, ha, k, h₁, h₂, rfl⟩ := hx
  clear h₁ h₂
  induction k using Fin.induction generalizing a with
  | zero =>
    exact ⟨v a 0, (h.ends a).1, (G.degree_pos_iff_exists_adj _).mpr ⟨_, h.paths a ha 0⟩, .rfl⟩
  | succ k ih =>
    obtain ⟨b, hb', had⟩ := hb a ha k
    obtain ⟨y, hy, hp, hr⟩ := ih b hb'
    exact ⟨y, hy, hp, had.reachable.trans hr⟩

end Segments

end LinearArboricity.Dense.Template

/-! Coordinates of the four-step interval, the unaltered edges of each
color, and the old paths along the selected rows. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n m : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C D : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d e : Bool}
    {z z' a r c : Label n} {k : Fin 21} {j : Batch} {R : Finset (Label n)}
    {μ δ : ℝ} {p : Fin q → V → V}

def indexStep (d : Bool) (k : Fin 4) : Fin 21 :=
  ⟨(if d then 17 else 0) + k.val, by split <;> omega⟩

def position (d : Bool) (k : Fin 5) : Layer :=
  ⟨(if d then 17 else 0) + k.val, by split <;> omega⟩

lemma index_band (d : Bool) (k : Fin 4) : StrandID.band d (indexStep d k) := by
  cases d <;> simp [StrandID.band, indexStep]

lemma index_exists (hk : StrandID.band d k) : ∃ l, indexStep d l = k := by
  cases d
  · exact ⟨⟨k.val, hk⟩, Fin.ext (Nat.zero_add _)⟩
  · change 17 ≤ k.val at hk
    exact ⟨⟨k.val - 17, by omega⟩, Fin.ext (show 17 + (k.val - 17) = k.val by omega)⟩

lemma position_left (d : Bool) (k : Fin 4) :
    position d k.castSucc = (indexStep d k).castSucc := rfl

lemma position_right (d : Bool) (k : Fin 4) :
    position d k.succ = (indexStep d k).succ := rfl

lemma position_inj (d : Bool) : Function.Injective (position d) :=
  fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

noncomputable def window (f : Frame U q n) (ω : Placement n)
    (j : Batch) (c : Label n) (d : Bool) (r : Label n) (k : Fin 5) : V :=
  strand f ω j c r (position d k)

omit [Fintype V] [NeZero n] in
lemma strand_separate {k l : Layer} (h : strand f ω j c a k = strand f ω j c r l) :
    a = r ∧ k = l := by
  have hh : (k,a) = (l,r) := by
    rw [← placement_strand f ω j c a k, ← placement_strand f ω j c r l]
    exact congrArg (placement f ω j c) (Subtype.ext h)
  exact ⟨congrArg Prod.snd hh, congrArg Prod.fst hh⟩

omit [Fintype V] [NeZero n] in
lemma window_stop (d : Bool) (R : Finset (Label n)) (e : Bool) (a : Label n) :
    ¬Inner R (window f ω j c d) (strand f ω j c a (stop e)) := by
  rintro ⟨r, _, k, hk, hk', he⟩
  have hh : position d k = stop e := (strand_separate he).2
  have hv := congrArg Fin.val hh
  cases d <;> cases e <;> norm_num [position, stop] at hv <;> omega

omit [Fintype V] [NeZero n] in
lemma window_inner (ha : a ∈ R) (hk : StrandID.band d k) :
    Inner R (window f ω j c d) (strand f ω j c a k.castSucc) ∨
    Inner R (window f ω j c d) (strand f ω j c a k.succ) := by
  obtain ⟨l, rfl⟩ := index_exists hk
  by_cases hl : l = 0
  · subst l
    exact Or.inr ⟨a, ha, 1, by decide, by decide, rfl⟩
  exact Or.inl ⟨a, ha, l.castSucc, ne_of_apply_ne Fin.val
    (show l.val ≠ 0 by omega), ne_of_apply_ne Fin.val (show l.val ≠ 4 by omega), rfl⟩

lemma window_segments (d : Bool)
    (ht : Thin (joined H f T I F ω g C (f.paint ω j c)) (T (f.paint ω j c)))
    (hr : ∀ a ∈ R, StrandID.EndRun (j, c, a) H f ω C d) :
    Segments (joined H f T I F ω g C (f.paint ω j c)) (T (f.paint ω j c))
      R (window f ω j c d) := by
  refine ⟨ht, ?_, ?_⟩
  · intro a b k l he
    obtain ⟨ha, hk⟩ := strand_separate he
    exact ⟨ha, position_inj d hk⟩
  · intro a ha k
    exact joined_colored _ (StrandID.intact_adj (hr a ha _ (index_band d k)))

lemma window_stable (h : Selection H f T I F ω g W X t C b d z z')
    (hfree : OriginalOnFree H f ω C X)
    (hsub : ∀ s ∈ switchSet b d z z', s.paint f ω = f.paint ω j c → s.2.2.2 ∈ R) :
    Stable (joined H f T I F ω g C (f.paint ω j c))
      (joined H f T I F ω g (four f ω C b d z z') (f.paint ω j c)) R (window f ω j c d) := by
  intro x y hx hy he
  rcases he with he | ⟨s, hs, hi, e, rfl, rfl⟩
  · exact Or.inl he
  by_cases hh : s ∈ switchSet b d z z'
  · rw [(h.original hfree hh).2] at hi
    have hr := hsub _ hh hi
    obtain ⟨rfl, rfl⟩ := paint_inj hi
    have hk := window_inner (f := f) (ω := ω) (j := s.1) (c := s.2.2.1)
      hr (mem_switchSet.mp hh).1
    cases e
    · exact (hk.elim hx hy).elim
    · exact (hk.elim hy hx).elim
  exact Or.inr ⟨s, hs, by rw [four, if_neg hh, hi], e, rfl, rfl⟩

end LinearArboricity.Dense.Template
