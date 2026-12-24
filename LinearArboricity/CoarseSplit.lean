import LinearArboricity.BinCapacity
import LinearArboricity.CoarseBins
import LinearArboricity.Flow

/-! Child capacities are integral. The rounding error is strictly
less than one, so no additional correction at a copy is needed. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

structure Quota (T : Finset (Sym2 V)) (o : V → V → Bool) (k : ℕ) : Prop where
  size : ∀ x i, (occupied T o x i).card ≤ k

structure Halves (T E M : Finset (Sym2 V)) (o : V → V → Bool)
    (c : V → V → C) (f : Sym2 V → ℝ) (b : Sym2 V → Bool) : Prop where
  fixed : Balance.Decides (T \ M) f b
  inner : ∀ x i, Balance.Fair (occupied E o x i \ M) f b
  other : ∀ x i p, Balance.Fair (category T E o c x i p) f b
  total : ∀ x i, Balance.Fair (occupied T o x i \ M) f b

theorem Flow.halves (h : Flow E M o α f) (c : V → V → C)
    (hs : E ⊆ T) (hm : ∀ e ∈ T, e ∈ M → e ∈ E) :
    ∃ b, Halves T E M o c f b := by
  obtain ⟨b,hb,hc⟩ := Balance.nested_split (T \ M) (code E o c) Prod.fst
    (fun e _ => h.range e)
  refine ⟨b,hb,fun x i => ?_,fun x i p => ?_,fun x i => ?_⟩
  · rw [← code_main (c := c) hs]
    exact (hc i).1 _
  · rw [← code_other hm]
    exact (hc i).1 _
  · rw [← code_vertex (E := E) (c := c)]
    exact (hc i).2 _

omit [Fintype V] [Fintype C] in
theorem Halves.quota (h : Halves T E M o c f b) (hf : Flow E M o α f)
    (hs : E ⊆ T) (hq : Quota T o k) (ha : 0 ≤ α ∧ α ≤ 1) {l : ℕ}
    (hl : (l : ℝ) = share α j * k) :
    Quota (Balance.piece (T \ M) b j) o l := by
  constructor
  intro x i
  have he : occupied (Balance.piece (T \ M) b j) o x i =
      Balance.piece (occupied T o x i \ M) b j :=
    (Balance.piece_fiber _ _ _ _ _).trans (congrArg (fun Z => Balance.piece Z b j)
      (occupied_sdiff T M o x i))
  rw [he]
  apply (h.total x i).capacity
  rw [hl]
  obtain ⟨t,ht,ht'⟩ := hf.totals x i
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq.size x i))
    (Balance.share_pos ha j))
  refine Balance.target_capacity (X := occupied E o x i) (Y := occupied T o x i)
    (M := M) (f := f) (occupied_sub hs) ht ha ?_ ht' j
  intro e he hm
  exact hf.other _ (fun hE => hm (mem_occupied.mpr ⟨hE,(mem_occupied.mp he).2⟩))

end LinearArboricity.Splitting

/-! Bound the two errors at an occupied copy. Only a removal from
the kernel can affect the count in addition to the rounding error. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

omit [Fintype V] [Fintype C] in
theorem Halves.inner_error (h : Halves T E M o c f b) (hf : Flow E M o α f)
    (hs : E ⊆ T) (x : V) (i j : Bool) :
    |((occupied (Balance.piece (T \ M) b j ∩ E) o x i).card : ℝ) -
        share α j * (occupied E o x i).card| <
      1 + (((occupied E o x i).card : ℝ) - (occupied E o x i \ M).card) := by
  obtain ⟨t,ht,ht'⟩ := hf.totals x i
  rw [piece_main hs]
  exact (h.inner x i).accuracy ht (Nat.cast_le.mpr (card_le_card sdiff_subset)) ht' j

omit [Fintype V] [Fintype C] in
theorem Halves.other_error (h : Halves T E M o c f b) (hf : Flow E M o α f)
    (hm : ∀ e ∈ T, e ∈ M → e ∈ E) (x : V) (i j : Bool) (p : C) :
    |((category (Balance.piece (T \ M) b j) E o c x i p).card : ℝ) -
        share α j * (category T E o c x i p).card| < 1 := by
  have hh := h.other x i p j
  have hc : ∀ e ∈ category T E o c x i p, f e = α :=
    fun e he => hf.other e (mem_filter.mp he).2.1
  rw [Balance.target_const hc] at hh
  rwa [piece_other hm]

structure Allocated (T E M : Finset (Sym2 V)) (o : V → V → Bool)
    (c : V → V → C) (α : ℝ) (Y : Finset (Sym2 V)) (j : Bool) (l : ℕ) : Prop where
  subset : Y ⊆ T \ M
  space : Quota Y o l
  inner : ∀ x i, |((occupied (Y ∩ E) o x i).card : ℝ) -
        share α j * (occupied E o x i).card| <
      1 + (((occupied E o x i).card : ℝ) - (occupied E o x i \ M).card)
  other : ∀ x i p, |((category Y E o c x i p).card : ℝ) -
    share α j * (category T E o c x i p).card| < 1

omit [Fintype V] [Fintype C] in
theorem Halves.allocate (h : Halves T E M o c f b) (hf : Flow E M o α f)
    (hs : E ⊆ T) (hq : Quota T o k) (ha : 0 ≤ α ∧ α ≤ 1) {l : ℕ}
    (hl : (l : ℝ) = share α j * k)
    (hm : ∀ e ∈ T, e ∈ M → e ∈ E) :
    Allocated T E M o c α (Balance.piece (T \ M) b j) j l :=
  ⟨filter_subset _ _,h.quota hf hs hq ha hl,fun x i => h.inner_error hf hs x i j,
    fun x i => h.other_error hf hm x i j⟩

end LinearArboricity.Splitting

/-! Composition of the two experiments and the integral split in a
coarse group. No tag pair is separated. All vacancies may be represented
by unused capacity at the copies. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

noncomputable def kernelDegree (U : Finset V) (o : V → V → Bool)
    (H : SimpleGraph V) (E : Finset (Sym2 V)) (i : Copy U) : ℝ :=
  (lifted U o H E).degree i

theorem complete_coarse (hc : Certified G H d a E (lifted U o H E)
      original X (kernelDegree U o H E) g l m k α B)
    (ho : DirectedSet T o) (hq : Quota T o k) (hs : E ⊆ T)
    (he : E ⊆ kernelSet H U)
    (hm : ∀ e ∈ T, e ∈ B.image Subtype.val → e ∈ E)
    (c : V → V → C) (ha : 0 ≤ α ∧ α ≤ 1) (hl : ∀ j, (cost j : ℝ) = share α j * k) :
    ∃ Y : Bool → Finset (Sym2 V), Balance.Divide (T \ B.image Subtype.val) Y ∧
      ∀ j, Allocated T E (B.image Subtype.val) o c α (Y j) j (cost j) ∧
        Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
          g l m k α (Y j ∩ E) j := by
  obtain ⟨f,t,hf,hp⟩ := hc
  have hh := flow_of_values he (ho.sub hs) ha hf
  obtain ⟨b,hb⟩ := hh.halves c hs hm
  refine ⟨_,Balance.piece_divide _ b,fun j => ⟨hb.allocate hh hs hq ha (hl j) hm,?_⟩⟩
  exact hp _ _ (takes_of_decides hb.fixed j)

end LinearArboricity.Splitting

/-! A coarse split into two actual edge sets. There is only one
current group. Eligible edges therefore all lie in its kernel set. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect

noncomputable def coarsePacket (U : Finset V) (o : V → V → Bool)
    (H : SimpleGraph V) (E : Finset (Sym2 V)) : Packet V (Copy U) :=
  ⟨E,lifted U o H E,original,kernelDegree U o H E⟩

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}

theorem split_coarse (r : Ranks G H d a)
    (hd : Transfer.Large K d) (hw : LargeWalk d) (hp : Pool.Large d)
    (hg : g ≤ girth d) (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hr : Transfer.Receiver G L N X)
    (h : Active G H N d a X g l m k (coarsePacket U o H E))
    (protect : Measures μ w K d)
    (ho : DirectedSet T o) (hq : Quota T o k) (hs : E ⊆ T)
    (he : E ⊆ kernelSet H U)
    (c : V → V → C) (hcost : ∀ j, (cost j : ℝ) = share α j * k) :
    ∃ (P : Finset (Sym2 V)) (B : Finset ↥P) (Y : Bool → Finset (Sym2 V)),
      Eligible G N P d ∧ P ⊆ E ∧
      Transfer.Receiver G (enlarge L N B) (remain N B) (X ∪ Transfer.blocked N B) ∧
      Disjoint X (Transfer.blocked N B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked N B, μ j v ≤ 2 / Real.log d ^ 3 * w j) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G P e → e' = e) ∧
      Balance.Divide (T \ B.image Subtype.val) Y ∧
      ∀ j, Allocated T E (B.image Subtype.val) o c α (Y j) j (cost j) ∧
        Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
          g l m k α (Y j ∩ E) j := by
  let q := fun _ : Unit => coarsePacket U o H E
  obtain ⟨P,B,hel,hP,hr',hx,hw',hb,hc⟩ :=
    split_packets (q := q) r hd hw hp hg hm (Nat.cast_pos.mpr hk) hl hu hr
      (fun _ => h) (fun _ _ _ _ _ => Subsingleton.elim _ _) protect
  have ht : P ⊆ E := by
    intro e he
    obtain ⟨_,he⟩ := hP _ he
    exact he
  have hu' : ∀ e ∈ T, e ∈ B.image Subtype.val → e ∈ E := by
    intro e _ hh
    obtain ⟨e,_,rfl⟩ := mem_image.mp hh
    exact ht e.property
  obtain ⟨Y,hY,hy⟩ := complete_coarse (hc ()) ho hq hs he hu' c
    ⟨by linarith only [hl],by linarith only [hu]⟩ hcost
  exact ⟨P,B,Y,hel,ht,hr',hx,hw',hb,hY,hy⟩

end LinearArboricity.Splitting

/-! Initial quota at the copies, accounting for all real and virtual
edges and allowing the remaining positions to be vacant. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

open Signs

theorem extremity_point (b : RealEdge G → Bool) (e : RealEdge G) (i : Bool) :
    extremity (side b) i e.val = point (endsOf G) b i e := by
  have he := point_edge b i e
  have hd : DirectedSet G.edgeFinset (side b) :=
    fun _ _ he => side_opp _ (mem_edgeFinset.mp he)
  have hx : s(point (endsOf G) b i e,point (endsOf G) b (!i) e) ∈ G.edgeFinset := by
    rw [he]; exact e.property
  have hh := hd.at_end hx ((side_point b he.symm i).mpr rfl)
  exact (congrArg (extremity (side b) i) he.symm).trans hh.1

omit [Fintype V] in
private theorem enters {J : Type*} [Fintype J] (g : Ends J V) (b : J → Bool)
    (i : Bool) (x : V) (z : J) (h : point g b i z = x) : z ∈ positions g b x i :=
  mem_filter.mpr ⟨mem_univ _,h⟩

omit [Fintype C] in
theorem initial_quota {b : Full (endsOf G) k → Bool} {cat : Ends (RealEdge G) C}
    (h : Oriented (endsOf G) k cat b) :
    Quota G.edgeFinset (side (fun e => b (.inl e))) k := by
  constructor
  intro x i
  let S := univ.filter (fun e : RealEdge G => point (endsOf G) (fun e => b (.inl e)) i e = x)
  have he : occupied G.edgeFinset (side (fun e => b (.inl e))) x i = S.image Subtype.val := by
    ext e
    rw [mem_occupied]
    constructor
    · rintro ⟨he,hx⟩
      let z : RealEdge G := ⟨e,he⟩
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,(extremity_point (fun e => b (.inl e)) z i).symm.trans hx⟩,rfl⟩
    · intro he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      exact ⟨z.property,(extremity_point (fun e => b (.inl e)) z i).trans (mem_filter.mp hz).2⟩
  rw [he,← h.equal x i]
  apply card_image_le.trans
  apply card_le_card_of_injOn Sum.inl _ (fun _ _ _ _ hh => Sum.inl.inj hh)
  intro z hz
  have hh := (mem_filter.mp hz).2
  have hv : point (filled (endsOf G) k) b i (.inl z) = some x :=
    congrArg some hh
  exact enters _ _ _ _ _ hv

end LinearArboricity.Splitting
