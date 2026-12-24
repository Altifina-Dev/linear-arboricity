import LinearArboricity.FullPrimeRadius

/-! Simultaneous fractional choices using tests at the original radius. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

structure LocalSpace (H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ) :
    Prop where
  projection : Projection H E F ι
  large : ∀ i, log D ^ 1100 ≤ n i
  real : ∀ i, (F.degree i : ℝ) ≤ n i
  upper : ∀ i, n i ≤ D
  few : ∀ i, ((obstructed F ι X i).card : ℝ) ≤ n i / 64
  outward : ∀ x i, ((rows H H (D-2) a E (x,ι i)).card : ℝ) ≤ n i * exp (-(base D)^2/2)

theorem LocalSpace.copies (h : LocalSpace H D a E F ι X n) (r : LocalOrder G H D a)
    (d : Transfer.Large K D) (_hw : LargeWalk D) :
    Copies D n (atCopy F ι) (obstructed F ι X) (rows H H (D-2) a E) F (edge ι) (barred ι X) := by
  have hd (i) : F.degree i ≤ D := Nat.cast_le.mp ((h.real i).trans (h.upper i))
  refine ⟨⟨h.large,fun i => ?_,h.projection.count hd,obstructed_sub F ι X,r.rows d⟩,
    h.projection.names,h.projection.local_sparse r h.outward,h.upper,h.few,?_⟩
  · rw [h.projection.card]
    exact h.real i
  · intro i j hj he
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,
      (mem_filter.mp hj).2⟩,rfl⟩

theorem LocalSpace.ready (h : LocalSpace H D a E F ι X n) (r : LocalOrder G H D a)
    (d : Transfer.Large K D) (_hw : LargeWalk D) (p : Pool.Large D)
    {g l : ℕ} (hg : g ≤ girth D) {m k α : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4) (hp : Allowed H E D g l m k)
    {M : SimpleGraph V} (he : ∀ e ∈ E, e ∉ M.edgeSet) :
    Ready H G M X D (excess D) g α (beta D l) (sigma D l m k)
      (fun i => sigma D (l+1) m (share α i * k)) (pack H H (D-2) a E F ι X n) := by
  refine ⟨make_parent p d hg hm hk hl hu hp,h.copies r d _hw,h.projection.realizes,?_⟩
  intro e hmem
  obtain ⟨i,j,hij,rfl⟩ := h.projection.covers e hmem
  exact ⟨r.sub (h.projection.graph i j hij),he _ hmem⟩

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {z : Sym2 V → Bool}
    {α : ℝ} {f : Sym2 V → ℝ}

variable {m k : ℝ} {g l : ℕ} {b : Bool} {Y : Finset (Sym2 V)}

structure LocalPreserved (H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ)
    (g l : ℕ) (m k α : ℝ) (Y : Finset (Sym2 V)) (b : Bool) : Prop where
  allowed : Allowed H Y D g (l+1) m (share α b * k)
  outward : ∀ p, ((rows H H (D-2) a Y p).card : ℝ) ≤
    (share α b + 2/log D^2)*(rows H H (D-2) a E p).card + log D^199
  blocked : ∀ i, (((obstructed F ι X i) ∩ Y).card : ℝ) ≤
    share α b*(obstructed F ι X i).card + n i/log D^2

def LocalCertified (H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (F : SimpleGraph C) (ι : C → V) (X : Finset V) (n : C → ℝ)
    (g l : ℕ) (m k α : ℝ) (B : Finset ↥P) : Prop :=
  ∃ f t, Values F ι B n α f t ∧
    ∀ Y b, Takes E Y B f b → LocalPreserved H D a E F ι X n g l m k α Y b

theorem LocalSpace.certified (h : LocalSpace H D a E F ι X n)
    (d : Transfer.Large K D) (p : Pool.Large D)
    (hg : g ≤ girth D) (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4) (hp : Allowed H E D g l m k)
    (hb : ∀ e ∈ E, e ∈ B.image Subtype.val → z e = true)
    (hz : Ordinary D n (atCopy F ι) (obstructed F ι X) (rows H H (D-2) a E) (chance D) z)
    (hs : Solution H D (excess D) g α (beta D l)
      (fun i => sigma D (l+1) m (share α i * k)) (pack H H (D-2) a E F ι X n) z B) :
    LocalCertified H D a E F ι X n g l m k α B := by
  obtain ⟨u,w,hs,hu',hc⟩ := hs
  obtain ⟨f,t,hf,ht⟩ := h.projection.values (n := n) (u := u) (w := w) (α := α) hb hc
  refine ⟨f,t,hf,fun Y b hy => ?_⟩
  have hh := hy.follows ht
  refine ⟨hp.next p d hg hm hk hl hu hs hy.subset
    (fun e he => ⟨hy.stays _ he,(hh _ he).2⟩),?_,?_⟩
  · intro j
    apply child_out (i := b) (u := u) d hl hu hz hu' j
    exact @Follows.inter V E z u b Y rankDec (outs H H (D-2) a j) hh
  · intro i
    apply child_block (i := b) (u := u) d hl hu hz hu' i
    · intro e he
      obtain ⟨ho,he'⟩ := mem_inter.mp he
      exact ⟨ho,(hh _ he').2⟩
    · apply le_trans (Nat.cast_le.mpr (card_le_card (obstructed_sub F ι X i)))
      rw [h.projection.card]
      exact h.real i

variable {M L : SimpleGraph V} {J : Type*} {Z : Type u} [Fintype J] [Fintype Z]
    {μ : J → V → ℝ} {w : J → ℝ}

open Transfer Protect

structure LocalActive (H M : SimpleGraph V) (D : ℕ) (a : V → V → ℕ) (X : Finset V)
    (g l : ℕ) (m k : ℝ) (q : Packet V C) : Prop where
  room : LocalSpace H D a q.E q.F q.vertex X q.n
  allowed : Allowed H q.E D g l m k
  outside : ∀ e ∈ q.E, e ∉ M.edgeSet

variable {q : Z → Packet V C}

variable {d : ℕ} {A : Finset (Finset V)}

theorem split_packets_local (htop : Transfer.Large 6 d) (hle : D ≤ d) (hw' : Payment.Watch d 6 A)
    (r : LocalOrder G H D a)
    (d : Transfer.Large K D) (_hw : LargeWalk D) (p : Pool.Large D)
    (hg : g ≤ girth D) (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hr : Transfer.Receiver G L M X) (h : ∀ i, LocalActive H M D a X g l m k (q i))
    (unique : ∀ i j e, e ∈ (q i).E → e ∈ (q j).E → i = j)
    (protect : Measures μ w K D) :
    ∃ (P : Finset (Sym2 V)) (B : Finset ↥P),
      Eligible G M P D ∧ (∀ e ∈ P, ∃ i, e ∈ (q i).E) ∧
      Transfer.Receiver G (enlarge L M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * w j) ∧
      Payment.Loss X (X ∪ Transfer.blocked M B) A (1/log D^3) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G P e → e' = e) ∧
      ∀ i, LocalCertified H D a (q i).E (q i).F (q i).vertex X (q i).n g l m k α B := by
  let Q := fun i => (q i).group H H (D-2) a X
  have hh (i) := (h i).room.ready r d _hw p hg hm hk hl hu (h i).allowed (h i).outside
  obtain ⟨z,B,hr',hx,hp,hold,hb,hc⟩ :=
    level_prime htop hle hw' (q := Q) d _hw hl hu hr r.degree hh unique protect
  let P := candidates Q z X
  have he (e) (he : e ∈ P) : ∃ i, e ∈ (q i).E ∧ z i e = true := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  refine ⟨P,B,candidates_move hr r.degree (fun i => (hh i).outside),?_,hr',hx,hp,hold,hb,?_⟩
  · intro e he'
    obtain ⟨i,hi,_⟩ := he e he'
    exact ⟨i,hi⟩
  · intro i
    apply (h i).room.certified (z := z i) d p hg hm hk hl hu (h i).allowed _ (hc i).1 (hc i).2
    intro e hi hmem
    obtain ⟨e',_,rfl⟩ := mem_image.mp hmem
    obtain ⟨j,hj,hz⟩ := he e' e'.property
    rwa [unique i j _ hi hj]

end LinearArboricity.Splitting
