import LinearArboricity.CutTransferPositions

/-! Orienting the outside paths yields matching problems with equally many heads and tails. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U : Type*} [Fintype U] {p : U → U} {b f : U → Bool} {v : Bool} {u : U}

noncomputable def side (b : U → Bool) (v : Bool) := univ.filter fun u ↦ b u = v
noncomputable def heads (b f : U → Bool) (v : Bool) := (side f true).filter fun u ↦ b u = v
noncomputable def tails (b f : U → Bool) (v : Bool) := (side f false).filter fun u ↦ b u = !v

@[simp]
theorem side_mem : u ∈ side b v ↔ b u = v := by simp [side]
@[simp]
theorem heads_mem : u ∈ heads b f v ↔ f u = true ∧ b u = v := by simp [heads]
@[simp]
theorem tails_mem : u ∈ tails b f v ↔ f u = false ∧ b u = !v := by simp [tails]

def EqualSides (b : U → Bool) := (side b true).card = (side b false).card

theorem sides_all (f : U → Bool) : (side f true).card + (side f false).card = Fintype.card U := by
  have he : side f true ∪ side f false = univ := by
    ext x; cases h : f x <;> simp [h]
  rw [← card_union_of_disjoint,he,card_univ]
  exact disjoint_left.mpr fun x hx hy ↦ (Ne.symm Bool.false_ne_true)
    ((side_mem.mp hx).symm.trans (side_mem.mp hy))

theorem halves (hp : Pairing p) (h : ∀ u, f (p u) ≠ f u) : EqualSides f := by
  have he : (side f true).image p = side f false := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hh := h y
      rw [side_mem.mp hy] at hh
      simpa using hh
    · intro hx
      have hh := h x
      rw [side_mem.mp hx] at hh
      exact mem_image.mpr ⟨p x,by simpa using hh,hp.inverse x⟩
  exact (card_image_of_injective _ hp.inverse.injective).symm.trans (congrArg Finset.card he)

theorem sizes (hb : EqualSides b) (hf : EqualSides f) (v : Bool) :
    (heads b f v).card = (tails b f v).card := by
  let R := (side f true).filter fun u ↦ b u = !v
  have h₁ : heads b f v ∪ R = side f true := by
    ext x
    cases hv : v <;> cases hx : b x <;> simp [hv,hx,R]
  have h₂ : tails b f v ∪ R = side b (!v) := by
    ext x
    cases hx : f x <;> simp [hx,R]
  have h₃ : Disjoint (heads b f v) R := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    have he := (heads_mem.mp hx).2.symm.trans (mem_filter.mp hy).2
    cases v <;> contradiction
  have h₄ : Disjoint (tails b f v) R := by
    exact disjoint_left.mpr fun x hx hy ↦ Bool.false_ne_true
      ((tails_mem.mp hx).1.symm.trans (side_mem.mp (mem_filter.mp hy).1))
  have hs : (side f true).card = (side b (!v)).card := by
    have := sides_all b
    have := sides_all f
    unfold EqualSides at hb hf
    cases v <;> simp <;> omega
  rw [← h₁, ← h₂, card_union_of_disjoint h₃, card_union_of_disjoint h₄] at hs
  exact Nat.add_right_cancel hs

theorem mixed (hp : Pairing p) (hb : EqualSides b) (hn : ¬ ∀ u, b (p u) ≠ b u) :
    ∃ x, b x = false ∧ b (p x) = false := by
  by_contra! h
  have hs : (side b false).image p = side b true := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      simpa using h u (side_mem.mp hu)
    · rw [card_image_of_injective _ hp.inverse.injective]
      exact le_of_eq hb
  apply hn
  intro u
  cases hu : b u
  · exact h u hu
  · have hh : u ∈ (side b false).image p := hs.symm ▸ side_mem.mpr hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    rw [hp.inverse _,side_mem.mp hv]
    decide

omit [Fintype U] in
theorem positions {I : Type*} [Fintype I] (hp : Pairing p)
    (hf : ∀ u, f (p u) ≠ f u) (x y : I → U) (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ u, (∃ i, x i = u) ↔ f u = true) (hy : ∀ u, (∃ i, y i = u) ↔ f u = false) :
    ∃ d : Positions p I, d.head = x ∧ d.tail = y := by
  have hh (i : I) := (hx (x i)).mp ⟨_,rfl⟩
  have ht (i : I) := (hy (y i)).mp ⟨_,rfl⟩
  have he (i : I) : ∃ j, x j = p (y i) := by
    have hu := hf (y i)
    rw [ht] at hu
    exact (hx _).mpr (by simpa using hu)
  choose q hq using he
  have hqi : Function.Injective q := by
    intro i j h
    exact hj (hp.inverse.injective ((hq i).symm.trans ((congrArg x h).trans (hq j))))
  let e := Equiv.ofBijective q ⟨hqi,Finite.injective_iff_surjective.mp hqi⟩
  refine ⟨⟨x,y,hi,hj,?_,?_,e,fun i ↦ (hq i).symm⟩,rfl,rfl⟩
  · exact fun i j h ↦ (Ne.symm Bool.false_ne_true) ((hh i).symm.trans ((congrArg f h).trans (ht j)))
  · intro u
    rw [hx,hy]
    cases f u <;> simp

end LinearArboricity.Cut.Join

/-! The undivided problem or the two problems produced by an orientation. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U : Type*} [Fintype U] {p : U → U} {b f : U → Bool} {v : Bool} {u : U}

theorem one_position (hp : Pairing p) (hb : EqualSides b)
    (hf : ∀ u, b (p u) ≠ b u) :
    ∃ d : Positions p (side b true), (∀ i, d.head i = i) ∧ (∀ i, b (d.tail i) = false) := by
  let e : side b true ≃ side b false := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using
    (show (side b true).card = (side b false).card from hb))
  obtain ⟨d,hx,hy⟩ := positions hp hf (fun x : side b true ↦ (x:U)) (fun x ↦ e x)
    Subtype.val_injective (fun _ _ h ↦ e.injective (Subtype.ext h))
    (fun u ↦ ⟨fun ⟨x,h⟩ ↦ h ▸ (side_mem.mp x.property), fun h ↦ ⟨⟨u,side_mem.mpr h⟩,rfl⟩⟩)
    (fun u ↦ ⟨fun ⟨x,h⟩ ↦ h ▸ (side_mem.mp (e x).property),
      fun h ↦ ⟨e.symm ⟨u,side_mem.mpr h⟩,by simp⟩⟩)
  exact ⟨d,fun i ↦ congrFun hx i,fun i ↦ by rw [hy]; exact side_mem.mp (e i).property⟩

abbrev Dual (b f : U → Bool) := ↥(heads b f true) ⊕ ↥(heads b f false)

def splitHead (b f : U → Bool) : Dual b f → U
  | .inl x => x
  | .inr x => x

def splitTail (e : ∀ v, heads b f v ≃ tails b f v) : Dual b f → U
  | .inl x => e true x
  | .inr x => e false x

theorem two_positions (hp : Pairing p) (hb : EqualSides b) (hf : ∀ u, f (p u) ≠ f u)
    (hn : ¬ ∀ u, b (p u) ≠ b u) :
    ∃ (e : ∀ v, heads b f v ≃ tails b f v) (d : Positions p (Dual b f)),
      d.head = splitHead b f ∧ d.tail = splitTail e ∧
      ∃ i j, d.paths (.inl i) = .inr j := by
  let e (v) : heads b f v ≃ tails b f v :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using sizes hb (halves hp hf) v)
  have he {v} (x : heads b f v) := heads_mem.mp x.property
  have ht {v} (x : heads b f v) := tails_mem.mp (e v x).property
  have hi : Function.Injective (splitHead b f) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim ((Ne.symm Bool.false_ne_true) ((he x).2.symm.trans ((congrArg b h).trans (he y).2)))
    · exact False.elim (Bool.false_ne_true ((he x).2.symm.trans ((congrArg b h).trans (he y).2)))
    · exact congrArg Sum.inr (Subtype.ext h)
  have hj : Function.Injective (splitTail e) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl ((e true).injective (Subtype.ext h))
    · exact False.elim (Bool.false_ne_true ((ht x).2.symm.trans ((congrArg b h).trans (ht y).2)))
    · exact False.elim ((Ne.symm Bool.false_ne_true) ((ht x).2.symm.trans ((congrArg b h).trans (ht y).2)))
    · exact congrArg Sum.inr ((e false).injective (Subtype.ext h))
  have hx u : (∃ i, splitHead b f i = u) ↔ f u = true := by
    constructor
    · rintro ⟨x|x,rfl⟩ <;> exact (he x).1
    intro h
    cases hu : b u
    · exact ⟨.inr ⟨u,heads_mem.mpr ⟨h,hu⟩⟩,rfl⟩
    · exact ⟨.inl ⟨u,heads_mem.mpr ⟨h,hu⟩⟩,rfl⟩
  have hy u : (∃ i, splitTail e i = u) ↔ f u = false := by
    constructor
    · rintro ⟨x|x,rfl⟩ <;> exact (ht x).1
    intro h
    cases hu : b u
    · exact ⟨.inl ((e true).symm ⟨u,tails_mem.mpr ⟨h,hu⟩⟩),by simp [splitTail]⟩
    · exact ⟨.inr ((e false).symm ⟨u,tails_mem.mpr ⟨h,hu⟩⟩),by simp [splitTail]⟩
  obtain ⟨d,hx',hy'⟩ := positions hp hf _ _ hi hj hx hy
  obtain ⟨x,hb₁,hb₂⟩ := mixed hp hb hn
  have hk : ∃ y, f y = false ∧ b y = false ∧ b (p y) = false := by
    cases hh : f x
    · exact ⟨x,hh,hb₁,hb₂⟩
    · exact ⟨p x,by simpa [hh] using hf x,hb₂,by rwa [hp.inverse]⟩
  obtain ⟨y,hf',hb',hp'⟩ := hk
  let z : tails b f true := ⟨y,tails_mem.mpr ⟨hf',hb'⟩⟩
  let i := (e true).symm z
  refine ⟨e,d,hx',hy',i,?_⟩
  have hh := d.outside (.inl i)
  rw [hx',hy',show splitTail e (.inl i) = y by simp [splitTail,i,z]] at hh
  rcases hj : d.paths (.inl i) with j | j
  · rw [hj] at hh
    exact False.elim (Bool.false_ne_true (hp'.symm.trans ((congrArg b hh).trans (he j).2)))
  · exact ⟨j,rfl⟩

end LinearArboricity.Cut.Join

/-! A matching at one expander in one color, for either case of the orientation. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U : Type*} [Fintype U] {p : U → U} {b f : U → Bool} {v : Bool} {u : U}

def Oriented (p : U → U) (b f : U → Bool) :=
  (∀ u, f (p u) ≠ f u) ∧ ((∀ u, b (p u) ≠ b u) → f = b)

def Solution (p : U → U) (b f : U → Bool) (e : ∀ v, heads b f v ≃ tails b f v)
    (F : ∀ v, heads b f v → heads b f v → Prop) :=
  ∃ r : U → U, Pairing r ∧ (∀ x, b (r x) ≠ b x) ∧ (∀ x y, Linked p r x y) ∧
    ∀ v, ∀ i : heads b f v, ∃ j, F v i j ∧ r i = (e v j : U)

theorem one_color (hp : Pairing p) (hb : EqualSides b) (hf : Oriented p b f) :
    ∃ e : ∀ v, heads b f v ≃ tails b f v,
      ∀ F : ∀ v, heads b f v → heads b f v → Prop, (∀ v, Solves (F v)) →
        Solution p b f e F := by
  by_cases hn : ∀ u, b (p u) ≠ b u
  · have := hf.2 hn
    subst f
    let e (v) : heads b b v ≃ tails b b v :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using sizes hb hb v)
    refine ⟨e,fun F hF ↦ ?_⟩
    let X := ↥(heads b b true)
    have hx (u : U) : (∃ i : X, (i:U) = u) ↔ b u = true := by simp [X]
    have hy (u : U) : (∃ i : X, (e true i : U) = u) ↔ b u = false := by
      constructor
      · rintro ⟨i,rfl⟩
        exact (tails_mem.mp (e true i).property).1
      · intro h
        exact ⟨(e true).symm ⟨u,by simp [h]⟩,by simp⟩
    obtain ⟨d,hx',hy'⟩ := positions hp hn (fun i : X ↦ (i:U)) (fun i ↦ (e true i : U))
      Subtype.val_injective (fun _ _ h ↦ (e true).injective (Subtype.ext h)) hx hy
    have hh (i j : X) (_ : F true i j) : b (d.head i) ≠ b (d.tail j) := by
      rw [hx',hy']
      exact (by
        have h₁ := (heads_mem.mp i.property).1
        have h₂ := (tails_mem.mp (e true j).property).1
        simp [h₁,h₂])
    obtain ⟨r,hr,hs,hc,he⟩ := d.one (hF true) hh
    refine ⟨r,hr,hs,hc,?_⟩
    intro v i
    cases v
    · obtain ⟨h₁,h₂⟩ := heads_mem.mp i.property
      exact False.elim (Bool.false_ne_true (h₂.symm.trans h₁))
    · simpa only [hx',hy'] using he i
  obtain ⟨e,d,hx,hy,hc⟩ := two_positions hp hb hf.1 hn
  refine ⟨e, fun F hF ↦ ?_⟩
  have hh (v) (i j : heads b f v) : b i ≠ b (e v j) := by
    rw [(heads_mem.mp i.property).2,(tails_mem.mp (e v j).property).2]
    cases v <;> decide
  obtain ⟨r,hr,hs,hl,h₁,h₂⟩ := d.two (hF true) (hF false) hc
    (by intro i j _; rw [hx,hy]; exact hh true i j)
    (by intro i j _; rw [hx,hy]; exact hh false i j)
  refine ⟨r,hr,hs,hl,?_⟩
  intro v i
  cases v
  · simpa only [hx,hy,splitHead,splitTail] using h₂ i
  · simpa only [hx,hy,splitHead,splitTail] using h₁ i

end LinearArboricity.Cut.Join
