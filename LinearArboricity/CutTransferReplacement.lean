import LinearArboricity.CutTransferExpose

/-! Initial abstract pairs and replacement at one bipartite expander. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {U I : Type*} [Fintype U] {p q : U → U} {c : U → I} {b : U → Bool} {i : I}

noncomputable def ports (c : U → I) (i : I) := univ.filter fun x ↦ c x = i

@[simp]
theorem mem_ports {x : U} : x ∈ ports c i ↔ c x = i := by simp [ports]

noncomputable def onSide (c : U → I) (b : U → Bool) (i : I) (v : Bool) :=
  univ.filter fun x ↦ c x = i ∧ b x = v

def BalancedPorts (c : U → I) (b : U → Bool) :=
  ∀ i, (onSide c b i true).card = (onSide c b i false).card

theorem initial (h : BalancedPorts c b) : ∃ q, Abstract q c b := by
  let e (i) : onSide c b i true ≃ onSide c b i false :=
    Fintype.equivOfCardEq (by simpa using h i)
  let q (x : U) : U :=
    if hx : b x = true then e (c x) ⟨x,by simp [onSide,hx]⟩
    else (e (c x)).symm ⟨x,by simp [onSide,hx]⟩
  have ht (i) (x : onSide c b i true) : q x = e i x := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨rfl,he⟩ := (mem_filter.mp hx).2
    simp [q,he]
  have hf (i) (x : onSide c b i false) : q x = (e i).symm x := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨rfl,he⟩ := (mem_filter.mp hx).2
    simp [q,he]
  have hh (x : U) : q (q x) = x ∧ c (q x) = c x ∧ b (q x) ≠ b x := by
    cases hx : b x
    · let u : onSide c b (c x) false := ⟨x,by simp [onSide,hx]⟩
      have hh := (mem_filter.mp ((e (c x)).symm u).property).2
      rw [show q x = (e (c x)).symm u from hf _ u,ht,Equiv.apply_symm_apply]
      exact ⟨rfl,hh.1,by rw [hh.2]; decide⟩
    · let u : onSide c b (c x) true := ⟨x,by simp [onSide,hx]⟩
      have hh := (mem_filter.mp (e (c x) u).property).2
      rw [show q x = e (c x) u from ht _ u,hf,Equiv.symm_apply_apply]
      exact ⟨rfl,hh.1,by rw [hh.2]; decide⟩
  exact ⟨q,⟨⟨fun x ↦ (hh x).1,fun x he ↦ (hh x).2.2 (congrArg b he)⟩,
    fun x ↦ (hh x).2.1,fun x ↦ (hh x).2.2⟩⟩

noncomputable def changeAt (q : U → U) (r : ports c i → ports c i) (x : U) :=
  if hx : x ∈ ports c i then (r ⟨x,hx⟩ : U) else q x

theorem change_here (q : U → U) (r : ports c i → ports c i) (x : ports c i) :
    changeAt q r x = (r x : U) := by simp [changeAt,x.property]

theorem change_away (q : U → U) (r : ports c i → ports c i) {x : U} (hx : c x ≠ i) :
    changeAt q r x = q x := by simp [changeAt,hx]

theorem change_abstract (a : Abstract q c b) (r : ports c i → ports c i) (hr : Pairing r)
    (hb : ∀ x, b (r x) ≠ b x) : Abstract (changeAt q r) c b := by
  have hh (x) : changeAt q r (changeAt q r x) = x ∧ c (changeAt q r x) = c x ∧
      b (changeAt q r x) ≠ b x := by
    by_cases h : c x = i
    · let y : ports c i := ⟨x,mem_ports.mpr h⟩
      rw [show changeAt q r x = (r y : U) from change_here q r y,change_here,hr.inverse y]
      exact ⟨rfl,(mem_ports.mp (r y).property).trans h.symm,hb y⟩
    rw [change_away _ _ h,change_away _ _ (by rwa [a.color])]
    exact ⟨a.inverse _,a.color _,a.side _⟩
  exact ⟨⟨fun x ↦ (hh x).1,fun x he ↦ (hh x).2.2 (congrArg b he)⟩,
    fun x ↦ (hh x).2.1,fun x ↦ (hh x).2.2⟩

theorem prepare_change (hp : Pairing p) (a : Abstract q c b) (i : I) :
    ∃ r : ports c i → ports c i, Pairing r ∧
      ∀ s : ports c i → ports c i, (∀ x y, Linked r s x y) →
        ∀ x y, Linked p q x y → Linked p (changeAt q s) x y := by
  let v (x : U) := if x ∈ ports c i then x else q x
  have hx := expose (S := ports c i) a.toPairing (by simp [a.color])
  obtain ⟨r,hr,he⟩ := outside hp hx.1 hx.2
  refine ⟨r,hr,fun s hs x y hh f h₁ h₂ ↦ hh f h₁ ?_⟩
  have hv : Stable v f := by
    intro z
    by_cases hz : c z = i
    · simp [v,hz]
    · simpa [v,hz,changeAt] using h₂ z
  have hu : Stable s (fun z ↦ f z) := by
    intro z
    exact (h₂ _).trans (congrArg f (change_here _ _ z))
  intro z
  by_cases hz : c z = i
  · exact hs ⟨z,mem_ports.mpr hz⟩ ⟨q z,mem_ports.mpr ((a.color z).trans hz)⟩
      _ (he f h₁ hv) hu
  · exact (h₂ _).trans (congrArg f (change_away _ _ hz))

end LinearArboricity.Cut.Join

/-! Replacing the pairs of one expander simultaneously across every color. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Join

variable {C I : Type*} {U : C → Type*} [∀ j, Fintype (U j)]
    {p : ∀ j, U j → U j} {c : ∀ j, U j → I} {b : ∀ j, U j → Bool}

abbrev LocalPairs (c : ∀ j, U j → I) (i : I) := ∀ j, ports (c j) i → ports (c j) i

def Joins (c : ∀ j, U j → I) (b : ∀ j, U j → Bool)
    (F : ∀ i, LocalPairs c i → Prop) :=
  ∀ i, ∀ P : LocalPairs c i, (∀ j, Pairing (P j)) →
    ∃ R : LocalPairs c i, F i R ∧ ∀ j, Pairing (R j) ∧ (∀ x, b j (R j x) ≠ b j x) ∧
      ∀ x y, Linked (P j) (R j) x y

theorem replace_all (hp : ∀ j, Pairing (p j)) (he : ∀ j, BalancedPorts (c j) (b j))
    {F : ∀ i, LocalPairs c i → Prop} (h : Joins c b F) (A : Finset I) :
    ∃ q : ∀ j, U j → U j,
      (∀ j, Abstract (q j) (c j) (b j) ∧ ∀ x y, c j x = c j y → Linked (p j) (q j) x y) ∧
      ∀ i ∈ A, ∃ R : LocalPairs c i, F i R ∧ ∀ j (x : ports (c j) i), q j x = (R j x : U j) := by
  induction A using Finset.induction_on with
  | empty =>
    have hh j : ∃ q, Abstract q (c j) (b j) ∧ ∀ x y, c j x = c j y → Linked (p j) q x y := by
      obtain ⟨q,hq⟩ := initial (he j)
      exact abstract_pairs (hp j) hq
    choose q hq using hh
    exact ⟨q,hq,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨q,hq,hA⟩ := ih
    choose P hP hL using fun j ↦ prepare_change (hp j) (hq j).1 i
    obtain ⟨R,hR,hr⟩ := h i P hP
    refine ⟨fun j ↦ changeAt (q j) (R j),fun j ↦ ⟨?_,?_⟩,?_⟩
    · exact change_abstract (hq j).1 (R j) (hr j).1 (hr j).2.1
    · exact fun x y he ↦ hL j _ (hr j).2.2 x y ((hq j).2 _ _ he)
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨R,hR,fun j x ↦ change_here _ _ _⟩
      obtain ⟨B,hB,hb⟩ := hA _ ha
      refine ⟨B,hB, fun j x ↦ ?_⟩
      have hh : c j x ≠ i := fun h ↦ hi ((mem_ports.mp x.property).symm.trans h ▸ ha)
      exact (change_away _ _ hh).trans (hb j x)

end LinearArboricity.Cut.Join
