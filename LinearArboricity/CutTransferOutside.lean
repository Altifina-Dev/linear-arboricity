import LinearArboricity.CutTransferDirectedHamilton

/-! Relabeling the heads by a permutation of the outside paths. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Join

open Router

variable {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]


theorem returns (p : Perm U) (x : U) : ∃ n : ℕ, (p^(n+1)) x = x := by
  let S := univ.filter fun z ↦ ∃ n : ℕ, (p^n) x = z
  have he (z) : z ∈ S ↔ ∃ n : ℕ, (p^n) x = z := by simp [S]
  have hx : x ∈ S := (he x).mpr ⟨0,by simp⟩
  have hs : S.image p ⊆ S := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨n,rfl⟩ := (he u).mp hu
    exact (he _).mpr ⟨n+1,by rw [pow_succ']; rfl⟩
  have hh : S.image p = S := eq_of_subset_of_card_le hs
    (card_image_of_injective S p.injective).ge
  obtain ⟨v,hv,hx'⟩ := mem_image.mp (show x ∈ S.image p by rwa [hh])
  obtain ⟨n,rfl⟩ := (he v).mp hv
  exact ⟨n,by rw [pow_succ']; exact hx'⟩

omit [Fintype X] in
theorem hit (p : Perm U) (u : X → U) (x : X) :
    ∃ (y : X) (n : ℕ), (p^(n+1)) (u x) = u y ∧
      ∀ m < n, ∀ z, (p^(m+1)) (u x) ≠ u z := by
  have h : ∃ n : ℕ, ∃ y, (p^(n+1)) (u x) = u y := by
    obtain ⟨n,hn⟩ := returns p (u x)
    exact ⟨n,x,hn⟩
  obtain ⟨y,hy⟩ := Nat.find_spec h
  exact ⟨y,Nat.find h,hy,fun m hm z he ↦ Nat.find_min h hm ⟨z,he⟩⟩

theorem induced (p : Perm U) (u : X → U) (hi : Function.Injective u) :
    ∃ q : Perm X, ∀ f g : U → Bool, (∀ a, f a = g (p a)) →
      (∀ a, (∀ i, a ≠ u i) → g a = f a) → ∀ i, f (u i) = g (u (q i)) := by
  choose q n hq hn using hit p u
  have bound (i j) (h : q i = q j) : n i ≤ n j := by
    by_contra! hlt
    let m := n i - n j - 1
    apply hn i m (by unfold m; omega) j
    apply (p^(n j+1)).injective
    rw [← Perm.mul_apply, ← pow_add, show n j+1+(m+1) = n i+1 by unfold m; omega,hq,hq,h]
  have inj : Function.Injective q := by
    intro i j h
    have hh := Nat.le_antisymm (bound i j h) (bound j i h.symm)
    apply hi
    apply (p^(n j+1)).injective
    rw [← hh, hq i, h, hh, hq j]
  refine ⟨Equiv.ofBijective q ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun f g hf hg i ↦ ?_⟩
  change f (u i) = g (u (q i))
  rw [← hq i]
  have step (m : ℕ) (hm : m ≤ n i) : f (u i) = g ((p^(m+1)) (u i)) := by
    induction m with
    | zero => simpa using hf (u i)
    | succ m ih =>
      rw [ih (by omega),hg _ (hn _ _ hm),hf,pow_succ' p (m+1)]
      rfl
  exact step _ le_rfl


variable {E : X → X → Prop} {ζ t : ℝ}

def Solves (E : X → X → Prop) :=
  ∀ p : Perm X, ∃ q : Perm X, (∀ x, E x (q x)) ∧
    ∀ f : X → Bool, (∀ x, f x = f (q (p x))) → ∀ x y, f x = f y

theorem relabel (a : ArcHypotheses E ζ t) (p : Perm X) :
    ArcHypotheses (fun x y ↦ E (p x) y) ζ t := by
  refine ⟨a.large,a.order,a.size,?_,fun x ↦ a.outdeg (p x),?_⟩
  · intro y
    have he := Equiv.sum_comp p (fun x ↦ if E x y then (1:ℕ) else 0)
    have hc : (univ.filter fun x ↦ E (p x) y).card = (univ.filter fun x ↦ E x y).card := by
      simpa only [card_filter] using he
    rw [hc]
    exact a.indeg y
  · intro T S
    have he := a.cuts (T.image p) S
    have hh : (T.image p)ᶜ = Tᶜ.image p := by
      ext x
      obtain ⟨y,rfl⟩ := p.surjective x
      simp [p.injective.eq_iff]
    rw [hh] at he
    simp only [total,unitSide,id_eq,crossing,rect,level,arcs,
      hh,sum_image p.injective.injOn] at he ⊢
    exact he

theorem solves [Nonempty X] (a : ArcHypotheses E ζ t) (hm : Mixing ζ) : Solves E := by
  intro p
  obtain ⟨q,hq,hc⟩ := (relabel a p).hamilton hm
  refine ⟨p.symm.trans q, fun x ↦ ?_, fun f hf x y ↦ ?_⟩
  · simpa using hq (p.symm x)
  obtain ⟨n,rfl⟩ := hc x y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (by simpa using hf ((q^n) x))

end LinearArboricity.Cut.Join

namespace LinearArboricity.Cut.Join

open Router

variable {X Y : Type*} [Fintype X] [Fintype Y] {E : X → X → Prop} {D : Y → Y → Prop}

theorem undivided (a : Solves E) (p : Perm X) :
    ∃ q : Perm X, (∀ x, E x (q x)) ∧ ∀ x y, ∃ n : ℕ, ((p.trans q)^n) x = y := by
  obtain ⟨q,hq,h⟩ := a p
  exact ⟨q,hq,fun x y ↦ same_orbit _ _ _ (fun f hf ↦ h f hf x y)⟩

theorem close_first (a : Solves E) (p : Perm (X ⊕ Y)) :
    ∃ q : Perm X, (∀ x, E x (q x)) ∧ ∀ f : X ⊕ Y → Bool,
      (∀ z, f z = f (sumCongr q (Equiv.refl Y) (p z))) →
      ∀ x y, f (.inl x) = f (.inl y) := by
  obtain ⟨r, hr⟩ := induced p Sum.inl Sum.inl_injective
  obtain ⟨q,hq,he⟩ := a r
  refine ⟨q,hq,fun f hf ↦ he (fun x ↦ f (.inl x)) ?_⟩
  apply hr f (fun u ↦ f (sumCongr q (Equiv.refl Y) u)) hf
  rintro (x|y) h
  · exact False.elim (h x rfl)
  · rfl

theorem close_second (a : Solves D) (p : Perm (X ⊕ Y)) :
    ∃ q : Perm Y, (∀ y, D y (q y)) ∧ ∀ f : X ⊕ Y → Bool,
      (∀ z, f z = f (sumCongr (Equiv.refl X) q (p z))) →
      ∀ x y, f (.inr x) = f (.inr y) := by
  obtain ⟨r,hr⟩ := induced p Sum.inr Sum.inr_injective
  obtain ⟨q,hq,he⟩ := a r
  refine ⟨q,hq,fun f hf ↦ he (fun y ↦ f (.inr y)) ?_⟩
  apply hr f (fun u ↦ f (sumCongr (Equiv.refl X) q u)) hf
  rintro (x|y) h
  · rfl
  · exact False.elim (h y rfl)

theorem divided (a : Solves E) (b : Solves D) (p : Perm (X ⊕ Y))
    (hm : ∃ x y, p (.inl x) = .inr y) :
    ∃ (q : Perm X) (r : Perm Y), (∀ x, E x (q x)) ∧ (∀ y, D y (r y)) ∧
      ∀ x y, ∃ n : ℕ, ((p.trans (sumCongr q r))^n) x = y := by
  obtain ⟨q,hq,h₁⟩ := close_first a p
  let e := p.trans (sumCongr q (Equiv.refl Y))
  obtain ⟨r,hr,h₂⟩ := close_second b e
  refine ⟨q,r,hq,hr,fun x y ↦ same_orbit _ _ _ ?_⟩
  intro f hf
  have hg (z : X ⊕ Y) : f z = f (sumCongr (Equiv.refl X) r (e z)) := by
    refine (hf z).trans ?_
    unfold e
    simp only [Equiv.trans_apply]
    cases p z <;> rfl
  have hb := h₂ f hg
  have hh (z) : f z = f (e z) := by
    refine (hg z).trans ?_
    rcases e z with i | j
    · rfl
    · exact hb _ _
  have ha := h₁ f hh
  obtain ⟨i,j,hij⟩ := hm
  have he : f (.inl i) = f (.inr j) := by simpa [e,hij] using hh (.inl i)
  have hc : ∀ z, f z = f (.inr j) := by
    rintro (u|v)
    · exact (ha u i).trans he
    · exact hb v j
  exact (hc x).trans (hc y).symm

end LinearArboricity.Cut.Join
