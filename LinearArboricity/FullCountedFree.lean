import LinearArboricity.FullCounted

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open Payment

variable {W : Type u} [Fintype W] {P : Point I V J → Prop}
    {name : Dart I V U J k → W} {bit : Dart I V U J k → Bool} {d : ℕ}

omit [Fintype W] in
theorem indicators {w : J → ℝ}
    (h : MarkBill (ends l R k) (coeff l o k) (wires l H k) flagHub P (d^3) name bit)
    (x : W → Bool) (j : J) (hd : 8 ≤ (d : ℝ)) (hw : 0 ≤ w j)
    (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) ≤ d)
    (ht : ∀ i, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*w j) :
    let l' := l.branch (fun z => readBit name bit x (.inl z))
    ∃ f : I → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ 4*max 1 (w j / d) ∧
      ∀ i, HubSplit (skew l j i) (skew l' j (i,true)) (skew l' j (i,false))
        (f i) (if P (port i j) then 1 else 0) := by
  obtain ⟨f,hf,hs,hh⟩ := h x (some j) (groupTags l k j)
    (fun _ _ b he => touches j b he) (portsAt V I j) (ports_iff j)
  let ι := fun i : I => (port i j : Point I V J)
  refine ⟨fun i => f (ι i),fun i => Int.cast_nonneg.mpr (hf _),?_,?_⟩
  · have hin : Function.Injective ι := fun _ _ he => congrArg Prod.fst he
    have hu := (Int.cast_le (R := ℝ)).mpr hs
    rw [portsAt,sum_image hin.injOn,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Nat.cast_pow] at hu
    exact hu.trans (by
      have hh := fee_cap l k j hd hw hk hc ht
      unfold portsAt at hh
      linarith only [hh])
  · intro i
    have he := (hub_error l H R o k i j (readBit name bit x)).trans
      (add_le_add_right (hh (port i j)) _)
    have hu := single_bill _ _ _ _ (hf _) he
    rw [tilt_sum] at hu
    exact hu

open Scale
variable {K n : ℕ} {D : J → Task V K} {q t : ℝ} {M : Finset (Sym2 V)}

theorem counted_split (s : Suitable l H R o k)
    (a : Route l H R k M d (fun j => Body.weight d (D j).J) P)
    (hz : Subjects D d q t) (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) = K)
    (X : Finset V) (hr : Room (pile l) D k)
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) :
    ∃ f, Exact l H R o k M f ∧ Checks l (fun z => f (.inl z)) D X q t k d n ∧
      Counted P l (fun z => f (.inl z)) D k d := by
  have hp : 0 < d := by exact_mod_cast hz.large.regular.dpos
  obtain ⟨nm,b,h,mark⟩ :=
    decide_costs s.even (coeff l o k) flagHub P (pow_pos hp 3) a.1
  obtain ⟨hi,hu⟩ := incidence h
  obtain ⟨x,hx,hy⟩ := hi.choose hu hz hk hc (b ∘ inject J k) X hr hw hn
  have hp' : 0 < (K:ℝ) :=
    (pow_pos hz.large.pos _).trans_le ((Stage.minimum_bound d).trans (Nat.cast_le.mpr hz.minimum))
  refine ⟨readBit nm b x,?_,⟨_,inferInstance,_,_,x,hi.law hu hk hc hp' hr.fits,
    hx,hy,fun _ _ _ => rfl,?_⟩,?_⟩
  · intro v hv hm
    apply h.exact x v hv
    intro he
    obtain ⟨i,e,hh,hM⟩ := a.2.1 v he hv
    exact hm i e hh hM
  · intro j i v u
    rw [number,branch_pile,Fragments.child,pile,filter_image,
      card_image_of_injective _ Sum.inr_injective]
    congr 1
    ext z
    simp [readBit,inject,and_assoc]
  · intro j
    have hd := hz.large
    have h₈ := ((by norm_num : (8:ℝ) ≤ 100).trans (scale_range hd).large).trans
      (scale_range hd).high
    have hw' := (div_nonneg hd.regular.dpos.le (pow_nonneg hd.regular.pos.le 24)).trans
      ((hz.sites j).expander.lower hd.regular)
    obtain ⟨f,hf,hs,hh⟩ := indicators (w := fun j => Body.weight d (D j).J) mark x j h₈ hw' hk (hc.le.trans (Nat.cast_le.mpr hz.stage))
      (fun i => hw i j)
    exact ⟨f,hf,hs,(a.2.2 j).trans (level_bound hk hc).le,hh⟩

end LinearArboricity.Channel.Turn
