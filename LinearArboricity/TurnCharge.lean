import LinearArboricity.TurnBudget

/-! Side differences of each expander obey a single split inequality.
The total allowance for defects is proportional to the weight. -/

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

noncomputable def skew (l : Labels U J I V) (j : J) (i : I) := ((|tilt l j i| : ℤ):ℝ)

omit [Fintype I] [Fintype V] [Fintype J] in
theorem skew_pos (l : Labels U J I V) (j : J) (i : I) : 0 ≤ skew l j i :=
  Int.cast_nonneg.mpr (abs_nonneg _)

omit [Fintype W] in
theorem charged {M : Finset (Sym2 V)} {w : J → ℝ} (a : Route l H R k M d w P)
    (h : MarkBill (ends l R k) (coeff l o k) (wires l H k) flagHub P (d^3) name bit)
    (x : W → Bool) (j : J) (hd : 8 ≤ (d : ℝ)) (hw : 0 ≤ w j)
    (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) ≤ d)
    (ht : ∀ i, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*w j) :
    let l' := l.branch (fun z => readBit name bit x (.inl z))
    ∃ f g : I → ℝ, (∀ i, 0 ≤ f i) ∧ (∀ i, g i ≤ 1) ∧
      (∑ i, f i) ≤ 4*max 1 (w j / d) ∧
      (∑ i, g i) ≤ 100 * Fintype.card I * w j / d + 1 ∧
      ∀ i, HubSplit (skew l j i) (skew l' j (i,true)) (skew l' j (i,false)) (f i) (g i) := by
  obtain ⟨f,hf,hs,hh⟩ := h x (some j) (groupTags l k j)
    (fun _ _ b he => touches j b he) (portsAt V I j) (ports_iff j)
  let ι := fun i : I => (port i j : Point I V J)
  refine ⟨fun i => f (ι i),fun i => if P (port i j) then 1 else 0,
    fun i => Int.cast_nonneg.mpr (hf _),by intro i; dsimp only; split <;> norm_num,?_,?_,?_⟩
  · have hin : Function.Injective ι := fun _ _ he => congrArg Prod.fst he
    have hu := (Int.cast_le (R := ℝ)).mpr hs
    rw [portsAt,sum_image hin.injOn,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Nat.cast_pow] at hu
    exact hu.trans (by
      have hh := fee_cap l k j hd hw hk hc ht
      unfold portsAt at hh
      linarith only [hh])
  · have hb := a.2.2 j
    rw [card_filter,Nat.cast_sum] at hb
    simpa using hb
  · intro i
    have he := (hub_error l H R o k i j (readBit name bit x)).trans
      (add_le_add_right (hh (port i j)) _)
    have hu := single_bill _ _ _ _ (hf _) he
    rw [tilt_sum] at hu
    exact hu

end LinearArboricity.Channel.Turn
