import LinearArboricity.TurnIncidence
import LinearArboricity.TurnCharge

/-! A single assignment of signs handles the simultaneous tag tests
and all side and defect bounds. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open Payment Scale

variable {P : Point I V J → Prop} {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}
    {M : Finset (Sym2 V)}

def Checks (l : Labels U J I V) (w : U → Bool) (D : J → Task V K)
    (X : Finset V) (q t : ℝ) (k d n : ℕ) :=
  ∃ (W : Type u) (_ : Fintype W) (name : Arc V I U → W) (bit : Arc V I U → Bool) (x : W → Bool),
    Law (pile l) name k K (fun _ => 12) (8*↑(d^3)) ∧
    LevelTests D d q t k X (pile l) name bit x ∧
    Families (pile l) name bit (fun j => Body.weight d (D j).J) k 12 n x ∧
    Counts (pile l) name bit x (number l) (number (l.branch w))

def Costs (l : Labels U J I V) (w : U → Bool) (D : J → Task V K) (d : ℕ) :=
  ∀ j, ∃ f g : I → ℝ, (∀ i, 0 ≤ f i) ∧ (∀ i, g i ≤ 1) ∧
    (∑ i, f i) ≤ 4*baseMass d (D j).J ∧
    (∑ i, g i) ≤ 100 * Fintype.card I * Body.weight d (D j).J / d + 1 ∧
    ∀ i, HubSplit (skew l j i) (skew (l.branch w) j (i,true))
      (skew (l.branch w) j (i,false)) (f i) (g i)

theorem decide_all (s : Suitable l H R o k)
    (a : Route l H R k M d (fun j => Body.weight d (D j).J) P)
    (hz : Subjects D d q t) (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) = K)
    (X : Finset V) (hr : Room (pile l) D k)
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) :
    ∃ f, Exact l H R o k M f ∧ Checks l (fun z => f (.inl z)) D X q t k d n ∧
      Costs l (fun z => f (.inl z)) D d := by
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
    exact charged a mark x j h₈ hw' hk (hc.le.trans (Nat.cast_le.mpr hz.stage))
      (fun i => hw i j)

end LinearArboricity.Channel.Turn
