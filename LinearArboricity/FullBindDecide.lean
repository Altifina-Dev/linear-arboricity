import LinearArboricity.FullBindCharge
import LinearArboricity.FullBindExact
import LinearArboricity.FullBindIncidence
import LinearArboricity.TurnDecide

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets.Bind
open Signs Fragments Separation Splitting
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {g : Wiring I V k} {S : Finset (Dart I V U J k)}
    {i : I} {x y : V} {j : J} {X : Finset V} {e : Sym2 V}

open Payment Scale

variable {P : Point I V J → Prop} {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}
    {M : Finset (Sym2 V)}

theorem decide_all (hb : Bonds g l H) (s : Suitable l H R o k)
    (a : Route g l H R M d (fun j => Body.weight d (D j).J) P)
    (hz : Subjects D d q t) (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) = K)
    (X : Finset V) (hr : Room (pile l) D k)
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) :
    ∃ f, Fixed g l H R o M f ∧ Checks l (fun z => f (.inl z)) D X q t k d n ∧
      Costs l (fun z => f (.inl z)) D d := by
  have hp : 0 < d := by exact_mod_cast hz.large.regular.dpos
  obtain ⟨nm,b,h,mark⟩ :=
    decide_costs (even hb s) (coeff l o k) flagHub P (pow_pos hp 3) a.1
  obtain ⟨hi,hu⟩ := Bind.incidence h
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
    exact Bind.charged a mark x j h₈ hw' hk (hc.le.trans (Nat.cast_le.mpr hz.stage))
      (fun i => hw i j)


end LinearArboricity.Sockets.Bind
