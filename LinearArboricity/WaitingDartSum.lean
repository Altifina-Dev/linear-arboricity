import LinearArboricity.WaitingDarts

/-! Transport of the signed hub sums and local degrees between
the position index and the graph of raw edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E I J : Type*} [Fintype I] [Fintype E] {key : I → E}
    {node : I → Option V} {coeff : I → Bool}

noncomputable def atHub (node : I → Option V) (v : V) :=
  univ.filter fun i => node i = some v

noncomputable def signed (node : I → Option V) (coeff : I → Bool)
    (key : I → E) (x : E → Bool) (v : V) : ℤ :=
  ∑ i ∈ atHub node v, value (coeff i)*value (x (key i))

namespace Layout

variable (p : Layout key)

omit [Fintype E] in
lemma all_ends (node : I → Option V) (S : Finset E) (v : V) :
    endsAt (p.ends node) S (.inl v) =
      ((atHub node v).filter fun i => key i ∈ S).image p.port := by
  ext a
  simp only [endsAt,atHub,mem_image,mem_filter,mem_product,mem_univ,and_true,true_and,
    hub_end]
  constructor
  · rintro ⟨ha,i,rfl,hi⟩
    exact ⟨i,⟨hi,(p.first i) ▸ ha⟩,rfl⟩
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨by rwa [p.first],i,rfl,hi⟩

omit [Fintype E] in
lemma number (node : I → Option V) (S : Finset E) (v : V) :
    degree (p.ends node) S (.inl v) = ((atHub node v).filter fun i => key i ∈ S).card := by
  rw [← count_ends,p.all_ends,card_image_of_injective _ p.port.injective]

lemma sum (node : I → Option V) (coeff : I → Bool) (x : E → Bool) (v : V) :
    ∑ e, contribution (p.ends node) (p.signs coeff) (.inl v) e (x e) =
      signed node coeff key x v := by
  rw [← end_sum,p.all_ends,filter_true_of_mem (fun _ _ => mem_univ _),
    sum_image p.port.injective.injOn,signed]
  refine sum_congr rfl fun i _ => ?_
  rw [positive,signs,at_port,p.first]
  cases ha : coeff i <;> cases hb : x (key i) <;> simp [value]

lemma balanced (node : I → Option V) (coeff : I → Bool)
    (h : ∀ v, ∑ i ∈ atHub node v, value (coeff i) = 0) :
    ∀ v, isHub v → ∑ e, contribution (p.ends node) (p.signs coeff) v e true = 0 := by
  rintro (v|v) hv
  · simpa only [signed,value,if_true,mul_one] using
      (p.sum node coeff (fun _ => true) v).trans (by simpa [signed,value] using h v)
  · contradiction

lemma loose_le (node : I → Option V) (label : E → Label E) (i : Label E) :
    (univ.filter fun j => node j = none ∧ label (key j) = i).card ≤
      (loose (p.ends node) univ isHub label i).card := by
  apply card_le_card_of_injOn p.port _ p.port.injective.injOn
  intro j hj
  obtain ⟨_,hj,hh⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,by rwa [p.first],?_⟩
  rw [tail,ends,at_port,point,hj]
  exact id

end Layout
end LinearArboricity.Terminal.Links
