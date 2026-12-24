import LinearArboricity.WaitingTrialModel

/-! Combining the parts of an activated vertex preserves all four
of its positions. The two auxiliary ends at one hub are balanced. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {a : V × Bool}

namespace Input

variable {D : Input V I U}

omit [Fintype U] in
lemma total (D : Input V I U) (G : SimpleGraph V) (T : Finset V) (p : V → V → Bool)
    (v : V) :
    ∑ b, ((usedAt G T p (v,b)).card + (D.used T (v,b)).card) =
      G.degree v + (univ.filter fun i => (D.place i).1 = v).card := by
  simp only [usedAt,used,card_filter,sum_add_distrib]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset I))]
  simp only [slot,site,Prod.mk.injEq,true_and]
  simp only [Finset.sum_ite_eq,mem_univ,if_true]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : (D.place i).1 = v <;> simp [h]

omit [Fintype U] in
lemma unused (D : Input V I U) (G : SimpleGraph V) (p : V → V → Bool)
    (v : V) (hv : v ∉ T) :
    (usedAt G T p (v,true)).card + (D.used T (v,true)).card = 0 := by
  have hh (i : I) : site T (D.place i) ≠ (v,true) := by
    by_cases h : (D.place i).1 = v <;> simp [site,h,hv]
  simp [usedAt,slot,hv,used,hh]

omit [Fintype U] in
lemma Full.total {D : Input V I U} (h : D.Full G T p) (v : V) :
    G.degree v + (univ.filter fun i => (D.place i).1 = v).card = 4 := by
  rw [← Input.total D G T p v]
  rw [Fintype.sum_bool,h,h]
  by_cases hv : v ∈ T <;> simp [slots,hv]

omit [Fintype U] in
lemma Full.mono {D : Input V I U} (h : D.Full G T p) (hk : K ⊆ T) :
    D.Full G K p := by
  rintro ⟨v,b⟩
  by_cases hv : v ∈ K
  · have he : usedAt G K p (v,b) = usedAt G T p (v,b) := by
      ext w
      simp [usedAt,slot,hv,hk hv]
    have he' : D.used K (v,b) = D.used T (v,b) := by
      ext i
      by_cases hh : (D.place i).1 = v <;> simp [used,site,hh,hv,hk hv]
    rw [he,he',h]
    simp [slots,hv,hk hv]
  · have hh := D.total G K p v
    rw [Fintype.sum_bool,D.unused _ _ _ hv,zero_add,h.total] at hh
    cases b
    · simpa only [slots,if_neg hv,Bool.false_eq_true] using hh
    · exact D.unused G p v hv |>.trans (by simp [slots,hv])

omit [Fintype V] in
lemma balanced {D : Input V I U}
    (h : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0)
    (Q : Finset (Option U)) : D.Equal Q := by
  intro u
  rw [atHub,sum_filter,Fintype.sum_sum_type]
  have hh : ∑ i ∈ atHub D.node u, value (D.side i) = 0 := h u
  rw [atHub,sum_filter] at hh
  change (∑ i, if D.node i = some u then value (D.side i) else 0) + _ = 0
  rw [hh]
  rw [zero_add,Fintype.sum_prod_type]
  refine sum_eq_zero fun a _ => ?_
  by_cases hu : some a.val = some u <;> simp [outlet,coeff,hu,value]

end Input
end LinearArboricity.Terminal.Project
