import LinearArboricity.PaymentFraction

/-! Keep the required number of colors from a preliminary splitting.
All edges in the discarded colors return to the second group. Edges
already moved to the receiver stay there. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}

variable {E : SimpleGraph V} {n t l : ℕ}

namespace Output

omit [Fintype I]

variable (f : Output G E L M X A μ N p k K) (e : Fin t ⊕ Fin l ≃ Fin k)

def kept (j : Fin t) := f.F (e (Sum.inl j))
def discarded (j : Fin l) := f.F (e (Sum.inr j))
def second (H : SimpleGraph V) := H \ E ⊔ joined (f.discarded e) univ

omit [Fintype V] in
lemma separate (u v : V) {H : SimpleGraph V} (hu : H.Adj u v → ¬(L ⊔ M).Adj u v) :
    count (L ⊔ M) s(u,v) + count H s(u,v) ≤ 1 := by
  by_cases hh : H.Adj u v
  · rw [count_zero.mpr (show s(u,v) ∉ (L ⊔ M).edgeSet from hu hh),zero_add]
    exact count_le _ _
  rw [count_zero.mpr (show s(u,v) ∉ H.edgeSet from hh),add_zero]
  exact count_le _ _

lemma batches (a : Sym2 V) :
    count (L ⊔ M) a + count E a = count (f.B ⊔ f.U) a +
      ((∑ j, count (f.kept e j) a) + ∑ j, count (f.discarded e j) a) := by
  rw [f.account,← Equiv.sum_comp e (fun j => count (f.F j) a),Fintype.sum_sum_type]
  rfl

lemma sub (j : Fin k) : f.F j ≤ E := by
  intro u v h
  have hh := f.account s(u,v)
  have he := count_here f.F j s(u,v)
  rw [count_eq.mpr (show s(u,v) ∈ (f.F j).edgeSet from h)] at he
  have := count_sub f.extends_receiver s(u,v)
  have := count_le E s(u,v)
  exact (count_eq (J := E) (e := s(u,v))).mp (by omega)

lemma second_le (h : E ≤ H) : f.second e H ≤ H :=
  sup_le (fun _ _ h => h.1) (joined_le (fun _ _ => (f.sub _).trans h))

lemma carry (h : E ≤ H) (hu : ∀ u v, H.Adj u v → ¬(L ⊔ M).Adj u v) (a : Sym2 V) :
    count (L ⊔ M) a + count H a = count (f.B ⊔ f.U) a +
      count (f.second e H) a + ∑ j, count (f.kept e j) a := by
  obtain ⟨u,v,rfl⟩ : ∃ u v, a = s(u,v) := Sym2.inductionOn a fun x y => ⟨x,y,rfl⟩
  have hh := separate u v (hu u v)
  have he := f.batches e s(u,v)
  have hs := count_split h s(u,v)
  have hd : ∑ j, count (f.discarded e j) s(u,v) ≤ 1 := by omega
  have hn : count (H \ E) s(u,v) + count (joined (f.discarded e) univ) s(u,v) ≤ 1 := by
    rw [joined_exact hd]
    omega
  rw [second,count_sup hn,joined_exact hd]
  omega

lemma still_free (h : E ≤ H) (hu : ∀ u v, H.Adj u v → ¬(L ⊔ M).Adj u v)
    (u v : V) (ha : (f.second e H).Adj u v) : ¬(f.B ⊔ f.U).Adj u v := by
  intro hh
  have he := f.carry e h hu s(u,v)
  rw [count_eq.mpr (show s(u,v) ∈ (f.B ⊔ f.U).edgeSet from hh),
    count_eq.mpr (show s(u,v) ∈ (f.second e H).edgeSet from ha)] at he
  have := separate u v (hu u v)
  omega

lemma combine (G H : SimpleGraph V) (v : V) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  exact degree_sup G H v

lemma second_degree (h : ∀ v, (H \ E).degree v ≤ 2*(n-k))
    (ht : n-k+l = 2*k) (v : V) : (f.second e H).degree v ≤ 2*(2*k) := by
  have hd : (joined (f.discarded e) univ).degree v ≤ l*2 :=
    (degree_sum _ _).trans ((sum_le_sum (s := univ) (fun j _ =>
      f.degree (e (Sum.inr j)) v)).trans (by simp))
  have hs : (f.second e H).degree v ≤ (H \ E).degree v + (joined (f.discarded e) univ).degree v := by
    unfold second
    convert combine (H \ E) (joined (f.discarded e) univ) v using 1 <;> congr 2 <;> exact Subsingleton.elim _ _
  have := h v
  omega

end Output
end LinearArboricity.Payment.Prime
