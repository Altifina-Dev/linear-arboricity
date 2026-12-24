import LinearArboricity.PaymentPrime

/-! A group of arbitrary cost can be divided into two prescribed
integer costs. Orient the vacant positions before rounding one
constant fraction on the two copies of each vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}

open Signs

variable {n : ℕ}

lemma orient (hd : ∀ v, H.degree v ≤ 2*n) :
    ∃ o, DirectedSet H.edgeFinset o ∧ Quota H.edgeFinset o n := by
  have hh (v) : Signs.degree (endsOf H) univ v ≤ 2*n := by
    rw [degree_graph]
    exact hd v
  obtain ⟨b,hb⟩ := orient_filled hh (fun _ _ => ())
  exact ⟨_,directed_edges H b,initial_quota hb⟩

lemma fraction (hd : ∀ v, H.degree v ≤ 2*n) (hn : 0 < n) (hk : k ≤ n) :
    ∃ E : SimpleGraph V, E ≤ H ∧ (∀ v, E.degree v ≤ 2*k) ∧
      ∀ v, (H \ E).degree v ≤ 2*(n-k) := by
  obtain ⟨o,ho,hq⟩ := orient hd
  let t : ℝ := (k:ℝ)/n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨by unfold t; positivity,(div_le_one hp).mpr (Nat.cast_le.mpr hk)⟩
  have hf : Flow H.edgeFinset ∅ o t (fun _ => t) := by
    refine ⟨fun _ => ht,fun _ _ => rfl,fun _ _ => ⟨0,by norm_num,?_⟩⟩
    simp [mul_comm]
  obtain ⟨choice,h⟩ := hf.halves (fun _ _ => ()) (Subset.refl _) (by simp)
  have he : (k:ℝ) = Potential.share t true * n :=
    (div_mul_cancel₀ _ hp.ne').symm
  have hu : ((n-k:ℕ):ℝ) = Potential.share t false * n := by
    rw [Nat.cast_sub hk]
    change (n:ℝ) - k = (1-t)*n
    unfold t
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  let E i := Balance.piece (H.edgeFinset \ ∅) choice i
  have hh (i : Bool) : DirectedSet (E i) o :=
    fun x y h => ho _ _ (mem_sdiff.mp (mem_filter.mp h).1).1
  refine ⟨portion H (E true),portion_sub _ _,
    Coarse.portion_degree (hh true) (h.quota hf (Subset.refl _) hq ht he) H,fun v => ?_⟩
  have hs : H \ portion H (E true) ≤ portion H (E false) := by
    intro x y he
    have hu : s(x,y) ∈ H.edgeFinset \ ∅ := by simp [he.1]
    have hn : choice s(x,y) ≠ true := fun h => he.2 ⟨he.1,mem_filter.mpr ⟨hu,h⟩⟩
    exact ⟨he.1,mem_filter.mpr ⟨hu,Bool.eq_false_iff.mpr hn⟩⟩
  exact (degree_le_of_le hs).trans
    (Coarse.portion_degree (hh false) (h.quota hf (Subset.refl _) hq ht hu) H v)

end LinearArboricity.Payment.Prime
