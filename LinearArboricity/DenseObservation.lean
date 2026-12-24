import LinearArboricity.DenseAllocation

/-! Computing degrees of an allocation with integer-valued indicator
functions at the two ends of each pivot. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {C : Allocation q n} {i : Fin q} {x : V}

noncomputable def presentPivots (H : SimpleGraph V) (f : Frame U q n)
    (ω : Placement n) : Finset (Pivot n) := univ.filter fun s => s.present H f ω

omit [Fintype V] in
@[simp] lemma mem_presentPivots {s : Pivot n} : s ∈ presentPivots H f ω ↔ s.present H f ω := by
  simp [presentPivots]

noncomputable def departures (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (C : Allocation q n) (x : V) (i : Fin q) :=
  (presentPivots H f ω ×ˢ (univ : Finset Bool)).filter fun e =>
    e.1.vertex f ω e.2 = x ∧ C e.1 = i

lemma departures_card (hc : Nat.Coprime n 30) :
    (departures H f ω C x i).card = (colored H f ω C i).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_bij (fun p _ => p.1.vertex f ω (!p.2))
  · rintro ⟨s, d⟩ h
    obtain ⟨hm, hx, hi⟩ := mem_filter.mp h
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨s, mem_presentPivots.mp (mem_product.mp hm).1, hi, d, hx, rfl⟩
  · rintro ⟨s, d⟩ h ⟨t, e⟩ h' he
    obtain ⟨hm, hx, _⟩ := mem_filter.mp h
    obtain ⟨_, hx', _⟩ := mem_filter.mp h'
    have hh := Pivot.unique hc (mem_presentPivots.mp (mem_product.mp hm).1)
      (hx.trans hx'.symm) he
    exact Prod.ext hh.1 hh.2
  · intro y hy
    obtain ⟨s, hs, hi, d, hx, he⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    exact ⟨(s, d), mem_filter.mpr ⟨mem_product.mpr ⟨mem_presentPivots.mpr hs, mem_univ _⟩,
      hx, hi⟩, he⟩

noncomputable def observe (f : Frame U q n) (ω : Placement n) (p : V → Fin q → ℤ)
    (s : Pivot n) (j : Fin q) := p (s.vertex f ω false) j + p (s.vertex f ω true) j

lemma allocation_degree (hc : Nat.Coprime n 30) :
    ((colored H f ω C i).degree x : ℤ) =
      ∑ s ∈ presentPivots H f ω, observe f ω (testAt x i) s (C s) := by
  rw [← departures_card hc, departures]
  let S := presentPivots H f ω ×ˢ (univ : Finset Bool)
  let a := fun e : Pivot n × Bool => e.1.vertex f ω e.2 = x ∧ C e.1 = i
  have hh : ((S.filter a).card : ℤ) = ∑ e ∈ S, if a e then (1 : ℤ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hh, sum_product]
  apply sum_congr rfl
  intro s _
  simp [a, observe, testAt, ite_and, add_comm]

noncomputable def gain (f : Frame U q n) (ω : Placement n) (p : V → Fin q → ℤ)
    (s : Pivot n) (j : Fin q) :=
  observe f ω p s j - observe f ω p s (s.paint f ω)

omit [Fintype V] [NeZero n] in
lemma gain_original (f : Frame U q n) (ω : Placement n) (p : V → Fin q → ℤ) (s : Pivot n) :
    gain f ω p s (s.paint f ω) = 0 := sub_self _

lemma degree_difference (hc : Nat.Coprime n 30) :
    ((colored H f ω C i).degree x : ℤ) - (strips H f ω i).degree x =
      ∑ s ∈ presentPivots H f ω, gain f ω (testAt x i) s (C s) := by
  rw [← colored_original H f ω, allocation_degree hc, allocation_degree hc, ← sum_sub_distrib]
  rfl

end LinearArboricity.Dense.Template
