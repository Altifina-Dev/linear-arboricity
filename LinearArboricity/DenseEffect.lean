import LinearArboricity.DenseColorLoad

/-! Reduction to realizing the requests and joining components.
A realization need only have the specified net effect at each pair
of a vertex and a color. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F J K L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {r : Fin q → V → ℕ}

def Realizes (B : Book L r) (K : Fin q → SimpleGraph V) : Prop :=
  ∀ x i, (K i).degree x +
    (∑ z : Excesses L r x, if source (K := L) (r := r) ⟨x, z⟩ = i then 1 else 0) =
      (L i).degree x + ∑ z : Excesses L r x, if B.dest ⟨x, z⟩ = i then 1 else 0

lemma realizes_iff (B : Book L r) (K : Fin q → SimpleGraph V) :
    Realizes B K ↔ ∀ x i, (K i).degree x = r i x := by
  unfold Realizes
  refine forall_congr' fun x => forall_congr' fun i => ?_
  rw [outgoing, B.incoming, incidence_balance, Nat.add_right_cancel_iff]

structure Bounded (f : Frame U q n) (B : Book L r) (m : ℕ) (μ δ : ℝ) : Prop where
  total : (Fintype.card (Requests L r) : ℝ) ≤ 205304 * μ * m ^ 2
  at_vertex : ∀ x ∈ f.layers, (Fintype.card (Excesses L r x) : ℝ) ≤ 9332 * μ * m
  at_color : ∀ i, let D := univ.filter fun z => source z = i ∨ B.dest z = i
                  D.card % 2 = 0 ∧ (D.card : ℝ) ≤ 176 * δ * m

structure Fulfilled (H : SimpleGraph V) (f : Frame U q n)
    (F J : Fin q → SimpleGraph V) (T : Fin q → Finset V)
    (B : Book L r) (K : Fin q → SimpleGraph V) : Prop where
  inside : ∀ i, K i ≤ between H f
  unique : ∀ x y, (between H f).Adj x y ↔ ∃! i, (K i).Adj x y
  effect : Realizes B K
  connected : ∀ i, ∀ x ∈ U, 0 < (F i).degree x + (J i).degree x + (K i).degree x →
    ∃ t ∈ T i, (F i ⊔ (J i ⊔ K i)).Reachable x t

theorem Rerouted.corrected (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F)
    {B : Book (strips H f ω) (required H f T I F ω g)}
    (hk : Fulfilled H f F (internal H f T I F ω g) T B K) :
    Corrected H f T I F (internal H f T I F ω g) K := by
  refine ⟨hk.inside, hk.unique, ?_, hk.connected⟩
  intro i x hx
  have he := hr.filled hp i x
  rw [if_pos hx] at he
  rw [(realizes_iff B K).mp hk.effect x i, required]
  omega

/-- Uniform input needed for the alternating walks and component mergers. -/
def RequestCorrection : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 20 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
      {B : Book (strips H f ω) (required H f T I F ω g)},
      Prepared H U T I p m n μ f F → Balanced H f T I F m μ ω →
      Rerouted H f T I F ω m μ δ P g → Bounded f B m μ δ →
      ∃ K, Fulfilled H f F (internal H f T I F ω g) T B K

theorem residual_of_requests (h : RequestCorrection.{u}) : Residual.{u} := by
  obtain ⟨μ, δ, hp, hs, hd, hd', hg, N, ha⟩ := h
  refine ⟨μ, δ, hp, hs, hd, hd', hg, N, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω P g hpre hb hr
  obtain ⟨B, ht, hv, hc⟩ := hr.requests hpre hb
  obtain ⟨K, hK⟩ := ha hm hpre hb hr (B := B) ⟨ht, hv, hc⟩
  exact ⟨K, hr.corrected hpre hK⟩

theorem layouts_of_requests (h : RequestCorrection.{u}) : TemplateLayouts.{u} :=
  layouts_of_residual (residual_of_requests h)

theorem extension_of_requests (h : RequestCorrection.{u}) : DenseExtension.{u} :=
  extension_of_residual (residual_of_requests h)

end LinearArboricity.Dense.Template
