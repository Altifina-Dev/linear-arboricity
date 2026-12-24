import LinearArboricity.WaitingScoreNear

/-! A connected family can use its own reserved vertices in each
cost-two group. The tag and return conditions persist when edges
are transferred and the two colours are separated. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet Directions

universe u

variable {V A J W U : Type u} [Fintype W] [Fintype J] [Fintype V] [Fintype A] [Fintype U]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I} {z : I → Bool}
    {L H : W → SimpleGraph V} {G : SimpleGraph V} {k d : ℕ} {task : J → Task V k}
    {order : W × Bool ≃ Fin k} {C : W → Bool → SimpleGraph V}
    {T Z : Finset (W × V)} {D : Input (W × V) I U} {X : Finset V}
    {Q : Finset (Option U)} {p : W × V → W × V → Bool} {sample : A → Finset ↥T}
    {blocks : A → ↥T → Finset I} {U₀ : A → Finset J} {P : U → J} {w : J → ℝ}
    {β ε q t : ℝ} {good : Finset J → Prop}

def Reserved (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (sample : A → Finset ↥T) (blocks : A → ↥T → Finset I) (p : W × V → W × V → Bool)
    (good : Finset J → Prop) (d : ℕ) :=
  ∀ i B, good B → ∃ a : A,
    (∀ x ∈ sample a, x.val.1 = i) ∧
    (∀ x ∈ sample a, blocks a x = B.biUnion fun j => tags j i x.val.2) ∧
    (∀ x ∈ sample a, ∀ u, Returning (L i) (present tags i B) (window d) x.val.2 u →
      p (i,x.val.2) (i,u) = true)

def Starts (F : Fin k → SimpleGraph V) (tag : J → Fin k → V → ℕ)
    (good : Finset J → Prop) (d : ℕ) :=
  ∀ c B, good B → (d:ℝ)/L2 d^227 ≤ (Outlet.starts F tag c B d).card

omit [Fintype J] in
lemma Result.starts (h : Result H D tags p P w Z Q d k q t β ε task X C z)
    (hd : Pool.Large d) (hb : 1/L2 d^100 ≤ β)
    (ha : Awards T (points D blocks) sample P β ε Z Q)
    (ok : Scores.OK (Outlet.read sample Z blocks) (fun _ => pointsAt D)
      (fun _ => (d:ℝ)^(0.9:ℝ)) z)
    (hu : Distinct tags) (hs : ∀ i, H i ≤ L i)
    (ht : Samples D tags sample blocks U₀ d) (hr : Reserved L tags sample blocks p good d)
    (order : W × Bool ≃ Fin k) :
    Starts (colorGraph C order) (actual task tags order z) good d := by
  intro c B hB
  let i := (order.symm c).1
  let b := (order.symm c).2
  obtain ⟨a,hx,he,hp⟩ := hr i B hB
  have hh : colorGraph C order c ≤ L i := ((h.children i).sub b).trans (hs i)
  refine from_kept hd hb h ha ok (show C i b = colorGraph C order c from rfl)
    hx (ht.place a) (fun _ _ => rfl) ?_ ?_ (ht.score a) ?_
  · intro x hu'
    rw [he _ hu']
    exact family_count hu B i x.val.2 b z
  · intro x hx' u hu'
    exact hp _ hx' _ (returning_mono hu' hh occupied_sub)
  · norm_num

end LinearArboricity.Terminal.Project
