import LinearArboricity.FullCubeDensity

/-! Regular completion with a coordinate for every doubling (§7). -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cube

universe u

variable {V W : Type u} {I : Type} {G : SimpleGraph V} {H F : SimpleGraph W}
    {p : W → V} {w : W → I → Bool} {d : ℕ} {θ ρ : ℝ}

theorem grow (k : ℕ) [Fintype W] [Nonempty W] [Fintype I] (h : Copies G H F p w)
    (e : G ↪g H) (hd : ∀ x, H.degree x ≤ d) (hk : ∀ x, d ≤ H.degree x + k) :
    ∃ (U : Type u) (_ : Fintype U) (_ : Nonempty U) (J : Type) (_ : Fintype J)
      (L R : SimpleGraph U) (a : U → V) (b : U → J → Bool),
      L.IsRegularOfDegree d ∧ Nonempty (G ↪g L) ∧ Copies G L R a b := by
  induction k generalizing W I with
  | zero =>
    exact ⟨W,inferInstance,inferInstance,I,inferInstance,H,F,p,w,fun x =>
      Nat.le_antisymm (hd x) (by simpa using hk x),⟨e⟩,h⟩
  | succ k ih =>
    refine ih (h.next d) (e.trans (firstCopy H d)) ?_ ?_
    · rintro ⟨x,b⟩
      rw [degree_double]
      have := hd x
      split <;> omega
    · rintro ⟨x,b⟩
      rw [degree_double]
      have := hk x
      split <;> omega

theorem regular [Fintype V] [Nonempty V] (hg : ∀ x, G.degree x ≤ d)
    (hd : 128 ≤ ρ^2 * d) (hr : 0 < ρ) (ht : θ ≤ 1)
    (hs : ∀ X : Finset V, (X.card : ℝ) ≤ (1+θ)*d → Cluster.Sparse G d ρ X) :
    ∃ (U : Type u) (_ : Fintype U) (_ : Nonempty U) (J : Type) (_ : Fintype J)
      (L R : SimpleGraph U) (a : U → V) (b : U → J → Bool),
      L.IsRegularOfDegree d ∧ Nonempty (G ↪g L) ∧ Copies G L R a b ∧
        ∀ Y : Finset U, (Y.card : ℝ) ≤ (1+θ)*d → Cluster.Sparse L d (ρ/2) Y := by
  obtain ⟨U,f,n,J,j,L,R,a,b,h,e,c⟩ :=
    grow d (start G) Embedding.refl hg (fun _ => Nat.le_add_left _ _)
  exact ⟨U,f,n,J,j,L,R,a,b,h,e,c,fun _ => c.sparse hd hr ht hs⟩

end LinearArboricity.Cube
