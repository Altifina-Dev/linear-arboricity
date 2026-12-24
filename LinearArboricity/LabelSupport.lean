import LinearArboricity.EligibleEdges
import LinearArboricity.CopyInputs

/-! Local consequences needed when a level contains many groups. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {S T : C → Finset (Sym2 V)}
    {n : C → ℝ} {R : I → Finset (Sym2 V)} {E P : Finset (Sym2 V)}
    {F : SimpleGraph C} {U : Finset C} {L : C → C → Option ↥P}
    {z : Sym2 V → Bool}

open Transfer Protect

variable {A : C → C → Sym2 V} {H M G₀ : SimpleGraph V} {X : Finset V}
    {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}

private theorem getEnd {Y : Type*} {e : Y} {y : C} {L : C → C → Option Y}
    (hy : y ∈ ends L e) : ∃ v, L y v = some e :=
  (mem_filter.mp hy).2

omit [Fintype V] in
theorem label_support {F' : SimpleGraph C} {i : Heavy F' (flex n S z) D} {e : ↥P}
    (l : Realizes F A E U X)
    (ht : 0 < tests F' (flex n S z) D (label F A P) i e) : e.val ∈ E := by
  obtain ⟨_,_,hl,_⟩ := l
  obtain ⟨y,hy,_⟩ := touches ht
  obtain ⟨v,hv⟩ := getEnd hy
  obtain ⟨had,he⟩ := label_name hv
  exact he ▸ (hl _ _ had).2

omit [Fintype V] in
theorem transferred (d : Transfer.Large K D) (a : Before F n D U L) (B : Finset ↥P)
    (hb : ∀ i, 1 / Transfer.scale D^3 ≤ ∑ e ∈ B, tests F n D L i e) :
    ∀ x, ∑ y, steps (walk (after F L B) n) (time D+1) x y ≤ 1 - 1/Transfer.scale D^3 := by
  obtain ⟨f,hs⟩ := a.flex.reduce (after_sub F L B)
  intro x
  apply loss (B := B) (L := L) a.flex.chain f.chain hs
  · intro j y hm
    rw [walk,if_neg (fun ha => ha.2.1 hm)]
  · have he : 2 ≤ Transfer.scale D^3 := (d.two.trans d.d_le).trans (by
      simpa using pow_le_pow_right₀ (d.one.trans d.d_le) (show 1 ≤ 3 by decide))
    exact one_div_le_one_div_of_le (by norm_num) he
  · intro hx
    exact hb ⟨x,hx⟩

end LinearArboricity.Splitting
