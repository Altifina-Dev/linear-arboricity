import LinearArboricity.Packets
import LinearArboricity.PrimeRound

/-! Simultaneous fractional splitting with an extra family of protection tests. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Transfer Protect

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {P : Finset (Sym2 V)}
    {H M G₀ : SimpleGraph V} {X : Finset V} {J : Type*} [Fintype J] {μ : J → V → ℝ}
    {w : J → ℝ} {Z : Type u} [Fintype Z]

variable {q : Z → Group V C I} {z : Z → Sym2 V → Bool}

variable {d : ℕ} {A : Finset (Finset V)}

theorem level_prime (htop : Transfer.Large 6 d) (hle : D ≤ d) (hw' : Payment.Watch d 6 A)
    (d : Transfer.Large K D) (hw : LargeWalk D)
    (lo : 1/4 ≤ α) (hi : α ≤ 3/4)
    (r : Transfer.Receiver G₀ H M X) (hd : ∀ i, G₀.degree i ≤ D)
    (a : ∀ i, Ready G G₀ M X D s g α b σ τ (q i))
    (unique : ∀ i j e, e ∈ (q i).E → e ∈ (q j).E → i = j)
    (hm : Measures μ w K D) :
    ∃ (z : Z → Sym2 V → Bool) (B : Finset ↥(candidates q z X)),
      Transfer.Receiver G₀ (enlarge H M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * w j) ∧
      Payment.Loss X (X ∪ Transfer.blocked M B) A (1/log D^3) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G₀ (candidates q z X) e → e' = e) ∧
      ∀ i, Ordinary D (q i).n (q i).S (q i).T (q i).R (chance D) (z i) ∧
        Solution G D s g α b τ (q i) (z i) B := by
  obtain ⟨z,hz'⟩ := Classical.axiomOfChoice
    (fun i => (a i).parent.select (a i).copies.data d)
  have hz (i) := (hz' i).1
  have ho (i) := (hz' i).2
  let P := candidates q z X
  have hp := Ready.prepare a d hw ho
  have hv (i) : Tests P (trial (q i) (z i) D P) D :=
    Before.valid (hp i) d
  have he : Eligible G₀ M P D := candidates_move r hd (fun i => (a i).outside)
  have ht := Tests.join hv (fun i j _ _ e h₁ h₂ =>
    unique i j e.val (label_support (a i).link h₁) (label_support (a j).link h₂))
  obtain ⟨_,B,_,hb,hr,hx,ht',_,hold⟩ := transfer_prime htop hle hw' d r he ht hm
  refine ⟨z,B,hr,hx,ht',hold,hb.separate,fun i => ⟨ho i,?_⟩⟩
  have loss' := transferred d (hp i) B (fun v => hb.lower ⟨i,v⟩)
  exact (a i).parent.complete (a i).copies.data d lo hi (hz i) (ho i) (hp i) B loss'

end LinearArboricity.Splitting

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

variable {M L : SimpleGraph V} {J : Type*} {Z : Type u} [Fintype J] [Fintype Z]
    {μ : J → V → ℝ} {w : J → ℝ} {m k α : ℝ} {g l : ℕ}

open Transfer Protect

variable {d : ℕ} {A : Finset (Finset V)}

variable {q : Z → Packet V C}

theorem split_packets_prime (htop : Transfer.Large 6 d) (hle : D ≤ d) (hw' : Payment.Watch d 6 A)
    (r : Ranks G H D a)
    (d : Transfer.Large K D) (hw : LargeWalk D) (p : Pool.Large D)
    (hg : g ≤ girth D) (hm : 0 < m) (hk : 0 < k)
    (hl : 1/4 ≤ α) (hu : α ≤ 3/4)
    (hr : Transfer.Receiver G L M X) (h : ∀ i, Active G H M D a X g l m k (q i))
    (unique : ∀ i j e, e ∈ (q i).E → e ∈ (q j).E → i = j)
    (protect : Measures μ w K D) :
    ∃ (P : Finset (Sym2 V)) (B : Finset ↥P),
      Eligible G M P D ∧ (∀ e ∈ P, ∃ i, e ∈ (q i).E) ∧
      Transfer.Receiver G (enlarge L M B) (remain M B) (X ∪ Transfer.blocked M B) ∧
      Disjoint X (Transfer.blocked M B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked M B, μ j v ≤ 2 / log D ^ 3 * w j) ∧
      Payment.Loss X (X ∪ Transfer.blocked M B) A (1/log D^3) ∧
      (∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G P e → e' = e) ∧
      ∀ i, Certified G H D a (q i).E (q i).F (q i).vertex X (q i).n g l m k α B := by
  let Q := fun i => (q i).group G H D a X
  have hh (i) := (h i).room.ready r d hw p hg hm hk hl hu (h i).allowed (h i).outside
  obtain ⟨z,B,hr',hx,hp,hold,hb,hc⟩ :=
    level_prime htop hle hw' (q := Q) d hw hl hu hr r.degree hh unique protect
  let P := candidates Q z X
  have he (e) (he : e ∈ P) : ∃ i, e ∈ (q i).E ∧ z i e = true := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  refine ⟨P,B,candidates_move hr r.degree (fun i => (hh i).outside),?_,hr',hx,hp,hold,hb,?_⟩
  · intro e he'
    obtain ⟨i,hi,_⟩ := he e he'
    exact ⟨i,hi⟩
  · intro i
    apply (h i).room.certified (z := z i) d p hg hm hk hl hu (h i).allowed _ (hc i).1 (hc i).2
    intro e hi hmem
    obtain ⟨e',_,rfl⟩ := mem_image.mp hmem
    obtain ⟨j,hj,hz⟩ := he e' e'.property
    rwa [unique i j _ hi hj]

end LinearArboricity.Splitting
