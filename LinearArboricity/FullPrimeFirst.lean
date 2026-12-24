import LinearArboricity.FullPrimeStrike
import LinearArboricity.FullPrimeDeal
import LinearArboricity.PrimeAdvance

/-! The first scheduled split separates every pair of sockets
in a class, alongside the scheduled real pairs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Separation Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {p k l m n z r : ℕ} {i : Fin 3}
    {G F H D E : SimpleGraph V} {Y W Z : Finset V} {f : V → Fin 3}

variable {σ : Spec V} {S : Bag V}

lemma many (h : Track D E F W p z f n i.val)
    (hp : Transfer.Large r p) (hz : z = 2^i.val*n) (hn : 100 ≤ n)
    (hs : F ≤ G) (hr : Recent G Z i.val)
    (hS : Small σ S 2)
    (ht : Tight σ S F (request F (targets D E W p) f i) n Y) :
    (p^Transfer.r0)^12 ≤ (candidates F Y (W ∪ Z)).card := by
  apply ht.many hp hS (h.schedule.request F hz) hn (h.sub.trans h.few.1)
    (X := W) _ (critical_block hs h.sub h.few.2.2 hr (by omega))
  exact fun v => (card_le_card (critical_mono h.sub v)).trans (h.few.2.2 v)

lemma first (h : Track D E F W p z f (2*n) i.val)
    (hz : z = 2^i.val*(2*n))
    (hs : H ≤ F) (hd : ∀ x, F.degree x + (row σ S x).card ≤ 2*(2*n))
    (hS : Small σ S 2)
    (hh : ∀ U, Minimal σ S F (request F (targets D E W p) f i) (2*n) U →
      ∃ e ∈ candidates F U Y, e ∉ H.edgeSet) :
    ∃ (C : Bool → SimpleGraph V) (b : Dir V),
      (∀ e, Payment.count H e = Payment.count (C false) e + Payment.count (C true) e) ∧
      ∀ j, Track D E (C j) W p z f n (i.val+1) ∧
        Separate σ (Balance.piece S b j) ∧
        ∀ x, (C j).degree x + (row σ (Balance.piece S b j) x).card ≤ 2*n := by
  have he := opens hs hd h.size hh
  obtain ⟨C,b,hc,hc'⟩ := deal (h.schedule.request H hz)
    (fun v => (Nat.add_le_add_right (degree_le_of_le hs) _).trans (hd v)) hS he
  refine ⟨C,b,hc,fun j => ?_⟩
  obtain ⟨hs',hd',hz,hf⟩ := hc' j
  refine ⟨⟨h.few,h.schedule,hs'.trans (hs.trans h.sub),
    fun x => (Nat.le_add_right _ _).trans (hd' x),?_⟩,hz,hd'⟩
  intro b hb
  by_cases ht : b = i
  · subst b
    exact request_deals h.size hs' hf
  have hl : b.val < i.val := by omega
  intro x hx
  refine (card_le_card (inter_subset_inter ?_ (Subset.refl _))).trans (h.past b hl x hx)
  exact fun _ hh => (mem_neighborFinset _ _ _).mpr (hs (hs' ((mem_neighborFinset _ _ _).mp hh)))

section

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {P : J → Bag V} {σ : Spec V} {S : Bag V}

theorem advance_first (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : 6 ≤ r)
    (hz : z = 2^i.val*(2*n)) (hn : 100 ≤ 2*n)
    (hc : Fintype.card J * (2*n) = k)
    (ht : ∀ j, Track (D j) (E j) (F j) W p z (f j) (2*n) i.val)
    (hy : Recent G Z i.val) (hP : Distribution S P) (hS : ∀ j, Small σ (P j) 2)
    (hspace : ∀ j x, (F j).degree x + (row σ (P j) x).card ≤ 2*(2*n)) :
    ∃ (T' U' : SimpleGraph V) (Z' : Finset V) (C : J × Bool → SimpleGraph V)
      (P' : J × Bool → Bag V), Distribution S P' ∧
      Books G H L M X A μ N (s+2/log p^3) T' U' (W ∪ Z') C ∧
      Fintype.card (J × Bool) * n = k ∧ Recent G Z' (i.val+1) ∧
      ∀ j, Track (D j.1) (E j.1) (C j) W p z (f j.1) n (i.val+1) ∧
        Separate σ (P' j) ∧ ∀ x, (C j).degree x + (row σ (P' j) x).card ≤ 2*n := by
  let R := fun j => request (F j) (targets (D j) (E j) W p) (f j) i
  have hh (j S) (htight : Tight σ (P j) (F j) (R j) (2*n) S) :=
    many (ht j) hp hz hn ((b.sub j).trans h.ranks.sub) hy (hS j) htight
  obtain ⟨B,hb,hμ,ho,hb',hs⟩ := strike b h hd hp hr hh
  choose C t hC hC' using fun j => first (ht j) hz sdiff_le (hspace j) (hS j) (hs j)
  have he := b.step h (b.eligible h) (clean_mem F _) hb hμ ho hC
  rw [union_assoc] at he
  refine ⟨_,_,_,_,_,hP.map (fun j => distribute (P j) (t j)),he,?_,recent_add hy hb',fun j => hC' _ j.2⟩
  rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hc]

end

end LinearArboricity.Payment.Prime.Marked
