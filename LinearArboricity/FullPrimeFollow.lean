import LinearArboricity.FullPrimeFirst

/-! Once separated, sockets within an ancestor need only be
allocated into its descendants' remaining degree capacity. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Separation Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {σ : Spec V} {S : Bag V} {P : J → Bag V}

def Reserve {J : Type*} (σ : Spec V) (P : J → Bag V) (F : J → SimpleGraph V) (n : ℕ) :=
  ∀ j, Separate σ (P j) ∧ ∀ x, (F j).degree x + (row σ (P j) x).card ≤ 2*n

lemma count_degree (H : SimpleGraph V) (x : V) :
    ∑ y, Payment.count H s(x,y) = H.degree x := by
  have he : H.neighborFinset x = univ.filter (fun y => H.Adj x y) := by ext; simp
  rw [← card_neighborFinset_eq_degree,he,card_filter]
  exact sum_congr rfl fun y _ => by by_cases h : H.Adj x y <;> simp [count,Splitting.tick,h]

lemma fill_two {C : Bool → SimpleGraph V} (hs : Separate σ S)
    (hd : ∀ x, H.degree x + (row σ S x).card ≤ 2*(2*n))
    (hf : ∀ i x, (C i).degree x ≤ 2*n)
    (hc : ∀ e, Payment.count H e = Payment.count (C false) e + Payment.count (C true) e) :
    ∃ R : Bool → Bag V, Distribution S R ∧ Reserve σ R C n := by
  have hg (x) : (row σ S x).card ≤ ∑ j, (2*n - (C j).degree x) := by
    have hh := sum_congr (show (univ : Finset V) = univ from rfl) (fun y _ => hc s(x,y))
    rw [sum_add_distrib,count_degree,count_degree,count_degree] at hh
    rw [Fintype.sum_bool]
    have := hd x
    omega
  obtain ⟨R,hR,hr,hr'⟩ := Sockets.fill (f := fun i x => 2*n - (C i).degree x) hs hg
  refine ⟨R,hR,fun j => ⟨hr j,fun x => ?_⟩⟩
  have := hr' j x
  have := hf j x
  omega

omit [Fintype J] in
lemma Reserve.branch {Q : J → SimpleGraph V} {C : J → Bool → SimpleGraph V}
    (h : Reserve σ P F (2*n)) (hP : Distribution S P) (hq : ∀ j, Q j ≤ F j)
    (hf : ∀ j i x, (C j i).degree x ≤ 2*n)
    (hc : ∀ j e, Payment.count (Q j) e = Payment.count (C j false) e + Payment.count (C j true) e) :
    ∃ P' : J × Bool → Bag V, Distribution S P' ∧
      Reserve σ P' (fun j => C j.1 j.2) n := by
  choose R hR hr using fun j => fill_two (H := Q j) (h j).1
    (fun x => (Nat.add_le_add_right (degree_le_of_le (hq j)) _).trans ((h j).2 x)) (hf j) (hc j)
  exact ⟨_,hP.map hR,fun j => hr _ j.2⟩

theorem advance (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : 6 ≤ r)
    (hz : z = 2^i.val*(2*n)) (hn : 100 ≤ 2*n)
    (hc : Fintype.card J * (2*n) = k)
    (ht : ∀ j, Track (D j) (E j) (F j) W p z (f j) (2*n) i.val)
    (hy : Recent G Z i.val) (hP : Distribution S P)
    (hR : Reserve σ P F (2*n)) :
    ∃ (T' U' : SimpleGraph V) (Z' : Finset V) (C : J × Bool → SimpleGraph V)
      (P' : J × Bool → Bag V), Distribution S P' ∧ Reserve σ P' C n ∧
      Books G H L M X A μ N (s+2/log p^3) T' U' (W ∪ Z') C ∧
      Fintype.card (J × Bool) * n = k ∧ Recent G Z' (i.val+1) ∧
      ∀ j, Track (D j.1) (E j.1) (C j) W p z (f j.1) n (i.val+1) := by
  let R := fun j => request (F j) (targets (D j) (E j) W p) (f j) i
  have hh (j S) (hS : Prime.Tight (F j) (R j) (2*n) S) :=
    (ht j).many hp hz hn ((b.sub j).trans h.ranks.sub) hy hS
  obtain ⟨B,hb,hμ,ho,hb',hs⟩ := b.strike h hd hp hr hh
  choose C hC hC' using fun j => (ht j).divide hz sdiff_le (hs j)
  have he := b.step h (b.eligible h) (clean_mem F _) hb hμ ho hC
  rw [union_assoc] at he
  obtain ⟨P',hP',hR'⟩ := hR.branch (C := C) hP
    (Q := fun j => F j \ Transfer.moved B)
    (fun _ => sdiff_le) (fun j b => (hC' j b).degree) hC
  refine ⟨_,_,_,_,P',hP',hR',he,?_,recent_add hy hb',fun j => hC' _ j.2⟩
  rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hc]


end LinearArboricity.Payment.Prime.Marked
