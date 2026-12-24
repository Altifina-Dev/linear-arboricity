import LinearArboricity.FullPrimeContext

/-! The three scheduled transfers below the separation threshold.
The first also separates all socket classes. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {J : Type u} [Fintype J] {F : J → SimpleGraph V} {R : J → V → Finset V}

lemma Books.local_disjoint (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a)
    (i j : Site F R n) (e : Sym2 V) (hi : e ∈ test F R n Y i)
    (hj : e ∈ test F R n Y j) : i = j := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  obtain ⟨i,S,hS⟩ := i
  obtain ⟨j,W,hW⟩ := j
  have ha : (Cycles.keep (F i) (· ∈ S \ Y)).Adj x y := mem_edgeFinset.mp hi
  have hb : (Cycles.keep (F j) (· ∈ W \ Y)).Adj x y := mem_edgeFinset.mp hj
  have he := b.unique_in h i j s(x,y) ha.1 hb.1
  subst j
  have hh := hS.unique hW (mem_sdiff.mp ha.2.1).1 (mem_sdiff.mp hb.2.1).1
  subst W
  rfl

theorem Books.local_strike (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : 6 ≤ r)
    (hh : ∀ i W, Tight (F i) (R i) n W →
      (p^Transfer.r0)^12 ≤ (candidates (F i) W Y).card) :
    ∃ B : Finset ↥(clean F Y), Transfer.Receiver G (Transfer.enlarge T U B)
      (Transfer.remain U B) (Y ∪ Transfer.blocked U B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked U B, μ j v ≤ 2/log p^3 * N j) ∧
      Loss Y (Y ∪ Transfer.blocked U B) A (1/log p^3) ∧
      Recent G (Transfer.blocked U B) 1 ∧
      ∀ i W, Minimal (F i) (R i) n W →
        ∃ e ∈ candidates (F i) W Y, e ∉ (F i \ Transfer.moved B).edgeSet := by
  have he := b.available h
  obtain ⟨B,hb,_,hμ,ho,hb',_,_,hh'⟩ := hit_components_prime hd h.scale h.previous hp
    b.receiver he (h.promote hp hr) (A := test F R n Y) (test_sub Y)
      (fun i => hh _ _ i.2.property.1) (b.local_disjoint h)
  refine ⟨B,hb,hμ,ho,hh',?_⟩
  intro i W hW
  obtain ⟨e,hi,hj⟩ := hb' ⟨i,W,hW⟩
  refine ⟨e.val,hj,?_⟩
  rw [edgeSet_sdiff,Set.mem_diff]
  exact fun hv => hv.2 ((Books.moved_iff he _).mpr ⟨e,hi,rfl⟩)

end LinearArboricity.Payment.Prime


namespace LinearArboricity.Payment.Prime.Marked

open Separation Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {J : Type u} [Fintype J] {F : J → SimpleGraph V} {R : J → V → Finset V}

variable {σ : Spec V} {Z : J → Bag V}

lemma local_disjoint (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a)
    (i j : Site σ Z F R n) (e : Sym2 V) (hi : e ∈ test σ Z F R n Y i)
    (hj : e ∈ test σ Z F R n Y j) : i = j := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  obtain ⟨i,S,hS⟩ := i
  obtain ⟨j,W,hW⟩ := j
  have ha : (Cycles.keep (F i) (· ∈ S \ Y)).Adj x y := mem_edgeFinset.mp hi
  have hb : (Cycles.keep (F j) (· ∈ W \ Y)).Adj x y := mem_edgeFinset.mp hj
  have he := b.unique_in h i j s(x,y) ha.1 hb.1
  subst j
  have hh := hS.unique hW (mem_sdiff.mp ha.2.1).1 (mem_sdiff.mp hb.2.1).1
  subst W
  rfl

theorem local_strike (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : 6 ≤ r)
    (hh : ∀ i W, Tight σ (Z i) (F i) (R i) n W →
      (p^Transfer.r0)^12 ≤ (candidates (F i) W Y).card) :
    ∃ B : Finset ↥(clean F Y), Transfer.Receiver G (Transfer.enlarge T U B)
      (Transfer.remain U B) (Y ∪ Transfer.blocked U B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked U B, μ j v ≤ 2/log p^3 * N j) ∧
      Loss Y (Y ∪ Transfer.blocked U B) A (1/log p^3) ∧
      Recent G (Transfer.blocked U B) 1 ∧
      ∀ i W, Minimal σ (Z i) (F i) (R i) n W →
        ∃ e ∈ candidates (F i) W Y, e ∉ (F i \ Transfer.moved B).edgeSet := by
  have he := b.available h
  obtain ⟨B,hb,_,hμ,ho,hb',_,_,hh'⟩ := hit_components_prime hd h.scale h.previous hp
    b.receiver he (h.promote hp hr) (A := test σ Z F R n Y) (test_sub Y)
      (fun i => hh _ _ i.2.property.1) (local_disjoint b h)
  refine ⟨B,hb,hμ,ho,hh',?_⟩
  intro i W hW
  obtain ⟨e,hi,hj⟩ := hb' ⟨i,W,hW⟩
  refine ⟨e.val,hj,?_⟩
  rw [edgeSet_sdiff,Set.mem_diff]
  exact fun hv => hv.2 ((Books.moved_iff he _).mpr ⟨e,hi,rfl⟩)


open Terminal

section

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {P : J → Bag V} {σ : Spec V} {S : Bag V}

theorem local_advance_first (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Context G H L M X A μ N d p k η a)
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
  obtain ⟨B,hb,hμ,ho,hb',hs⟩ := local_strike b h hd hp hr hh
  choose C t hC hC' using fun j => first (ht j) hz sdiff_le (hspace j) (hS j) (hs j)
  have he := b.add_level h (b.available h) (clean_mem F _) hb hμ ho hC
  rw [union_assoc] at he
  refine ⟨_,_,_,_,_,hP.map (fun j => distribute (P j) (t j)),he,?_,recent_add hy hb',fun j => hC' _ j.2⟩
  rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hc]

end

section
variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {σ : Spec V} {S : Bag V} {P : J → Bag V}

theorem local_advance (b : Books G H L M X A μ N s T U (W ∪ Z) F)
    (h : Context G H L M X A μ N d p k η a)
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
  obtain ⟨B,hb,hμ,ho,hb',hs⟩ := b.local_strike h hd hp hr hh
  choose C hC hC' using fun j => (ht j).divide hz sdiff_le (hs j)
  have he := b.add_level h (b.available h) (clean_mem F _) hb hμ ho hC
  rw [union_assoc] at he
  obtain ⟨P',hP',hR'⟩ := hR.branch (C := C) hP
    (Q := fun j => F j \ Transfer.moved B)
    (fun _ => sdiff_le) (fun j b => (hC' j b).degree) hC
  refine ⟨_,_,_,_,P',hP',hR',he,?_,recent_add hy hb',fun j => hC' _ j.2⟩
  rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hc]


end

end LinearArboricity.Payment.Prime.Marked
