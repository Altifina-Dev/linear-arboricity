import LinearArboricity.ChannelData

/-! Running a whole directed level with the additional protected
measures for the current groups. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

variable {T E : I → Finset (Sym2 V)} {o : I → V → V → Bool}
    {M : Finset (Sym2 V)} {c : I → V → V → C}
    {k : ℕ}

open Potential
open Payment Fragments Scale

variable {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}

open SimpleGraph

variable {G H : SimpleGraph V} {R : Finset V} {r : V → V → ℕ} {P : Finset (Sym2 V)}
    {Z : Finset ↥P} {g y : ℕ} {m : ℝ}

open Transfer Protect

variable {L N : SimpleGraph V} {W : Type*} [Fintype W]
    {μ : W → V → ℝ} {ν : W → ℝ} {u : ℕ}

variable {m₀ : J → V → ℕ} {a₀ : ℝ} {l₀ : ℕ}

theorem Data.advance (p : Data D m₀ d n q t l (2*k) l₀ X a₀ T o)
    (s : Source D m₀ d) (h : Subjects D d q t) (hk : 1 ≤ k)
    (hl : (l₀:ℝ) ≤ L2 d ^ 2)
    (hn : (n : ℝ) ≤ L2 d^25) (hs : ∀ i, E i ⊆ T i)
    (ho : ∀ i, DirectedSet (T i) (o i))
    (he : ∀ i, E i ⊆ kernelSet H R)
    (hρ : Ranks G H d r) (hd : Transfer.Large 7 d) (hu : LargeWalk d)
    (hg : g ≤ girth d) (hm : 0 < m)
    (hx : Transfer.Receiver G L N X)
    (ha : ∀ i, Active G H N d r X g y m (2*k) (coarsePacket R (o i) H (E i)))
    (unique : ∀ i j e, e ∈ T i → e ∈ T j → i = j)
    (protect : Measures μ ν 6 d) (c : I → V → V → C) :
    ∃ (P : Finset (Sym2 V)) (Z : Finset ↥P), ∃ Y w,
      Eligible G N P d ∧ (∀ e ∈ P, ∃ i, e ∈ E i) ∧
      Transfer.Receiver G (enlarge L N Z) (remain N Z) (X ∪ Transfer.blocked N Z) ∧
      Disjoint X (Transfer.blocked N Z) ∧
      (∀ j, ∑ v ∈ Transfer.blocked N Z, μ j v ≤ 2 / Real.log d ^ 3 * ν j) ∧
      (∀ e ∈ Z, ∀ e' ∈ Z, e' ∈ near G P e → e' = e) ∧
      Split G H R X r T E o c D l q t m d k n g y Z Y w ∧
      Data D m₀ d n q t (l.branch w) k (l₀+1) (X ∪ Transfer.blocked N Z) a₀
        Y (o ∘ Prod.fst) := by
  obtain ⟨hr,hw,hm'⟩ := p.ready s h hl
  have hc := p.tests.book.cost
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr hw hm' hc
  have hp := protect.combine hm' (by exact_mod_cast hd.two)
  obtain ⟨P,Z,Y,w,hel,hP,hx',hb,hμ,hn',hz⟩ :=
    split_level h hk hc hr hw hn hs p.fits ho he hρ hd hu hg hm hx ha unique hp c
  refine ⟨P,Z,Y,w,hel,hP,hx',hb,fun j => hμ (Sum.inl j),hn',hz,
    p.child s h hz.tags hz.capacity subset_union_left ?_⟩
  intro j i
  have he : (X ∪ Transfer.blocked N Z) \ X = Transfer.blocked N Z := by
    ext x
    have hh : x ∈ X → x ∉ Transfer.blocked N Z := fun hy => disjoint_left.mp hb hy
    simp only [mem_sdiff,mem_union]
    tauto
  rw [he]
  exact hμ (Sum.inr (j,i))

end LinearArboricity.Channel
