import LinearArboricity.FullLineChoice

/-! Composition with the simultaneous transfer and the correction
of the fractional degrees. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Potential

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable {l : Labels U J I V}
    {T E S : I → Bag V} {M : Bag V} {σ : Spec V} {u₀ : Dir V}
    {o : I → V → V → Bool} {c : I → V → V → C}
    {k : ℕ} {f : I → Sym2 V → ℝ} {z : Arc V I U → ℤ}

open Payment Fragments Scale

variable {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}
open SimpleGraph

variable {G H : SimpleGraph V} {R : Finset V} {r : V → V → ℕ} {P : Finset (Sym2 V)}
    {Z : Finset ↥P} {g y : ℕ} {m : ℝ}

open Transfer Protect

variable {L N : SimpleGraph V} {W : Type*} [Fintype W]
    {μ : W → V → ℝ} {ν : W → ℝ} {u : ℕ}

variable {m₀ : J → V → ℕ} {a₀ : ℝ} {l₀ : ℕ}

theorem certified (h : Subjects D d q t) (hk : 1 ≤ k)
    (hc : Fintype.card I * (2*(k:ℝ)) = K)
    (hr : Room (pile l) D (2*k))
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*(2*k)*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) (hs : ∀ i, E i ⊆ T i)
    (hq : Safe σ u₀ S l T o (2*k)) (ho : ∀ i, DirectedSet (T i) (o i))
    (he : ∀ i, E i ⊆ kernelSet H R)
    (hz : ∀ i, Certified G H d r (E i) (lifted R (o i) H (E i))
      original X (kernelDegree R (o i) H (E i)) g y m (2*k) (1/2) Z)
    (hm : ∀ i e, e ∈ T i → e ∈ Z.image Subtype.val → e ∈ E i) (c : I → V → V → C) :
    ∃ Y w, ∃ (p₁ : I → Dir V),
      (∀ i, Evenly σ (S i) u₀ (1/2) (p₁ i)) ∧
      Safe σ u₀ (children S p₁) (l.branch w) Y (o ∘ Prod.fst) k ∧ Split G H R X r T E o c D l q t m d k n g y Z Y w := by
  unfold Certified at hz
  choose f u hf hu using hz
  have hh (i : I) := flow_of_values (he i) ((ho i).sub (hs i))
    (show (0:ℝ) ≤ 1/2 ∧ 1/2 ≤ 1 by norm_num) (hf i)
  obtain ⟨Y,w,p₁,he₁,hs₁,hw',hy,ha⟩ := Line.choose h hk hc X hr hw hn hs hq hh hm c
  refine ⟨Y,w,p₁,he₁,hs₁,hw',hy,fun i => (ha i).1,?_,?_⟩
  · intro i b
    obtain ⟨_,_,hb⟩ := (ha i).2
    exact (hb b).2
  · intro i b
    obtain ⟨z,hd,hz⟩ := (ha i).2
    rw [(hz b).1]
    exact hu i _ b (takes_of_decides hd b)

theorem split_level (h : Subjects D d q t) (hk : 1 ≤ k)
    (hc : Fintype.card I * (2*(k:ℝ)) = K)
    (hr : Room (pile l) D (2*k))
    (hw : ∀ i j, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*(2*k)*Body.weight d (D j).J)
    (hn : (n : ℝ) ≤ L2 d^25) (hs : ∀ i, E i ⊆ T i)
    (hq : Safe σ u₀ S l T o (2*k)) (ho : ∀ i, DirectedSet (T i) (o i))
    (he : ∀ i, E i ⊆ kernelSet H R)
    (hρ : Ranks G H d r) (hd : Transfer.Large u d) (hu : LargeWalk d)
    (hg : g ≤ girth d) (hm : 0 < m)
    (hx : Transfer.Receiver G L N X)
    (ha : ∀ i, Active G H N d r X g y m (2*k) (coarsePacket R (o i) H (E i)))
    (unique : ∀ i j e, e ∈ T i → e ∈ T j → i = j)
    (protect : Measures μ ν u d) (c : I → V → V → C) :
    ∃ (P : Finset (Sym2 V)) (Z : Finset ↥P), ∃ Y w, ∃ (p₁ : I → Dir V),
      (∀ i, Evenly σ (S i) u₀ (1/2) (p₁ i)) ∧
      Safe σ u₀ (children S p₁) (l.branch w) Y (o ∘ Prod.fst) k ∧
      Eligible G N P d ∧ (∀ e ∈ P, ∃ i, e ∈ E i) ∧
      Transfer.Receiver G (enlarge L N Z) (remain N Z) (X ∪ Transfer.blocked N Z) ∧
      Disjoint X (Transfer.blocked N Z) ∧
      (∀ j, ∑ v ∈ Transfer.blocked N Z, μ j v ≤ 2 / Real.log d ^ 3 * ν j) ∧
      (∀ e ∈ Z, ∀ e' ∈ Z, e' ∈ near G P e → e' = e) ∧
      Split G H R X r T E o c D l q t m d k n g y Z Y w := by
  let Q := fun i => coarsePacket R (o i) H (E i)
  have hp : (0:ℝ) < 2*k := by positivity
  obtain ⟨P,Z,hel,hP,hx',hb,hμ,hn',hz⟩ :=
    split_packets (q := Q) (α := 1/2) hρ hd hu h.large hg hm hp (by norm_num)
      (by norm_num) hx ha (fun i j e a b => unique i j e (hs _ a) (hs _ b)) protect
  have hh (i : I) (e) (ht : e ∈ T i) (hZ : e ∈ Z.image Subtype.val) : e ∈ E i := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hZ
    obtain ⟨j,hj⟩ := hP _ e.property
    obtain rfl := unique i j _ ht (hs j hj)
    exact hj
  obtain ⟨Y,w,p₁,he₁,hs₁,hY⟩ := Line.certified h hk hc hr hw hn hs hq ho he hz hh c
  exact ⟨P,Z,Y,w,p₁,he₁,hs₁,hel,hP,hx',hb,hμ,hn',hY⟩


end LinearArboricity.Sockets.Line
