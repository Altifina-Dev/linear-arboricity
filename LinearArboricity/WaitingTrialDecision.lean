import LinearArboricity.WaitingTrialOther

/-! A common choice for the terminal girth exclusions and all
physical tag tests. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots Fragments TagTest

universe u

variable {V U A J W : Type u} {I : Type*} [Fintype V] [Fintype I] [Fintype U]
    [Fintype W] [Fintype J] {L : W → SimpleGraph V} {T Z : Finset (W × V)}
    {p : W × V → W × V → Bool} {Q : Finset (Option U)} {D : Input (W × V) I U}
    {s : Sym2 (W × V) → Bool} {S : Free.Slots (sheets L) s} {y : W × V → Bool}
    {pos : D.Choice (sheets L) T p Q → Position (W × V) (Extra Q)}
    {d K k : ℕ} {P : U → J} {w : J → ℝ} {M : Finset (Sym2 V)} {B : Finset ↥M}
    {label : Piece (W × V) (Extra Q) → Label (Piece (W × V) (Extra Q))}
    {sign : Piece (W × V) (Extra Q) → Bool} {group : U → W}
    {tags : J → W → V → Finset I} {large : J → Prop}
    {β ε q t : ℝ} {G F : SimpleGraph V} {task : J → Payment.Task V k}
    {score : A → ↥T → ℝ} {sample : A → Finset ↥T}

abbrev Names (W V : Type*) (Q : Finset (Option U)) := Label (Piece (W × V) (Extra Q))

structure Result (L : W → SimpleGraph V) (D : Input (W × V) I U) (tags : J → W → V → Finset I)
    (p : W × V → W × V → Bool) (P : U → J) (w : J → ℝ) (Z : Finset (W × V)) (Q : Finset (Option U))
    (d k : ℕ) (q t β ε : ℝ) (task : J → Payment.Task V k) (X : Finset V)
    (C : W → Bool → SimpleGraph V) (z : I → Bool) : Prop where
  children : ∀ i, Free.Children (L i) (Free.target d) (C i)
  capacity : ∀ i v c, (C i c).degree v +
    (univ.filter fun a => (D.place a).1 = (i,v) ∧ z a = c).card ≤ 2
  paired : ∀ i j, (D.place i).1 ∈ Z → D.place i = D.place j → z i = z j → i = j
  separate : ∀ a i v u, (D.place a).1 = (i,v) → (i,v) ∈ Z → (C i (z a)).Adj v u →
    p (i,v) (i,u) ≠ (D.place a).2
  cost : ∀ j, (D.sideLoss P z j : ℝ) ≤ feeBound P w k d β ε j
  tests : ∃ (name : I → Names W V Q) (bit : I → Bool) (x : Names W V Q → Bool),
    LevelTests task d q t 2 X tags name bit x ∧ ∀ i, z i = (x (name i) == bit i)

theorem Groups.choose (g : Groups D tags P group large)
    (h : (D.pad (sheets L) T p).Placement Z p Q S pos)
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hc : Fintype.card W * (2:ℝ) = k) (hp : 0 < (k : ℝ))
    (hm : (K:ℝ) ≤ Scale.L2 d ^ 2000)
    (ht : ∀ j i v, v ∉ Body.verts (task j).J → tags j i v = ∅)
    (hz : Subjects task d q t) (X : Finset V)
    (Test : (I → Bool) → Prop)
    (hTest : ∀ (name : I → Names W V Q) (bit : I → Bool),
      Law tags name 2 k (lastCap d large) ((d:ℝ)^K) →
      Checked d (fun x => Test (fun i => x (name i) == bit i)))
    (he : Transfer.Eligible G F M d)
    (ha : Awards T score sample P β ε Z Q) (hy : ∀ v ∈ Z, y v = false)
    (hr : Ready (S.restrict (after_le (sheets L) (Sym2.map Prod.snd) B)) y
      (shuffle y ∘ pos) ((D.pad (sheets L) T p).outlet Q)
      ((D.pad (sheets L) T p).coeff Q) P w k d label sign) :
    ∃ C z, Test z ∧ Result (fun i => L i \ moved B) D tags p P w Z Q d k q t β ε task X C z := by
  have hh := g.law h hd hk hc hp hr
  let f := D.original (sheets L) T p Q
  let hs := after_le (sheets L) (Sym2.map Prod.snd) B
  let S' := S.restrict hs
  let bits := fun i => S'.bit y sign (shuffle y (pos (f i)))
  have hb (j) : lastCap d large j ≤ Scale.L2 d ^ 600 + 2 := by
    unfold lastCap
    split
    · exact le_add_of_nonneg_left (pow_nonneg hz.large.regular.pos.le _)
    · exact le_rfl
  have hm' := hh.regime hz hb (by positivity) (width_power hz.large hm)
  obtain ⟨x,hx,htest,hg⟩ := hh.joint hz X bits hb hm' ht (hTest _ bits hh) hr.tests
    ((traceCost_le hd hk).trans (trace_bound hd.log)) (by simp)
  have hc' := make hd hk x hg
  let C := (S'.fragmentBoard y label sign).graph x
  let z := fun i => S'.colour y label sign x (shuffle y (pos (f i)))
  refine ⟨fun i c => slice (C c) i,z,htest,fun i => slice_children he hc' i,?_,?_,?_,?_,?_⟩
  · intro i v c
    refine le_trans (Nat.add_le_add (slice_degree _ _ _) ?_)
      (h.fits hs label sign x y (i,v) c)
    refine le_of_eq (congrArg Finset.card ?_)
    apply congrArg (fun h => @Finset.filter I _ h univ)
    exact Subsingleton.elim _ _
  · exact fun _ _ hi heq => h.paired hs label sign x hy hi heq
  · intro a i v u hv hi hu
    have hu' : (C (z a)).Adj (D.place a).1 (i,u) := hv ▸ (show (C (z a)).Adj (i,v) (i,u) from hu)
    have hh := h.real_other hs label sign x hy (i := a) (hv ▸ hi) (c := z a) rfl hu'
    rwa [hv] at hh
  · exact ha.cost hr x
  · exact ⟨_,_,x,hx,fun _ => rfl⟩

end LinearArboricity.Terminal.Project
