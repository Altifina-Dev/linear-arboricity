import LinearArboricity.History

/-! The distance tests are made in the original regular graph.
After the split, restricted balls only lose outgoing edges. -/
open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

variable {A : Finset (SimpleGraph V)} {D W : SimpleGraph V} {v : V}
    {junk : Finset V → V → V → Bool × Bool}

variable {G₀ : SimpleGraph V}

theorem smaller_ball (sub : G ≤ G₀) (x : V) (r : ℕ) :
    Body.ball G x r ⊆ Body.ball G₀ x r := by
  intro v hv
  obtain ⟨p,hp⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _,p.map (.ofLE sub),by rwa [Walk.length_map]⟩

theorem Ranks.smaller (h : Ranks G₀ H d a) (sub : G ≤ G₀) (hh : H ≤ G) :
    Ranks G H d a := by
  refine ⟨fun v => (degree_le_of_le sub).trans (h.degree v),hh,?_,?_⟩
  · intro x v hv y hy
    exact h.distinct x v (smaller_ball sub x _ hv) y (smaller_ball sub x _ hy)
  · intro x v hv
    apply lt_of_le_of_lt _ (h.few x v (smaller_ball sub x _ hv))
    apply Nat.cast_le.mpr
    apply card_le_card
    exact filter_subset_filter _ (inter_subset_inter (Subset.refl _) (smaller_ball sub _ _))

theorem Branch.smaller (h : Branch G₀ H N U X d k l m a o T E) (sub : G ≤ G₀) :
    Branch G H N U X d k l m a o T E := by
  refine ⟨h.set,h.kernel,h.directed,h.quota,h.outside,h.allowed,h.degree,?_,h.neighbors⟩
  intro p
  apply le_trans _ (h.orient p)
  apply Nat.cast_le.mpr
  apply card_le_card
  letI : DecidableEq (Sym2 V) := rankDec
  intro e he
  obtain ⟨ho,hm⟩ := mem_inter.mp he
  obtain ⟨hp,y,hy,hw⟩ := mem_out.mp ho
  exact mem_inter.mpr ⟨mem_out.mpr ⟨smaller_ball sub _ _ hp,y,smaller_ball sub _ _ hy,hw⟩,hm⟩

theorem smaller_receiver (h : Transfer.Receiver G₀ L N X) (sub : L ⊔ N ≤ G) :
    Transfer.Receiver G L N X :=
  ⟨sub,h.linear,h.spanning,h.separate,h.matching,h.clear⟩

omit [Fintype C] [Fintype J] in
theorem RecordDivision.smaller
    (h : RecordDivision G₀ H L N X U T E o a d k u l m c μ w P B Z)
    (sub : G ≤ G₀) (hh : H ≤ G) (he : E ⊆ kernelSet H U)
    (hs : enlarge L N B ⊔ remain N B ≤ G) :
    RecordDivision G H L N X U T E o a d k u l m c μ w P B Z := by
  refine ⟨?_,h.kernel,smaller_receiver h.receiver hs,h.fresh,h.measure,?_,h.divide,h.counts⟩
  · have ha := h.eligible
    refine ⟨fun v => (degree_le_of_le sub).trans (ha.degree v),ha.matching,?_,ha.clean,ha.free⟩
    intro e hem
    exact edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp (he (h.kernel hem))).1)
  · intro e hb f hf hnear
    apply h.separated e hb f hf
    obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hnear
    obtain ⟨y,hy,hf'⟩ := mem_biUnion.mp hx'
    exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,smaller_ball sub x _ hy,hf'⟩⟩

variable {L' N' : SimpleGraph V} {X' : Finset V} {R : Finset (Sym2 V)}
    {F : Fin ks.length → Finset (Sym2 V)}

omit [Fintype C] [Fintype J] in
theorem History.smaller (h : History G₀ H U d m a o cat μ w L N X l k ks s T E L' N' X' R F)
    (sub : G ≤ G₀) (hh : H ≤ G) (hs : L' ⊔ N' ≤ G) :
    History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F := by
  induction h with
  | stop lo hi h hr =>
    exact .stop lo hi (h.smaller sub) (smaller_receiver hr hs)
  | @step L N X l k u ks s T E P B Y L' N' X' R F split h hr div group tail ih =>
    have hv := tail.final.2.2.2.trans hs
    have hu := hv
    rw [div.eligible.expand L B] at hu
    have hl : L ⊔ N ≤ G :=
      (sup_le (le_sup_left.trans le_sup_right) le_sup_left).trans hu
    exact .step split (h.smaller sub) (smaller_receiver hr hl)
      (div.smaller sub hh h.kernel hv) (group.smaller sub) (ih hs)

end LinearArboricity.Splitting
