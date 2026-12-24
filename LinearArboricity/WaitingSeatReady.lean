import LinearArboricity.WaitingSeatBoard

/-! The terminal choice of signs for a balanced group of positions.
The input graph can be the disjoint union of the real groups. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Scale Transfer Sequence Directions Trace Signs LocalLemma Sampling Links

universe u

variable {V A H : Type u} {J I : Type*} [Fintype V] [Fintype A] [Fintype H]
    [Fintype I] [Fintype J] {G : SimpleGraph V} {s : Sym2 V → Bool}
    {d K k : ℕ} {S : Slots G s} {y : V → Bool} {pos : I → Position V A}
    {node : I → Option H} {coeff : I → Bool} {P : H → J} {w : J → ℝ}
    {label : Piece V A → Label (Piece V A)} {sign : Piece V A → Bool}

def assign (pos : I → Position V A) (coeff : I → Bool) (i : I) := coeff i == (pos i).2

noncomputable def targetKey (S : Slots G s) (y : V → Bool) (pos : I → Position V A) :=
  fun i => S.key y (pos i).1

abbrev reversal (S : Slots G s) (y : V → Bool) (pos : I → Position V A)
    (node : I → Option H) (coeff : I → Bool) (P : H → J) (w : J → ℝ) (k d : ℕ)
    (label : Piece V A → Label (Piece V A)) (sign : Piece V A → Bool) :=
  Positions node (assign pos coeff) (S.targetKey y pos) P w k d G (S.piece y A) Bool label sign

structure Ready (S : Slots G s) (y : V → Bool) (pos : I → Position V A)
    (node : I → Option H) (coeff : I → Bool) (P : H → J) (w : J → ℝ) (k d : ℕ)
    (label : Piece V A → Label (Piece V A)) (sign : Piece V A → Bool) : Prop where
  plan : reversal S y pos node coeff P w k d label sign
  capacity : ∀ e, (univ.filter fun i => S.key y (pos i).1 = e).card ≤ 2
  tests : DirectTests fair (fun x => ∀ c, Girth
    ((S.fragmentBoard y label sign).graph x c) (d^5)) (traceCost d) (d^5)

theorem ready [Nonempty J] [Nonempty V] (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hdeg : ∀ v, G.degree v ≤ 4) (hg : Girth G (blockSize d 1000))
    (hu : ∀ v, (atHub node v).card ≤ d^K)
    (hs : ∀ v, ∑ i ∈ atHub node v, value (coeff i)*value (pos i).2 = 0)
    (hw : ∀ j, 0 ≤ w j) (hP : ∀ j, (univ.filter fun v => P v = j).card ≤ k)
    (hu' : ∀ v, ((atHub node v).card:ℝ) ≤ 2*w (P v))
    (hi : Function.Injective pos) (hf : ∀ i, S.MateFree y (pos i))
    (hc : Clear G (S.rule le_rfl) y (blockSize d 500) (d^(r0*12)))
    (hb : ∀ Q : Sequence G, Q.len = d^(r0*12) → ¬ Q.passage (S.rule le_rfl) y) :
    ∃ label sign, Ready S y pos node coeff P w k d label sign := by
  have hr : 0 < d^(r0*12) := pow_pos (by have := hd.cover.degree; omega) _
  obtain ⟨R,hr,hp,hy⟩ := hc.raw (B := S.board le_rfl y) hr hb
    (fun _ _ _ h x c => different (S := S) (hs := le_rfl) (y := y) h x c)
  let R' := remap (fun _ => (false,∅)) (fun _ => true) R hr (A := A)
  let route : Routes G (S.piece y A) (d^(r0*12)) := ⟨R'.route,R'.short,R'.holds⟩
  have hh (v) : ∑ i ∈ atHub node v, value (assign pos coeff i) = 0 := by
    simpa only [assign,val_eq] using hs v
  obtain ⟨label,sign,c⟩ := Links.positions (key := S.targetKey y pos) Bool hd hk hdeg route
    hu hh hw hP hu' (by
      intro e
      refine le_trans (card_le_card ?_) (key_card R hr hp hy hi hf e)
      intro i hi
      simp only [mem_filter,targetKey] at hi ⊢
      exact hi) hg
  exact ⟨label,sign,c,key_card R hr hp hy hi hf,c.tests _ (remap label sign R hr) rfl (fun _ _ => rfl)⟩

omit [Fintype J] in
lemma Ready.cost (h : Ready S y pos node coeff P w k d label sign)
    (x : Label (Piece V A) → Bool) (j : J) :
    ∑ v ∈ univ.filter (fun v => P v = j),
      |∑ i ∈ atHub node v, value (coeff i)*value (S.colour y label sign x (pos i))| ≤
        2*(Links.fee k (d^3) (blockSize d 50) (w j) (hubThreshold d):ℤ) := by
  refine le_trans (le_of_eq ?_) (h.plan.cost j x)
  refine sum_congr rfl fun v _ => congrArg abs (sum_congr rfl fun i _ => ?_)
  simp only [colour,tag,bit,targetKey,assign,val_eq]
  ring

omit [Fintype A] in
lemma make (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (x : Label (Piece V A) → Bool)
    (hg : ∀ c, Girth ((S.fragmentBoard y label sign).graph x c) (d^5)) :
    Children G (target d) ((S.fragmentBoard y label sign).graph x) := by
  obtain ⟨h,h'⟩ := S.partitions le_rfl (selected label sign x) y
  refine ⟨by rw [children,children]; exact h,by rw [children,children]; exact h',?_,?_⟩
  · intro c v
    rw [children]
    exact S.bound le_rfl _ y c v
  · exact fun c v q hq => lt_of_le_of_lt (powers hd hk).2.2.2 (hg c v q hq)

end LinearArboricity.Terminal.Free.Slots
