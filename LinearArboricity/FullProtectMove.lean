import LinearArboricity.FullProtectDescent
import LinearArboricity.FullScopeMove

/-! Record the actual pairs and their relation to each parent.
No vertices become blocked above the split of the pairs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Sockets

variable {σ : Spec V} {S : Bag V}


namespace Activated

variable {R : I → Bag V}

variable {E : Type*} {μ : E → V → ℝ} {M : E → ℝ}

/-- The protected cost-two groups map to the specified earlier groups. -/
def Protected (D : b.Tasks i) (X : Finset V) (t : ColorsAt b i s A)
    (F : b.Ink i → Bag V) (leaf : b.Ink i → I) :=
  ∃ (n : ℕ) (W Z B : Type u) (_ : Fintype W) (_ : Fintype Z) (_ : Fintype B)
    (q : Endgame.Supply b i s A D n W Z B) (P : W → Bag V) (f : W → I),
    q.X = X ∧
    (∀ a, leaf a = f (q.order.symm a).1) ∧
    Endgame.Descent q.L q.tags X P t F (fun a => (q.order.symm a).1) 2 ∧
    SideLoss D (Endgame.multiplicity q.tags) (t.X \ X) b.d

def Traced (μ : E → V → ℝ) (M : E → ℝ) (p : Activated b i s A D k r z I U) (σ : Spec V) (S : Bag V) (R : I → Bag V) (a : ℝ) :=
  ∃ (c : ColorsAt b i s A) (F : b.Ink i → Bag V) (leaf : b.Ink i → I), ExitReady c ∧
    Located σ S F c.F (fun t v => ∑ j, (c.T j).tag t v) 1 ∧
    Endgame.Descent p.L p.labels.tags p.X R c F leaf k ∧
    Comparison D (Turn.skew p.labels) c.T leaf b.d a ∧
    (∀ e, ∑ v ∈ c.X \ p.X, μ e v ≤ 4/log b.d^3 * M e) ∧
    Protected D p.X c F leaf

set_option maxHeartbeats 1300000 in
theorem down_traced (p : Activated b i s A D (2*c) r z I U)
    (h : Endgame.Parameters b) (hc : 0 < c) (he : 2 ∣ c)
    (hfit : Located σ S R p.L (marks p.labels) (2*c)) :
    ∃ q : Activated b i s A D c (r+1) z (I × Bool) U,
      ∃ R', Located σ S R' q.L (marks q.labels) c ∧
        ∀ a, Traced μ M q σ S R' a → Traced μ M p σ S R (a+24) := by
  let E := prepare p.labels.tags (fun _ => False) (assigned p.labels.location p.part) p.labels.flag
  have hs := s.subjects p.course.matches_task
  have ht := p.within E (fun _ => rfl)
  have he' : 4 ∣ 2*c := by omega
  have hd : 1 ≤ b.d := by exact_mod_cast h.transfer.one
  have hdep := (stages_depth p.depth (by omega)).2.2.2
  obtain ⟨W,inst,_,name,bit,hlaw,hlim,hx⟩ := halve_limited ht he' hd p.labels.distinct p.labels.position
    p.room.fits p.volume (positive b i)
  obtain ⟨x,hpass,htest,_⟩ := p.saved.select_signs hs p.room p.labels.distinct h.transfer le_rfl
    (fun v => b.degree v) p.size (limit h) (Endgame.Supply.scale b) hlaw bit p.X hlim
    (fun j t => by
      simpa only [pile_size,Labels.tags] using (flat_mass p.labels hs p.book p.course.source hdep j t))
  obtain ⟨hfee,F,hP,hF,hcap⟩ := hx x
  let w := readBit name bit x
  have hw : ∀ L : Input ((I × Bool) × V) U (b.BodyID × (I × Bool)),
      (∀ a, L.place a = assigned (p.labels.branch w).location p.part a) →
      Within L (sheets (nextGraph F)) (duplicate p.T) (copyParts p.p) c := by
    intro L hL
    have hc' : Project.Capacity E F p.T p.p (2*c) w := hcap
    have hh := hc'.next (loc := p.labels.location) (part := p.part) (E := L)
      (fun _ => rfl) hL
    rwa [show 2*c/2=c by omega] at hh
  have room : Room (p.labels.branch w).tags D c := by
    let l := p.labels.branch w
    let L := prepare l.tags (fun _ => False) (assigned l.location p.part) l.flag
    have hh := (hw L (fun _ => rfl)).space (loc := l.location) (fun _ => rfl)
    apply hh.room l.distinct l.position
    rw [p.labels.branch_tags]
    exact branch_out p.room w
  obtain ⟨hb,hwaste⟩ := Turn.static_records p.book p.waste hs p.course.source hlaw hpass room
  have hcost := p.expenses.halve (w := w) hfee
    (flat_fee p.labels p.volume (by omega) hs p.book p.course.source hdep)
  have build :
      ∃ q : Activated b i s A D c (r+1) z (I × Bool) U,
        q.L = nextGraph F ∧ q.labels = p.labels.branch w ∧ q.X = p.X := by
    refine ⟨⟨p.course,p.H,p.M,p.X,nextGraph F,p.S,duplicate p.T,copyParts p.p,
    p.labels.branch w,p.part,copySample p.sample,?_,p.transfer.trans (Nat.le_succ _),?_,room,hb,
    hwaste,p.left,p.right,hcost,p.exposed.static (Channel.divide hP hF),p.eligible,
    p.present_next hP,fun j => girth_le (p.girth j.1) (hF _ _),sparse_next p.sparse hF,
    fun j => windows_le (p.windows j.1) (hF _ _),hw,?_⟩,rfl,rfl,rfl⟩
    · rw [pow_succ,mul_assoc,p.depth]
    · have hh := p.size
      push_cast at hh
      linarith only [hh,Nat.cast_nonneg (α := ℝ) c]
    · have hh := p.saved.next p.labels.distinct htest hF (dvd_mul_right _ _)
      rw [show 2*c/2=c by omega] at hh
      rw [p.labels.branch_tags]
      exact hh
  obtain ⟨q,hq,hq',hqX⟩ := build
  have hcap := q.capacity
  rw [hq,hq'] at hcap
  obtain ⟨R',hr',hsub⟩ := hfit.branch hcap (fun j => hF _ _) (by
    intro j x y h₁ h₂
    exact Bool.false_ne_true (((hP j x y).mp (hF j false h₁)).unique h₁ h₂))
  refine ⟨q,R',by rwa [hq,hq'],?_⟩
  rintro a ⟨t,Z,leaf,exit,hz,desc,bound,hfee',guard⟩
  rw [hq,hq',hqX] at desc
  rw [hq'] at bound
  rw [hqX] at guard hfee'
  obtain ⟨n',W',Z',B',_,_,_,q',P',f',eq,proj,split,loss⟩ := guard
  exact ⟨t,Z,_,exit,hz,desc.up (fun _ => hF _ _) hsub,
    Turn.compare_up bound hfee p.volume (by omega) hs p.book p.course.source hdep
      (positive b i) p.mass_bound,hfee',
    n',W',Z',B',_,_,_,q',P',fun w => (f' w).1,eq,fun a => congrArg Prod.fst (proj a),split,loss⟩

end Activated

end LinearArboricity.Channel
