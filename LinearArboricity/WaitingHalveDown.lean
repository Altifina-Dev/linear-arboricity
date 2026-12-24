import LinearArboricity.WaitingHalveState
import LinearArboricity.PrimeFlatHalve

/-! One simultaneous division of all activated groups. The
protected samples are needed only from this point onwards. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace Activated

variable (p : Activated b i s A D k r z I U)

include p in
lemma volume : Fintype.card I * k = b.ks.get i := by
  exact_mod_cast p.book.cost

lemma positive (b : Setup V) (i : b.Time) : 0 < b.ks.get i := by
  exact_mod_cast Endgame.Supply.positive b i

lemma limit (h : Endgame.Parameters b) : (1+b.θ/2)*b.d ≤ 2*b.d := by
  exact mul_le_mul_of_nonneg_right (by linarith only [h.one]) (Nat.cast_nonneg _)

lemma present_next {F : I → Bool → SimpleGraph V}
    (h : ∀ j v u, (p.L j).Adj v u ↔ ∃! a, (F j a).Adj v u) :
    ∀ e ∈ p.S, ∃ w, e ∈ (nextGraph F w).edgeSet := by
  rintro ⟨v,u⟩ he
  obtain ⟨j,hj⟩ := p.present _ he
  obtain ⟨a,ha,_⟩ := (h j v u).mp hj
  exact ⟨(j,a),ha⟩

theorem down (p : Activated b i s A D (2*c) r z I U)
    (h : Endgame.Parameters b) (hc : 0 < c) (he : 2 ∣ c) :
    Nonempty (Activated b i s A D c (r+1) z (I × Bool) U) := by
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
  refine ⟨⟨p.course,p.H,p.M,p.X,nextGraph F,p.S,duplicate p.T,copyParts p.p,
    p.labels.branch w,p.part,copySample p.sample,?_,p.transfer.trans (Nat.le_succ _),?_,room,hb,
    hwaste,p.left,p.right,hcost,p.exposed.static (Channel.divide hP hF),p.eligible,
    p.present_next hP,fun j => girth_le (p.girth j.1) (hF _ _),sparse_next p.sparse hF,
    fun j => windows_le (p.windows j.1) (hF _ _),hw,?_⟩⟩
  · rw [pow_succ,mul_assoc,p.depth]
  · have hh := p.size
    push_cast at hh
    linarith only [hh,Nat.cast_nonneg (α := ℝ) c]
  · have hh := p.saved.next p.labels.distinct htest hF (dvd_mul_right _ _)
    rw [show 2*c/2=c by omega] at hh
    rw [p.labels.branch_tags]
    exact hh

end Activated
end LinearArboricity.Channel
