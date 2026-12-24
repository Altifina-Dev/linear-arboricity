import LinearArboricity.FullLastCarry
import LinearArboricity.WaitingHalveAll

/-! Activation keeps the labels and graphs. On the following levels
the partition into ordinary and reserved positions still gives a
bound on the sum of the real degree and tag count. -/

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

namespace RoundBoard

variable (p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ k r z 3 I U)

theorem activate_marked (params : Endgame.Parameters b) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (hr : 2^r*k = b.ks.get i) (hz : z ≤ r) (hl : log b.w/2 ≤ k) (hu : (k:ℝ) ≤ 2*log b.w)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) (h : p.Clean)
    (hfit : SocketRoom σ S p.graph (marks p.labels) k) :
    ∃ q : Activated b i s A D k r z I U, SocketRoom σ S q.L (marks q.labels) k := by
  obtain ⟨T,f,part,R,hR,ht,hw⟩ := p.reserve params course hr hl hu hg
  obtain ⟨S,he,hp,hwin⟩ := p.clean_edges h
  have hh := (params.reserve hl hu).degree
  push_cast at hh
  refine ⟨⟨course,p.L,p.N,p.X,p.graph,S,T,f,p.labels,part,R,hr,hz,hh,
    p.labels.room p.capacity p.tests.book,p.tests.book,p.tests.blocked,p.left,p.right,p.expenses,
    ?_,he,hp,hg,ht,hwin,hw,hR.relax (residual_start _ _)⟩,hfit⟩
  simp only [p.edges]
  exact p.exposed

end RoundBoard

namespace Activated

lemma capacity (p : Activated b i s A D k r z I U) : Turn.Capacity p.labels p.L k := by
  let E := prepare p.labels.tags (fun _ => False) (assigned p.labels.location p.part) p.labels.flag
  have hh := (p.within E (fun _ => rfl)).space (loc := p.labels.location) (fun _ => rfl)
  intro j v
  have ht := hh (j,v)
  have he : Terminal.Project.pile p.labels.location (j,v) = Turn.rows p.labels j v := by
    ext x
    simp [Terminal.Project.pile,Labels.location,Turn.rows]
  rw [he] at ht
  refine le_trans (Nat.add_le_add_right ?_ _) ht
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (Prod.mk j) ?_ ?_
  · intro y hy
    exact (mem_neighborFinset _ _ _).mpr ⟨rfl,(mem_neighborFinset _ _ _).mp hy⟩
  · intro y _ y' _ he
    exact (Prod.mk.inj he).2

theorem down_marked (p : Activated b i s A D (2*c) r z I U)
    (h : Endgame.Parameters b) (hc : 0 < c) (he : 2 ∣ c)
    (hfit : SocketRoom σ S p.L (marks p.labels) (2*c)) :
    ∃ q : Activated b i s A D c (r+1) z (I × Bool) U,
      SocketRoom σ S q.L (marks q.labels) c := by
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
        q.L = nextGraph F ∧ q.labels = p.labels.branch w := by
    refine ⟨⟨p.course,p.H,p.M,p.X,nextGraph F,p.S,duplicate p.T,copyParts p.p,
    p.labels.branch w,p.part,copySample p.sample,?_,p.transfer.trans (Nat.le_succ _),?_,room,hb,
    hwaste,p.left,p.right,hcost,p.exposed.static (Channel.divide hP hF),p.eligible,
    p.present_next hP,fun j => girth_le (p.girth j.1) (hF _ _),sparse_next p.sparse hF,
    fun j => windows_le (p.windows j.1) (hF _ _),hw,?_⟩,rfl,rfl⟩
    · rw [pow_succ,mul_assoc,p.depth]
    · have hh := p.size
      push_cast at hh
      linarith only [hh,Nat.cast_nonneg (α := ℝ) c]
    · have hh := p.saved.next p.labels.distinct htest hF (dvd_mul_right _ _)
      rw [show 2*c/2=c by omega] at hh
      rw [p.labels.branch_tags]
      exact hh
  obtain ⟨q,hq,hq'⟩ := build
  have hcap := q.capacity
  rw [hq,hq'] at hcap
  refine ⟨q,?_⟩
  rw [hq,hq']
  refine hfit.branch hcap (fun j => hF _ _) ?_
  intro j x y h₁ h₂
  exact Bool.false_ne_true (((hP j x y).mp (hF j false h₁)).unique h₁ h₂)

end Activated

end LinearArboricity.Channel
