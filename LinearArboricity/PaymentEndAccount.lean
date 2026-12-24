import LinearArboricity.PaymentEndTests
import LinearArboricity.PrimeOutput

/-! Conservation through both terminal transfers and the split into colors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

namespace Supply

variable (p : Supply b i s A D n W I U) {z : I → Bool} {Y : Finset V}
    {order : W × Bool ≃ b.Ink i}

open Transfer

lemma before (e : Sym2 V) :
    Payment.count (s.L ⊔ s.M) e + Payment.count (b.real i) e =
    Payment.count (p.H ⊔ p.M) e + ∑ w, Payment.count (p.L w) e := by
  simpa only [Channel.ledger,mem_list,Payment.count] using p.exposed.account e

lemma sub (w : W) : p.L w ≤ b.G := by
  intro x y he
  have ha := count_here p.L w s(x,y)
  rw [count_eq.mpr (show s(x,y) ∈ (p.L w).edgeSet from he)] at ha
  exact count_eq.mp (show Payment.count b.G s(x,y) = 1 from by
    have := count_le b.G s(x,y)
    have := p.before s(x,y)
    have := s.ledger.stage s(x,y)
    omega)

lemma unique (w w' : W) (e : Sym2 V) (h : e ∈ (p.L w).edgeSet) (h' : e ∈ (p.L w').edgeSet) :
    w = w' := p.exposed.unique w w' e (mem_list.mpr h) (mem_list.mpr h')

variable {B : Finset ↥p.S} {B' : Finset ↥(survives p.S (blocked p.M B))}
    {C : W → Bool → SimpleGraph V}

lemma on_moved (he : Eligible b.G (remain p.M B) (survives p.S (blocked p.M B)) b.d)
    (e : Sym2 V) (h : e ∈ (moved B).edgeSet ∨ e ∈ (moved B').edgeSet) :
    e ∈ p.S := by
  rcases h with h | h
  · obtain ⟨a,_,rfl⟩ := (Prime.Books.moved_iff p.eligible _).mp h
    exact a.property
  · obtain ⟨a,_,rfl⟩ := (Prime.Books.moved_iff he _).mp h
    exact (mem_survives.mp a.property).1

lemma account (ord : W × Bool ≃ b.Ink i)
    (he : Eligible b.G (remain p.M B) (survives p.S (blocked p.M B)) b.d)
    (hc : ∀ w, Free.Children ((p.L w \ moved B) \ moved B') (Free.target b.d) (C w))
    (e : Sym2 V) :
    Payment.count (s.L ⊔ s.M) e + Payment.count (b.real i) e =
    Payment.count (enlarge (enlarge p.H p.M B) (remain p.M B) B' ⊔
      remain (remain p.M B) B') e + ∑ c, Payment.count (colorGraph C ord c) e := by
  rw [p.before e,Prime.Books.enlarged he,Prime.Books.enlarged p.eligible,
    ← Equiv.sum_comp ord,Fintype.sum_prod_type]
  have hcount (w : W) : (∑ a, Payment.count (colorGraph C ord (ord (w,a))) e) =
      Payment.count ((p.L w \ moved B) \ moved B') e := by
    simp only [colorGraph,Equiv.symm_apply_apply,Fintype.sum_bool]
    rw [add_comm]
    exact (Prime.two_counts (hc w) e).symm
  simp only [hcount]
  by_cases hm : e ∈ (moved B).edgeSet ∨ e ∈ (moved B').edgeSet
  · obtain ⟨w,hw⟩ := p.present e (p.on_moved he e hm)
    have ha := count_here p.L w e
    rw [count_eq.mpr hw] at ha
    have hz (w) : Payment.count ((p.L w \ moved B) \ moved B') e = 0 := by
      apply count_zero.mpr
      simp only [edgeSet_sdiff,Set.mem_diff]
      tauto
    have hu : e ∈ (p.H ⊔ p.M ⊔ moved B ⊔ moved B').edgeSet := by
      simp only [edgeSet_sup,Set.mem_union]
      tauto
    rw [count_eq.mpr hu]
    simp only [hz,sum_const_zero]
    have := p.before e
    have := s.ledger.stage e
    have := count_le b.G e
    omega
  · obtain ⟨ha,hb⟩ := not_or.mp hm
    simp [Payment.count,ha,hb]

lemma final_windows
    (hw : ∀ w a, Windows (C w a) (survives (survives p.S (blocked p.M B))
      (blocked (remain p.M B) B')) (blockSize b.d 500) 10)
    (ord : W × Bool ≃ b.Ink i) (c : b.Ink i) :
    Windows (colorGraph C ord c)
      (survives b.G.edgeFinset (p.X ∪ blocked p.M B ∪ blocked (remain p.M B) B'))
        (Payment.window b.d) 10 := by
  refine Prime.win_mono (hw (ord.symm c).1 (ord.symm c).2) ?_
  intro e ha
  obtain ⟨ha,hx'⟩ := mem_survives.mp ha
  obtain ⟨ha,hx⟩ := mem_survives.mp ha
  have h0 (v) (hv : v ∈ e) := (p.exposed.receiver.clear v).mp (p.eligible.clean e ha v hv)
  exact mem_survives.mpr ⟨mem_edgeFinset.mpr (p.eligible.sub _ ha),fun v hv hh =>
    (mem_union.mp hh).elim (fun h => (mem_union.mp h).elim (h0 v hv) (hx v hv)) (hx' v hv)⟩

end Supply
end LinearArboricity.Payment.Endgame
