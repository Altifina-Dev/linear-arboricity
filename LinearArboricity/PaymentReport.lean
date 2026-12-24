import LinearArboricity.PaymentBags
import LinearArboricity.CutTransferWalkCosts
import LinearArboricity.LoadLengths

/-! Certificates for the three kinds of lists produced in a main
stage. A small-family certificate assigns a whole selected window
on the cycle to each incident vertex of its list. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join


open Terminal.Sequence

abbrev Edges (V : Type u) := Finset (Sym2 V)
abbrev Tickets (V : Type u) := V → Finset (Edges V)

structure Offer (b : Setup V) (Y : Finset V) (B : Edges V) (T : Tickets V)
    (C E : Edges V) (k : Kind) : Prop where
  sub : E ⊆ C
  stage : k ≠ .rest
  pool : k = .large → E ⊆ B ∧
    (1-b.θ/50)*tau b.d*(1+b.θ/2)*b.d ≤ (E.card:ℝ) ∧
    (1-b.θ/50)*E.card ≤ ((survives E Y).card:ℝ)
  patch : k = .small → tau b.d^2*b.d*L2 b.d^260 ≤ (E.card:ℝ) ∧
    ∀ v ∈ pathEnds E, ∃ S ∈ T v, S.Nonempty ∧ S ⊆ C
  cycle : k = .stage → (b.d:ℝ)*log b.d^10 ≤ (E.card:ℝ)
  safe : k ≠ .large → (E.card:ℝ)/100 ≤ (survives E Y).card

def ListReport (b : Setup V) : Result b := fun i F Y =>
  ∃ (B : Edges V) (T : Tickets V),
    (∀ v, (((B.filter fun e => v ∈ e).card):ℝ) ≤
      (1+2/log b.d)*tau b.d*(2*b.ks.get i)) ∧
    (∀ v, ((T v).card:ℝ) ≤ 4*tau b.d^2*(b.ks.get i)) ∧
    ∀ k v (w : (F k).Walk v v), w.IsCycle →
      ∃ (E : Edges V) (l : Kind), Offer b Y B T w.edges.toFinset E l

namespace ColorsAt

variable (c : ColorsAt b i s A)

noncomputable def saved := Clean.witness c.F b.d

lemma size {S : Finset V} (hs : S ∈ c.saved) :
    log b.d ^ 12 ≤ (S.card:ℝ) :=
  Clean.witness_size c.split.degree b.large c.split.girth hs

lemma local_load (v : V) : (c.saved.filter fun S => v ∈ S).card ≤ b.d*2 :=
  (Clean.witness_load c.split.degree b.d v).trans (Nat.mul_le_mul_right _ (b.stages i))

lemma watch : Watch b.d 5 c.saved := by
  refine ⟨fun _ h => c.size h,fun v => (c.local_load v).trans ?_⟩
  have hh := b.sampling.degree
  exact (Nat.mul_le_mul_left b.d (by omega : 2 ≤ b.d)).trans
    ((sq _).ge.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end ColorsAt

lemma saved_loss (z : Moves c c.saved) :
    Loss c.X z.X c.saved (iota b.w / 8) := by
  intro S hs
  have hh := i.isLt
  have hu : ((i.val + 1:ℕ):ℝ) ≤ 4 * log b.d :=
    (Nat.cast_le.mpr hh).trans b.length
  exact (z.extra hs).trans (mul_le_mul_of_nonneg_right
    (b.scales.current hu) (Nat.cast_nonneg _))

namespace Route

variable (r : Route z R)

noncomputable def bank := univ.biUnion (fun j => univ.biUnion (r.pool j))

noncomputable def tickets (v : V) :=
  (markedPairs (windowsAt (Ends.mates c.F) R (Ends.Long c.F b.d)
    (Ends.piece c.F b.d) v) r.f).image (Ends.piece c.F b.d)

noncomputable def watched := c.saved ∪
  univ.biUnion (fun j => univ.image fun k => pathEnds (r.pool j k))

lemma load (hs : Sums c.T R z.X b.d (b.time i) r.f) (v : V) :
    ((r.bank.filter fun e => v ∈ e).card:ℝ) ≤
      (1+2/log b.d)*tau b.d*(2*b.ks.get i) := by
  let B j k := (r.pool j k).filter fun e => v ∈ e
  have he : r.bank.filter (fun e => v ∈ e) ⊆ univ.biUnion fun j => univ.biUnion (B j) := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨j,hj,hk⟩ := mem_biUnion.mp he
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hk
    exact mem_biUnion.mpr ⟨_,hj,mem_biUnion.mpr ⟨_,hk,mem_filter.mpr ⟨h,hv⟩⟩⟩
  have hc : (r.bank.filter fun e => v ∈ e).card ≤ ∑ j, ∑ k, (B j k).card :=
    (card_le_card he).trans (card_biUnion_le.trans
      (sum_le_sum (fun j _ => card_biUnion_le)))
  have ht := (Nat.cast_le (α := ℝ)).mpr hc
  simp_rw [Nat.cast_sum] at ht
  refine ht.trans ((r.pool_load hs v).trans ?_)
  have hf := b.transfer.pos
  have hg := b.large.tau.1
  have hm := div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) hf.le
  have hi : 1+1/log b.d ≤ 1+2/log b.d := by linarith only [hm]
  refine le_trans (b := (1+2/log b.d)*2*tau b.d*b.ks.get i) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 2))
    hg) (Nat.cast_nonneg _)) (le_of_eq (by ring))

end Route

structure Picked (r : Route z R) : Prop where
  sums : Sums c.T R z.X b.d (b.time i) r.f
  exits : ∀ k (S : Finset b.BodyID), S.Nonempty → small b S → tau b.d^2*b.d/L2 b.d^230/2 ≤
    ((markedPairs (StageRanks.exits (Ends.mates c.F) R (Ends.Long c.F b.d) k S) r.f).card:ℝ)
  tickets : ∀ v, ((r.tickets v).card:ℝ) ≤ 4*tau b.d^2*(b.ks.get i)

theorem Moves.pick (z : Moves c W) (ht : b.θ ≤ 1) (he : ExitReady c)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.Adequate.{u} b.d) :
    ∃ (R : Moves.Places c) (r : Route z R), Picked r := by
  obtain ⟨R,hr⟩ := z.assign
  obtain ⟨r,hs,hh,hc⟩ := z.route_exits hr g hh (hr.supply ht he) hr.fixed
  exact ⟨R,r,hs,hh,fun v => (Nat.cast_le.mpr card_image_le).trans (hc v)⟩

end LinearArboricity.Payment
