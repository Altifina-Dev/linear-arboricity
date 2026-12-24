import LinearArboricity.WaitingTraceFragments
import LinearArboricity.WaitingLinkWindow

/-! Distinct raw edges and many fragments for every eligible path.
These claims do not require the path to be monochromatic for any
assignment of the signs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Trace

open Sequence Directions Board Links

variable {V F E A I W J : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {B : Board G F} {l m t b c h d K : ℕ} {R : Raw B E A l m} {P : Sequence G}

theorem Raw.distinct_on (R : Raw B E A l m) (hg : Girth G (17*l)) (hp : P.len ≤ l)
    (hel : P.Eligible R.rule R.choice) {e f : Sym2 V} (he : P.hit e) (hf : P.hit f)
    (eq : R.id e = R.id f) : e = f := by
  obtain ⟨i,hi,rfl⟩ := he
  obtain ⟨j,hj,rfl⟩ := hf
  have hu := R.holds (P.edge i) (P.adj i hi)
  have hv := R.holds (P.edge j) (P.adj j hj)
  rw [← eq] at hv
  obtain ⟨a,ha,ha'⟩ := hu
  obtain ⟨b,hb,hb'⟩ := hv
  have h1 : P.hit ((R.route (R.id (P.edge i))).edge a) := ⟨i,hi,ha'.symm⟩
  have h2 : P.hit ((R.route (R.id (P.edge i))).edge b) := ⟨j,hj,hb'.symm⟩
  have hh : a = b := by
    rcases lt_trichotomy a b with hab|hab|hab
    · exact (distinct_raw hg hp hel (R.fits _) (R.short _) R.avoids hab hb h1 h2).elim
    · exact hab
    · exact (distinct_raw hg hp hel (R.fits _) (R.short _) R.avoids hab ha h2 h1).elim
  exact ha'.symm.trans ((congrArg (R.route (R.id (P.edge i))).edge hh).trans hb')

theorem Raw.distinct_positions (R : Raw B E A l m) (hg : Girth G (17*l)) (hp : P.len ≤ l)
    (hl : 2 < P.len) (hel : P.Eligible R.rule R.choice)
    {i j : ℕ} (hi : i < P.len) (hj : j < P.len) (eq : R.id (P.edge i) = R.id (P.edge j)) :
    i = j := by
  have he := R.distinct_on hg hp hel ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ eq
  exact le_antisymm (le_of_not_gt (fun h ↦ edge_ne hl h hi he.symm))
    (le_of_not_gt (fun h ↦ edge_ne hl h hj he))

variable [Fintype W]

theorem Fragments.eligible (M : Fragments R H I J b c h)
    (hg : Girth G (17*l)) (hl : 2 < l) (hh : 0 < h) (hl' : 100*h ≤ l)
    (hb : 100*(3*t*b) ≤ l) (hc : 100*(3*t*c) ≤ h)
    (hp : P.len = l) (hx : P.Eligible R.rule R.choice) :
    3*t < ((range l).image (B.label P)).card := by
  let ord := fun i ↦ M.ordinary (R.id (P.edge i))
  let raw := fun i ↦ M.edge (R.id (P.edge i))
  have hi (i) (hi : i < l) (j) (hj : j < l) (he : R.id (P.edge i) = R.id (P.edge j)) :
      i = j := R.distinct_positions hg hp.le (by omega) hx (by omega) (by omega) he
  have hadj (i) (hi : i < l) : P.edge i ∈ G.edgeSet := P.adj i (by omega)
  refine many_signs (B.label P) ord raw M.routes M.path hh hl' hb hc ?_ M.size ?_ ?_
    (M.tests P hp hx) (M.passages P hp hx)
  · intro f
    refine le_trans (card_le_card_of_injOn (fun i ↦ R.id (P.edge i)) ?_ ?_) (M.bound f)
    · intro i he
      obtain ⟨hu,hv,hw⟩ := mem_filter.mp he
      rw [← hw]
      exact M.account _ (hadj _ (mem_range.mp hu)) hv
    · intro i hu j hv he
      exact hi i (mem_range.mp (mem_filter.mp hu).1) j (mem_range.mp (mem_filter.mp hv).1) he
  · intro i hu j hv ha ha' he
    exact hi i hu j hv (M.unique _ _ ha ha' he)
  · intro i hu hv
    exact M.cover _ (hadj _ hu) hv

theorem Fragments.many_eligible
    (M : Fragments R H I J (2*blockSize d 100^2+2+12*blockSize d 50)
      (2*(4+30*blockSize d 50)+1) (blockSize d 100))
    (hd : Transfer.Large K d) (hg : Girth G (17*l)) (hl : l = blockSize d 500)
    (hp : P.len = l) (hx : P.Eligible R.rule R.choice) :
    3 * log d ^ 3 < (((range l).image (B.label P)).card : ℝ) := by
  subst l
  have hl := (length_estimates hd (by decide : 1 ≤ 500)).2.2
  have hh := (length_estimates hd (by decide : 1 ≤ 100)).2.2
  have hd' := blockSize_gap hd (by decide : 100 < 500)
  have hu := M.eligible hg (by omega) (by omega) (by omega)
    (links_long hd) (links_short hd) hp hx
  have hu' := Nat.cast_lt (α := ℝ) |>.mpr hu
  push_cast at hu'
  linarith only [hu',Nat.le_ceil (log d ^ 3)]

end LinearArboricity.Terminal.Trace
