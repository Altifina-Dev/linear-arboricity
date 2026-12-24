import LinearArboricity.PaymentArchive
import LinearArboricity.PaymentSubjects

/-! Composition through all main stages. The split procedure gives
the real colors and the tags. The join procedure uses the selected
payments. Old reports and all tracked sets persist through both. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {J : SimpleGraph V} {v u : V}
    {c : ColorsAt b i s A}

def spareBound (b : Setup V) (i : b.Time) (J : b.Family) :=
  ∀ v, ((joined J univ).degree v:ℝ) ≤
    2 * L4 b.d ^ (-(1:ℝ)/300) * b.quota i

def Leftovers (c : ColorsAt b i s A) (J : b.BodyID → b.Batch i) :=
  spareBound b i (fun l => (c.T l).R \ joined (J l) univ)

def FinalBound {n : ℕ} (a : Position b n) :=
  n = b.ks.length → spareBound b b.last (fun l => a.D l \ b.Q b.last l.val)

lemma Joins.bound {z : Moves c W} {J : b.BodyID → b.Batch i}
    (h : Joins z J) (hl : Leftovers c J) : FinalBound h.next := by
  intro hi
  have he : i = b.last := Fin.ext (by have := b.last_index; omega)
  subst i
  have hw : waiting b.last = {b.last} := by
    ext j
    simp only [waiting,mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.le_def]
    have := b.last_index
    omega
  have hs : joined (fun l => h.next.D l \ b.Q b.last l.val) univ ≤
      joined (fun l => (c.T l).R \ joined (J l) univ) univ := by
    rintro u v ⟨l,_,hu⟩
    refine ⟨l,mem_univ _,?_,hu.1.2⟩
    rw [c.source.free_edges]
    refine ⟨hu.1.1.1,?_⟩
    rw [hw]
    rintro ⟨j,hj,hv⟩
    rw [mem_singleton.mp hj] at hv
    exact hu.2 hv
  intro v
  exact (Nat.cast_le.mpr (degree_le_of_le hs)).trans (hl v)

abbrev Condition (b : Setup V) :=
  ∀ (i : b.Time) (s : Position b i.val) (A : Finset (Finset V)), ColorsAt b i s A → Prop

def Divides (b : Setup V) (Q : Condition b) :=
  ∀ (i : b.Time) (s : Position b i.val) (A : Finset (Finset V)), Watch b.d 5 A →
    ∃ c : ColorsAt b i s A, Q i s A c

def Reassembles (b : Setup V) (Q : Condition b) (P : Result b) :=
  ∀ (i : b.Time) (s : Position b i.val) (A : Finset (Finset V)) (c : ColorsAt b i s A),
    Q i s A c → ∃ W, Watch b.d 5 W ∧ ∀ z : Moves c W,
      ∃ (J : b.BodyID → b.Batch i) (B : Finset (Finset V)),
        Joins z J ∧ Leftovers c J ∧ Report P i (filled c.F J) z.X B

structure Run (b : Setup V) (P : Result b) (A₀ : Finset (Finset V)) where
  last : Position b b.ks.length
  A : Finset (Finset V)
  guard : Archive P A₀ last A
  slack : FinalBound last

variable {Q : Condition b} {P : Result b} {A₀ : Finset (Finset V)}

theorem run (split : Divides b Q) (join : Reassembles b Q P) (h0 : Watch b.d 3 A₀) :
    Nonempty (Run b P A₀) := by
  have hh (n : ℕ) (hn : n ≤ b.ks.length) :
      ∃ (a : Position b n) (A : Finset (Finset V)), Archive P A₀ a A ∧ FinalBound a := by
    induction n with
    | zero =>
      refine ⟨Position.initial b,A₀,Archive.init P h0,?_⟩
      intro he
      have := b.last_index
      omega
    | succ k ih =>
      let i : b.Time := ⟨k,hn⟩
      obtain ⟨s,A,h,_⟩ := ih (by omega)
      have ha := h.watch (by omega)
      obtain ⟨c,hc⟩ := split i s A ha
      obtain ⟨W,hw,assemble⟩ := join i s A c hc
      obtain ⟨z⟩ := c.pay ha hw
      obtain ⟨J,B,hj,hl,hr⟩ := assemble z
      exact ⟨hj.next,A ∪ B,h.advance hj hr,hj.bound hl⟩
  obtain ⟨s,A,h,hs⟩ := hh _ le_rfl
  exact ⟨⟨s,A,h,hs⟩⟩

namespace Run

variable (f : Run b P A₀)

lemma watch : Watch b.d 5 f.A := f.guard.watch le_rfl

lemma reports {Y : Finset V} (hs : f.last.X ⊆ Y)
    (hy : Loss f.last.X Y f.A (iota b.w / 2)) (i : b.Time) :
    P i (f.last.F i) Y :=
  f.guard.stable le_rfl hs hy i (by simp [prior])

lemma saved : Loss b.X₁ f.last.X A₀ (iota b.w / 4) :=
  f.guard.fixed.relax (Subset.refl _) (f.last.total le_rfl)

lemma free : spareBound b b.last (fun l => f.last.D l \ b.Q b.last l.val) :=
  f.slack rfl

end Run
end LinearArboricity.Payment
