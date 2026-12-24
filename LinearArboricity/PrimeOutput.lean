import LinearArboricity.PrimeFree
import LinearArboricity.PrimeAccount

/-!
Cost two gives the desired final output once the preceding
splits have furnished sparse short cycles and clean windows.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Transfer Protect Terminal Sequence Waiting

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}
    {J : Type u} [Fintype J] {F : J → SimpleGraph V} {s : ℝ}
    {P : Finset (Sym2 V)} {B : Finset ↥P}

noncomputable def clean (F : J → SimpleGraph V) (Y : Finset V) :=
  survives (joined F univ).edgeFinset Y

lemma clean_here (F : J → SimpleGraph V) (Y : Finset V) (j : J) :
    Separation.Covers (F j) Y (clean F Y) := by
  intro x y he hx hy
  refine mem_survives.mpr ⟨mem_edgeFinset.mpr (count_eq.mp
    ((count_join F _).mpr ⟨j,he⟩)),?_⟩
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl|rfl
  · exact hx
  · exact hy

lemma clean_mem (F : J → SimpleGraph V) (Y : Finset V) (e : Sym2 V) (he : e ∈ clean F Y) :
    ∃ j, e ∈ (F j).edgeSet :=
  (count_join F e).mp (count_eq.mpr (mem_edgeFinset.mp (mem_survives.mp he).1))

lemma Books.eligible (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a) : Eligible G U (clean F Y) p := by
  refine ⟨h.ranks.degree,b.receiver.matching,?_,?_,?_⟩
  · intro e he
    obtain ⟨j,hj⟩ := clean_mem F Y _ he
    exact edgeSet_mono ((b.sub j).trans h.ranks.sub) hj
  · intro e he v hv
    exact (b.receiver.clear v).mpr ((mem_survives.mp he).2 v hv)
  · intro e he
    obtain ⟨j,hj⟩ := clean_mem F Y _ he
    exact b.free h _ _ hj

lemma Input.promote (h : Input G H L M X A μ N d p k η a)
    (hp : Transfer.Large r p) (hr : 6 ≤ r) : Measures μ N r p := by
  refine ⟨h.measures.range,h.measures.bound,h.measures.large,fun v =>
    (h.measures.overlap v).trans (Nat.pow_le_pow_right ?_ hr)⟩
  have := hp.cover.degree
  omega

omit [Fintype V] in
lemma win_mono {l z : ℕ} {S : Finset (Sym2 V)} (h : Windows H P l z) (hs : P ⊆ S) :
    Windows H S l z := by
  intro x y q hq hl
  refine (h q hq hl).trans (Nat.mul_le_mul_left _ ?_)
  suffices hh : ∀ a : List (Sym2 V),
      (a.filter (· ∈ P)).length ≤ (a.filter (· ∈ S)).length from hh q.edges
  intro a
  induction a with
  | nil => simp
  | cons e a ih =>
    by_cases he : e ∈ P
    · simpa [he,hs he] using ih
    by_cases ht : e ∈ S <;> simp [he,ht] <;> omega

lemma two_counts {C : Bool → SimpleGraph V} {l : ℕ}
    (h : Free.Children H l C) (e : Sym2 V) :
    count H e = count (C false) e + count (C true) e := by
  rw [← h.cover]
  apply count_sup
  by_cases he : e ∈ (C false).edgeSet
  · have hh : e ∉ (C true).edgeSet := by
      intro ht
      have ha : e ∈ (C false ⊓ C true).edgeSet := by simp [he,ht]
      simp [h.disjoint.eq_bot] at ha
    rw [count_zero.mpr hh,add_zero]
    exact count_le _ _
  rw [count_zero.mpr he,zero_add]
  exact count_le _ _

theorem Books.finish (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : r0*12+1 ≤ r)
    (hc : Fintype.card J * 2 = k)
    (hs : s + 2/log p^3 ≤ K/log p)
    (hg : ∀ j, Directions.Girth (F j) (Free.girth p))
    (hf : ∀ j v, (F j).degree v ≤ 4)
    (hw : ∀ j, Windows (F j) (clean F Y) (Free.window p) 5) :
    Nonempty (Output G H L M X A μ N p k K) := by
  have he := b.eligible h
  have hm := h.promote hp ((by decide : 6 ≤ r0*12+1).trans hr)
  obtain ⟨B,C,hb,_,hμ,ho,_,_,_,_,hc',hw'⟩ :=
    Free.terminal_prime hd h.scale h.previous hp hr b.receiver he hm
      (fun j => (b.sub j).trans h.ranks.sub) hg hf (b.unique h) hw
  have b' := b.step h he (clean_mem F Y) hb hμ ho (C := C) (fun j => two_counts (hc' j))
  let j : Fin k ≃ J × Bool := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨⟨fun i => C (j i).1 (j i).2,_,_,_,b'.receiver,b'.extends_receiver,b'.grows,?_,
    fun i => (hc' (j i).1).degree _,fun i => (hc' (j i).1).girth _,?_,
    b'.previous.relax Subset.rfl hs,?_⟩⟩
  · intro e
    rw [b'.account e]
    exact congrArg (_ + ·) (Equiv.sum_comp j (fun q => count (C q.1 q.2) e)).symm
  · intro i
    refine win_mono (hw' (j i).1 (j i).2) ?_
    intro e ha
    obtain ⟨ha,hx⟩ := mem_survives.mp ha
    exact mem_survives.mpr ⟨mem_edgeFinset.mpr (he.sub _ ha),fun v hv hh =>
      (mem_union.mp hh).elim ((mem_survives.mp ha).2 v hv) (hx v hv)⟩
  · intro i
    exact (b'.measures i).trans (mul_le_mul_of_nonneg_right hs
      ((pow_nonneg hp.pos.le _).trans (h.measures.large i)))

end LinearArboricity.Payment.Prime
