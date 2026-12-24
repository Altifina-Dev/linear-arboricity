import LinearArboricity.DenseFourFinish
import LinearArboricity.ComponentPaths

/-! The spanning paths of §5 and the exact effect of the last four
switches on the vertex sets of the components of the main color. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Dense.Template

universe u

variable {n : ℕ} [NeZero n]

/-- Every edge of the complete graph belongs to exactly one path.
Each path visits every vertex and uses all edges of its color. The
two involutions of every color have the indicated half behavior. -/
theorem template (hc : Nat.Coprime n 30) :
    (∀ v w : Point n, v ≠ w → ∃! i : Ink n, (path i).Adj v w) ∧
    (∀ i : Ink n, ∃ (x y : Point n) (p : (path i).Walk x y), p.IsPath ∧
      (∀ z, z ∈ p.support) ∧ ∀ z w, s(z,w) ∈ p.edges ↔ (path i).Adj z w) ∧
    ∀ c : Label n, ((∀ a, (rho c a).1 = a.1) ∧ (∀ b, (sigma c b).1 ≠ b.1) ∧
      (∀ i, ∃! x, rho c (i, x) = (i, x))) ∨
    ((∀ a, (rho c a).1 ≠ a.1) ∧ (∀ b, (sigma c b).1 = b.1) ∧
      (∀ i, ∃! x, sigma c (i, x) = (i, x))) := by
  refine ⟨fun _ _ h => unique_color hc h,?_,fixed_points hc⟩
  intro i
  have hh := path_connected hc i
  obtain ⟨v⟩ := hh.nonempty
  obtain ⟨x,y,p,hp,hv,he⟩ :=
    (isLinearForest_iff_component_paths _).mp (path_linear hc i) v
  exact ⟨x,y,p,hp,fun z => (hv z).mpr (hh v z),fun z w =>
    (he z w).trans (and_iff_right (hh v z))⟩

variable {V : Type u} [Fintype V]

omit [NeZero n] in
lemma Segments.component {G K : SimpleGraph V} {E : Finset V}
    {R : Finset (Label n)} {v : Label n → Fin 5 → V} {u : Label n}
    (h : Segments G E R v) (hu : u ∈ R) (ho : Stable G K R v)
    (hd : ∀ x, G.degree x = K.degree x)
    (hr : ∀ a ∈ R, K.Reachable (v a 0) (v a 4))
    (hl : ∀ a ∈ R, K.Reachable (v u 0) (v a 0))
    (hb : Backward K v R) (x : V) :
    K.Reachable (v u 0) x ↔ ∃ a ∈ R, G.Reachable (v a 0) x := by
  let S (x : V) := ∃ a ∈ R, G.Reachable (v a 0) x
  have hi {x : V} (hx : Inner R v x) : S x := by
    obtain ⟨a,ha,k,_,_,rfl⟩ := hx
    exact ⟨a,ha,h.reach ha 0 k⟩
  have he (x : V) (hx : ¬S x) : G.neighborFinset x = K.neighborFinset x := by
    refine eq_of_subset_of_card_le ?_ (hd x).symm.le
    intro y hy
    have hg := (G.mem_neighborFinset x y).mp hy
    refine (K.mem_neighborFinset x y).mpr (ho x y (mt hi hx) ?_ hg)
    intro hm
    obtain ⟨a,ha,hv⟩ := hi hm
    exact hx ⟨a,ha,hv.trans hg.symm.reachable⟩
  constructor
  · intro hx
    change S x
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact ⟨u,hu,.rfl⟩
    | @tail x y _ hxy ih =>
      by_contra hn
      obtain ⟨a,ha,hg⟩ := ih
      have hh := (K.mem_neighborFinset _ _).mpr hxy.symm
      rw [← he y hn] at hh
      exact hn ⟨a,ha,hg.trans ((G.mem_neighborFinset _ _).mp hh).symm.reachable⟩
  · rintro ⟨a,ha,hx⟩
    by_cases hm : Inner R v x
    · obtain ⟨b,hb',k,hk,hk',rfl⟩ := hm
      clear hx hk hk'
      induction k using Fin.induction generalizing b with
      | zero => exact hl _ hb'
      | succ k ih =>
        obtain ⟨c,hc,he⟩ := hb b hb' k
        exact (ih c hc).trans he.symm.reachable
    exact (hl a ha).trans (h.forward ho hr hx (h.ends a).1 hm)

variable {U : Finset V} {q m : ℕ} {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C : Allocation q n} {t : ℕ} {b : StrandID n} {d : Bool}
    {z z' : Label n} {μ δ : ℝ} {p : Fin q → V → V}

/-- The new component consists of precisely the union of the old
components through the three intervals. This also covers the case
where the two auxiliary rows were in the same component. -/
theorem Selection.threecycle (h : Selection H f T I F ω g W X t C b d z z')
    (hf : OriginalOnFree H f ω C X) (hp : Prepared H U T I p m n μ f F)
    (hr : Rerouted H f T I F ω m μ δ P g) (hs : P ⊆ X)
    (hd : FixedDegrees H f T I F ω g C) :
    let i := b.paint f ω
    let G := joined H f T I F ω g C i
    let K := joined H f T I F ω g (four f ω C b d z z') i
    let v := window f ω b.1 b.2.1 d
    ∀ x, K.Reachable (v b.2.2 0) x ↔
      ∃ a ∈ ({b.2.2,z,z'} : Finset _), G.Reachable (v a 0) x := by
  intro i G K v x
  have hk := h.fixed hp.coprime hf hd
  have ht := hd.thin hp hr i
  have ho : Stable G K {b.2.2,z,z'} v := window_stable h hf fun _ hh hi => main_sub hh hi
  have hl := (h.main_connected hf hr hs ht (hk.thin hp hr i)).1
  obtain ⟨hb,h₁,h₂,_⟩ := h.main_table hf
  refine (h.main_paths hf ht).component (mem_insert_self _ _) ho ?_ hl ?_ hb x
  · intro y
    exact Nat.add_right_cancel ((hd.balance hp hr i y).trans (hk.balance hp hr i y).symm)
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .rfl
    · exact (hl _ (mem_insert_self _ _)).trans h₂.symm
    · exact h₁.trans (hl _ (by simp)).symm

end LinearArboricity.Dense.Template
