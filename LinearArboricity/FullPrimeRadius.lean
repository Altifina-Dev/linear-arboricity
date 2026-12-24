import LinearArboricity.FullTerminalPrime

/-! Allow for the two possible extra receiver neighbors in the auxiliary
transfer graph. The real edges are tested on the original radius. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

structure LocalOrder (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ) : Prop where
  degree : ∀ v, G.degree v ≤ D
  sub : H ≤ G
  radius : Body.radius (D-2) ≤ Body.radius D
  walk : time D ≤ Body.radius (D-2)
  girth : 2*Terminal.Free.girth D ≤ Body.radius (D-2)
  distinct : ∀ x, ∀ v ∈ Body.ball H x (Body.radius (D-2)), ∀ y ∈ Body.ball H x (Body.radius (D-2)),
    a x v = a x y → v = y
  few : ∀ x, ∀ v ∈ Body.ball H x (Body.radius (D-2)),
    ((ahead H (Body.ball H x (Body.radius (D-2))) (a x) v).card : ℝ) < 6*D / L2 D^10

attribute [local instance 2500] rankDec

theorem LocalOrder.counts (r : LocalOrder G H D a) (d : Transfer.Large K D) :
    Counts D (outs H H (D-2) a) (orientCap D) := by
  constructor
  · intro p
    have hu : outs H H (D-2) a p ⊆ (G.neighborFinset p.2).image (fun y => s(p.2,y)) := by
      intro e he
      obtain ⟨_,y,_,ha,_,eq⟩ := mem_out.mp he
      exact mem_image.mpr ⟨y,(mem_neighborFinset _ _ _).mpr (r.sub ha),eq⟩
    exact (card_le_card hu).trans (card_image_le.trans (r.degree _))
  intro e
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  apply le_trans _ (radius_cap d)
  apply Nat.cast_le.mpr
  apply le_trans _ (Body.ball_le (G := H) (fun v => (degree_le_of_le r.sub).trans (r.degree v)) (Body.radius D) x)
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hv,z,hz,_,_,he⟩ := mem_out.mp (mem_filter.mp hp).2
    have hx : x ∈ Body.ball H p.1 (Body.radius (D-2)) := by
      rcases Sym2.eq_iff.mp he with h | h
      · exact h.1 ▸ hv
      · exact h.2 ▸ hz
    obtain ⟨_,w,hw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,w.reverse,by simpa using hw.trans r.radius⟩
  · intro p hp q hq he
    obtain ⟨_,v,_,_,hv,hv'⟩ := mem_out.mp (mem_filter.mp hp).2
    obtain ⟨_,w,_,_,hw,hw'⟩ := mem_out.mp (mem_filter.mp hq).2
    apply Prod.ext he
    rcases Sym2.eq_iff.mp (hv'.trans hw'.symm) with h | h
    · exact h.1
    rw [he,h.1,h.2] at hv
    exact (hv.not_ge hw.le).elim

theorem LocalOrder.rows (r : LocalOrder G H D a) (d : Transfer.Large K D) :
    Counts D (Splitting.rows H H (D-2) a E) (orientCap D) :=
  (r.counts d).restrict (fun _ => inter_subset_left)

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

theorem Projection.local_ball (h : Projection H E F ι) (r : LocalOrder G H D a)
    (hj : j ∈ Body.ball F i (time D)) :
    ι j ∈ Body.ball H (ι i) (Body.radius (D-2)) := by
  let f : F →g H := ⟨ι,fun {x y} he => h.graph x y he⟩
  obtain ⟨_,p,hp⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,p.map f,by rw [Walk.length_map]; exact hp.trans r.walk⟩

omit [Fintype C] in
private theorem unpack_local {q : C → Prop} {U : Finset C}
    (hy : j ∈ U.filter q) : j ∈ U ∧ q j := mem_filter.mp hy

theorem Projection.local_sparse (h : Projection H E F ι) (r : LocalOrder G H D a)
    (hb : ∀ x i, ((rows H H (D-2) a E (x,ι i)).card : ℝ) ≤ n i * exp (-(base D)^2/2)) :
    SparseCopies F n D := by
  intro x
  have hm := fun {y : C} (hy : y ∈ Body.ball F x (time D)) => h.local_ball r hy
  refine ⟨fun i j => a (ι x) (ι i) < a (ι x) (ι j),?_,?_⟩
  · intro i hi j hj he
    have hh : a (ι x) (ι i) ≠ a (ι x) (ι j) :=
      fun h' => (h.graph _ _ he).ne (r.distinct _ _ (hm hi) _ (hm hj) h')
    omega
  · intro i hi
    apply le_trans _ (hb (ι x) i)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (edge ι i)
    · intro j hj
      obtain ⟨hl,he⟩ := mem_inter.mp hj
      obtain ⟨hh,hlt⟩ := unpack_local hl
      have ha := (mem_neighborFinset _ _ _).mp he
      exact mem_inter.mpr ⟨mem_out.mpr ⟨hm hi,ι j,hm hh,h.graph i j ha,hlt,rfl⟩,
        h.belongs i j ha⟩
    · intro j hj k hk he
      exact h.inj ((mem_neighborFinset _ _ _).mp (mem_inter.mp hj).2)
        ((mem_neighborFinset _ _ _).mp (mem_inter.mp hk).2) he

end LinearArboricity.Splitting
