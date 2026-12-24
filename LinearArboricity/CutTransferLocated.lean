import LinearArboricity.CutTransferTested
import LinearArboricity.CutTransferAllColors

/-! Locating the ports on the vertices of the bipartite graph. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V U X Y : Type*} [Fintype V] [Fintype U] [Fintype X] [Fintype Y]
    {A B : Finset V} {σ γ ε : ℝ} {D : A → B → ℝ}
    {b f : U → Bool} {loc : U → V} {x : X → U} {y : Y → U}

noncomputable def rows (loc : U → V) (A : Finset V) (a : A) :=
  univ.filter fun u ↦ loc u = a

structure Located (loc : U → V) (b : U → Bool) (A B : Finset V) : Prop where
  left : ∀ u, loc u ∈ A ↔ b u = true
  right : ∀ u, loc u ∈ B ↔ b u = false
  bound : ∀ v, (univ.filter fun u ↦ loc u = v).card ≤ 2

omit [Fintype V] in
lemma Located.cells (a : Located loc b A B) (S : Finset V) : Cells (rows loc S) := by
  refine ⟨fun v ↦ a.bound v,?_⟩
  intro v w u hv hw
  exact Subtype.ext ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2)

def Presents (loc : U → V) (A : Finset V) (x : X → U) (f : U → Bool) :=
  Function.Injective x ∧ ∀ u, (∃ i, x i = u) ↔ f u = true ∧ loc u ∈ A

omit [Fintype V] [Fintype U] [Fintype X] in
lemma Presents.mem (h : Presents loc A x f) (i : X) : loc (x i) ∈ A :=
  ((h.2 _).mp ⟨i,rfl⟩).2

noncomputable def slice (h : Presents loc A x f) (hs : 0 < σ) : Side A X :=
  ⟨fun i ↦ ⟨loc (x i),h.mem i⟩,fun _ ↦ 1/σ,fun _ ↦ one_div_pos.mpr hs⟩

noncomputable def physical (loc : U → V) (x : X → U) (hs : 0 < σ) : Side V X :=
  ⟨fun i ↦ loc (x i),fun _ ↦ 1/σ,fun _ ↦ one_div_pos.mpr hs⟩

omit [Fintype V] in
lemma Presents.count (h : Presents loc A x f) (hs : 0 < σ) (v : A) :
    grouped (slice h hs) univ v = mark (rows loc A) f v / σ := by
  let Z := slice h hs
  have he : (univ.filter fun i ↦ Z.row i = v).image x =
      (rows loc A v).filter fun u ↦ f u := by
    ext u
    constructor
    · intro hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      have hh := congrArg Subtype.val (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,((h.2 _).mp ⟨i,rfl⟩).1⟩
    · intro hu
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
      have hr := (mem_filter.mp h₁).2
      obtain ⟨i,rfl⟩ := (h.2 _).mpr ⟨h₂,by rw [hr]; exact v.property⟩
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Subtype.ext hr⟩,rfl⟩
  unfold mark
  rw [← he,card_image_of_injective _ h.1,grouped]
  simp only [Z,slice,sum_const,nsmul_eq_mul,mul_one_div]
  congr 3
  ext
  simp

noncomputable def pad (D : A → B → ℝ) (u v : V) :=
  if hu : u ∈ A then if hv : v ∈ B then D ⟨u,hu⟩ ⟨v,hv⟩ else 0 else 0

omit [Fintype V] in
lemma pad_apply (u : A) (v : B) : pad D u v = D u v := by simp [pad]

omit [Fintype V] [Fintype U] in
lemma lift_cut {g : U → Bool} (h : Presents loc A x f) (h' : Presents loc B y g)
    (hs : 0 < σ)
    (ha : Balanced D (slice h hs) (slice h' hs) ε)
    (he : Expands D (slice h hs) (slice h' hs) γ) :
    Balanced (pad D) (physical loc x hs) (physical loc y hs) ε ∧
    Expands (pad D) (physical loc x hs) (physical loc y hs) γ := by
  have hf i j : pad D (loc (x i)) (loc (y j)) =
      D ((slice h hs).row i) ((slice h' hs).row j) :=
    pad_apply ((slice h hs).row i) ((slice h' hs).row j)
  refine ⟨⟨fun i ↦ ?_,fun j ↦ ?_⟩,fun S T ↦ ?_⟩
  · simpa only [level,physical,hf] using ha.left i
  · simpa only [level,physical,transpose,hf] using ha.right j
  · simpa only [crossing,rect,total,level,physical,hf] using he S T

end LinearArboricity.Cut.Draw

/-! A pool after payments and the ports of one color on its two sides. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V U X Y : Type*} [Fintype V] [Fintype U] [Fintype X] [Fintype Y]
    {A B : Finset V} {J Q : SimpleGraph V} {d : ℕ} {t : ℝ} {D : A → B → ℝ}
    {b f : U → Bool} {loc : U → V} {x : X → U} {y : Y → U}

structure PoolData (J Q : SimpleGraph V) (A B : Finset V) (d : ℕ) (t : ℝ)
    (D : A → B → ℝ) : Prop where
  start : PoolStart J Q A B d t
  growth : Growth 3000 d
  ready : Ready d
  large : L4 d ≤ t
  bounded : Bounded J d
  left : A ⊆ verts J
  right : B ⊆ verts J
  unpaid : Unpaid (array Q A B (share d J) t) D

structure Fits (H : PoolData J Q A B d t D) (loc : U → V) (b : U → Bool) : Prop
    extends Located loc b A B where
  first : Prepared J d t (rows loc A) H.start.left (array Q A B (share d J) t)
  second : Prepared J d t (rows loc B) H.start.right (transpose (array Q A B (share d J) t))

variable {H : PoolData J Q A B d t D} {σ : ℝ} {p : U → U} {z : Bool}

lemma PoolData.limits (H : PoolData J Q A B d t D) : Limits d :=
  Draw.limits ((H.growth.one 3).trans (Nat.le_ceil _))

def Result (d : ℕ) (W : V → V → ℝ) (loc : U → V) (x : X → U) (y : Y → U)
    (hs : 0 < σ) :=
  Balanced W (physical loc x hs) (physical loc y hs) (2/L3 d ^ 18) ∧
  Expands W (physical loc x hs) (physical loc y hs) (1/L2 d ^ 2100 / 200)

omit [Fintype V] [Fintype U] in
lemma Result.swap {W : V → V → ℝ} {hs : 0 < σ} (h : Result d W loc x y hs) :
    Result d (transpose W) loc y x hs := ⟨h.1.swap,h.2.swap⟩

omit [Fintype U] in
lemma PoolData.result (H : PoolData J Q A B d t D)
    {g : U → Bool} (hx : Presents loc A x f) (hy : Presents loc B y g) (hs : 0 < σ)
    (ha : PortSide J d t (slice hx hs) H.start.left (array Q A B (share d J) t))
    (hb : PortSide J d t (slice hy hs) H.start.right (transpose (array Q A B (share d J) t))) :
    Result d (pad D) loc x y hs := by
  obtain ⟨h₁,h₂⟩ := port_ratio H.start H.growth H.ready H.large H.bounded H.left H.right ha hb H.unpaid
  exact lift_cut hx hy hs h₁ h₂

omit [Fintype V] in
lemma Presents.head (hf : ∀ u, loc u ∈ A ↔ b u = z) (f : U → Bool) :
    Presents loc A (fun i : heads b f z ↦ (i:U)) (fun u ↦ decide (f u = true)) := by
  refine ⟨Subtype.val_injective,fun u ↦ ?_⟩
  simp [hf]

omit [Fintype V] in
lemma Presents.tail (hf : ∀ u, loc u ∈ A ↔ b u = !z) (e : heads b f z ≃ tails b f z) :
    Presents loc A (fun i ↦ (e i:U)) (fun u ↦ decide (f u = false)) := by
  refine ⟨fun _ _ h ↦ e.injective (Subtype.ext h),fun u ↦ ?_⟩
  simp only [decide_eq_true_eq,hf]
  constructor
  · rintro ⟨i,rfl⟩
    exact tails_mem.mp (e i).property
  intro h
  exact ⟨e.symm ⟨u,tails_mem.mpr h⟩,by simp⟩

omit [Fintype V] [Fintype U] [Fintype X] in
lemma Presents.every (h : Presents loc A x f) (hf : ∀ u, loc u ∈ A → f u = true) :
    Presents loc A x (fun _ ↦ true) := by
  refine ⟨h.1,fun u ↦ ?_⟩
  rw [h.2]
  exact ⟨fun hh ↦ ⟨rfl,hh.2⟩,fun hh ↦ ⟨hf _ hh.2,hh.2⟩⟩

omit [Fintype V] in
lemma Presents.all_rows (h : Presents loc A x (fun _ ↦ true)) (hs : 0 < 2*tau d) (v : A) :
    grouped (slice h hs) univ v = baseMass (rows loc A) d v := by
  rw [h.count]
  simp [mark,baseMass]

lemma Fits.all (a : Fits H loc b) (hx : Presents loc A x (fun _ ↦ true))
    (hy : Presents loc B y (fun _ ↦ true)) (hs : 0 < 2*tau d) :
    Result d (pad D) loc x y hs :=
  H.result hx hy hs (a.first.full H.limits (hx.all_rows hs))
    (a.second.full H.limits (hy.all_rows hs))

lemma Fits.some (a : Fits H loc b) {g : U → Bool}
    (hx : Presents loc A x f) (hy : Presents loc B y g)
    (hp : Passed (rows loc A) (array Q A B (share d J) t) (L3 d^9) t (1/2)
      (tau d) (testRange J d t) f)
    (hq : Passed (rows loc B) (transpose (array Q A B (share d J) t)) (L3 d^9) t
      (1/2) (tau d) (testRange J d t) g) :
    Result d (pad D) loc x y H.limits.pos :=
  H.result hx hy H.limits.pos (a.first.divided H.limits hp (hx.count H.limits.pos))
    (a.second.divided H.limits hq (hy.count H.limits.pos))

end LinearArboricity.Cut.Draw

/-!
Choose the orientation in one color. The two possible directions are
recorded on the original vertex set, so that a common pool can be assigned.
-/

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V U : Type*} [Fintype V] [Fintype U]
    {A B : Finset V} {J Q : SimpleGraph V} {d : ℕ} {t : ℝ} {D : A → B → ℝ}
    {b : U → Bool} {loc : U → V} {p : U → U} {H : PoolData J Q A B d t D}

noncomputable def direction (D : A → B → ℝ) (z : Bool) :=
  if z then pad D else transpose (pad D)

lemma Fits.orient (a : Fits H loc b) (h : Pairing p) :
    ∃ (f : U → Bool) (σ : ℝ) (hs : 0 < σ), Oriented p b f ∧ tau d ≤ σ ∧
      ∀ z (e : heads b f z ≃ tails b f z),
        Result d (direction D z) loc (fun i : heads b f z ↦ (i:U)) (fun i ↦ (e i:U)) hs := by
  have hc := H.limits
  by_cases hu : ∀ u, b (p u) ≠ b u
  · have hs : 0 < 2*tau d := mul_pos (by norm_num) hc.pos
    refine ⟨b,2*tau d,hs,⟨hu,fun _ ↦ rfl⟩,by linarith only [hc.pos],fun z e ↦ ?_⟩
    cases z
    · haveI : IsEmpty ↥(heads b b false) := by
        refine ⟨fun i ↦ ?_⟩
        obtain ⟨h₁,h₂⟩ := heads_mem.mp i.property
        exact Bool.false_ne_true (h₂.symm.trans h₁)
      refine ⟨⟨fun i ↦ isEmptyElim i,fun i ↦ isEmptyElim i⟩,fun S T ↦ ?_⟩
      have hz (R : Finset ↥(heads b b false)) (g : ↥(heads b b false) → ℝ) :
          ∑ i ∈ R, g i = 0 := sum_eq_zero fun i _ ↦ isEmptyElim i
      simp only [crossing,rect,total,hz,zero_add,min_self,mul_zero,le_refl]
    · have hh := (Presents.head a.left b).every (fun u hv ↦ decide_eq_true ((a.left u).mp hv))
      have ht := (Presents.tail a.right e).every (fun u hv ↦ decide_eq_true ((a.right u).mp hv))
      exact a.all hh ht hs
  obtain ⟨f,hf,hh⟩ := choose a.first.toCells a.second.toCells h H.start.bounds H.start.dual
    hc.large hc.cost (testRange J d t)
  refine ⟨f,tau d,hc.pos,⟨hf,fun h' ↦ (hu h').elim⟩,le_rfl,fun z e ↦ ?_⟩
  cases z
  · exact (a.some (Presents.tail a.left e) (Presents.head a.right f)
      (hh false).1 (hh true).2).swap
  · exact a.some (Presents.head a.left f) (Presents.tail a.right e)
      (hh true).1 (hh false).2

end LinearArboricity.Cut.Draw
