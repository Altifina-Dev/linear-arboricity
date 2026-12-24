import LinearArboricity.TagSites

/-! Tests for local counts and pair counts on the whole level. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w z a

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z} {W : Type a}
    [Fintype V] [Fintype I] [Fintype J] [Fintype W]
    {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {k K b N : ℝ} {cap : J → ℝ}

open Real LocalLemma Sampling

variable {L : Type a} [Fintype L] {A D H R n : ℝ} {j : L → J}

def Rows (j : L → J) (n : ℝ) :=
  ∀ p, ((univ.filter fun l => j l = p).card : ℝ) ≤ n

structure Cost (N n H A D : ℝ) : Prop where
  size : 0 ≤ n
  allowance : 0 ≤ A
  pos : 0 ≤ D
  total : N*n * exp (-H/4) ≤ A

variable {i : L → I} {s : L → ℝ} {g : L → V → ℝ} {Y : L → Finset V}
    {A' : ℝ}

theorem Law.linear (h : Law T name k K cap N) (bit : E → Bool) (hc : Cost N n H A D)
    (hj : Rows j n) (hv : ∀ l, TagTest.Vector (Y l) (g l) (s l) A')
    (hs : ∀ l, 0 < s l) (ha : 0 < A') (hr : 0 < R)
    (hh : ∀ l, H ≤ s l/(2*cap (j l)*R^2))
    (hd : ∀ l, 4*(1 + 2*(2*s l*(2*k))*D) ≤ s l/(2*cap (j l)*R^2)) (i : L → I) :
    RootTests (fun _ : W => coin (1/2))
      (fun x => ∀ l, ¬ A'/R*s l <
        |∑ v, g l v * inc (co T name bit (j l) (i l)) k x v|) A D := by
  let test := fun l =>
    ((h.level bit (j l)).data (i l)).test (hv l) (hs l) ha hr h.pos
  have ht : Scheduled test A D := by
    refine h.schedule hc.size (fun p => univ.filter (fun l => j l = p))
      hj ?_ hh ?_ hc.total
    · intro w l hw
      exact ⟨j l,read_linear (j := j l) (i := i l) (Y := Y l) hw,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    · intro l
      have hb : ((test l).read.card : ℝ) ≤ 2*s l*(2*k) :=
        ((h.level bit (j l)).data (i l)).input_card (hv l)
      have := hc.pos
      apply le_trans _ (hd l)
      gcongr
  exact ht.batch hc.allowance hc.pos

theorem Law.product (h : Law T name k K cap N) (bit : E → Bool) (hc : Cost N n H A D)
    (hj : Rows j n) (hr : 0 < R)
    (hh : ∀ l, H ≤ K/(4*cap (j l)*R^2))
    (hd : ∀ l, 4*(1 + 2*(4*K)*D) ≤ K/(4*cap (j l)*R^2)) (u v : L → V) :
    RootTests (fun _ : W => coin (1/2))
      (fun x => ∀ l, ¬ K/R < |pairs (co T name bit (j l)) k (u l) (v l) x -
        bias (co T name bit (j l)) k (u l) (v l)|) A D := by
  let test := fun l => (h.level bit (j l)).test (u l) (v l) hr
  have ht : Scheduled test A D := by
    refine h.schedule hc.size (fun p => univ.filter (fun l => j l = p))
      hj ?_ hh ?_ hc.total
    · intro w l hw
      exact ⟨j l,read_pair (j := j l) (x := u l) (y := v l) hw,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    · intro l
      have hb : ((test l).read.card : ℝ) ≤ 4*K := (h.level bit (j l)).card (u l) (v l)
      have := hc.pos
      apply le_trans _ (hd l)
      gcongr
  exact ht.batch hc.allowance hc.pos

variable {P : L → Finset J} {w : L → ℝ}

theorem Law.families (h : Law T name k K cap N) (bit : E → Bool) (hc : Cost N n H A D)
    (hj : ∀ p, ((univ.filter fun l => p ∈ P l).card : ℝ) ≤ n)
    (hl : Limited T name b) (hb : 0 < b) (hcap : ∀ j, cap j ≤ b)
    (hp : ∀ l, (P l).Nonempty) (hw : ∀ l, 0 < w l)
    (hs : ∀ l, ∑ v, ∑ j ∈ P l, ((T j (i l) v).card : ℝ) ≤ 4*k*w l)
    (hh : ∀ l, H ≤ b*w l/(8*(P l).card*√k))
    (hd : ∀ l, 4*(1 + 2*(4*k*w l)*D) ≤ b*w l/(8*(P l).card*√k)) :
    RootTests (fun _ : W => coin (1/2))
      (fun x => ∀ l, ¬ 2*b*w l*k^(-(3 : ℝ)/4) <
        energy (fun v z => ∑ j ∈ P l, co T name bit j (i l) v z) k x) A D := by
  let F := fun l => h.family bit (i l) hl hb (fun j _ => hcap j) (hp l) (hw l) (hs l)
  let test := fun l => (F l).test h.pos
  have ht : Scheduled test A D := by
    refine h.schedule hc.size (fun p => univ.filter (fun l => p ∈ P l))
      hj ?_ hh ?_ hc.total
    · intro z l hz
      obtain ⟨j,hj,hj'⟩ := read_family (T := T) (name := name) (P := P l)
        (i := i l) (w := z) hz
      exact ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
    · intro l
      have hh' : ((test l).read.card : ℝ) ≤ 4*k*w l := (F l).card
      have := hc.pos
      apply le_trans _ (hd l)
      gcongr
  exact ht.batch hc.allowance hc.pos

end LinearArboricity.Fragments
