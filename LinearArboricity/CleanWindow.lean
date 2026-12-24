import LinearArboricity.Segments

/-! The clean-edge estimate of §9.2.4 after the five most recent
transfers. Instead of summing distances between successive losses
we partition a path into pieces of length between 1000 and 1999. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {G H F : SimpleGraph V} {U X Y : Finset V}
    {r : V → ℕ} {n g : ℕ} {x y z : V} {S : Finset (Sym2 V)}

noncomputable def used (Y : Finset V) (p : G.Walk x y) :=
  (p.support.filter (· ∈ Y)).length

noncomputable def flag (Y : Finset V) (x : V) := if x ∈ Y then 1 else (0 : ℕ)

omit [Fintype V] in
theorem loss {A S : Finset (Sym2 V)}
    (h : ∀ x y, G.Adj x y → s(x,y) ∈ A → x ∉ Y → y ∉ Y → s(x,y) ∈ S)
    (p : G.Walk x y) :
    count A p + flag Y x ≤ count S p + 2 * used Y p := by
  induction p with
  | @nil x => by_cases hx : x ∈ Y <;> simp [count,used,flag,hx]
  | @cons x y z ha p ih =>
    have he := h x y ha
    have hc (T : Finset (Sym2 V)) : count T (p.cons ha) = count T p +
        if s(x,y) ∈ T then 1 else 0 := by
      by_cases hh : s(x,y) ∈ T <;> simp [count,hh]
    have hu : used Y (p.cons ha) = used Y p + flag Y x := by
      by_cases hx : x ∈ Y <;> simp [used,flag,hx]
    rw [hc,hc,hu]
    unfold flag at *
    split_ifs at * <;> first | omega | tauto

def Recent (G : SimpleGraph V) (Y : Finset V) (n : ℕ) :=
  ∀ x, (Body.ball G x 2000 ∩ Y).card ≤ 4 * n

theorem Recent.zero (G : SimpleGraph V) : Recent G ∅ 0 := by
  intro x
  simp

open Transfer in
theorem Recent.next {M : SimpleGraph V} {d : ℕ} {P : Finset (Sym2 V)}
    {I : Type*} {ψ : I → ↥P → ℝ} {T : Finset (Finset V)} {B : Finset ↥P}
    (h : Recent G Y n) (a : Round G M P ψ T d B)
    (he : Eligible G M P d) (hs : M ≤ G) :
    Recent G (Y ∪ blocked M B) (n+1) := by
  intro x
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans ((Nat.add_le_add (h x)
    (a.ball (r := 2000) (by decide) he hs x)).trans_eq (by ring))

theorem Recent.short (h : Recent G Y n) (hs : H ≤ G) (p : H.Walk x y)
    (hp : p.IsPath) (hl : p.length ≤ 2000) : used Y p ≤ 4*n := by
  unfold used
  rw [← List.toFinset_card_of_nodup (hp.support_nodup.filter _)]
  apply le_trans _ (h x)
  apply card_le_card
  intro z hz
  obtain ⟨hu,hz⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(p.takeUntil z hu).mapLe hs,?_⟩,
    of_decide_eq_true hz⟩
  simpa using (p.length_takeUntil_le hu).trans hl

theorem Separated.clean_short (h : Separated H F U X r g)
    (hy : Recent G Y n) (hn : n ≤ 5) (hs : H ≤ G) (ht : Covers H (X ∪ Y) S)
    {p : H.Walk x y} (hp : p.IsPath) (hl : 1000 ≤ p.length) (hu : p.length ≤ 2000) :
    p.length ≤ 5 * count S p := by
  let A := (Cycles.keep H (· ∉ X)).edgeFinset
  have ha : Covers H X A := fun _ _ he hx hy => mem_edgeFinset.mpr ⟨he,hx,hy⟩
  have hb : ∀ x y, H.Adj x y → s(x,y) ∈ A → x ∉ Y → y ∉ Y → s(x,y) ∈ S := by
    intro x y he ha hx hy
    have hu : (Cycles.keep H (· ∉ X)).Adj x y := mem_edgeFinset.mp ha
    exact ht x y he (fun he => (mem_union.mp he).elim hu.2.1 hx)
      (fun he => (mem_union.mp he).elim hu.2.2 hy)
  have hc := loss hb p
  have hd := hy.short hs p hp hu
  have he := h.clean ha hp
  omega

theorem Separated.clean_window (h : Separated H F U X r g)
    (hy : Recent G Y n) (hn : n ≤ 5) (hs : H ≤ G) (ht : Covers H (X ∪ Y) S)
    {p : H.Walk x y} (hp : p.IsPath) (hl : 1000 ≤ p.length) :
    p.length ≤ 5 * (p.edges.filter (· ∈ S)).length := by
  suffices hh : ∀ m : ℕ, ∀ {x : V} (p : H.Walk x y), p.IsPath →
      1000 ≤ p.length → p.length ≤ m → p.length ≤ 5 * count S p from hh _ _ hp hl le_rfl
  intro m
  induction m with
  | zero => intro x p _ hl hu; omega
  | succ m ih =>
    intro x p hp hl hu
    by_cases hm : p.length ≤ 2000
    · exact h.clean_short hy hn hs ht hp hl hm
    obtain ⟨z,a,b,he,rfl⟩ := Separation.segment p hl
    have ha := h.clean_short hy hn hs ht hp.of_append_left he.ge (by omega)
    rw [Walk.length_append] at hu hm ⊢
    have hb := ih b hp.of_append_right (by omega) (by omega)
    rw [count_append]
    omega

end LinearArboricity.Separation
