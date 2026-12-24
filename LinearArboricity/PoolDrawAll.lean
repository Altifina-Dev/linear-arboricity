import LinearArboricity.PoolLocal

/-! Simultaneous pool certificates for all expanders and all balls. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Pool

open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {G J : SimpleGraph V}
    {d : ℕ} {p : Option I → ℝ} {t : I → ℝ} {last : I} {P : Finset (SimpleGraph V)}

noncomputable def region (G : SimpleGraph V) (P : Finset (SimpleGraph V)) (d : ℕ) :
    (↥P ⊕ V) → Finset V :=
  Sum.elim (fun J => verts J.val) (fun v => ball G v (radius d))

def Good (G : SimpleGraph V) (P : Finset (SimpleGraph V)) (d : ℕ) (p : Option I → ℝ)
    (t : I → ℝ) (last : I) (W : Finset V) : (↥P ⊕ V) → Draw V I → Prop :=
  Sum.elim (fun J x => ∀ i ∈ univ, StageTest J.val d p t W i x)
    (fun v x => ∀ X ⊆ ball G v (radius d), X.Nonempty → SparseTest G d last X x)

lemma Good.read (G : SimpleGraph V) (P : Finset (SimpleGraph V)) (d : ℕ)
    (p : Option I → ℝ) (t : I → ℝ) (last : I) (W : Finset V) (k : ↥P ⊕ V)
    (x y : Draw V I) (h : ∀ a ∈ region G P d k, ∀ b ∈ region G P d k, x s(a,b) = y s(a,b)) :
    Good G P d p t last W k x ↔ Good G P d p t last W k y := by
  cases k with
  | inl J =>
    have he (i : I) : select J.val x (some i) = select J.val y (some i) := by
      ext a b
      exact and_congr_right fun hab => by
        rw [h a (mem_verts.mpr ⟨b, hab⟩) b (mem_verts.mpr ⟨a, hab.symm⟩)]
    simp only [Good, Sum.elim_inl, StageTest, DegreeTest, CutTest, he]
  | inr v =>
    refine forall_congr' fun X => forall_congr' fun hx => forall_congr' fun _ => ?_
    have he : inc (select G x (some last)) X = inc (select G y (some last)) X := by
      unfold inc
      rw [← card_arcs, ← card_arcs]
      congr 1
      refine filter_congr fun a ha => ?_
      obtain ⟨h1, h2⟩ := mem_product.mp ha
      exact and_congr_right fun _ => by rw [h _ (hx h2) _ (hx h1)]
    unfold SparseTest
    rw [he]

lemma Sizes.ball (s : Sizes d) (hg : Bounded G d) (v : V) :
    (Body.ball G v (radius d)).card ≤ n0 d :=
  (ball_le (fun x => (hg x).le) _ _).trans (radius_le s.growth s.ready)

lemma Sizes.overlap (s : Sizes d) (f : Family G d P) (hg : Bounded G d) (v : V) :
    (univ.filter fun k => v ∈ region G P d k).card ≤ 2 * n0 d := by
  let T := univ.filter fun J : ↥P => v ∈ verts J.val
  have ht : T.card ≤ (P.filter fun J => v ∈ verts J).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
    exact fun J hj => mem_filter.mpr ⟨J.property, (mem_filter.mp hj).2⟩
  have hs : T.card ≤ n0 d := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans (Nat.cast_le.mpr ht) ((f.overlap s.ready hg v).trans ?_)
    refine le_trans (pow_le_pow_right₀ s.ready.one (show 12 ≤ 2000 by decide)) ?_
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [Real.add_one_le_exp (L2 d ^ 2000)]
  have he : (univ.filter fun k => v ∈ region G P d k) ⊆
      T.image Sum.inl ∪ (Body.ball G v (radius d)).image Sum.inr := by
    intro k hk
    cases k with
    | inl J =>
      exact mem_union_left _ (mem_image.mpr ⟨J,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, rfl⟩)
    | inr w =>
      exact mem_union_right _ (mem_image.mpr ⟨w, ball_symm (mem_filter.mp hk).2, rfl⟩)
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans (s.ball hg v))))

lemma Valid.chance_good (h : Valid d p t last) (f : Family G d P) (hg : Bounded G d)
    (W : Finset V) (k : ↥P ⊕ V) :
    chance p (fun x => ¬ Good G P d p t last W k x) ≤ 1 / (n0 d : ℝ)^8 := by
  let n := n0 d
  have hn : (32 : ℝ) ≤ n := h.sizes.large
  have hp := tiny_pos n
  refine le_trans ?_ (tiny_sum hn)
  cases k with
  | inl J =>
    have hb : Bounded J.val d :=
      fun x => (degree_le_of_le (f.sub _ J.property)).trans_lt (hg x)
    refine le_trans (h.law.all (S := univ) (StageTest J.val d p t W)
      (fun i _ => h.stage (f.expander _ J.property) hb W i)) ?_
    rw [card_univ]
    have hc : (Fintype.card I : ℝ) ≤ n := by exact_mod_cast h.count
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg n) hp.le)]
  | inr v =>
    refine le_trans (h.law.subsets hn (h.sizes.ball hg v) (SparseTest G d last)
      (fun X _ _ => h.sparse G X)) ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn]) hp.le

theorem Valid.draw (h : Valid d p t last) (f : Family G d P) (hg : Bounded G d)
    (W : Finset V) : ∃ x : Draw V I, ∀ k, Good G P d p t last W k x := by
  refine h.law.avoid_tests h.sizes.large (region G P d) ?_
    (h.sizes.overlap f hg) _ (Good.read G P d p t last W) (h.chance_good f hg W)
  rintro (J | v)
  · exact (f.expander _ J.property).size
  · exact h.sizes.ball hg v

end LinearArboricity.Pool
