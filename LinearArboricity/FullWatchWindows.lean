import LinearArboricity.FullWatchPaths
import LinearArboricity.FullWatch
import LinearArboricity.PaymentBanks

/-! Window sets for an entire batch or an arbitrary collection of
previous batches. The pool endpoint sets are added once joins are known. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment

open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d l k h : ℕ}
    {A B : Finset (Finset V)} {b : Setup V} {i : b.Time} {s : Position b i.val}
    {c : ColorsAt b i s A}

namespace WindowSets

variable {G : SimpleGraph V} {X : Finset V}

omit [Fintype V] in
lemma Window.size (h : Window G l X) : X.card = l+1 := by
  obtain ⟨_,_,p,hp,rfl,rfl⟩ := h
  rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]

noncomputable def family (F : I → SimpleGraph V) (l : ℕ) :=
  univ.biUnion fun i => windows (F i) l

theorem watch {F : I → SimpleGraph V}
    (hd : ∀ i z, (F i).degree z ≤ 2) (hc : Fintype.card I ≤ d)
    (hl : log d ^ 12 ≤ ((l+1:ℕ):ℝ)) (hu : l+1 ≤ d) :
    Watch d 2 (family F l) := by
  refine ⟨?_,?_⟩
  · intro X hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    rwa [Window.size (mem_filter.mp hi).2]
  · intro v
    let T i := (windows (F i) l).filter (fun X => v ∈ X)
    have hs : (family F l).filter (fun X => v ∈ X) ⊆ univ.biUnion T := by
      intro X hx
      obtain ⟨hx,hv⟩ := mem_filter.mp hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hv⟩⟩
    refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ T (l+1)
      (fun i _ => overlap (hd i) v l)).trans ?_)
    rw [sq,card_univ]
    exact Nat.mul_le_mul hc hu

lemma size_bounds (hd : Pool.Large d) :
    log d ^ 12 ≤ ((window d + 1 : ℕ) : ℝ) ∧ window d + 1 ≤ d := by
  have hh : 4 * L2 d ^ 500 ≤ d := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith only [hd.regular.scale] : 4 ≤ L2 d)
      (pow_nonneg hd.regular.pos.le _)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hd.regular.one (by decide : 500+1 ≤ 5000)).trans
      (hd.separate.trans (four_le hd))
  have hu : (window d : ℝ) < L2 d ^ 500 + 1 := Nat.ceil_lt_add_one
    (pow_nonneg hd.regular.pos.le _)
  have he : 1 ≤ L2 d ^ 500 := one_le_pow₀ hd.regular.one
  have ht := (Clean.scale hd).1
  constructor
  · push_cast
    linarith only [ht,Nat.cast_nonneg (α := ℝ) (window d)]
  · exact_mod_cast (show (window d : ℝ) + 1 ≤ d by linarith only [hu,hh,he])

theorem batches {F : Colors V b.ks} (J : Finset b.Time)
    (hd : ∀ i ∈ J, ∀ k v, (F i k).degree v ≤ 2) :
    Watch b.d 3 (J.biUnion fun i => family (F i) (window b.d)) := by
  have hx (i) (hi : i ∈ J) : Watch b.d 2 (family (F i) (window b.d)) :=
    watch (hd i hi) (by simpa using b.stages i)
      (size_bounds b.large).1 (size_bounds b.large).2
  refine ⟨?_,?_⟩
  · intro X hX
    obtain ⟨i,hi,hX⟩ := mem_biUnion.mp hX
    exact (hx i hi).size _ hX
  · intro v
    let T i := (family (F i) (window b.d)).filter (fun X => v ∈ X)
    have hs : (J.biUnion fun i => family (F i) (window b.d)).filter (fun X => v ∈ X) ⊆
        J.biUnion T := by
      intro X hX
      obtain ⟨hX,hv⟩ := mem_filter.mp hX
      obtain ⟨i,hi,hX⟩ := mem_biUnion.mp hX
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hX,hv⟩⟩
    have hc : J.card ≤ b.d := by
      have hh := sum_le_sum (s := univ) (fun j _ =>
        (show 1 ≤ cost b.ks b.n j from (Stage.minimum_power _).pos.trans_le
          (minimum_cost b.schedule j)))
      rw [cost_sum b.schedule] at hh
      simp only [sum_const,card_univ,smul_eq_mul,mul_one,Label,Fintype.card_option,
        Fintype.card_fin] at hh
      refine (card_le_univ J).trans ?_
      rw [Fintype.card_fin]
      have := b.identity
      omega
    refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ T (b.d^2)
      (fun i hi => (hx i hi).overlap v)).trans ?_)
    rw [pow_succ' b.d 2]
    exact Nat.mul_le_mul_right _ hc

end WindowSets

omit [Fintype V] in
theorem Watch.collect (ha : Watch d k A) (hb : Watch d h B) (hd : 2 ≤ d) :
    Watch d (max k h + 1) (A ∪ B) := by
  refine ⟨fun X hx => (mem_union.mp hx).elim (ha.size X) (hb.size X),?_⟩
  intro v
  rw [filter_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add (ha.overlap v) (hb.overlap v)).trans ?_)
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem ColorsAt.all_windows (c : ColorsAt b i s A) :
    Watch b.d 2 (WindowSets.family c.F (window b.d)) :=
  WindowSets.watch c.split.degree (by simpa [Setup.Ink] using b.stages i)
    (WindowSets.size_bounds b.large).1 (WindowSets.size_bounds b.large).2

namespace Route

variable {z : Moves c c.saved} {R : Moves.Places c} (r : Route z R)

noncomputable def fullWatch := r.watched ∪ WindowSets.family c.F (window b.d)

theorem all_sets (hs : Picked r) (g : Scale.Growth 60000000 b.d) :
    Watch b.d 4 r.fullWatch :=
  (r.pool_watch hs g).collect c.all_windows (by exact_mod_cast b.transfer.two)

end Route

end LinearArboricity.Payment
