import LinearArboricity.DenseFourEdges

/-! Composition across all four steps. The primary strands undergo
a three-cycle and each auxiliary pair returns to its original rows. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n m : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C D : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d e : Bool}
    {z z' a r c : Label n} {k : Fin 21} {j : Batch} {R : Finset (Label n)}
    {μ δ : ℝ} {p : Fin q → V → V}

def AcrossStep (K : SimpleGraph V) (v : Label n → Fin 5 → V) (k : Fin 4) (a r : Label n) :=
  K.Adj (v a k.castSucc) (v r k.succ)

def Backward (K : SimpleGraph V) (v : Label n → Fin 5 → V) (R : Finset (Label n)) :=
  ∀ a ∈ R, ∀ k : Fin 4, ∃ b ∈ R, K.Adj (v a k.succ) (v b k.castSucc)

omit [Fintype V] [NeZero n] in
lemma across_four {K : SimpleGraph V} {v : Label n → Fin 5 → V} {u w : Label n}
    (h₁ : AcrossStep K v 0 a r) (h₂ : AcrossStep K v 1 r c)
    (h₃ : AcrossStep K v 2 c u) (h₄ : AcrossStep K v 3 u w) : K.Reachable (v a 0) (v w 4) := by
  unfold AcrossStep at *
  exact h₁.reachable.trans (h₂.reachable.trans (h₃.reachable.trans h₄.reachable))

omit [NeZero n] in
lemma four_rows (d : Bool) (z z' : Label n) :
    stepRow d z z' (indexStep d 0) = z ∧ stepRow d z z' (indexStep d 1) = z' ∧
    stepRow d z z' (indexStep d 2) = z ∧ stepRow d z z' (indexStep d 3) = z' := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩

namespace Selection

variable (h : Selection H f T I F ω g W X t C b d z z')
    (hf : OriginalOnFree H f ω C X)
include h hf

lemma main_across (l : Fin 4) (he : stepRow d z z' (indexStep d l) = r)
    (ha : a = z ∨ a = z') (hn : r ≠ a) :
    let K := joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)
    let v := window f ω b.1 b.2.1 d
    AcrossStep K v l b.2.2 r ∧ AcrossStep K v l r b.2.2 ∧ AcrossStep K v l a a :=
  ⟨h.fresh_main hf (index_band d l) he false, (h.fresh_main hf (index_band d l) he true).symm,
    joined_colored _ (StrandID.intact_adj (h.unchanged_main hf ha (fun hh => hn (he.symm.trans hh))))⟩

lemma main_table :
    let K := joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)
    let v := window f ω b.1 b.2.1 d
    Backward K v {b.2.2,z,z'} ∧ K.Reachable (v b.2.2 0) (v z' 4) ∧
      K.Reachable (v z 0) (v b.2.2 4) ∧ K.Reachable (v z' 0) (v z 4) := by
  intro K v
  obtain ⟨h₀, h₁, h₂, h₃⟩ := four_rows d z z'
  have hn := h.rows.different
  have ha := h.main_across hf 0 h₀ (Or.inr rfl) hn
  have hb := h.main_across hf 1 h₁ (Or.inl rfl) hn.symm
  have hc := h.main_across hf 2 h₂ (Or.inr rfl) hn
  have hd := h.main_across hf 3 h₃ (Or.inl rfl) hn.symm
  refine ⟨?_, across_four ha.1 hb.2.2 hc.2.1 hd.1,
    across_four ha.2.1 hb.1 hc.2.2 hd.2.1, across_four ha.2.2 hb.2.1 hc.1 hd.2.2⟩
  intro a hu l
  simp only [mem_insert, mem_singleton] at hu
  rcases step_choice d z z' (indexStep d l) with he | he
  · obtain ⟨h₁, h₂, h₃⟩ := h.main_across hf l he (Or.inr rfl) hn
    unfold AcrossStep at h₁ h₂ h₃
    rcases hu with rfl | rfl | rfl
    · exact ⟨_, by simp, h₂.symm⟩
    · exact ⟨_, by simp, h₁.symm⟩
    · exact ⟨_, by simp, h₃.symm⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.main_across hf l he (Or.inl rfl) hn.symm
    unfold AcrossStep at h₁ h₂ h₃
    rcases hu with rfl | rfl | rfl
    · exact ⟨_, by simp, h₂.symm⟩
    · exact ⟨_, by simp, h₃.symm⟩
    · exact ⟨_, by simp, h₁.symm⟩

lemma aux_across (l : Fin 4) (he : stepRow d z z' (indexStep d l) = r) :
    let K := joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)
    let v := window f ω b.1 (auxInk b r) d
    AcrossStep K v l b.2.2 r ∧ AcrossStep K v l r b.2.2 :=
  by
    intro K v
    unfold AcrossStep v window
    rw [position_left, position_right]
    exact h.fresh_aux hf (index_band d l) he

lemma aux_along (l : Fin 4) (hr : r = z ∨ r = z')
    (he : stepRow d z z' (indexStep d l) ≠ r) :
    let K := joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)
    let v := window f ω b.1 (auxInk b r) d
    AcrossStep K v l b.2.2 b.2.2 ∧ AcrossStep K v l r r :=
  ⟨joined_colored _ (StrandID.intact_adj (h.unchanged_aux hf hr (mem_insert_self _ _) he)),
    joined_colored _ (StrandID.intact_adj (h.unchanged_aux hf hr
      (mem_insert_of_mem (mem_singleton_self _)) he))⟩

lemma aux_table (hr : r = z ∨ r = z') :
    let K := joined H f T I F ω g (four f ω C b d z z') (auxPaint b r f ω)
    let v := window f ω b.1 (auxInk b r) d
    Backward K v {b.2.2,r} ∧ ∀ a ∈ ({b.2.2,r} : Finset _), K.Reachable (v a 0) (v a 4) := by
  intro K v
  constructor
  · intro a hu l
    simp only [mem_insert, mem_singleton] at hu
    by_cases he : stepRow d z z' (indexStep d l) = r
    · obtain ⟨h₁, h₂⟩ := h.aux_across hf l he
      unfold AcrossStep at h₁ h₂
      rcases hu with rfl | rfl
      · exact ⟨_, by simp, h₂.symm⟩
      · exact ⟨_, by simp, h₁.symm⟩
    · obtain ⟨h₁, h₂⟩ := h.aux_along hf l hr he
      unfold AcrossStep at h₁ h₂
      rcases hu with rfl | rfl
      · exact ⟨_, by simp, h₁.symm⟩
      · exact ⟨_, by simp, h₂.symm⟩
  intro a hu
  simp only [mem_insert, mem_singleton] at hu
  obtain ⟨h₀, h₁, h₂, h₃⟩ := four_rows d z z'
  have hn := h.rows.different
  rcases hr with rfl | rfl
  · have ha := h.aux_across hf 0 h₀
    have hb := h.aux_along hf 1 (Or.inl rfl) (by rwa [h₁, ne_comm])
    have hc := h.aux_across hf 2 h₂
    have hd := h.aux_along hf 3 (Or.inl rfl) (by rwa [h₃, ne_comm])
    rcases hu with rfl | rfl
    · exact across_four ha.1 hb.2 hc.2 hd.1
    · exact across_four ha.2 hb.1 hc.1 hd.2
  · have ha := h.aux_along hf 0 (Or.inr rfl) (by rwa [h₀])
    have hb := h.aux_across hf 1 h₁
    have hc := h.aux_along hf 2 (Or.inr rfl) (by rwa [h₂])
    have hd := h.aux_across hf 3 h₃
    rcases hu with rfl | rfl
    · exact across_four ha.1 hb.1 hc.2 hd.2
    · exact across_four ha.2 hb.2 hc.1 hd.1

end Selection

end LinearArboricity.Dense.Template

/-! The two additional rows were chosen as partners in an end
matching. Their outer portions still join at that matching. Together
with the three-cycle and the parity argument, this puts all six
boundary vertices into a single new component. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n m : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C D : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d e : Bool}
    {z z' a r c : Label n} {k : Fin 21} {j : Batch} {R : Finset (Label n)}
    {μ δ : ℝ} {p : Fin q → V → V}

def boundaryAt (e : Bool) : Fin 5 := if e then 4 else 0

lemma position_side (d : Bool) : position d (boundaryAt d) = stop d := by cases d <;> rfl

omit [Fintype V] [NeZero n] in
lemma outer_portion {u : StrandID n} (hu : u.2 ∉ X) (hf : OriginalOnFree H f ω C X)
    (b : StrandID n) (d : Bool) (z z' : Label n) (e : Bool) :
    (colored H f ω (four f ω C b d z z') (u.paint f ω)).Reachable
      (u.vertex f ω (position d (boundaryAt e))) (u.vertex f ω (stop e)) := by
  have hh (k) (hk : ¬StrandID.band d k) : u.Intact H f ω (four f ω C b d z z') k := by
    have hc := hf u hu k
    have hn : u.pivot k ∉ switchSet b d z z' := fun hs => hk (mem_switchSet.mp hs).1
    exact ⟨hc.1, by rw [four, if_neg hn, hc.2]⟩
  cases e
  · apply SimpleGraph.Reachable.symm
    refine StrandID.between (Nat.zero_le _) ?_
    intro k _ hlt
    apply hh
    cases d
    · exact (Nat.not_lt_zero k.val hlt).elim
    · exact Nat.not_le.mpr hlt
  · refine StrandID.between (Nat.le_of_lt_succ (position d (boundaryAt true)).isLt) ?_
    intro k hle _
    apply hh
    cases d
    · exact Nat.not_lt.mpr hle
    · exact (Nat.not_le.mpr k.isLt hle).elim

namespace Selection

variable (h : Selection H f T I F ω g W X t C b d z z')
    (hf : OriginalOnFree H f ω C X)
include h hf

lemma matched_connection (hr : Rerouted H f T I F ω m μ δ P g) (hp : P ⊆ X) :
    let K := joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)
    let v := window f ω b.1 b.2.1 d
    K.Reachable (v z (boundaryAt b.2.1.1)) (v z' (boundaryAt b.2.1.1)) := by
  intro K v
  let u : StrandID n := (b.1, b.2.1, z)
  let w : StrandID n := (b.1, b.2.1, z')
  let e := b.2.1.1
  have hm : w = u.partner e := Prod.ext rfl (Prod.ext rfl h.rows.matched)
  have hc : Clean H f T I F ω b.1 b.2.1 z :=
    clean_of_available (x := (b.2.1, z))
      (fun hh => switch_free h.rows.first (hp (hr.covers hh))) _
  have he : K.Adj (u.vertex f ω (stop e)) (w.vertex f ω (stop e)) := by
    rw [hm, u.partner_vertex]
    exact joined_internal _ (hc.tip g e)
  exact ((outer_portion (u := u) (switch_free h.rows.first) hf b d z z' e).mono
    (joined_colored _)).trans (he.reachable.trans
    ((outer_portion (u := w) (switch_free h.rows.second) hf b d z z' e).symm.mono
      (joined_colored _)))

lemma main_paths (ht : Thin (joined H f T I F ω g C (b.paint f ω)) (T (b.paint f ω))) :
    Segments (joined H f T I F ω g C (b.paint f ω)) (T (b.paint f ω))
      {b.2.2,z,z'} (window f ω b.1 b.2.1 d) := by
  refine window_segments d ht ?_
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact h.run
  · exact fun k _ => hf _ (switch_free h.rows.first) k
  · exact fun k _ => hf _ (switch_free h.rows.second) k

lemma aux_paths (hr : r = z ∨ r = z')
    (ht : Thin (joined H f T I F ω g C (auxPaint b r f ω)) (T (auxPaint b r f ω))) :
    Segments (joined H f T I F ω g C (auxPaint b r f ω)) (T (auxPaint b r f ω))
      {b.2.2,r} (window f ω b.1 (auxInk b r) d) :=
  window_segments d ht fun _ ha k _ => hf _ (h.aux_unmarked hr ha) k

lemma outside_row (hr : r = z ∨ r = z') :
    ¬(joined H f T I F ω g C (b.paint f ω)).Reachable (b.vertex f ω (stop d))
      (window f ω b.1 b.2.1 d r 0) := by
  intro he
  rcases hr with hr | hr <;> subst r
  · exact h.rows.outside (he.trans ((hf.follow (a := (b.1, b.2.1, z))
      (switch_free h.rows.first) _ 0).mono (joined_colored _)))
  · exact h.rows.outside' (he.trans ((hf.follow (a := (b.1, b.2.1, z'))
      (switch_free h.rows.second) _ 0).mono (joined_colored _)))

lemma main_connected (hr : Rerouted H f T I F ω m μ δ P g) (hp : P ⊆ X)
    (ht : Thin (joined H f T I F ω g C (b.paint f ω)) (T (b.paint f ω)))
    (hk : Thin (joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)) (T (b.paint f ω))) :
    let K := joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)
    let v := window f ω b.1 b.2.1 d
    (∀ a ∈ ({b.2.2,z,z'} : Finset _), K.Reachable (v a 0) (v a 4)) ∧
      K.Reachable (b.vertex f ω (stop d)) (v z 0) := by
  intro K v
  have hs := h.main_paths hf ht
  have ho : Stable (joined H f T I F ω g C (b.paint f ω)) K {b.2.2,z,z'} v :=
    window_stable h hf fun _ hh hi => main_sub hh hi
  have ha : K.Reachable (v b.2.2 0) (v b.2.2 4) := by
    refine hs.around hk ho (mem_insert_self _ _) ?_
    intro r hu hh
    rw [mem_insert, mem_insert, mem_singleton] at hu
    rcases hu with he | hu
    · exact he
    have hl := hs.reach (mem_insert_self _ _) (boundaryAt d) 0
    apply False.elim
    apply h.outside_row hf hu
    rw [← position_side d]
    exact hl.trans hh
  obtain ⟨_, hl, hm, hn⟩ := h.main_table hf
  have hm' : K.Reachable (v b.2.2 0) (v z 0) := ha.trans hm.symm
  have hz : K.Reachable (v z 0) (v z' 4) := hm'.symm.trans hl
  have hz' : K.Reachable (v z 0) (v z' 0) := by
    have hh := h.matched_connection hf hr hp
    unfold boundaryAt at hh
    split at hh
    · exact (hz.trans hh.symm).trans hn.symm
    · exact hh
  refine ⟨?_, ?_⟩
  · intro r hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ha
    · exact hz'.trans hn
    · exact hz'.symm.trans hz
  · rw [← position_side d]
    suffices K.Reachable (v b.2.2 (boundaryAt d)) (v z 0) from this
    unfold boundaryAt
    split
    · exact hm.symm
    · exact hm'

end Selection

end LinearArboricity.Dense.Template
