import LinearArboricity.BodyExtract

/-! The two hypercube estimates in §7. A matching cut through each edge
suffices. This also handles a disjoint union of subgraphs of cubes. -/

open Finset SimpleGraph Real LinearArboricity.Body
open scoped Classical

namespace LinearArboricity.Cube

universe u v w

variable {V : Type u} {I : Type v} {J : Type w} {G : SimpleGraph V}

def graph (I : Type v) : SimpleGraph (I → Bool) where
  Adj x y := ∃! i, x i ≠ y i
  symm _ _ h := by simpa only [ne_comm] using h
  loopless _ h := by obtain ⟨_,h,_⟩ := h; exact h rfl

def Splits (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → ∃ f : V → Bool, f x ≠ f y ∧
    ∀ a b c, G.Adj a b → G.Adj a c → f a ≠ f b → f a ≠ f c → b = c

lemma split_copies {a : V → J} {w : V → I → Bool}
    (hi : ∀ x y, a x = a y → w x = w y → x = y)
    (h : ∀ ⦃x y⦄, G.Adj x y → a x = a y ∧ (graph I).Adj (w x) (w y)) : Splits G := by
  intro x y he
  obtain ⟨i,hi',_⟩ := (h he).2
  refine ⟨fun z => w z i,hi',?_⟩
  intro u v z hv hz hv' hz'
  refine hi _ _ ((h hv).1.symm.trans (h hz).1) (funext fun j => ?_)
  by_cases hj : j = i
  · subst j
    change w u i ≠ w v i at hv'
    change w u i ≠ w z i at hz'
    cases h₁ : w u i <;> cases h₂ : w v i <;> cases h₃ : w z i <;>
      simp_all only [ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false]
  · have hb : w u j = w v j := by
      by_contra hn
      exact hj ((show ∃! k, w u k ≠ w v k from (h hv).2).unique hn hv')
    have hc : w u j = w z j := by
      by_contra hn
      exact hj ((show ∃! k, w u k ≠ w z k from (h hz).2).unique hn hz')
    exact hb.symm.trans hc

lemma split_embedded {w : V → I → Bool} (hi : Function.Injective w)
    (h : ∀ ⦃x y⦄, G.Adj x y → (graph I).Adj (w x) (w y)) : Splits G :=
  split_copies (a := fun _ => ()) (w := w) (fun _ _ _ he => hi he) fun _ _ he => ⟨rfl,h he⟩

lemma split_subgraph {H : SimpleGraph (I → Bool)} (h : H ≤ graph I) : Splits H :=
  split_embedded (w := id) Function.injective_id h

variable [Fintype V] {Y : Finset V} {s : ℕ}

theorem Splits.min_degree (h : Splits G) (hn : Y.Nonempty)
    (hs : ∀ v ∈ Y, s ≤ degIn G Y v) : 2^s ≤ Y.card := by
  induction s generalizing Y with
  | zero => exact card_pos.mpr hn
  | succ s ih =>
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (hs x hx))
    obtain ⟨ha,hy⟩ := mem_inter.mp hy
    obtain ⟨f,hf,hb⟩ := h x y ((mem_neighborFinset G x y).mp ha)
    let A (b : Bool) := Y.filter fun v => f v = b
    have hc (b : Bool) (hz : (A b).Nonempty) : 2^s ≤ (A b).card := by
      apply ih hz
      intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      have hd : degIn G (Y \ A b) v ≤ 1 := by
        apply card_le_one.mpr
        intro z hz t ht
        obtain ⟨hz,hz'⟩ := mem_inter.mp hz
        obtain ⟨ht,ht'⟩ := mem_inter.mp ht
        obtain ⟨hz',hz''⟩ := mem_sdiff.mp hz'
        obtain ⟨ht',ht''⟩ := mem_sdiff.mp ht'
        exact hb v z t ((mem_neighborFinset G v z).mp hz) ((mem_neighborFinset G v t).mp ht)
          (fun e => hz'' (mem_filter.mpr ⟨hz',e.symm.trans he⟩))
          (fun e => ht'' (mem_filter.mpr ⟨ht',e.symm.trans he⟩))
      have hsum : degIn G (A b) v + degIn G (Y \ A b) v = degIn G Y v := by
        rw [← deg_union G disjoint_sdiff_self_right,union_sdiff_of_subset (filter_subset _ _)]
      have := hs v hv
      omega
    have hx' := hc (f x) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have hy' := hc (f y) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    have hdis : Disjoint (A (f x)) (A (f y)) := disjoint_left.mpr
      fun _ hu hv => hf ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
    have hcard := card_le_card (union_subset (filter_subset (fun v => f v = f x) Y)
      (filter_subset (fun v => f v = f y) Y))
    rw [card_union_of_disjoint hdis] at hcard
    rw [pow_succ]
    omega

theorem Splits.low (h : Splits G) (hn : Y.Nonempty) :
    ∃ v ∈ Y, degIn G Y v ≤ Nat.log 2 Y.card := by
  obtain ⟨v,hv,hb⟩ := exists_min_image Y (degIn G Y) hn
  exact ⟨v,hv,Nat.le_log_of_pow_le (by decide) (h.min_degree hn hb)⟩

theorem Splits.incidences (h : Splits G) (Y : Finset V) :
    inc G Y ≤ 2 * (Y.card * Nat.log 2 Y.card) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with h0 | hn
    · simp [h0,inc,between]
    obtain ⟨v,hv,hb⟩ := h.low hn
    have ht := ih _ (erase_ssubset hv)
    have hu := Nat.mul_le_mul_left (Y.erase v).card
      (Nat.log_mono_right (b := 2) (card_le_card (erase_subset v Y)))
    have hd : degIn G (Y.erase v) v ≤ degIn G Y v :=
      card_le_card (inter_subset_inter_left (erase_subset v Y))
    have he := inc_insert G (notMem_erase v Y)
    rw [insert_erase hv] at he
    have hh := congrArg (· * Nat.log 2 Y.card) (card_erase_add_one hv)
    simp only [add_mul,one_mul] at hh
    omega

lemma internal_count (G : SimpleGraph V) (Y : Finset V) :
    inc G Y = 2 * (inside G Y).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  refine Eq.trans ?_ (sum_subset (subset_univ Y) ?_)
  · exact sum_congr rfl fun _ hv => (inside_degree G hv).symm
  · intro v _ hv
    exact degree_out (fun he => hv (show v ∈ Y by
      obtain ⟨u,hu⟩ := mem_verts.mp he
      exact hu.2.1))

theorem Splits.edges (h : Splits G) (Y : Finset V) :
    (inside G Y).edgeFinset.card ≤ Y.card * Nat.log 2 Y.card := by
  have hh := h.incidences Y
  rw [internal_count] at hh
  omega

theorem Splits.total (h : Splits G) :
    G.edgeFinset.card ≤ Fintype.card V * Nat.log 2 (Fintype.card V) := by
  have hh := h.incidences univ
  have he : inc G univ = 2 * G.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp [inc,between,degIn]
  rw [he,card_univ] at hh
  omega

lemma log_le {m : ℕ} (hm : 0 < m) : (Nat.log 2 m : ℝ) ≤ log m / log 2 := by
  have he : ((2 : ℝ) ^ Nat.log 2 m) ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl

theorem Splits.real_bound (h : Splits G) (hn : Y.Nonempty) :
    ((inside G Y).edgeFinset.card : ℝ) ≤ Y.card * (log Y.card / log 2) := by
  refine (Nat.cast_le.mpr (h.edges Y)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (log_le (card_pos.mpr hn)) (Nat.cast_nonneg _)

end LinearArboricity.Cube
