import LinearArboricity.FullTerminalReturn

/-! Return bound including both endpoints of each end segment when
they are internal to the full path or based cycle. Specify the edge
immediately preceding the vertex to avoid exposing its own pair. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions

namespace Sequence

variable {V A : Type*} {G : SimpleGraph V} {s : ℕ} {P Q : Sequence G}
    {i k : ℕ} {b : Bool} {π : Continuation V A} {x : V → A}

lemma all_known_inclusive (hg : Girth G (2*s)) (hp : P.visible π b x (s+1)) (hq : Q.visible π b x (s+1))
    (hl : P.len = Q.len) (ht : P.turn b P.len = Q.turn b Q.len)
    (h0 : P.turn b 0 = Q.turn b 0) (h1 : P.turn b 1 = Q.turn b 1) :
    ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  apply oriented_eq (b := b) hl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact h0
    | succ i =>
      by_cases h : i = 0
      · exact h ▸ h1
      by_cases h' : i+(s+1) ≤ P.len
      · exact right (hp i (by omega) h') (hq i (by omega) (by omega))
          (ih i (by omega) (by omega)) (ih (i-1) (by omega) (by omega))
      · exact suffix_unique hg hl ht (by omega) hi (by omega) (ih i (by omega) (by omega))

end Sequence

open Directions Sequence

variable {V A I : Type*} {G : SimpleGraph V} {s m D n : ℕ}
    {P : I → Sequence G} {π : Continuation V A} {x : V → A}

namespace Collection

lemma fixed_inclusive (h : Collection P s m n) (B : Finset I) (b : Bool) (k l : ℕ) (u v : V)
    (hb : ∀ i ∈ B, (P i).visible π b x (s+1) ∧ (P i).len = l ∧ k+(s+1) ≤ (P i).len ∧
      (P i).turn b k = u ∧ (P i).turn b (k+1) = v) :
    B.card ≤ n := by
  rcases B.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  obtain ⟨T,ht,he⟩ := h.ends b ((P j).turn b 0) ((P j).turn b 1)
  have hu (i) (hi : i ∈ B) :
      (P i).turn b 0 = (P j).turn b 0 ∧ (P i).turn b 1 = (P j).turn b 1 := by
    obtain ⟨hp,hl,hs,hk,hv⟩ := hb i hi
    obtain ⟨hq,hl',_,hk',hv'⟩ := hb j hj
    exact first_known hp hq (hl.trans hl'.symm) hs (hk.trans hk'.symm) (hv.trans hv'.symm)
  refine le_trans (card_le_card_of_injOn (fun i => (P i).turn b (P i).len) ?_ ?_) ht
  · intro i hi
    exact he i (hu i hi).1 (hu i hi).2
  · intro i hi i' hi' hlast
    have hl := (hb i hi).2.1.trans (hb i' hi').2.1.symm
    exact h.separate i i' hl (all_known_inclusive h.girth (hb i hi).1 (hb i' hi').1 hl hlast
      ((hu i hi).1.trans (hu i' hi').1.symm) ((hu i hi).2.trans (hu i' hi').2.symm))

lemma count_inclusive [Fintype V] (h : Collection P s m n) (B : Finset I) (u : V)
    (hd : G.degree u ≤ D)
    (hb : ∀ i ∈ B, ∃ (b : Bool) (k : ℕ), k < (P i).len ∧ k+(s+1) ≤ (P i).len ∧
      (P i).turn b (k+1) = u ∧ (P i).visible π b x (s+1)) :
    B.card ≤ 2*(m*((m+1)*D))*n := by
  let C := (univ : Finset Bool) ×ˢ range m ×ˢ range (m+1) ×ˢ G.neighborFinset u
  let F (c : Bool × ℕ × ℕ × V) := B.filter fun i =>
    (P i).visible π c.1 x (s+1) ∧ (P i).len = c.2.2.1 ∧ c.2.1+(s+1) ≤ (P i).len ∧
      (P i).turn c.1 c.2.1 = c.2.2.2 ∧ (P i).turn c.1 (c.2.1+1) = u
  have he : B ⊆ C.biUnion F := by
    intro i hi
    obtain ⟨b,k,hk,hs,hv,hp⟩ := hb i hi
    have ha := (P i).adjacent b k hk
    rw [hv] at ha
    refine mem_biUnion.mpr ⟨(b,k,(P i).len,(P i).turn b k),?_,
      mem_filter.mpr ⟨hi,hp,rfl,hs,rfl,hv⟩⟩
    simp only [C,mem_product,mem_univ,mem_range,mem_neighborFinset]
    have := h.upper i
    exact ⟨trivial,by omega,by omega,ha.symm⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  have hf (c) (_ : c ∈ C) : (F c).card ≤ n :=
    h.fixed_inclusive (π := π) (x := x) (F c) c.1 c.2.1 c.2.2.1 c.2.2.2 u
      (fun _ hi => (mem_filter.mp hi).2)
  refine (sum_le_sum hf).trans ?_
  simp only [sum_const,smul_eq_mul,C,card_product,card_univ,Fintype.card_bool,
    card_range,card_neighborFinset_eq_degree]
  gcongr

end Collection
end LinearArboricity.Terminal


namespace LinearArboricity.Terminal.Collection
open LocalLemma Sampling Sequence

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I] {G : SimpleGraph V}
    {s m D n t : ℕ} {P : I → Sequence G} {π : Continuation V A}
    {p : V → A → ℝ} {δ : ℝ}

theorem returns_inclusive (h : Collection P s m n) (hd : ∀ u, G.degree u ≤ D)
    (hp : ∀ v a, 0 ≤ p v a)
    (hr : ∀ i b, t ≤ (((P i).tailPath b (s+1)).filter (rare π p δ)).card) :
    Returns p (fun i => (P i).passage π) (fun i => (P i).inside) t δ
      (2*(m*((m+1)*(D : ℝ)))*n) m := by
  refine ⟨fun _ _ _ h' => depends h', fun i => one ?_,
    fun i => Nat.cast_le.mpr (size.trans (h.upper i)),?_⟩
  · have := h.positive
    have := h.lower i
    omega
  intro u
  have ho (i) : ∃ b k, u ∈ (P i).inside →
      0 < k ∧ k < (P i).len ∧ k+s ≤ (P i).len ∧ (P i).turn b k = u := by
    by_cases hi : u ∈ (P i).inside
    · obtain ⟨b,k,hk⟩ := (P i).choose_side hi (h.lower i)
      exact ⟨b,k,fun _ => hk⟩
    · exact ⟨false,0,fun h => False.elim (hi h)⟩
  choose b k hk using ho
  let H := fun i => ((P i).tailPath (b i) (s+1)).filter (rare π p δ)
  refine ⟨H,fun i => (P i).specified π (b i), fun i x => (P i).visible π (b i) x (s+1),
    fun i _ => hr i _,?_,?_,?_⟩
  · intro i _ v hv
    exact test hp (mem_filter.mp hv).1 (mem_filter.mp hv).2
  · intro i _ x y h'
    exact revealed (Nat.succ_pos s) (filter_subset _ _) h'
  · intro x
    have h' := h.count_inclusive (π := π) (x := x)
      (univ.filter fun i => u ∈ (P i).inside ∧ (P i).visible π (b i) x (s+1)) u (hd u)
      (fun i hi => by
        obtain ⟨hu,hv⟩ := (mem_filter.mp hi).2
        obtain ⟨hk0,hk',hs,he⟩ := hk i hu
        exact ⟨b i,k i-1,by omega,by omega,by simpa only [Nat.sub_add_cancel hk0] using he,hv⟩)
    exact_mod_cast h'

end LinearArboricity.Terminal.Collection

namespace LinearArboricity.Terminal
open LocalLemma Sampling Directions Sequence Signs Links

namespace Multi

variable {V A I E : Type*} [Fintype V] [Fintype A] [Fintype I] {G : SimpleGraph V}
    {g : Ends E V} {R : Finset E} {s : ℕ} {P : I → Sequence G}
    {pair : Continuation V A} {p : V → A → ℝ} {M n δ d K : ℝ}

theorem return_charge_inclusive (hg : Girth G (2*s)) (hs : 0 < s)
    (hm : 1 ≤ M) (hn : 1 ≤ n) (hd : ∀ v, (G.degree v : ℝ) ≤ M)
    (hlo : ∀ i, 2*s ≤ (P i).len) (hhi : ∀ i, ((P i).len : ℝ) ≤ M)
    (hu : Separate P) (he : EndChoices P n)
    (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : ∀ i b, (s:ℝ)/2 ≤ (((P i).tailPath b (s+1)).filter (rare pair p δ)).card)
    (v : V) :
    ∑ i with v ∈ (P i).inside, mean (weight p) (event ((P i).passage pair)) ≤
      2*(M*((M+1)*M))*n*δ^((s:ℝ)/2) := by
  have hc := collection hg hs hlo hhi hu he
  have h := hc.returns_inclusive (fun u => Nat.le_floor (hd u)) hp
    (fun i b => Nat.ceil_le.mpr (hr i b))
  have hm' := Nat.floor_le (zero_le_one.trans hm)
  have hn' := Nat.floor_le (zero_le_one.trans hn)
  refine (h.charge hp ht hδ.le hδ' v).trans (mul_le_mul ?_ ?_ (by positivity)
    (by have := zero_le_one.trans hm; have := zero_le_one.trans hn; positivity))
  · gcongr
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ' (Nat.le_ceil _)

theorem returns_inclusive {P : I → Sequence (graph g R)}
    (hd : 2 ≤ d) (hk : 0 ≤ K) (hn : 1 ≤ n) (hs : 0 < s)
    (hg : Above g R (2*s)) (hm : ∀ v, (Signs.degree g R v:ℝ) ≤ d^K)
    (hlo : ∀ i, 2*s ≤ (P i).len) (hhi : ∀ i, ((P i).len:ℝ) ≤ d^K)
    (hu : Separate P) (he : EndChoices P n)
    (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : ∀ i b, (s:ℝ)/2 ≤ (((P i).tailPath b (s+1)).filter (rare pair p δ)).card)
    (v : V) :
    ∑ i with v ∈ (P i).inside, mean (weight p) (event ((P i).passage pair)) ≤
      d^(3*K+2)*n*δ^((s:ℝ)/2) := by
  have h := simple_girth hg (r := 2*s) (by push_cast; exact le_rfl)
  have hh : 1 ≤ d^K := Real.one_le_rpow (by linarith) hk
  refine (return_charge_inclusive h hs hh hn (fun u =>
    (Nat.cast_le.mpr (degree_le _ _ _)).trans (hm u)) hlo hhi hu he hp ht hδ hδ' hr v).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (polynomial hd hk) (zero_le_one.trans hn)) (by positivity)

end Multi
end LinearArboricity.Terminal
