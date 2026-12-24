import LinearArboricity.Tickets

/-! A simultaneous local-lemma estimate for the three round loads. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Separation
open Sampling LocalLemma

universe u

variable {V : Type u} [Fintype V] {C : V → Finset V} {k : ℕ}

noncomputable def demand (C : V → Finset V) (v : V) (i : Fin 3) (x : Draw V) :=
  (((arrivals C v).filter fun u => color C x u = i).card : ℝ)

theorem demand_reads (C : V → Finset V) (v : V) (i : Fin 3) :
    Reads (demand C v i) (inputs C v) := by
  intro x y he
  unfold demand
  congr 2
  exact filter_congr fun u hu => by
    unfold color
    rw [he _ (mem_image.mpr ⟨u,hu,rfl⟩)]

theorem Conflicts.change (h : Conflicts C k) (v : V) (i : Fin 3)
    {B : Finset V} (hb : B ∈ inputs C v) (x y : Draw V) (he : ∀ A, A ≠ B → x A = y A) :
    demand C v i x ≤ demand C v i y + 2 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  let T (a : Draw V) := (arrivals C v).filter (fun w => color C a w = i)
  have hc : T x ⊆ T y ∪ block C u := by
    intro w hw
    obtain ⟨hw,hc⟩ := mem_filter.mp hw
    by_cases ha : block C w = block C u
    · exact mem_union_right _ (ha ▸ mem_insert_self _ _)
    · apply mem_union_left
      refine mem_filter.mpr ⟨hw,?_⟩
      unfold color at hc ⊢
      rwa [he _ ha] at hc
  have hh := ((card_le_card hc).trans (card_union_le _ _)).trans
    (Nat.add_le_add le_rfl (h.block_size (arrival_live hu)))
  change ((T x).card : ℝ) ≤ (T y).card + 2
  exact_mod_cast hh

theorem Conflicts.changes (h : Conflicts C k) (v : V) (i : Fin 3) :
    Changes (demand C v i) (inputs C v) (fun _ => 2) := by
  intro B hb x y he
  rw [abs_le]
  constructor
  · linarith only [h.change v i hb y x (fun A ha => (he A ha).symm)]
  · linarith only [h.change v i hb x y he]

noncomputable def uniform (_ : Finset V) (_ : Fin 6) : ℝ := 1/6

omit [Fintype V] in
theorem uniform_sum (B : Finset V) : ∑ i, uniform B i = 1 := by norm_num [uniform]

noncomputable def chance (i : Fin 3) : ℝ := (3 - i.val : ℝ)/6

omit [Fintype V] in
theorem ticket_mean (B : Finset V) (b : Bool) (i : Fin 3) :
    mean (uniform B) (fun a => if ticket b a = i then 1 else 0) = chance i := by
  have he : ∀ b : Bool, ∀ i : Fin 3,
      (univ.filter fun a : Fin 6 => ticket b a = i).card + i.val = 3 := by decide
  unfold mean
  simp only [uniform,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (((univ.filter fun a : Fin 6 => ticket b a = i).card : ℝ)) + i.val = 3 := by
    exact_mod_cast he b i
  unfold chance
  linarith

theorem Conflicts.small (h : Conflicts C k) (B : Finset V) (T : Finset V)
    (ht : ∀ v ∈ T, B ∈ inputs C v) : T.card ≤ 4 :=
  (card_le_card (show T ⊆ univ.filter (fun v => B ∈ inputs C v) from
    fun v hv => mem_filter.mpr ⟨mem_univ _,ht v hv⟩)).trans (h.column B)

noncomputable local instance (priority := 2500) drawDec (W : Type u) :
    DecidableEq (Finset W) := Classical.typeDecidableEq _

theorem demand_mean (C : V → Finset V) (v : V) (i : Fin 3) :
    mean (weight (uniform (V := V))) (demand C v i) = (arrivals C v).card * chance i := by
  have he (x : Draw V) : demand C v i x =
      ∑ u ∈ arrivals C v, if color C x u = i then (1 : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hh (u : V) :
      mean (weight (uniform (V := V))) (fun x => if color C x u = i then 1 else 0) = chance i := by
    unfold color
    exact (mean_coordinate (p := uniform (V := V)) uniform_sum (block C u)
      (fun a => if ticket (lead (block C u) u) a = i then 1 else 0)).trans
        (ticket_mean (block C u) (lead (block C u) u) i)
  simp only [mean,he,mul_sum]
  rw [sum_comm]
  exact (sum_congr rfl (fun u _ => hh u)).trans (by rw [sum_const,nsmul_eq_mul])

end LinearArboricity.Separation

/-! The three rounds need strict slack in the bounds on prescribed
positions. It suffices to control the number of arrivals to within
k/50 at each vertex and in each round. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Separation
open Sampling LocalLemma

universe u

variable {V : Type u} [Fintype V] {C : V → Finset V} {k : ℕ}

theorem log_cost (hk : 20000 ≤ log k) :
    1000000 * log k ^ 2 ≤ k ∧ 2 * (k : ℝ) ≤ exp (10 * log k) ∧ 12 ≤ exp (10 * log k) := by
  have hp : (0 : ℝ) < k := by
    by_contra! h
    have hh := h.antisymm (Nat.cast_nonneg _)
    rw [hh,log_zero] at hk
    norm_num at hk
  have he : (log k / 4) ^ 4 ≤ (k : ℝ) := by
    calc
      _ ≤ exp (log k / 4) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (log k/4)]) _
      _ = k := by
        rw [← Real.exp_nat_mul,show ((4 : ℕ) : ℝ) * (log k / 4) = log k by ring,exp_log hp]
  have hx : 256000000 ≤ log k ^ 2 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · linarith only [he, mul_le_mul_of_nonneg_right hx (sq_nonneg (log k))]
  · have hh : 2 ≤ exp (9 * log k) := by linarith only [hk,add_one_le_exp (9*log k)]
    rw [show 10 * log k = 9 * log k + log k by ring,exp_add,exp_log hp]
    exact mul_le_mul_of_nonneg_right hh hp.le
  · linarith only [hk,add_one_le_exp (10*log k)]

attribute [local instance 2500] drawDec

theorem Conflicts.draw (h : Conflicts C k) (hk : 20000 ≤ log k) :
    ∃ x : Draw V, ∀ v i, demand C v i x ≤ (arrivals C v).card * chance i + k / 50 := by
  obtain ⟨hl,hu,hc⟩ := log_cost hk
  have hw (B : Finset V) (b : Fin 6) : 0 ≤ uniform B b := by norm_num [uniform]
  have hq (B : Finset V) : mean (uniform B) (fun b => @ite ℝ (b = 0) (Classical.propDecidable _) 0 1) ≤ 1 := by
    refine le_trans (sum_le_sum (fun b _ => ?_)) (uniform_sum B).le
    by_cases h : b = 0 <;> simp [h,uniform]
  have hr (v : V) : ((inputs C v).card : ℝ) ≤ 2 * k := by exact_mod_cast h.read v
  have hn (B : Finset V) :
      ((univ.filter fun p : V × Fin 3 => B ∈ inputs C p.1).card : ℝ) ≤ exp (10 * log k) := by
    apply le_trans _ hc
    let T := univ.filter fun v => B ∈ inputs C v
    have hh : univ.filter (fun p : V × Fin 3 => B ∈ inputs C p.1) ⊆ T ×ˢ univ := by
      intro p hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,mem_univ _⟩
    have hb := card_le_card hh
    have ha : T.card ≤ 4 := h.small B T (fun _ hv => (mem_filter.mp hv).2)
    rw [card_product,card_univ,Fintype.card_fin] at hb
    exact_mod_cast (show (univ.filter fun p : V × Fin 3 => B ∈ inputs C p.1).card ≤ 12
      by omega)
  have ht (p : V × Fin 3) : log k ^ 2 + (1/1000 : ℝ)^2 *
      ((∑ _j ∈ inputs C p.1, (1 : ℝ)) * 2^2) ≤ (1/1000 : ℝ) * (k/50) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    linarith only [hl,hr p.1,Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨x,hx⟩ := concentrate (p := uniform (V := V)) (a := fun _ => 0) (q := fun _ => 1) hw uniform_sum hq
    (by linarith : 100 ≤ log k) (fun p : V × Fin 3 => demand C p.1 p.2)
    (fun p => inputs C p.1) (fun _ => 2) (fun _ => 1/1000) (fun _ => k/50)
    (fun p => demand_reads C p.1 p.2) (fun p => h.changes p.1 p.2)
    (fun p => (hr p.1).trans hu) hn (fun _ => by norm_num) ht
  refine ⟨x,?_⟩
  intro v i
  have hh : demand C v i x - mean (weight (uniform (V := V))) (demand C v i) ≤ k / 50 :=
    (abs_le.mp (hx (v,i))).2
  rw [demand_mean] at hh
  linarith

noncomputable def cap (k : ℕ) (i : Fin 3) := 3 * (k : ℝ) / (2 * 2 ^ i.val)

noncomputable def prescribed (C : V → Finset V) (f : V → Fin 3) (v : V) (i : Fin 3) :=
  univ.filter fun u => (v ∈ C u ∧ f u = i) ∨ (u ∈ C v ∧ f v = i)

def ThreeRounds (C : V → Finset V) (k : ℕ) (f : V → Fin 3) : Prop :=
  ProperOn C univ f ∧ ∀ v i, ((prescribed C f v i).card : ℝ) ≤ cap k i + 2

theorem Conflicts.schedule (h : Conflicts C k) (hk : 20000 ≤ log k) :
    ∃ f, ThreeRounds C k f := by
  obtain ⟨x,hx⟩ := h.draw hk
  obtain ⟨f,hf,he⟩ := h.extend x
  refine ⟨f,hf,?_⟩
  intro v i
  have hs : prescribed C f v i ⊆
      ((arrivals C v).filter fun u => color C x u = i) ∪ C v := by
    intro u hu
    by_cases hn : u ∈ C v
    · exact mem_union_right _ hn
    obtain ⟨hv,hh⟩ := ((mem_filter.mp hu).2).resolve_right (fun ha => hn ha.1)
    have ha : u ∈ arrivals C v := mem_filter.mpr ⟨mem_univ _,hv,hn⟩
    exact mem_union_left _ (mem_filter.mpr ⟨ha,(he u (arrival_live ha)).symm.trans hh⟩)
  have hc : ((prescribed C f v i).card : ℝ) ≤ demand C v i x + 2 := by
    unfold demand
    exact_mod_cast ((card_le_card hs).trans (card_union_le _ _)).trans
      (Nat.add_le_add le_rfl (h.size v))
  have hd : ((arrivals C v).card : ℝ) ≤ 2 * k := by exact_mod_cast h.arrive v
  have hh := hx v i
  have hp := Nat.cast_nonneg (α := ℝ) k
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by exact (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl|rfl|rfl <;>
    norm_num [cap,chance] at hh ⊢ <;> linarith

end LinearArboricity.Separation
