import LinearArboricity.FullLinePlan

/-! Total capacities include every socket at its designated end. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → (V ⊕ Sym2 V) × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

omit [Fintype C] [Fintype J] in
theorem tally_whole (g : Arc V I U → ℝ) (i : I) (v : V) (b d : Bool) :
    tally (port l a d) g (whole i (.inl v) b) =
    if d = b then tally (Prod.fst ∘ a i d) (fun e => g (.inl (i,e))) (.inl v) +
      ∑ z ∈ stripe l i v b, g (.inr z) else 0 := by
  have he (z : U) : port l a d (.inr z) = whole i (.inl v) b ↔
      d = b ∧ l.grp z = i ∧ l.vtx z = v ∧ l.dir z = b := by
    by_cases hz : l.dir z = d
    · simp [port,pos,hz,whole,collect,atTag,and_left_comm,and_comm]
    · simp [port,pos,hz,whole,collect,atHub]
      grind
  rw [tally,Fintype.sum_sum_type]
  simp only [he,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i]
  · by_cases hd : d = b
    · simp [port,pos,collect,whole,hd,tally,stripe,sum_filter]
    · simp [port,pos,collect,whole,hd]
  · intro j hj
    simp [port,pos,collect,whole,hj]

omit [Fintype C] [Fintype J] in
theorem net_whole (g : Arc V I U → ℝ) (i : I) (v : V) (b : Bool) :
    net (port l a false) (port l a true) g (whole i (.inl v) b) =
    (if b then -1 else 1) * (tally (Prod.fst ∘ a i b) (fun e => g (.inl (i,e))) (.inl v) +
      ∑ z ∈ stripe l i v b, g (.inr z)) := by
  rw [net_eq,tally_whole,tally_whole]
  cases b <;> simp

variable {l a} {z : Arc V I U → ℤ} {B : Node (V ⊕ Sym2 V) J I C → ℤ}

omit [Fintype C] [Fintype J] in
theorem Plan.mark_sum (h : Plan l a A f z B) (S : Finset U) :
    (∑ x ∈ S, (z (.inr x) : ℝ)) = (piece S (mark z) true).card := by
  rw [Balance.piece,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rcases h.binary (.inr x) with he|he <;> simp [Channel.mark,he]

omit [Fintype C] [Fintype J] [Fintype V] [Fintype I] [Fintype U] in
theorem not_hub {x : Node (V ⊕ Sym2 V) J I C} {i : I} {v : V} {b : Bool}
    (h : collect x = whole i (.inl v) b) : hub x = none := by
  rcases x with ⟨i',⟨v',d,c⟩|⟨j,d⟩⟩
  · rfl
  · simp [collect,whole] at h

omit [Fintype C] [Fintype J] in
theorem Plan.whole_true (h : Plan l a A f z B) (i : I) (v : V) (b : Bool) :
    let E := Balance.fiber (A i) (Prod.fst ∘ a i b) (.inl v)
    |(((piece E (pick z i) true).card : ℝ) + (piece (stripe l i v b) (mark z) true).card) -
      ((∑ e ∈ E, f i e) + (stripe l i v b).card / 2)| < 1 := by
  have hh := h.total (whole i (.inl v) b) (fun _ hx => not_hub hx)
  change |net (port l a false) (port l a true) (fun e => (z e : ℝ)) (whole i (.inl v) b) -
    net (port l a false) (port l a true) (values A f) (whole i (.inl v) b)| < 1 at hh
  rw [net_whole,net_whole,← mul_sub,abs_mul,h.mark_sum] at hh
  have he : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
  rw [he,one_mul] at hh
  change |(tally (Prod.fst ∘ a i b) (fun e => (z (.inl (i,e)) : ℝ)) (.inl v) + _) -
    (tally (Prod.fst ∘ a i b) (masked (A i) (f i)) (.inl v) +
      ∑ _x ∈ stripe l i v b, (1:ℝ)/2)| < 1 at hh
  rw [(h.realizes i).tally,tally_mask,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
  exact hh

omit [Fintype C] [Fintype J] in
theorem Plan.whole_both (h : Plan l a A f z B) (i : I) (v : V) (b d : Bool) :
    let E := fiber (A i) (Prod.fst ∘ a i b) (.inl v)
    |(((piece E (pick z i) d).card : ℝ) + (piece (stripe l i v b) (mark z) d).card) -
      (target E (f i) d + (stripe l i v b).card / 2)| < 1 := by
  cases d
  · let E := fiber (A i) (Prod.fst ∘ a i b) (.inl v)
    have hh := h.whole_true i v b
    have he : ((piece E (pick z i) false).card : ℝ) + (piece E (pick z i) true).card =
        E.card := by exact_mod_cast piece_count E (pick z i)
    let T := stripe l i v b
    have ht : ((piece T (mark z) false).card : ℝ) + (piece T (mark z) true).card =
        T.card := by exact_mod_cast piece_count T (mark z)
    simp only [Balance.target,Bool.false_eq_true,↓reduceIte] at hh ⊢
    rw [abs_lt] at hh ⊢
    constructor <;> linarith only [hh.1,hh.2,he,ht]
  · exact h.whole_true i v b

omit [Fintype C] [Fintype J] in
theorem Plan.capacity (h : Plan l a A f z B) (i : I) (v : V) (b d : Bool) {k : ℕ}
    (ht : target (fiber (A i) (Prod.fst ∘ a i b) (.inl v)) (f i) d +
      (stripe l i v b).card / 2 ≤ k) :
    (fiber (piece (A i) (pick z i) d) (Prod.fst ∘ a i b) (.inl v)).card +
      (piece (stripe l i v b) (mark z) d).card ≤ k := by
  rw [piece_fiber]
  apply Nat.le_of_lt_succ
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_succ]
  linarith only [ht,(abs_lt.mp (h.whole_both i v b d)).2]


end LinearArboricity.Sockets.Line
