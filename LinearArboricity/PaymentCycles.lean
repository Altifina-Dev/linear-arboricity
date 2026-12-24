import LinearArboricity.PaymentClean

/-! Initial clean proportions for real cycles and chosen windows.
Long cycles lose at most a single incomplete segment in this count. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

namespace Clean

open Terminal.Sequence

variable {G : SimpleGraph V} {S : Finset (Sym2 V)} {Y X : Finset V}
    {d l : ℕ} {w : G.Walk v v}

omit [Fintype V] in
lemma divide (hw : Windows G S l 10) (hl : 0 < l)
    (p : G.Walk u v) (hp : p.IsPath) :
    p.length ≤ 10*Separation.count S p + l := by
  suffices hh : ∀ n : ℕ, ∀ {x : V} (q : G.Walk x v), q.IsPath → q.length ≤ n →
      q.length ≤ 10*Separation.count S q + l from hh _ _ hp le_rfl
  intro n
  induction n with
  | zero => intro x q _ hq; omega
  | succ n ih =>
    intro x q hq hn
    by_cases hm : l ≤ q.length
    · obtain ⟨_,a,b,ha,rfl⟩ := Separation.segment q hm
      have hh : l ≤ 10*Separation.count S a := hw _ hq.of_append_left ha
      rw [Walk.length_append] at hn ⊢
      have hb := ih b hq.of_append_right (by omega)
      rw [Separation.count_append,Nat.mul_add]
      omega
    · omega

omit [Fintype V] in
lemma cycle (hw : Windows G (survives S X) l 10) (hl : 0 < l)
    (hc : w.IsCycle) (hh : 2*l < w.length) :
    w.edges.toFinset.card ≤ 30*(survives w.edges.toFinset X).card := by
  rw [List.toFinset_card_of_nodup hc.edges_nodup,Walk.length_edges]
  have h₁ := filterLength hc.edges_nodup S X
  cases w with
  | nil => simp
  | cons h p =>
    have h₂ := divide hw hl p ((Walk.cons_isCycle_iff _ _).mp hc).1
    rw [Walk.length_cons] at hh ⊢
    rw [Walk.edges_cons,List.filter_cons] at h₁
    rw [Walk.edges_cons]
    unfold Separation.count at h₂
    split at h₁ <;> try simp only [List.length_cons] at h₁
    all_goals omega

omit [Fintype V] in
lemma path (hw : Windows G (survives S X) l 10)
    (p : G.Walk u v) (hp : p.IsPath) (hl : p.length = l) :
    p.edges.toFinset.card ≤ 30*(survives p.edges.toFinset X).card := by
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges]
  have h₁ := filterLength hp.edges_nodup S X
  have h₂ := hw p hp hl
  omega

lemma scale (hd : Pool.Large d) :
    2*log d ^ 12 ≤ (window d:ℝ) ∧ 0 < window d ∧ 2*window d ≤ Terminal.Free.target d := by
  have hl := hd.regular
  have hh : 4*L2 d^500 ≤ (d:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hl.scale] : 4 ≤ L2 d)
      (pow_nonneg hl.pos.le 500)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hl.one (by decide : 500+1 ≤ 5000)).trans
      (hd.separate.trans (four_le hd))
  have hs : L2 d ^ 500 ≤ (window d:ℝ) := Nat.le_ceil _
  have ht := hd.growth.log_degree
  have hu : (window d:ℝ) < L2 d ^ 500 + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : 1 ≤ L2 d ^ 500 := one_le_pow₀ hl.one
  refine ⟨?_,by exact_mod_cast (show (0:ℝ) < window d by linarith),?_⟩
  · have hh' : 2*log d^12 ≤ L2 d*L2 d^12 :=
      mul_le_mul (by linarith only [hl.scale])
        (pow_le_pow_left₀ (by linarith) hd.log 12) (by positivity) hl.pos.le
    rw [← pow_succ'] at hh'
    exact hh'.trans ((pow_le_pow_right₀ hl.one (by decide : 12+1 ≤ 500)).trans hs)
  · have hd' : 2*(window d:ℝ) ≤ d := by linarith only [hh,hu,he]
    have h₀ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d)
      (one_le_pow₀ ht.le (n := 10))
    exact_mod_cast hd'.trans (h₀.trans (Nat.le_ceil _))

omit [Fintype V] in
lemma cycle_size (hd : Pool.Large d) (hg : Terminal.Directions.Girth G (Terminal.Free.target d))
    (hw : w.IsCycle) :
    2*window d < w.length ∧ (d:ℝ)*log d^10 ≤ w.edges.toFinset.card := by
  have ht := hg v w hw
  rw [List.toFinset_card_of_nodup hw.edges_nodup, Walk.length_edges]
  exact ⟨(scale hd).2.2.trans_lt ht,(Nat.le_ceil _).trans (Nat.cast_le.mpr ht.le)⟩

end Clean
end LinearArboricity.Payment
