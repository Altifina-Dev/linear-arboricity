import LinearArboricity.WaitingTransferScale

/-! Edges within distance r₀, and edges whose transfer could block a
given vertex. Both sets have explicit size bounds. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Transfer

universe u

variable {V : Type u} [Fintype V] {G M : SimpleGraph V} {d K : ℕ}
    {P : Finset (Sym2 V)} {S : Finset V}

structure Eligible (G M : SimpleGraph V) (P : Finset (Sym2 V)) (d : ℕ) : Prop where
  degree : ∀ v, G.degree v ≤ d
  matching : ∀ v, M.degree v ≤ 1
  sub : ∀ e ∈ P, e ∈ G.edgeSet
  clean : ∀ e ∈ P, ∀ v ∈ e, v ∈ M.support
  free : ∀ e ∈ P, e ∉ M.edgeSet

noncomputable def incident (P : Finset (Sym2 V)) (v : V) :=
  univ.filter (fun e : ↥P => v ∈ e.val)

noncomputable def near (G : SimpleGraph V) (P : Finset (Sym2 V)) (e : ↥P) :=
  e.val.toFinset.biUnion fun x => (Body.ball G x r0).biUnion (incident P)

noncomputable def unit (M : SimpleGraph V) (v : V) := insert v (M.neighborFinset v)

noncomputable def mark (M : SimpleGraph V) (e : Sym2 V) :=
  e.toFinset.biUnion (unit M)

noncomputable def touching (M : SimpleGraph V) (P : Finset (Sym2 V)) (S : Finset V) :=
  univ.filter (fun e : ↥P => ∃ v ∈ S, v ∈ mark M e.val)

lemma Eligible.incident_card (h : Eligible G M P d) (v : V) : (incident P v).card ≤ d := by
  refine le_trans (card_le_card_of_injOn (s := incident P v)
    (t := (G.neighborFinset v).image fun x => s(v,x)) Subtype.val ?_
    (fun _ _ _ _ he => Subtype.ext he)) (card_image_le.trans (h.degree v))
  intro e he
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp he).2
  have hh := h.sub _ e.property
  rw [hx] at hh
  exact mem_image.mpr ⟨x, (mem_neighborFinset _ _ _).mpr hh, hx.symm⟩

lemma Eligible.mark_card (h : Eligible G M P d) (e : Sym2 V) : (mark M e).card ≤ 4 := by
  have hu (x) : (unit M x).card ≤ 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (h.matching x) 1)
  refine card_biUnion_le.trans ((sum_le_sum (s := e.toFinset) (fun x _ => hu x)).trans ?_)
  rw [sum_const, smul_eq_mul, Sym2.card_toFinset]
  split <;> decide

lemma Eligible.touch_card (h : Eligible G M P d) (S : Finset V) :
    (touching M P S).card ≤ 2 * S.card * d := by
  have hs : touching M P S ⊆ S.biUnion (fun v => (unit M v).biUnion (incident P)) := by
    intro e he
    obtain ⟨v, hv, hw⟩ := (mem_filter.mp he).2
    obtain ⟨x, hx, hx'⟩ := mem_biUnion.mp hw
    have hh : x ∈ unit M v := by
      rcases mem_insert.mp hx' with rfl | h'
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp h').symm)
    exact mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨x, hh,
      mem_filter.mpr ⟨mem_univ _, Sym2.mem_toFinset.mp hx⟩⟩⟩
  have hu (v) : ((unit M v).biUnion (incident P)).card ≤ 2 * d := by
    refine card_biUnion_le.trans ((sum_le_sum (s := unit M v)
      (fun x _ => h.incident_card x)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.add_le_add_right (h.matching v) 1))
  refine (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum (s := S) (fun v _ => hu v)).trans ?_))
  rw [sum_const, smul_eq_mul, ← mul_assoc, mul_comm 2 S.card]

lemma mem_near {e f : ↥P} :
    f ∈ near G P e ↔ ∃ x ∈ e.val, ∃ y ∈ f.val, y ∈ Body.ball G x r0 := by
  simp only [near, mem_biUnion, Sym2.mem_toFinset, incident, mem_filter, mem_univ, true_and]
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm

lemma Eligible.near_card (h : Eligible G M P d) (e : ↥P) :
    (near G P e).card ≤ 2 * (d+1)^r0 * d := by
  have hu (x) : ((Body.ball G x r0).biUnion (incident P)).card ≤ (d+1)^r0 * d := by
    refine card_biUnion_le.trans ((sum_le_sum (s := Body.ball G x r0)
      (fun y _ => h.incident_card y)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Body.ball_le h.degree _ _)
  have he : e.val.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  refine card_biUnion_le.trans ((sum_le_sum (s := e.val.toFinset) (fun x _ => hu x)).trans ?_)
  rw [sum_const, smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ he

lemma Eligible.neighbors (h : Eligible G M P d) (hd : Large K d) :
    Neighbors (near G P) (scale d) := by
  have hc := hd.cover.degree
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hd.budget
    linarith only [this, sq_nonneg (height d)]
  · intro e
    obtain ⟨x, y, he⟩ : ∃ x y, e.val = s(x,y) :=
      Sym2.inductionOn e.val fun x y => ⟨x,y,rfl⟩
    rw [mem_near, he]
    exact ⟨x, Sym2.mem_mk_left _ _, x, Sym2.mem_mk_left _ _,
      mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩⟩
  · intro e f he
    obtain ⟨x, hx, y, hy, hb⟩ := mem_near.mp he
    exact mem_near.mpr ⟨y, hy, x, hx, Pool.ball_symm hb⟩
  · intro e
    rw [le_div_iff₀ (by norm_num), scale, ← pow_mul]
    suffices (near G P e).card * 2 ≤ d ^ (r0 * 2) by exact_mod_cast this
    have h1 : (d+1)^2 ≤ d^3 := by
      have hh := Nat.mul_le_mul_right (d^2) (show 4 ≤ d by omega)
      nlinarith
    have hh (n : ℕ) (hn : 2 ≤ n) : 2 * (d+1)^(2*n) * d * 2 ≤ d^((2*n)*2) := by
      have h2 : (d+1)^(2*n) ≤ d^(3*n) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left h1 n
      refine le_trans ?_ (Nat.pow_le_pow_right (show 0 < d by omega)
        (show 3*n+2 ≤ 2*n*2 by omega))
      rw [pow_add]
      have ht := Nat.mul_le_mul_right d (Nat.mul_le_mul (show 4 ≤ d by omega) h2)
      linarith only [ht]
    refine le_trans (Nat.mul_le_mul_right _ (h.near_card e)) ?_
    rw [show r0 = 2*50000 by rfl]
    exact hh 50000 (by decide)

end LinearArboricity.Transfer
