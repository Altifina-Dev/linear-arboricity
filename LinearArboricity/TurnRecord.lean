import LinearArboricity.TurnDecide
import LinearArboricity.ChannelData

/-! None of the estimates on a branch require a fixed orientation
during the three prescribed rounds. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open Payment Scale

variable {K d r m n : ℕ} {D : J → Task V K} {q t a : ℝ} {w : U → Bool}
    {X Y : Finset V} {M : J → V → ℕ}

omit [Fintype I] [Fintype V] in
theorem capacity_total (l : Labels U J I V) (i : I) (v : V) :
    ∑ j, (pile l j i v).card = (rows l i v).card := by
  rw [Channel.sizes]
  have he (b) : stripe l i v b = Balance.piece (rows l i v) l.dir b := by
    ext x
    simp [rows,stripe,Balance.piece,and_assoc]
  rw [he,he,Balance.piece_count]

def Capacity (l : Labels U J I V) (H : I → SimpleGraph V) (k : ℕ) :=
  ∀ i x, (H i).degree x + (rows l i x).card ≤ 2*k

omit [Fintype I] in
theorem Capacity.all (hc : Capacity l H k) (i : I) (v : V) :
    ∑ j, ((pile l j i v).card : ℝ) ≤ 2*k := by
  rw [← Nat.cast_sum,capacity_total]
  exact_mod_cast (Nat.le_add_left _ _).trans (hc i v)

omit [Fintype I] in
theorem Capacity.enough (hc : Capacity l H k) : Enough (number l) k := by
  intro j i v
  exact (single_le_sum (f := fun a => ((pile l a i v).card : ℝ))
    (fun _ _ => by positivity) (mem_univ j)).trans (hc.all i v)

theorem Capacity.room (hc : Capacity l H k) (p : Book D M d q t (number l) k r) :
    Room (pile l) D k :=
  ⟨hc.all,fun j i v hv => card_eq_zero.mp (p.absent j i v hv)⟩

theorem Checks.advance (p : Record D M d n q t l (2*k:ℕ) r X (Channel.toll d a r))
    (h : Subjects D d q t) (s : Source D M d)
    (hw : Checks l w D X q t (2*k) d n)
    {F : I × Bool → SimpleGraph V} (hc : Capacity (l.branch w) F k)
    (hx : X ⊆ Y)
    (ha : ∀ j i, ∑ v ∈ Y \ X, density (number l) (2*k:ℕ) j i v ≤
      2/Real.log d^3 * (2*Body.weight d (D j).J)) :
    Record D M d n q t (l.branch w) k (r+1) Y (Channel.toll d a (r+1)) := by
  obtain ⟨W,inst,name,bit,x,hl,ht,hf,hc'⟩ := hw
  have hb (j : J) : (fun _ : J => (12:ℝ)) j ≤ 2*L2 d^600 := by
    have hh := h.large.regular.scale.trans
      (le_self_pow₀ h.large.regular.one (by decide : 600 ≠ 0))
    dsimp
    linarith
  have he : Enough (number (l.branch w)) ((↑(2*k:ℕ):ℝ)/2) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*(k:ℝ)/2 = k by ring]
    exact hc.enough
  have ho : (↑(2*k:ℕ):ℝ)/2 = k := by push_cast; ring
  have hy : Channel.toll d a r + 2/Real.log d^3 + 4*(2/Real.log d^3) = Channel.toll d a (r+1) := by
    unfold Channel.toll
    rw [Nat.cast_succ]
    ring
  have h₁ := p.book.step h s.panels he hc' hl hb ht
  have h₂ := p.families.step hc' hf
  have h₃ := p.blocked.next p.book s h hc' ht hx ha
  rw [ho] at h₁ h₂ h₃
  rw [hy] at h₃
  exact ⟨h₁,h₂,h₃⟩

end LinearArboricity.Channel.Turn
