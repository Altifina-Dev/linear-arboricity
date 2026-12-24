import LinearArboricity.DenseWalking

/-! The alternating layer sequence of v44 §5.3. Repeating two odd-sum
steps acts by a nonzero translation on the eleven layers of either parity. -/

open scoped Classical

namespace LinearArboricity.Dense.Template

def Step (j : Batch) (x y : Layer) : Prop :=
  consecutive ((order j).symm x) ((order j).symm y)

def oddStep (j : Batch) (x : Layer) : Layer :=
  ⟨(23 + 2 * j.val - x.val) % 22, Nat.mod_lt _ (by decide)⟩

def evenStep (j : Batch) (x : Layer) : Layer :=
  ⟨(22 + 2 * j.val - x.val) % 22, Nat.mod_lt _ (by decide)⟩

variable {j j' : Batch} {x y z : Layer} {n m : ℕ}

lemma Step.symm (h : Step j x y) : Step j y x := consecutive_symm h

lemma Step.ne (h : Step j x y) : x ≠ y :=
  fun he => consecutive_ne h (congrArg (order j).symm he)

lemma odd_valid (j : Batch) (x : Layer) : Step j x (oddStep j x) := by
  have hn : x ≠ oddStep j x := by
    rw [Ne, Fin.ext_iff]
    unfold oddStep
    simp only
    omega
  apply (position_step j hn).mp
  simp only [oddStep]
  omega

lemma even_valid (h : home x ≠ j) : Step j x (evenStep j x) := by
  have hn : x ≠ evenStep j x := by
    rw [Ne, Fin.ext_iff] at h ⊢
    simp only [evenStep, home] at h ⊢
    omega
  apply (position_step j hn).mp
  simp only [evenStep]
  omega

def stride (j j' : Batch) : ℕ := 11 + j'.val - j.val

lemma stride_unit (h : j ≠ j') : Nat.Coprime 11 (stride j j') := by
  have hf : ∀ x : Fin 22, x.val ≠ 0 → x.val ≠ 11 → Nat.Coprime 11 x.val := by decide
  rw [Ne, Fin.ext_iff] at h
  unfold stride
  exact hf ⟨_, by omega⟩ (by simp only; omega) (by simp only; omega)

lemma odd_shift (j j' : Batch) (x : Layer) :
    (oddStep j' (oddStep j x)).val = (x.val + 2 * stride j j') % 22 := by
  simp only [oddStep, stride]
  omega

inductive DoublePath (j j' : Batch) : Layer → Layer → ℕ → Prop
  | nil (x : Layer) : DoublePath j j' x x 0
  | tail {x y u v : Layer} {k : ℕ} (p : DoublePath j j' x y k)
      (a : Step j y u) (b : Step j' u v) : DoublePath j j' x v (k + 1)

lemma DoublePath.trans (p : DoublePath j j' x y n) (q : DoublePath j j' y z m) :
    DoublePath j j' x z (n + m) := by
  induction q with
  | nil => exact p
  | tail _ a b ih => exact ih.tail a b

lemma double_path (j j' : Batch) (x : Layer) (k : ℕ) :
    ∃ y, DoublePath j j' x y k ∧ y.val = (x.val + 2 * (stride j j' * k)) % 22 := by
  induction k with
  | zero => exact ⟨x, .nil _, by simp [Nat.mod_eq_of_lt x.isLt]⟩
  | succ k ih =>
    obtain ⟨y, hp, hy⟩ := ih
    refine ⟨_, hp.tail (odd_valid _ _) (odd_valid _ _), ?_⟩
    rw [odd_shift, hy, Nat.mul_succ]
    omega

lemma double_return (j j' : Batch) (x : Layer) : DoublePath j j' x x 11 := by
  obtain ⟨y, hp, hy⟩ := double_path j j' x 11
  have hh : y = x := Fin.ext (by omega)
  rwa [hh] at hp

lemma same_parity (h : j ≠ j') (he : x.val % 2 = y.val % 2) :
    ∃ k, k ≤ 10 ∧ DoublePath j j' x y k := by
  let f : Fin 11 → Fin 11 := fun k =>
    ⟨(stride j j' * k.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hi : Function.Injective f := by
    intro k l he
    have hh : k.val ≡ l.val [MOD 11] :=
      Nat.ModEq.cancel_left_of_coprime (stride_unit h) (congrArg Fin.val he)
    unfold Nat.ModEq at hh
    exact Fin.ext (by omega)
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hi
    ⟨((22 + y.val - x.val) / 2) % 11, Nat.mod_lt _ (by decide)⟩
  have hh := congrArg Fin.val hk
  simp only [f] at hh
  obtain ⟨z, hp, hz⟩ := double_path j j' x k.val
  have heq : z = y := Fin.ext (by omega)
  subst z
  exact ⟨_, by omega, hp⟩

end LinearArboricity.Dense.Template
