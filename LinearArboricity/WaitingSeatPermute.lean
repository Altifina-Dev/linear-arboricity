import LinearArboricity.WaitingSeatPair

/-! Changing the pairing permutes the positions but keeps their
initial signs. Prescribed parts are unchanged. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Sequence Links

variable {V A I : Type*} {G H : SimpleGraph V} {s : Sym2 V → Bool}
    {v : V} {S : Slots G s} {y : V → Bool} {T : Finset V} {p : Position V A}

def shuffle (y : V → Bool) : Position V A → Position V A
  | (.inl (v,b),z) => (.inl (v,b ^^ (y v && z)),z)
  | (.inr a,z) => (.inr a,z)

lemma shuffle_sign (y : V → Bool) (p : Position V A) : (shuffle y p).2 = p.2 := by
  rcases p with ⟨⟨v,b⟩|a,z⟩ <;> rfl

lemma shuffle_twice (y : V → Bool) : Function.Involutive (shuffle (A := A) y) := by
  rintro ⟨⟨v,b⟩|a,z⟩
  · simp [shuffle]
  · rfl

lemma shuffle_kept (hy : ∀ v ∈ T, y v = false) (hv : v ∈ T)
    (hp : ∃ t, p.1 = .inl (v,t)) : shuffle y p = p := by
  obtain ⟨t,ht⟩ := hp
  rcases p with ⟨a,z⟩
  change a = .inl (v,t) at ht
  subst a
  simp [shuffle,hy _ hv]

lemma shuffle_real (S : Slots G s) (y : V → Bool) (A : Type*) (v u : V) :
    shuffle y (S.realPos (fun _ => false) A v u) = S.realPos y A v u := by
  simp [shuffle,realPos,seat,part]

def restrict (S : Slots G s) (hs : H ≤ G) : Slots H s :=
  ⟨S.number,fun v u w hu hw => S.unique v u w (hs hu) (hs hw)⟩

lemma MateFree.shuffle (h : S.MateFree (fun _ => false) p) (hs : H ≤ G) (y : V → Bool) :
    (S.restrict hs).MateFree y (Slots.shuffle y p) := by
  intro v u hu he
  rw [← shuffle_real] at he
  exact h v u (hs hu) ((shuffle_twice y).injective he)

lemma open_after {l m : ℕ} (h : Clear G (S.rule le_rfl) y l m)
    (hs : H ≤ G) (ho : ∀ P : Sequence H, P.len = m → ¬ P.passage (S.rule le_rfl) y) :
    Clear H ((S.restrict hs).rule le_rfl) y l m ∧
      ∀ P : Sequence H, P.len = m → ¬ P.passage ((S.restrict hs).rule le_rfl) y :=
  ⟨Free.restricted S hs h.avoids h.girth,
    fun P hp hx => ho P hp (Free.larger_pass S hs hx)⟩

end LinearArboricity.Terminal.Free.Slots
