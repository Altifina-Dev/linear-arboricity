import LinearArboricity.WaitingSheetSlice

/-! No real passage moves between copies of different groups, so
the total influence on an expander counts at most two tags per
ordinary passage, even when all of its hubs are considered. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Sequence Links Free.Slots

universe u

variable {V A : Type u} {J : Type u} {I H : Type*} {L : J → SimpleGraph V} {G : SimpleGraph (J × V)}
    {s : Sym2 (J × V) → Bool} {S : Free.Slots G s} {y : J × V → Bool}
    {a b : Seat (J × V) A} {pos : I → Position (J × V) A} {node : I → Option H}
    {U : Finset H}

def index (aux : A → J) : Seat (J × V) A → J :=
  Sum.elim (fun p => p.1.1) aux

lemma stable (h : G ≤ sheets L) (j : J) :
    Sequence.Stable G (S.rule le_rfl) y (fun e => e.map Prod.fst = s(j,j)) := by
  intro u v w hu hv _
  change s(u.1,v.1) = _ → s(v.1,w.1) = _
  rw [(h hu).1,(h hv).1]
  exact id

lemma real_index (h : G ≤ sheets L) (aux : A → J)
    {e : Sym2 (J × V)} (he : S.key y a = .inl e) :
    e.map Prod.fst = s(index aux a,index aux a) := by
  obtain ⟨v,u,hu,rfl,ht⟩ := key_left he
  rw [← ht]
  apply ((id_mem (π := S.rule le_rfl) (x := y) (e := s(v,u)) hu).2 _
    (stable h v.1)).mp
  change s(v.1,u.1) = s(v.1,v.1)
  rw [(h hu).1]

lemma same_index (h : G ≤ sheets L) (aux : A → J) (he : S.key y a = S.key y b) :
    index aux a = index aux b := by
  cases ht : S.key y b with
  | inl e =>
    have hh := (real_index h aux (he.trans ht)).symm.trans (real_index h aux ht)
    exact (Sym2.eq_iff.mp hh).elim And.left And.left
  | inr e =>
    rw [key_right (he.trans ht),key_right ht]

lemma separated (h : G ≤ sheets L) (aux : A → J) (group : H → J)
    (hg : ∀ i v, node i = some v → group v = index aux (pos i).1)
    (hi : Set.InjOn group ↑U) :
    SeparatedBy node (S.targetKey y pos) U := by
  intro v hv w hw he
  apply hi hv hw
  refine (he (fun z => group v = group z) ?_).mp rfl
  intro i j x y' hx hy hh
  dsimp only
  rw [hg i x hx,hg j y' hy,same_index (S := S) (y := y) h aux (show S.key y (pos i).1 = S.key y (pos j).1 from hh)]

lemma shuffled_index (aux : A → J) (y : J × V → Bool) (p : Position (J × V) A) :
    index aux (shuffle y p).1 = index aux p.1 := by
  rcases p with ⟨⟨v,b⟩|a,z⟩ <;> rfl

lemma after_separated {R : Finset (Sym2 V)} {B : Finset ↥R}
    (aux : A → J) (group : H → J)
    (hg : ∀ i v, node i = some v → group v = index aux (pos i).1)
    (hi : Set.InjOn group ↑U)
    {s : Sym2 (J × V) → Bool}
    (S : Free.Slots (sheets L) s) (y : J × V → Bool) :
    SeparatedBy node ((S.restrict (after_le (sheets L) (Sym2.map Prod.snd) B)).targetKey
      y (shuffle y ∘ pos)) U :=
  separated (after_le _ _ _) aux group (fun i v hv =>
    (hg i v hv).trans (shuffled_index aux y (pos i)).symm) hi

end LinearArboricity.Terminal.Project
