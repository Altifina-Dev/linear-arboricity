import LinearArboricity.WaitingRawTransfer

/-! At a real vertex with at most two incident edges of each initial
sign one fair bit chooses a pairing of opposite signs. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sampling Sequence Trace

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w z : V}

def Balanced (G : SimpleGraph V) (s : Sym2 V → Bool) :=
  ∀ v b, ((G.neighborFinset v).filter fun u => s s(v,u) = b).card ≤ 2

structure Slots (G : SimpleGraph V) (s : Sym2 V → Bool) where
  number : V → V → Bool
  unique : ∀ v u w, G.Adj v u → G.Adj v w → s s(v,u) = s s(v,w) →
    number v u = number v w → u = w

lemma slots (h : Balanced G s) : Nonempty (Slots G s) := by
  let T (v : V) (b : Bool) := (G.neighborFinset v).filter fun u => s s(v,u) = b
  have he (v b) : ∃ f : V → Bool, Set.InjOn f ↑(T v b) := by
    have hh : Fintype.card ↥(T v b) ≤ Fintype.card Bool := by
      rw [Fintype.card_coe,Fintype.card_bool]
      exact h v b
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
    refine ⟨fun u => if h : u ∈ T v b then f ⟨u,h⟩ else false,?_⟩
    intro u hu w hw h
    change u ∈ T v b at hu
    change w ∈ T v b at hw
    dsimp only at h
    rw [dif_pos hu,dif_pos hw] at h
    exact congrArg Subtype.val (f.injective h)
  choose f hf using he
  refine ⟨fun v u => f v (s s(v,u)) u,?_⟩
  intro v u w hu hw h he
  dsimp only at he
  rw [h] at he
  exact hf _ _ (mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu,h⟩)
    (mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw,rfl⟩) he

namespace Slots

variable (S : Slots G s)

def part (v : V) (a : Bool) (u : V) :=
  S.number v u ^^ (a && s s(v,u))

omit [Fintype V] in
lemma single {a} (hu : G.Adj v u) (hw : G.Adj v w) (he : S.part v a u = S.part v a w)
    (hh : s s(v,u) = s s(v,w)) : u = w := by
  unfold part at he
  rw [hh] at he
  apply S.unique _ _ _ hu hw hh
  have hu : ∀ x y z : Bool, (x ^^ z) = (y ^^ z) → x = y := by decide
  exact hu _ _ _ he

def rule (hs : H ≤ G) : Continuation V Bool where
  link v a u w := H.Adj v u ∧ H.Adj v w ∧ s s(v,u) ≠ s s(v,w) ∧ S.part v a u = S.part v a w
  sym := by
    rintro v a u w ⟨hu,hw,hh,he⟩
    exact ⟨hw,hu,hh.symm,he.symm⟩
  unique := by
    rintro v a u w z ⟨_,hw,hh,he⟩ ⟨_,hz,hh',he'⟩
    apply S.single (hs hw) (hs hz) (he.symm.trans he')
    have hu : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
    exact hu _ _ _ hh hh'

omit [Fintype V] in
lemma proper (hs : H ≤ G) (v u : V) (a : Bool) : ¬ (S.rule hs).link v a u u :=
  fun h => h.2.2.1 rfl

omit [Fintype V] in
lemma rare_edge (hs : H ≤ G) (v : V) : rare (S.rule hs) fair (1/2) v := by
  intro u w
  let L := S.rule hs
  have h : ¬(L.link v false u w ∧ L.link v true u w) := by
    rintro ⟨⟨_,_,hn,hf⟩,_,_,_,ht⟩
    unfold part at hf ht
    have hu : ∀ a b c d : Bool, a ≠ b → (c ^^ (false && a)) = (d ^^ (false && b)) →
        (c ^^ (true && a)) = (d ^^ (true && b)) → False := by decide
    exact hu _ _ _ _ hn hf ht
  change mean (fair v) (event fun a => L.link v a u w) ≤ _
  by_cases h1 : L.link v false u w <;> by_cases h2 : L.link v true u w <;>
    norm_num [mean,event,Fintype.sum_bool,fair,coin,h1,h2] at *

end Slots
end LinearArboricity.Terminal.Free
