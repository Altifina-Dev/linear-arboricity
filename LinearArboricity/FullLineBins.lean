import LinearArboricity.ChannelLevel
import LinearArboricity.FullSocketBounds

/-! The two socket bins at a copy and at a class. A direction is
kept throughout the ordinary splits of the stage. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Signs Potential

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable {l : Labels U J I V}
    {T E S : I → Bag V} {M : Bag V} {σ : Spec V} {u₀ : Dir V}
    {o : I → V → V → Bool} {c : I → V → V → C}
    {k : ℕ} {f : I → Sym2 V → ℝ} {z : Arc V I U → ℤ}
    {D : Node (V ⊕ Sym2 V) J I (Option (Option C)) → ℤ}

noncomputable def site (σ : Spec V) (w : Dir V) (S E : I → Bag V)
    (o : I → V → V → Bool) (c : I → V → V → C)
    (i : I) (b : Bool) (e : Sym2 V) : (V ⊕ Sym2 V) × Option (Option C) :=
  if e ∈ S i then
    (if w e = b then .inl (σ.site e) else .inr (σ.cls e),none)
  else
    (.inl (bins E o c i b e).1, some (bins E o c i b e).2)

noncomputable def active (S T : I → Bag V) (M : Bag V) (i : I) : Bag V :=
  (T i \ M) ∪ S i

variable (σ u₀ S T E o c M)

omit [Fintype I] [Fintype C] [Fintype V] in
theorem socket_at (i : I) (b : Bool) (v : V) :
    fiber (active S T M i) (site σ u₀ S E o c i b) (.inl v,none) =
      atRow σ (S i) u₀ v b := by
  ext e
  by_cases h : e ∈ S i <;> by_cases hw : u₀ e = b <;>
    simp [fiber,site,active,atRow,piece,row,h,hw]

omit [Fintype I] [Fintype C] [Fintype V] in
theorem socket_cls (i : I) (b : Bool) (x : Sym2 V) :
    fiber (active S T M i) (site σ u₀ S E o c i (!b)) (.inr x,none) =
      atCol σ (S i) u₀ x b := by
  ext e
  by_cases h : e ∈ S i <;> cases b <;> cases hw : u₀ e <;>
    simp [fiber,site,active,atCol,piece,col,h,hw]

variable {S T}

omit [Fintype I] [Fintype C] [Fintype V] in
theorem real_at (hd : ∀ i, Disjoint (T i) (S i)) (i : I) (b : Bool) (v : V)
    (x : Option C) :
    fiber (active S T M i) (site σ u₀ S E o c i b) (.inl v,some x) =
      fiber (T i \ M) (bins E o c i b) (v,x) := by
  ext e
  by_cases h : e ∈ S i
  · have hh := disjoint_right.mp (hd i) h
    simp [fiber,site,active,h,hh]
  · simp [fiber,site,active,h,Prod.ext_iff]

omit [Fintype I] [Fintype C] [Fintype V] in
theorem union_at (hd : ∀ i, Disjoint (T i) (S i)) (i : I) (b : Bool) (v : V) :
    fiber (active S T M i) (Prod.fst ∘ site σ u₀ S E o c i b) (.inl v) =
      (occupied (T i) (o i) v b \ M) ∪ atRow σ (S i) u₀ v b := by
  ext e
  by_cases h : e ∈ S i
  · have hh := disjoint_right.mp (hd i) h
    by_cases hw : u₀ e = b <;>
      simp [fiber,site,active,mem_occupied,atRow,piece,row,h,hw,hh]
  · simp [fiber,site,active,h,Channel.bins,code,atRow,piece,row,mem_occupied]
    tauto

omit [Fintype I] [Fintype V] in
theorem apart (hd : ∀ i, Disjoint (T i) (S i)) (i : I) (b : Bool) (v : V) :
    Disjoint (occupied (T i) (o i) v b \ M) (atRow σ (S i) u₀ v b) := by
  apply (hd i).mono
  · exact fun _ h => (mem_occupied.mp (mem_sdiff.mp h).1).1
  · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

end LinearArboricity.Sockets.Line
