import LinearArboricity.WaitingSeatEnd

/-! Fragment signs act on every position of the same raw edge,
simultaneously reversing both halves at a pair. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free.Slots
open Sequence Links Trace

universe u

variable {V A : Type u} {G : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w : V} {S : Slots G s} {y : V → Bool} {p : Position V A}
    {Q : Sequence G} {m l : ℕ}

variable (S y) (label : Piece V A → Label (Piece V A)) (sign : Piece V A → Bool)

noncomputable def bit (p : Position V A) := sign (S.key y p.1) == p.2

noncomputable def tag (p : Position V A) := label (S.key y p.1)

noncomputable def colour (x : Label (Piece V A) → Bool) (p : Position V A) :=
  x (S.tag y label p) == S.bit y sign p

def selected (x : Label (Piece V A) → Bool) (e : Sym2 V) :=
  sign (.inl e) == x (label (.inl e))

lemma compare_signs : ∀ a b c : Bool, (a == b) = c ↔ b = (a == c) := by decide

noncomputable def fragmentBoard : Board G (Label (Piece V A)) where
  sign := fun e => label (S.piece y A e)
  need := fun c e => sign (S.piece y A e) == need s c e
  next := by
    intro x c u v w z hu hw hz hwu hzu hx hw' hz'
    exact (S.board le_rfl y).next (selected label sign x) c u v w z hu hw hz hwu hzu
      ((compare_signs _ _ _).mpr hx) ((compare_signs _ _ _).mpr hw') ((compare_signs _ _ _).mpr hz')

lemma children (x : Label (Piece V A) → Bool) (c : Bool) :
    (S.fragmentBoard y label sign).graph x c =
      (S.board le_rfl y).graph (selected label sign x) c := by
  ext u v
  exact and_congr_right fun _ => (compare_signs _ _ _).symm

lemma real_iff (x : Label (Piece V A) → Bool) (c : Bool) (h : G.Adj v u) :
    ((S.fragmentBoard y label sign).graph x c).Adj v u ↔
      S.colour y label sign x (S.realPos y A v u) = c := by
  change G.Adj v u ∧ x (label (S.piece y A s(v,u))) =
    (sign (S.piece y A s(v,u)) == need s c s(v,u)) ↔ _
  rw [and_iff_right h,colour,tag,bit,realPos]
  dsimp only
  rw [key_real S y A h]
  exact (show ∀ a b c d : Bool, a = (b == (c == d)) ↔ (a == (b == c)) = d by decide) _ _ _ _

lemma opposite_colour (x : Label (Piece V A) → Bool) (a : Seat V A) (b c : Bool)
    (h : S.colour y label sign x (a,b) = S.colour y label sign x (a,c)) : b = c := by
  exact (show ∀ a b c d : Bool, (a == (b == c)) = (a == (b == d)) → c = d
    by decide) _ _ _ _ h

variable {S y}

noncomputable def remap [Nonempty V] (R : Raw (S.board le_rfl y) (Sym2 V) Bool l m)
    (hr : R.id = rawId G (S.rule le_rfl) y) :
    Raw (S.fragmentBoard y label sign) (Piece V A) Bool l m where
  rule := R.rule
  choice := R.choice
  id := S.piece y A
  route := Sum.elim R.route (fun _ => blank (Classical.arbitrary V))
  short := by
    rintro (e|a)
    · exact R.short e
    · exact Nat.zero_le _
  fits := by
    rintro (e|a)
    · exact R.fits e
    · exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  holds := by
    intro e he
    have hh := R.holds e he
    rw [hr] at hh
    exact hh
  avoids := R.avoids
  separate := by
    intro u v w h x c hx hx'
    exact R.separate u v w h (selected label sign x) c
      ((compare_signs _ _ _).mpr hx) ((compare_signs _ _ _).mpr hx')

end LinearArboricity.Terminal.Free.Slots
