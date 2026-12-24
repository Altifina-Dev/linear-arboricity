import LinearArboricity.RoundBoard

/-! Enter the prescribed rounds by forgetting the split into two
oriented copies of each vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard

theorem degree_part {H : SimpleGraph V} {T : Finset (Sym2 V)} {o : V → V → Bool}
    (ho : DirectedSet T o) (v : V) :
    (portion H T).degree v ≤ (occupied T o v false).card + (occupied T o v true).card := by
  let S := (portion H T).neighborFinset v
  have hc (a : Bool) : (Balance.piece S (o v) a).card ≤ (occupied T o v a).card := by
    refine card_le_card_of_injOn (fun y => s(v,y)) ?_ ?_
    · intro y hy
      obtain ⟨hy,ha⟩ := mem_filter.mp hy
      have hh := ((mem_neighborFinset _ _ _).mp hy).2
      exact mem_occupied.mpr ⟨hh,(ho.at_end hh ha).1⟩
    · intro x _ y _ hxy
      rcases Sym2.eq_iff.mp hxy with hh|hh
      · exact hh.2
      · exact hh.2.trans hh.1
  have hu := Nat.add_le_add (hc false) (hc true)
  rw [Balance.piece_count] at hu
  exact hu

theorem capacity_of (p : Board b i s A D n k r y I U) :
    Turn.Capacity p.labels (fun j => portion b.H (p.T j)) k := by
  intro j v
  rw [← Turn.capacity_total,Channel.sizes]
  have hc := degree_part (H := b.H) (p.directed j) v
  have ha := p.data.fits j v false
  have hb := p.data.fits j v true
  dsimp only
  omega

def enter {p : Board b i s A D n k r y I U} (a : Sharp p) :
    RoundBoard b i s A D n k r y 0 I U :=
  ⟨p.L,p.N,p.X,p.T,p.o,p.labels,p.exposed,capacity_of p,
    Turn.start_expenses p.data.account _,a.data.tests,p.directed,p.real,p.left,p.right⟩

theorem cardinal (p : RoundBoard b i s A D n k r z m I U)
    (he : 2^r*k = b.ks.get i) (hk : 0 < k) : Fintype.card I = 2^r := by
  apply Nat.eq_of_mul_eq_mul_right hk
  rw [he]
  exact_mod_cast p.tests.book.cost

end RoundBoard

end LinearArboricity.Channel
