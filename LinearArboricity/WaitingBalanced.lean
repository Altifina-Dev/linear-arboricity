import LinearArboricity.WaitingSlots
import LinearArboricity.RealDegree
import LinearArboricity.WaitingExposureStep

/-! Connected components of a graph given by its two end maps. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {u v w : V} {e : E}

def stable (g : Ends E V) (S : Finset E) (T : Finset V) :=
  ∀ e ∈ S, ∀ b, g e b ∈ T → g e (!b) ∈ T

def joined (g : Ends E V) (S : Finset E) (v w : V) :=
  ∀ T, stable g S T → (v ∈ T ↔ w ∈ T)

lemma joined_edge (he : e ∈ S) (a b : Bool) : joined g S (g e a) (g e b) := by
  intro T ht
  cases a <;> cases b
  · rfl
  · exact ⟨ht e he false,ht e he true⟩
  · exact ⟨ht e he true,ht e he false⟩
  · rfl

lemma joined.trans (h : joined g S v u) (h' : joined g S u w) : joined g S v w :=
  fun T ht => (h T ht).trans (h' T ht)

lemma joined.symm (h : joined g S v u) : joined g S u v :=
  fun T ht => (h T ht).symm

noncomputable def piece (g : Ends E V) (S : Finset E) (v : V) :=
  S.filter fun e => joined g S v (g e false)

lemma joined.piece_eq (h : joined g S v u) : piece g S v = piece g S u := by
  ext e
  simp only [piece,mem_filter]
  exact and_congr_right fun _ => ⟨h.symm.trans,h.trans⟩

lemma piece_mem (he : e ∈ S) (a : Bool) :
    e ∈ piece g S (g e a) := mem_filter.mpr ⟨he,joined_edge he _ _⟩

lemma piece_connected (g : Ends E V) (S : Finset E) (v : V) :
    ConnectedAt g (piece g S v) v := by
  intro T hv ht
  let U := T.filter fun u => joined g S v u
  have hc : stable g S U := by
    intro e he b h
    obtain ⟨hu,hj⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ht e (mem_filter.mpr ⟨he,hj.trans (joined_edge he _ _)⟩) b hu,
      hj.trans (joined_edge he _ _)⟩
  intro e he b
  obtain ⟨he,hj⟩ := mem_filter.mp he
  have hh := hj.trans (joined_edge he false b)
  exact (mem_filter.mp ((hh U hc).mp (mem_filter.mpr ⟨hv,fun _ _ => Iff.rfl⟩))).1

lemma off_piece (he : e ∈ S) (h : e ∉ piece g S v) (b : Bool) : g e b ≠ v :=
  fun h' => h (h' ▸ piece_mem (g := g) he b)

lemma piece_degree (g : Ends E V) (S : Finset E) (v u : V) :
    degree g (piece g S v) u = if joined g S v u then degree g S u else 0 := by
  split
  · next h =>
    rw [h.piece_eq]
    refine sum_subset (filter_subset _ _) fun e he hn => ?_
    simp [inc,off_piece he hn]
  · next h =>
    apply sum_eq_zero
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have hu (b) : g e b ≠ u := fun h' => h (h' ▸ hj.trans (joined_edge he false b))
    simp [inc,hu]

end LinearArboricity.Terminal.Links

/-! Solve each component separately. The parity condition is needed
only for the components disjoint from the free vertices. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {S : Finset E} {u v w : V} {e : E} {P : V → Prop}

lemma assemble (h : ∀ v, ∃ f : E → Bool, ∀ u, ¬P u →
    ∑ e ∈ piece g S v, contribution g c u e (f e) = 0) :
    ∃ f : E → Bool, ∀ u, ¬P u → ∑ e ∈ S, contribution g c u e (f e) = 0 := by
  have hh (T : Finset E) : ∃ f : E → Bool, (∃ v, T = piece g S v) →
      ∀ u, ¬P u → ∑ e ∈ T, contribution g c u e (f e) = 0 := by
    by_cases he : ∃ v, T = piece g S v
    · obtain ⟨v,rfl⟩ := he
      obtain ⟨f,hf⟩ := h v
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => true,fun h => False.elim (he h)⟩
  choose f hf using hh
  refine ⟨fun e => f (piece g S (g e false)) e,fun v hv => ?_⟩
  rw [← sum_subset (show piece g S v ⊆ S from filter_subset _ _) (fun e he hn => by
    simp [contribution,off_piece he hn])]
  refine Eq.trans (sum_congr rfl ?_) (hf (piece g S v) ⟨v,rfl⟩ v hv)
  intro e he
  rw [(mem_filter.mp he).2.piece_eq]

variable [Fintype V]

theorem component_signs (hd : ∀ v, ¬P v → 2 ∣ degree g S v)
    (hp : ∀ v, (∀ u, joined g S v u → ¬P u) → ∏ e ∈ piece g S v, factor c e = 1) :
    ∃ f : E → Bool, ∀ u, ¬P u → ∑ e ∈ S, contribution g c u e (f e) = 0 := by
  apply assemble
  intro v
  by_cases h : ∃ u, joined g S v u ∧ P u
  · obtain ⟨u,hj,hu⟩ := h
    rw [hj.piece_eq]
    have he (w) (hw : ¬P w) : 2 ∣ degree g (piece g S u) w := by
      rw [piece_degree]
      split
      · exact hd w hw
      · exact dvd_zero _
    obtain ⟨_,_,_,hs⟩ := free_signs (piece_connected g S u) hu he c
    obtain ⟨f,_,hf⟩ := hs true (fun _ => true)
    exact ⟨f,hf⟩
  · push Not at h
    have he : EvenAt g (piece g S v) := by
      intro w
      rw [piece_degree]
      split
      · next hj => exact hd w (h w hj)
      · exact dvd_zero _
    obtain ⟨_,_,_,hs⟩ := even_signs (piece_connected g S v) he c
    obtain ⟨f,_,hf⟩ := hs true (fun _ => true)
    exact ⟨f,fun u _ => by simpa [hp v h] using hf u⟩

theorem plain_signs (hd : ∀ v, ¬P v → 4 ∣ degree g S v) :
    ∃ f : E → Bool, ∀ u, ¬P u →
      ∑ e ∈ S, contribution g (fun _ _ => true) u e (f e) = 0 := by
  apply component_signs (fun v hv => dvd_trans (by decide : 2 ∣ 4) (hd v hv))
  intro v h
  have hu : 4 ∣ ∑ y, degree g (piece g S v) y := by
    refine dvd_sum fun y _ => ?_
    rw [piece_degree]
    split
    · next hy => exact hd _ (h _ hy)
    · exact dvd_zero _
  rw [handshake] at hu
  obtain ⟨k,hk⟩ := hu
  have he : (piece g S v).card = 2*k := by omega
  have ht (e : E) : factor (fun _ _ => true) e = -1 := rfl
  simp only [ht,prod_const,he,pow_mul]
  norm_num

end LinearArboricity.Terminal.Links

open SimpleGraph

namespace LinearArboricity.Terminal.Free
open Signs Splitting Links

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma all_ends {E U : Type*} [Fintype E] {g : Ends E U} {a : Signs.Dart E} {u : U}
    (h : tail g a = u) : a ∈ endsAt g univ u :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h⟩

theorem balanced (hd : ∀ v, G.degree v ≤ 4) : ∃ s, Balanced G s := by
  let g := endsOf G
  let W := filled g 2
  have hd' (v) : Signs.degree g univ v ≤ 2*2 := (degree_graph G v).le.trans (hd v)
  have he (v) : Signs.degree W univ (some v) = 4 := degree_filled (k := 2) hd' v
  have hn (v : Option V) (hv : ¬v = none) : 4 ∣ Signs.degree W univ v := by
    cases v
    · exact False.elim (hv rfl)
    · rw [he]
  obtain ⟨f,hf⟩ := plain_signs (P := fun v => v = none) hn
  let s := fun e => if h : e ∈ G.edgeFinset then f (.inl ⟨e,h⟩) else false
  refine ⟨s,fun v b => ?_⟩
  let D := endsAt W univ (some v)
  have hc : D.card = 4 := (count_ends _ _ _).trans (he v)
  let p := positive (fun _ _ => true) f
  have hh : (D.filter p).card = (D.filter fun a => ¬p a).card :=
    halves _ _ ((end_sum W _ _ _ _).trans (hf (some v) (by simp)))
  have ht : (D.filter p).card + (D.filter fun a => ¬p a).card = D.card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _),filter_union_filter_neg_eq]
  let T := D.filter fun a => f a.1 = b
  have hu : T.card ≤ 2 := by
    cases b
    · have h' : T = D.filter fun a => ¬p a := by ext a; simp [T,p,positive]
      rw [h']
      omega
    · have h' : T = D.filter p := by ext a; simp only [T,p,positive,mem_filter]; exact and_congr_right (fun _ => eq_comm)
      rw [h']
      omega
  refine le_trans (card_le_card_of_surjOn (fun a => (head W a).getD v) ?_) hu
  intro u hu
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  have he' : s(v,u) ∈ G.edgeFinset := mem_edgeFinset.mpr ((mem_neighborFinset _ _ _).mp ha)
  let e : RealEdge G := ⟨s(v,u),he'⟩
  obtain ⟨i,hi,hi'⟩ := ends_at (e := e) (x := v) (y := u) rfl
  refine ⟨(.inl e,i),mem_filter.mpr ⟨all_ends (congrArg some hi),?_⟩,?_⟩
  · rw [show s s(v,u) = f (.inl e) from dif_pos he'] at hb
    exact hb
  · exact hi'

end LinearArboricity.Terminal.Free
