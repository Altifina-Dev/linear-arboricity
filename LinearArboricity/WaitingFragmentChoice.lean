import LinearArboricity.WaitingFragmentPlan

/-! Choose the fragment reversals, with the two sets of cuts made
for all groups of the stage in the same budget. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence

attribute [local instance 2500] sigmaEq

universe u

variable {V D : Type u} {E J : Type*} [Fintype V] [Fintype E] [Fintype J]
    {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r b m n k N : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop} {a : E → Bool}
    {L : ℝ} {M : D → Finset (Sym2 V)}

variable (h : ∀ v, hub v → ∑ e ∈ F ∪ R, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c (F ∪ R) s hub h).Choice)

omit [Fintype V] [Fintype E] in
lemma remove_hub {Q : E → Finset E} {t : E → Bool}
    (hs : StripLabels g c X r Q t) (hx : X ⊆ S)
    (hf : ∀ v, ¬hub v → degree g S v ≤ 1) (he : e ∈ X) (b : Bool) : hub (g e b) := by
  by_contra hn
  have hh : 2 ∣ degree g X (g e b) :=
    even_hub (s := fun e => t e == true) (hs.total (fun _ => true) _)
  have he' : 1 ≤ degree g X (g e b) := by
    refine le_trans ?_ (single_le_sum (f := fun f => inc g f (g e b)) (fun _ _ => Nat.zero_le _) he)
    cases b <;> simp [inc]
  have hu : degree g X (g e b) ≤ 1 := (sum_le_sum_of_subset hx).trans (hf _ hn)
  omega

omit [Fintype V] [Fintype E] in
lemma loose_bound {Q : E → Finset E} {t : E → Bool}
    (hs : StripLabels g c (S \ (F ∪ R)) r Q t)
    (hf : ∀ v, ¬hub v → degree g S v ≤ 1)
    (B : Finset (Link h)) (i : Label E) :
    (loose g S hub (fun e => if e ∈ F ∪ R
      then (false,zone (incidence h x).adj B e) else (true,Q e)) i).card ≤ 2 := by
  let p := incidence h x
  let lab := fun e => if e ∈ F ∪ R then (false,zone p.adj B e) else (true,Q e)
  let A := loose g S hub lab i
  have hz (d) (hd : d ∈ A) : zone p.adj B d.1 = i.2 := by
    obtain ⟨hd,ha,hn⟩ := mem_filter.mp hd
    by_cases h : d.1 ∈ F ∪ R
    · exact congrArg Prod.snd ((show (false,zone p.adj B d.1) = lab d.1 from (if_pos h).symm).trans ha)
    · exact False.elim (hn (remove_hub hs sdiff_subset hf
        (mem_sdiff.mpr ⟨(mem_product.mp hd).1,h⟩) d.2))
  rcases A.eq_empty_or_nonempty with h0|⟨d,hd⟩
  · exact (card_eq_zero.mpr h0).le.trans (Nat.zero_le _)
  refine le_trans (card_le_card ?_) (p.free_ends B d.1)
  intro k hk
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨?_,mem_univ _⟩,?_⟩
  · rw [hz d hd,← hz k hk]
    exact mem_insert_self _ _
  · intro hu
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hu
    apply (mem_filter.mp hk).2.2
    change hub (tail g (port h x j b))
    rw [port_tail]
    exact hub_link h j

theorem plan {Q : E → Finset E} {t : E → Bool} (hr : 2 ≤ r) (hr' : 10*b ≤ r)
    (hp : Prepared g c S r F R a)
    (hs : StripLabels g c (S \ (F ∪ R)) r Q t)
    (P : V → J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hl : 2 ≤ L)
    (hk : ∀ j, (hubs hub P j).card ≤ k)
    (hu : ∀ v, hub v → (degree g (F ∪ R) v : ℝ) ≤ 2*w (P v))
    (hm : 0 < m) (hn : 0 < n) (hN : 6*m+1 < N)
    (hx : ∀ q : Sequence (graph g (ordinary g R r)),
      Danger (largeHub g (F ∪ R) hub L) M b N q →
        ¬ q.passage (continuation g R hr (from_signs g c (F ∪ R) s hub h)) x) :
    Nonempty (FragmentPlan g c S R r hub P w k m n L _
      (continuation g R hr (from_signs g c (F ∪ R) s hub h)) x
      (largeHub g (F ∪ R) hub L) N) := by
  obtain ⟨B,hB,ht⟩ := cut_links h x P w hw k hl hp.charge hk hu hm hn
  let T := univ \ B
  let Z := zone (incidence h x).adj T
  obtain ⟨U,hU,hv,hq⟩ := zone_routes h x hr hr' hx T (by omega)
    (fun e => (ht e).1.trans_lt hN) (fun e => (ht e).2.1) (fun e => (ht e).2.2)
  let lab := fun e => if e ∈ F ∪ R then (false,Z e) else (true,Q e)
  let sign := fun e => if e ∈ F ∪ R then s e else t e
  have hsub : F ∪ R ⊆ S := union_subset hp.inside (hp.strips.sub.trans sdiff_subset)
  refine ⟨⟨lab,sign,fun i => U i.2,?_,?_,?_,fun i => hU i.2,fun i => hv i.2,?_,fun hf => loose_bound h x hs hf T,?_⟩⟩
  · intro e he
    unfold lab
    split
    · exact mem_insert_self _ _
    · next hu => exact hs.mem _ (mem_sdiff.mpr ⟨he,hu⟩)
  · intro e he
    unfold lab
    split
    · exact (ht e).1.trans (by omega)
    · next hu => exact (hs.small _ (mem_sdiff.mpr ⟨he,hu⟩)).trans (by omega)
  · intro e he
    unfold lab
    split
    · next hu => exact (zone_other h x T hu (ht e).2.2).trans (by omega)
    · next hu =>
      exact (card_le_card sdiff_subset).trans
        ((hs.small _ (mem_sdiff.mpr ⟨he,hu⟩)).trans (by omega))
  · intro e he
    have hu : e ∈ F ∪ R := mem_union_right _ (mem_sdiff.mp he).1
    rw [show lab e = (false,Z e) from if_pos hu]
    exact hq _ he
  · intro j z
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hB j)) (by norm_num))
    refine le_trans ?_ (cut_cost h x P j B (fun W => z (false,W)))
    apply le_of_eq
    refine sum_congr rfl fun v _ => congrArg abs ?_
    rw [← sum_sdiff hsub]
    have he : ∑ e ∈ S \ (F ∪ R), contribution g c v e (sign e == z (lab e)) = 0 := by
      refine Eq.trans (sum_congr rfl ?_) (hs.total (fun W => z (true,W)) v)
      exact fun _ he => by simp only [sign,lab,if_neg (mem_sdiff.mp he).2]
    rw [he,zero_add]
    exact sum_congr rfl fun _ he => by simp only [sign,lab,if_pos he]; rfl

end LinearArboricity.Terminal.Links
