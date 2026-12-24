import LinearArboricity.Owners

/-! Each independent variable affects only a bounded number of tags in
total. We count the departures at hubs in the original set of edges
when bounding the errors caused by the cuts. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w

variable {E : Type u} {V : Type v} {J : Type w}
    {L : List (List (Signed E))} {S : Finset E} {C : Finset (Signed E)}
    {g : Ends E V} {c : Ends E Bool}

variable {name : E → Signed E} {bit : E → Bool} {m : ℕ}
    {hub : V → Option J}

theorem Assignment.total (h : Assignment L C S name bit) (hp : Pieces g c S L)
    (hc : Short (fun a => (hub (tail g a.1)).isSome) C m L.flatten)
    (i : Signed E) (T : Finset E) (ht : T ⊆ S)
    (hv : ∀ e ∈ T, ∃ d, (hub (g e d)).isSome) :
    (T.filter fun e => name e = i).card ≤ 8*m := by
  let q := fun a : Signed E => decide (a.1.1 ∈ T)
  refine (h.card (q := q) i T ht (fun _ _ ha => decide_eq_true ha)).trans ?_
  let P := fun s : V × Bool => (hub s.1).isSome
  apply load_total (P := P) (s := before g c) (t := after g c)
    (List.Nodup.of_map _ hp.nodup) hc
  · intro p hmem
    obtain ⟨x,hx⟩ := (hp.closed p hmem).2.2
    exact ⟨x,x,hx⟩
  · rintro ⟨⟨e,d⟩,s⟩ _ ha
    obtain ⟨t,ht⟩ := hv e (of_decide_eq_true ha)
    cases d <;> cases t <;> simp [P,before,after,head,tail,ht]

theorem projected_card {p : List (Signed E)} (hn : (project p).Nodup)
    (Q : Signed E → Prop) (T : Finset E) (ht : ∀ a ∈ p, Q a → a.1.1 ∈ T) :
    (p.toFinset.filter Q).card ≤ T.card := by
  apply card_le_card_of_injOn (fun a => a.1.1)
  · intro a ha
    obtain ⟨ha,hq⟩ := mem_filter.mp ha
    exact ht a (List.mem_toFinset.mp ha) hq
  · intro a ha b hb he
    exact List.inj_on_of_nodup_map hn (List.mem_toFinset.mp (mem_filter.mp ha).1)
      (List.mem_toFinset.mp (mem_filter.mp hb).1) he

theorem charges_at (C : Finset (Signed E)) (x : Signed E → Bool) (g : Ends E V)
    (v : V) {p : List (Signed E)} (hn : p.Nodup) :
    charges g v (cuts C x) p ≤ ((C.filter fun a => tail g a.1 = v).card : ℤ) := by
  rw [charges_eq,← List.toFinset_card_of_nodup (hn.filter _)]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro a ha
  exact mem_filter.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2)

theorem inactive (h : Cuts (fun a : Signed E => hub (tail g a.1)) m L.flatten C)
    (v : V) (hv : hub v = none) (x : Signed E → Bool) :
    charges g v (cuts C x) L.flatten = 0 := by
  have hz (a : Signed E) : cost g v (cuts C x) a = 0 := by
    by_cases he : tail g a.1 = v
    · have hn : a ∉ C := by
        intro ha
        have hh := (h.valid a ha).2
        simp [he,hv] at hh
      simp [cost,cuts,hn]
    · simp [cost,he]
  unfold charges
  rw [funext hz]
  generalize L.flatten = p
  simp

theorem cut_count (h : Cuts (fun a : Signed E => hub (tail g a.1)) m L.flatten C)
    (hp : Pieces g c S L) (j : J) (T : Finset E)
    (ht : ∀ e ∈ S, ∀ b, hub (g e b) = some j → e ∈ T) :
    (C.filter (fun a => hub (tail g a.1) = some j)).card ≤ ⌈(T.card : ℝ) / m⌉₊ := by
  apply le_trans _ (Nat.ceil_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (projected_card hp.nodup
      (fun a => hub (tail g a.1) = some j) T (by
        intro a ha he
        exact ht _ (hp.covers ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
          _ he))) (by positivity)))
  convert h.count j using 1
  congr 5
  ext a
  simp

end LinearArboricity.Fragments
