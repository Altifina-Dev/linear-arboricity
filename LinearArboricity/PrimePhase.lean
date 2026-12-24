import LinearArboricity.PrimeStrike

/-! A group remembers its ancestor at the separation threshold
and the conflicts of that ancestor already resolved. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation Terminal

universe u

variable {V : Type u} [Fintype V] {p k l m n z r : ℕ} {i : Fin 3}
    {G F H D E : SimpleGraph V} {Y W Z : Finset V} {f : V → Fin 3}

noncomputable def targets (D E : SimpleGraph V) (W : Finset V) (p : ℕ) :=
  pairs D E univ W (fun _ => 0) (Free.girth p)

structure Track (D E F : SimpleGraph V) (W : Finset V) (p z : ℕ)
    (f : V → Fin 3) (n l : ℕ) : Prop where
  few : Few D E W p z
  schedule : ThreeRounds (targets D E W p) z f
  sub : F ≤ D
  degree : ∀ x, F.degree x ≤ 2*n
  past : ∀ i : Fin 3, i.val < l → Deals (targets D E W p) f i F

lemma Few.schedule (c : Few D E W p z) (hz : 20000 ≤ log z) :
    ∃ f, Track D E D W p z f z 0 := by
  obtain ⟨f,hf⟩ := (pair_conflicts c.2.2 c.2.1).schedule hz
  exact ⟨f,c,hf,le_rfl,c.2.1,by simp⟩

lemma Track.size (h : Track D E F W p z f n l) (x : V) :
    (targets D E W p x).card ≤ 2 :=
  (card_le_card (pair_sub _ _ _ _ _ _ _)).trans (h.few.2.2 x)

lemma Track.many (h : Track D E F W p z f n i.val)
    (hp : Transfer.Large r p) (hz : z = 2^i.val*n) (hn : 100 ≤ n)
    (hs : F ≤ G) (hr : Recent G Z i.val)
    (ht : Tight F (request F (targets D E W p) f i) n Y) :
    (p^Transfer.r0)^12 ≤ (candidates F Y (W ∪ Z)).card := by
  apply ht.many hp (h.schedule.request F hz) hn (h.sub.trans h.few.1)
    (X := W) _ (critical_block hs h.sub h.few.2.2 hr (by omega))
  exact fun v => (card_le_card (critical_mono h.sub v)).trans (h.few.2.2 v)

lemma Track.divide (h : Track D E F W p z f (2*n) i.val)
    (hz : z = 2^i.val*(2*n))
    (hs : H ≤ F)
    (hh : ∀ S, Minimal F (request F (targets D E W p) f i) (2*n) S →
      ∃ e ∈ candidates F S Y, e ∉ H.edgeSet) :
    ∃ C : Bool → SimpleGraph V,
      (∀ e, Payment.count H e = Payment.count (C false) e + Payment.count (C true) e) ∧
      ∀ j, Track D E (C j) W p z f n (i.val+1) := by
  have he := opens hs h.degree h.size hh
  obtain ⟨C,hc,hc'⟩ := deal (h.schedule.request H hz)
    (fun v => (degree_le_of_le hs).trans (h.degree v)) he
  refine ⟨C,hc,fun j => ?_⟩
  obtain ⟨hs',hd,hf⟩ := hc' j
  refine ⟨h.few,h.schedule,hs'.trans (hs.trans h.sub),hd,?_⟩
  intro b hb
  by_cases ht : b = i
  · subst b
    exact request_deals h.size hs' hf
  have hl : b.val < i.val := by omega
  intro x hx
  refine (card_le_card (inter_subset_inter ?_ (Subset.refl _))).trans (h.past b hl x hx)
  exact fun _ hh => (mem_neighborFinset _ _ _).mpr (hs (hs' ((mem_neighborFinset _ _ _).mp hh)))

lemma Track.done (h : Track D E F W p z f n 3) :
    Separated F E univ W (fun _ => 0) (Free.girth p) :=
  separated_of_rounds h.few.2.2 h.sub (L := fun _ => F) (fun _ => le_rfl)
    (f := f) (fun i => h.past i i.isLt)

end LinearArboricity.Payment.Prime
