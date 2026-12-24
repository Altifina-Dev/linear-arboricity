import LinearArboricity.WaitingReturns

/-! A direct high-girth proof of the returning-directions lemma. Labels
on an oriented edge are destinations reachable without going back through
its tail. Distinct forward edges have disjoint short label sets. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Directions

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {s r n L : ℕ}
    {x y z u : V} {S : Finset V}

def Girth (G : SimpleGraph V) (L : ℕ) :=
  ∀ x, ∀ p : G.Walk x x, p.IsCycle → L < p.length

omit [Fintype V] in
lemma Girth.fork (h : Girth G L) (hx : G.Adj y x) (hz : G.Adj y z) (hne : x ≠ z)
    (p : G.Walk x z) (hp : y ∉ p.support) : L < p.length + 2 := by
  have hn : y ∉ p.bypass.support := fun hy => hp (p.support_bypass_subset hy)
  have hc : (Walk.cons hx (p.bypass.concat hz.symm)).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨(Walk.concat_isPath_iff _).mpr
      ⟨p.bypass_isPath, hn⟩, ?_⟩
    rw [Walk.edges_concat,List.concat_eq_append]
    intro ha
    rw [List.mem_append,List.mem_singleton] at ha
    rcases ha with he | he
    · exact hn (p.bypass.fst_mem_support_of_mem_edges he)
    · rw [show s(z,y) = s(y,z) from Sym2.eq_swap] at he
      exact hne (Sym2.congr_right.mp he)
  have hh := h _ _ hc
  rw [Walk.length_cons, Walk.length_concat] at hh
  have := p.length_bypass_le
  omega

noncomputable def labels (G : SimpleGraph V) (S : Finset V) (n : ℕ) (x y : V) :=
  S.filter (fun v => ∃ p : G.Walk y v, p.length ≤ n ∧ x ∉ p.support)

omit [Fintype V] in
lemma Girth.disjoint (h : Girth G L) (hn : 2*n+2 ≤ L)
    (hx : G.Adj y x) (hz : G.Adj y z) (hne : x ≠ z) :
    Disjoint (labels G S n y x) (labels G S n y z) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨p,hp,hp'⟩ := (mem_filter.mp hv).2
  obtain ⟨q,hq,hq'⟩ := (mem_filter.mp hw).2
  have ha : y ∉ (p.append q.reverse).support := by
    simp [Walk.mem_support_append_iff,hp',hq']
  have hh := h.fork hx hz hne _ ha
  rw [Walk.length_append, Walk.length_reverse] at hh
  omega

omit [Fintype V] in
lemma Girth.forward (h : Girth G L) (hn : n+2 ≤ L)
    (hx : G.Adj y x) (hz : G.Adj y z) (hne : x ≠ z) :
    labels G S n y z ⊆ labels G S (n+1) x y := by
  intro v hv
  obtain ⟨hv,p,hp,hp'⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hv,.cons hz p, by simpa using hp, ?_⟩
  rw [Walk.support_cons, List.mem_cons]
  rintro (he|he)
  · exact hx.ne he.symm
  · have hh := h.fork hz hx hne.symm (p.takeUntil x he)
      (fun hy => hp' (p.support_takeUntil_subset he hy))
    have := p.length_takeUntil_le he
    omega

def Core (H : SimpleGraph V) := ∀ x y, H.Adj x y → 2 ≤ H.degree y

lemma Core.next (h : Core H) (hx : H.Adj x y) : ∃ z, H.Adj y z ∧ x ≠ z := by
  have hc : ((H.neighborFinset y).erase x).Nonempty := by
    rw [← card_pos,card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hx.symm),
      card_neighborFinset_eq_degree]
    have := h x y hx
    omega
  obtain ⟨z,hz⟩ := hc
  obtain ⟨hz,he⟩ := mem_erase.mp hz
  exact ⟨z,(mem_neighborFinset _ _ _).mp he,hz.symm⟩

lemma Core.far (h : Core H) (hsub : H ≤ G) (hg : Girth G L) (hn : 2*n+2 ≤ L)
    (hx : H.Adj x y) :
    ∃ z ∈ H.support, ∃ p : G.Walk y z, p.length = n ∧ x ∉ p.support ∧
      ∀ q : G.Walk x z, n < q.length := by
  induction n generalizing x y with
  | zero =>
    exact ⟨y,⟨x,hx.symm⟩,.nil,rfl,by simp [hx.ne],
      fun _ => Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hx.ne)⟩
  | succ n ih =>
    obtain ⟨u,hu,hne⟩ := h.next hx
    obtain ⟨z,hz,p,hp,hnp,hh⟩ := ih (by omega) hu
    refine ⟨z,hz,.cons (hsub hu) p,by simp [hp],?_,?_⟩
    · rw [Walk.support_cons, List.mem_cons]
      rintro (he|he)
      · exact hx.ne he
      · have ht := hg.fork (hsub hu) (hsub hx.symm) hne.symm (p.takeUntil x he)
          (fun hy => hnp (p.support_takeUntil_subset he hy))
        have := p.length_takeUntil_le he
        omega
    · intro q
      by_cases hy : y ∈ q.support
      · have he : (q.takeUntil y hy).length + (q.dropUntil y hy).length = q.length := by
          rw [← Walk.length_append,Walk.take_spec]
        have ht : 0 < (q.takeUntil y hy).length :=
          Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hx.ne)
        have := hh (q.dropUntil y hy)
        omega
      · have ha : y ∉ (q.append p.reverse).support := by
          simp [Walk.mem_support_append_iff,hy,hnp]
        have ht := hg.fork (hsub hx.symm) (hsub hu) hne _ ha
        rw [Walk.length_append, Walk.length_reverse] at ht
        omega

def Near (G H : SimpleGraph V) (S : Finset V) (s : ℕ) :=
  ∀ z ∈ H.support, ∃ v ∈ S, ∃ p : G.Walk z v, p.length ≤ s

lemma Core.nonempty (h : Core H) (hsub : H ≤ G) (hg : Girth G L)
    (hs : 2*s+2 ≤ L) (hd : Near G H S s) (hx : H.Adj x y) (hn : 2*s ≤ n) :
    (labels G S n x y).Nonempty := by
  obtain ⟨z,hz,p,hp,hp',hh⟩ := h.far hsub hg hs hx
  obtain ⟨v,hv,q,hq⟩ := hd _ hz
  refine ⟨v,mem_filter.mpr ⟨hv,p.append q,?_,?_⟩⟩
  · rw [Walk.length_append]
    omega
  · rw [Walk.mem_support_append_iff]
    rintro (he|he)
    · exact hp' he
    · have ht := hh (q.takeUntil x he).reverse
      rw [Walk.length_reverse] at ht
      have := q.length_takeUntil_le he
      omega

end LinearArboricity.Terminal.Directions
