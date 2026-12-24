import LinearArboricity.PaymentBags

/-! A vertex in a graph of maximum degree two belongs to at most
ℓ + 1 distinct vertex sets of paths of length ℓ. Orient each path
through the vertex by fixing the two possible directions there. The
number of edges in the first direction determines the entire set. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Payment.WindowSets

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {u v x y : V}
    {A B X Y : Finset V} {l n : ℕ}

def Starts (p : G.Walk v x) (A : Finset V) := 0 < p.length → p.getVert 1 ∈ A

lemma neighbor (p : G.Walk v x) (h : 0 < p.length) :
    p.getVert 1 ∈ G.neighborFinset v := by
  apply (mem_neighborFinset _ _ _).mpr
  simpa using p.adj_getVert_succ h

lemma others (hd : ∀ z, G.degree z ≤ 2) (h : G.Adj u v) :
    ((G.neighborFinset v).erase u).card ≤ 1 := by
  rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h.symm),
    card_neighborFinset_eq_degree]
  have := hd v
  omega

lemma after {h : G.Adj u v} {p : G.Walk v x} (hp : (p.cons h).IsPath) :
    Starts p ((G.neighborFinset v).erase u) := by
  intro hi
  refine mem_erase.mpr ⟨?_,neighbor _ hi⟩
  intro he
  exact ((Walk.cons_isPath_iff _ _).mp hp).2 (he ▸ p.getVert_mem_support 1)

lemma determined (hd : ∀ z, G.degree z ≤ 2) (ha : A.card ≤ 1)
    {p : G.Walk v x} {q : G.Walk v y} (hp : p.IsPath) (hq : q.IsPath)
    (ht : p.length = n) (hu : q.length = n) (h₁ : Starts p A) (h₂ : Starts q A) :
    p.support.toFinset = q.support.toFinset := by
  induction n generalizing v x y A with
  | zero =>
    cases p <;> cases q <;> simp_all
  | succ n ih =>
    cases p with
    | nil => simp at ht
    | @cons _ a _ h p =>
      cases q with
      | nil => simp at hu
      | @cons _ b _ g q =>
        have he : a = b := by
          simpa using card_le_one.mp ha _ (h₁ (by simp)) _ (h₂ (by simp))
        subst b
        rw [Walk.length_cons,Nat.succ.injEq] at ht hu
        have hh := ih (others hd h) hp.of_cons hq.of_cons ht hu (after hp) (after hq)
        simp [hh]

lemma directions (hd : ∀ z, G.degree z ≤ 2) (v : V) :
    ∃ A B, A.card ≤ 1 ∧ B.card ≤ 1 ∧ G.neighborFinset v = A ∪ B := by
  rcases (G.neighborFinset v).eq_empty_or_nonempty with h|⟨u,hu⟩
  · exact ⟨∅,∅,by simp,by simp,by simp [h]⟩
  exact ⟨{u},(G.neighborFinset v).erase u,by simp,
    others hd ((mem_neighborFinset _ _ _).mp hu).symm, by simp [hu]⟩

lemma orient (ha : A.card ≤ 1) (hb : B.card ≤ 1) (he : G.neighborFinset v = A ∪ B)
    (p : G.Walk v x) (q : G.Walk v y)
    (hne : 0 < p.length → 0 < q.length → p.getVert 1 ≠ q.getVert 1) :
    (Starts p A ∧ Starts q B) ∨ (Starts q A ∧ Starts p B) := by
  have one {z} (r : G.Walk v z) : Starts r A ∨ Starts r B := by
    by_cases h : 0 < r.length
    · have hh := neighbor r h
      rw [he,mem_union] at hh
      exact hh.imp (fun h _ => h) (fun h _ => h)
    · exact Or.inl fun h' => (h h').elim
  have two (D E : Finset V) (hs : E.card ≤ 1) (hu : G.neighborFinset v = D ∪ E) :
      Starts p D ∨ Starts q D := by
    by_contra! h
    unfold Starts at h
    push_neg at h
    obtain ⟨⟨hp,hp'⟩,hq,hq'⟩ := h
    have hh := neighbor p hp
    have ht := neighbor q hq
    rw [hu,mem_union] at hh ht
    exact hne hp hq (card_le_one.mp hs _ (hh.resolve_left hp') _ (ht.resolve_left hq'))
  have := one p
  have := one q
  have := two A B hb he
  have := two B A ha (he.trans (union_comm _ _))
  tauto

def Code (G : SimpleGraph V) (v : V) (A B : Finset V) (l i : ℕ) (X : Finset V) :=
  ∃ (x y : V) (p : G.Walk v x) (q : G.Walk v y), p.IsPath ∧ q.IsPath ∧
    p.length = i ∧ p.length + q.length = l ∧ Starts p A ∧ Starts q B ∧
    X = p.support.toFinset ∪ q.support.toFinset

def Window (G : SimpleGraph V) (l : ℕ) (X : Finset V) :=
  ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.length = l ∧ X = p.support.toFinset

lemma encode (ha : A.card ≤ 1) (hb : B.card ≤ 1) (he : G.neighborFinset v = A ∪ B)
    (h : Window G l X) (hv : v ∈ X) :
    ∃ i ∈ range (l+1), Code G v A B l i X := by
  obtain ⟨x,y,p,hp,ht,rfl⟩ := h
  obtain ⟨q,r,hq,hr,rfl⟩ := hp.mem_support_iff_exists_append.mp (List.mem_toFinset.mp hv)
  have hu : (q.append r).support.toFinset = q.reverse.support.toFinset ∪ r.support.toFinset := by
    ext z
    simp [Walk.mem_support_append_iff]
  have hn (_ : 0 < q.reverse.length) (h : 0 < r.length) :
      q.reverse.getVert 1 ≠ r.getVert 1 := by
    have hr' : G.Adj v (r.getVert 1) := (mem_neighborFinset _ _ _).mp (neighbor _ h)
    apply hp.ne_of_mem_support_of_append hr'.ne.symm _ (r.getVert_mem_support 1)
    simp
  rw [Walk.length_append] at ht
  rcases orient ha hb he q.reverse r hn with h | h
  · exact ⟨q.reverse.length,mem_range.mpr (by rw [Walk.length_reverse]; omega),
      _,_,q.reverse,r,hq.reverse,hr,rfl,by rw [Walk.length_reverse,ht],h.1,h.2,hu⟩
  · exact ⟨r.length,mem_range.mpr (by omega),_,_,r,q.reverse,hr,hq.reverse,rfl,
      by rw [Walk.length_reverse,add_comm,ht],h.1,h.2,hu.trans (union_comm _ _)⟩

lemma unique_code (hd : ∀ z, G.degree z ≤ 2) (ha : A.card ≤ 1) (hb : B.card ≤ 1)
    (hx : Code G v A B l n X) (hy : Code G v A B l n Y) : X = Y := by
  obtain ⟨_,_,p,q,hp,hq,ht,hu,ha',hb',rfl⟩ := hx
  obtain ⟨_,_,r,s,hr,hs,ht',hu',ha'',hb'',rfl⟩ := hy
  rw [determined hd ha hp hr ht ht' ha' ha'',
    determined hd hb hq hs rfl (by omega) hb' hb'']

noncomputable def windows (G : SimpleGraph V) (l : ℕ) := univ.filter (Window G l)

theorem overlap (hd : ∀ z, G.degree z ≤ 2) (v : V) (l : ℕ) :
    ((windows G l).filter fun X => v ∈ X).card ≤ l+1 := by
  obtain ⟨A,B,ha,hb,he⟩ := directions hd v
  let T := (windows G l).filter fun X => v ∈ X
  have hh (X) (hx : X ∈ T) := encode ha hb he
    (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  choose! f hf hf' using hh
  rw [← card_range (l+1)]
  exact card_le_card_of_injOn f (fun X h => hf X h) (fun X h Y g eq =>
    unique_code hd ha hb (hf' X h) (eq.symm ▸ hf' Y g))

end LinearArboricity.Payment.WindowSets
