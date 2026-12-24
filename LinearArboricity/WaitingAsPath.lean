import LinearArboricity.WaitingBatchFree
import LinearArboricity.CleanWindow

/-! Translate clean edge counts on simple walks to the passage tests. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V : Type*} {G : SimpleGraph V} {P : Sequence G} {i j : ℕ}
    {S : Finset (Sym2 V)}

lemma separate (hp : P.atV 0 ≠ P.atV P.len) (hi : i < j) (hj : j ≤ P.len) :
    P.atV i ≠ P.atV j := by
  intro he
  by_cases h : i = 0
  · subst i
    by_cases h : j = P.len
    · exact hp (h ▸ he)
    · have := P.simple j 0 hi (by omega) (by omega) he.symm
      omega
  · have := P.simple i j (by omega) (by omega) hj he
    omega

lemma as_path (hp : P.atV 0 ≠ P.atV P.len) (i n : ℕ) (hn : i+n ≤ P.len) :
    ∃ p : G.Walk (P.atV i) (P.atV (i+n)), p.IsPath ∧ p.length = n ∧
      (∀ v ∈ p.support, ∃ j, i ≤ j ∧ j ≤ i+n ∧ v = P.atV j) ∧ (∀ e ∈ p.edges, P.hit e) := by
  induction n generalizing i with
  | zero =>
    refine ⟨.nil,by simp,rfl,?_,by simp⟩
    exact fun v hv => ⟨i,le_rfl,le_rfl,by simpa using hv⟩
  | succ n ih =>
    rw [show i+(n+1)=i+1+n by omega]
    obtain ⟨p,hp',ht,hv,he⟩ := ih (i+1) (by omega)
    refine ⟨.cons (P.adj i (by omega)) p,hp'.cons ?_,by simp [ht],?_,?_⟩
    · intro h
      obtain ⟨j,hj,hj',hh⟩ := hv _ h
      exact separate hp hj (by omega) hh
    · intro v h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨i,le_rfl,by omega,h⟩
      · obtain ⟨j,hj,hj',hh⟩ := hv v h
        exact ⟨j,by omega,hj',hh⟩
    · intro e h
      rw [Walk.edges_cons] at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨i,by omega,h.symm⟩
      · exact he e h

lemma count (hp : P.atV 0 ≠ P.atV P.len) (S : Finset (Sym2 V)) :
    ∃ p : G.Walk (P.atV 0) (P.atV P.len), p.IsPath ∧ p.length = P.len ∧
      (p.edges.filter (· ∈ S)).length ≤ (eligibleEnds S P).card := by
  have hh := as_path hp 0 P.len (by omega)
  rw [zero_add] at hh
  obtain ⟨p,hp',ht,_,he⟩ := hh
  refine ⟨p,hp',ht,?_⟩
  rw [← List.toFinset_card_of_nodup (hp'.edges_nodup.filter _)]
  refine le_trans (card_le_card ?_) (card_image_le (f := Subtype.val))
  intro e h
  obtain ⟨h,h'⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  exact mem_image.mpr ⟨⟨e,of_decide_eq_true h'⟩,mem_filter.mpr ⟨mem_univ _,he e h⟩,rfl⟩

variable {l m d : ℕ}

def Windows (G : SimpleGraph V) (S : Finset (Sym2 V)) (l k : ℕ) :=
  ∀ ⦃u v⦄ (p : G.Walk u v), p.IsPath → p.length = l → l ≤ k*(p.edges.filter (· ∈ S)).length

lemma Windows.divide {k : ℕ} (h : Windows G S l k) (hl : 2 < l)
    (hp : P.atV 0 ≠ P.atV P.len) :
    P.len ≤ k*(eligibleEnds S P).card+l := by
  obtain ⟨p,hp',ht,hc⟩ := count hp S
  have hh (n : ℕ) : ∀ {x y : V} (q : G.Walk x y), q.IsPath → q.length ≤ n →
      q.length ≤ k*Separation.count S q + l := by
    induction n with
    | zero => intro x y q _ hq; omega
    | succ n ih =>
      intro x y q hq hn
      by_cases hm : l ≤ q.length
      · obtain ⟨z,a,b,he,rfl⟩ := Separation.segment q hm
        have ha : l ≤ k*Separation.count S a := h a hq.of_append_left he
        rw [Walk.length_append] at hn ⊢
        have hb := ih b hq.of_append_right (by omega)
        rw [Separation.count_append,Nat.mul_add]
        omega
      · omega
  rw [← ht]
  exact (hh _ p hp' le_rfl).trans (Nat.add_le_add_right (Nat.mul_le_mul_left k hc) _)

lemma Windows.enough (h : Windows G S l 10) (hl : 2 < l) (hm : 2*l ≤ m)
    (hs : (m:ℝ) = Transfer.scale d ^ 12)
    (P : Sequence G) (hp : P.len = m) (hx : P.atV 0 ≠ P.atV P.len) :
    Transfer.scale d ^ 12 / 20 ≤ (eligibleEnds S P).card := by
  rw [← hs,div_le_iff₀ (by norm_num)]
  have he := h.divide hl hx
  exact_mod_cast (show m ≤ (eligibleEnds S P).card * 20 by omega)

lemma Windows.weaken (h : Windows G S l 5) : Windows G S l 10 := by
  intro u v p hp hl
  have := h p hp hl
  omega

variable {H J : SimpleGraph V} {Y : Finset V}

noncomputable def survives (S : Finset (Sym2 V)) (Y : Finset V) :=
  S.filter fun e => ∀ y ∈ e, y ∉ Y

lemma mem_survives {e : Sym2 V} :
    e ∈ survives S Y ↔ e ∈ S ∧ ∀ y ∈ e, y ∉ Y := mem_filter

lemma Windows.subset (h : Windows G S l 5) (hs : H ≤ G) : Windows H S l 5 := by
  intro u v p hp hl
  have hh := h _ (hp.mapLe hs) (by rwa [← Walk.length_edges,sub_edges,Walk.length_edges])
  rwa [sub_edges] at hh

variable [Fintype V]

lemma Windows.after (h : Windows H S l 5) (hs : H ≤ G) (hl : 1000 ≤ l)
    (hb : Separation.Recent G Y 1) : Windows H (survives S Y) l 10 := by
  have ha (u v) (_h : H.Adj u v) (he : s(u,v) ∈ S) (hu : u ∉ Y) (hv : v ∉ Y) :
      s(u,v) ∈ survives S Y := by
    refine mem_survives.mpr ⟨he,?_⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl|rfl
    · exact hu
    · exact hv
  have hh (n : ℕ) : ∀ {x y : V} (p : H.Walk x y), p.IsPath → 1000 ≤ p.length → p.length ≤ n →
      10*Separation.count S p ≤ 10*Separation.count (survives S Y) p + p.length := by
    have hu {x y : V} (q : H.Walk x y) (hq : q.IsPath) (hl : 1000 ≤ q.length)
        (hn : q.length ≤ 2000) :
        10*Separation.count S q ≤ 10*Separation.count (survives S Y) q + q.length := by
      have := Separation.loss ha q
      have := hb.short hs q hq hn
      omega
    induction n with
    | zero => intro x y q _ hq hn; omega
    | succ n ih =>
      intro x y q hq hq' hn
      by_cases hm : q.length ≤ 2000
      · exact hu q hq hq' hm
      obtain ⟨z,a,b,he,rfl⟩ := Separation.segment q hq'
      have h' := hu a hq.of_append_left he.ge (by omega)
      rw [Walk.length_append] at hn hm ⊢
      have hb := ih b hq.of_append_right (by omega) (by omega)
      rw [Separation.count_append,Separation.count_append]
      omega
  intro x y p hp he
  have hu := hh _ p hp (by omega) le_rfl
  have ht := h p hp he
  unfold Separation.count at hu
  omega

end LinearArboricity.Terminal.Sequence
