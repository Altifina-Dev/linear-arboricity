import LinearArboricity.DartCuts

/-! Each fragment reads one bit. We use its marked departure as its
name. The initial bit can be named by any element of the walk. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments

universe u

variable {A : Type u} {a b i : A} {q : A → Bool} {p t : List A} {C : Finset A} {m : ℕ}

noncomputable def advanceKey (C : Finset A) (a b : A) := if a ∈ C then a else b

noncomputable def finish (C : Finset A) (b : A) : List A → A
  | [] => b
  | a :: p => finish C (advanceKey C a b) p

noncomputable def label (C : Finset A) (b : A) : List A → List (A × A)
  | [] => []
  | a :: p => (a,advanceKey C a b) :: label C (advanceKey C a b) p

theorem label_fst (C : Finset A) (b : A) (p : List A) :
    (label C b p).map Prod.fst = p := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih => simp [label,ih]

theorem finish_mem (C : Finset A) (b : A) (p : List A) :
    finish C b p = b ∨ finish C b p ∈ p := by
  induction p generalizing b with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    rw [finish,List.mem_cons]
    by_cases h : a ∈ C
    · rw [advanceKey,if_pos h]
      exact Or.inr (ih a)
    · rw [advanceKey,if_neg h]
      exact (ih b).imp_right Or.inr

noncomputable def front (C : Finset A) : List A → List A
  | [] => []
  | a :: p => if a ∈ C then [] else a :: front C p

theorem front_spec (C : Finset A) (p : List A) :
    (∃ t, p = front C p ++ t) ∧ ∀ x ∈ front C p, x ∉ C := by
  induction p with
  | nil => exact ⟨⟨[],rfl⟩,by simp [front]⟩
  | cons a p ih =>
    rw [front]
    split
    · exact ⟨⟨_,rfl⟩,by simp⟩
    · obtain ⟨⟨t,ht⟩,hh⟩ := ih
      exact ⟨⟨t,congrArg (List.cons a) ht⟩,fun x hx =>
        (List.mem_cons.mp hx).elim (fun he => he.symm ▸ ‹a ∉ C›) (hh x)⟩

theorem Short.first (h : Short q C m p) : ((front C p).filter q).length < 2*m := by
  obtain ⟨⟨t,ht⟩,hh⟩ := front_spec C p
  exact h [] _ t ht hh

theorem Short.rest (h : Short q C m (a :: p)) : Short q C m p := by
  exact Short.part (a := [a]) (c := []) (by simpa using h)

noncomputable def load (q : A → Bool) (i : A) (L : List (A × A)) :=
  (L.filter (fun x => q x.1 && decide (x.2 = i))).length

noncomputable def unit (q : A → Bool) (a : A) : ℕ := if q a then 1 else 0

theorem load_cons (C : Finset A) (a b i : A) (p : List A) (q : A → Bool) :
    load q i (label C b (a :: p)) = load q i (label C (advanceKey C a b) p) +
      (if advanceKey C a b = i then unit q a else 0) := by
  by_cases h : advanceKey C a b = i <;> cases he : q a <;> simp [load,label,h,he,unit]

theorem Short.bound (h : Short q C m p) (hn : p.Nodup) (i b : A) :
    load q i (label C b p) ≤ (if i ∈ p then 2*m else 0) +
      (if b = i then ((front C p).filter q).length else 0) := by
  induction p generalizing b with
  | nil => simp [load,label]
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp hn
    have hu := ih h.rest hp (advanceKey C a b)
    have hv : unit q a ≤ 1 := by unfold unit; split <;> decide
    rw [load_cons,front]
    simp only [List.mem_cons]
    by_cases hc : a ∈ C
    · simp [advanceKey,hc] at hu ⊢
      have hh := h.rest.first
      by_cases he : a = i
      · subst i
        simp [ha] at hu ⊢
        omega
      · simp [he,Ne.symm he] at hu ⊢
        exact hu
    · have he : ((a :: front C p).filter q).length =
          ((front C p).filter q).length + unit q a := by cases hq : q a <;> simp [hq,unit]
      simp only [advanceKey,if_neg hc,he] at hu ⊢
      by_cases he'' : i = a
      · subst i
        by_cases he' : b = a <;> simp [ha,he'] at hu ⊢ <;> omega
      · by_cases hi : i ∈ p <;> by_cases he' : b = i <;>
          simp [hi,he',he''] at hu ⊢ <;> omega

end LinearArboricity.Fragments

/-! The initial sign around a circuit is the last sign prescribed at
a cut, or the independent sign of the first edge for an uncut circuit.
Names of independent signs do not overlap between circuits. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments

universe u

variable {A : Type u} {a b i : A} {q : A → Bool} {p t : List A} {C : Finset A} {m : ℕ}

noncomputable def piece (C : Finset A) : List A → List (A × A)
  | [] => []
  | a :: p => label C (finish C a (a :: p)) (a :: p)

theorem piece_fst (C : Finset A) (p : List A) : (piece C p).map Prod.fst = p := by
  cases p with
  | nil => rfl
  | cons a p => exact label_fst _ _ _

theorem label_mem (h : (a,i) ∈ label C b p) : i = b ∨ i ∈ p := by
  induction p generalizing b with
  | nil => simp [label] at h
  | cons x p ih =>
    rw [label,List.mem_cons] at h
    have hh : i = advanceKey C x b ∨ i ∈ p := by
      exact h.elim (fun h => Or.inl (congrArg Prod.snd h)) ih
    rw [List.mem_cons]
    unfold advanceKey at hh
    split at hh <;> tauto

theorem piece_mem (h : (a,i) ∈ piece C p) : i ∈ p := by
  cases p with
  | nil => simp [piece] at h
  | cons x p =>
    rw [piece] at h
    rcases label_mem h with h|h
    · rw [h]
      exact (finish_mem C x (x :: p)).elim (fun h => h.symm ▸ List.mem_cons_self) id
    · exact h

theorem Short.piece (h : Short q C m p) (hn : p.Nodup) (i : A) :
    load q i (Fragments.piece C p) ≤ 4*m := by
  cases p with
  | nil => simp [Fragments.piece,load]
  | cons a p =>
    rw [Fragments.piece]
    have hh := h.bound hn i (finish C a (a :: p))
    have ht := h.first
    split_ifs at hh <;> omega

noncomputable def batch (C : Finset A) (L : List (List A)) := (L.map (piece C)).flatten

variable {L : List (List A)}

theorem batch_fst (C : Finset A) (L : List (List A)) :
    (batch C L).map Prod.fst = L.flatten := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change (piece C p ++ batch C L).map Prod.fst = p ++ L.flatten
    rw [List.map_append,piece_fst,ih]

theorem batch_mem (h : (a,i) ∈ batch C L) : i ∈ L.flatten := by
  obtain ⟨l,hl,he⟩ := List.mem_flatten.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact List.mem_flatten.mpr ⟨p,hp,piece_mem he⟩

theorem load_zero {r : List (A × A)} (h : ∀ a, (a,i) ∉ r) (q : A → Bool) :
    load q i r = 0 := by
  unfold load
  have he : r.filter (fun x => q x.1 && decide (x.2 = i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,b⟩ ha
    obtain ⟨ha,hb⟩ := List.mem_filter.mp ha
    have hh : b = i := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2
    exact h a (hh ▸ ha)
  rw [he]
  rfl

theorem load_append (q : A → Bool) (i : A) (p l : List (A × A)) :
    load q i (p ++ l) = load q i p + load q i l := by simp [load]

theorem load_batch {b : ℕ} (hn : L.flatten.Nodup) (i : A)
    (hp : ∀ p ∈ L, load q i (piece C p) ≤ b) :
    load q i (batch C L) ≤ b := by
  induction L with
  | nil => simp [load,batch]
  | cons p L ih =>
    rw [List.flatten_cons,List.nodup_append] at hn
    change load q i (piece C p ++ batch C L) ≤ b
    rw [load_append]
    by_cases h : i ∈ p
    · have he : ∀ a, (a,i) ∉ batch C L := fun _ ha =>
        hn.2.2 i h i (batch_mem ha) rfl
      rw [load_zero he,add_zero]
      exact hp p (List.mem_cons_self)
    · have he : ∀ a, (a,i) ∉ piece C p := fun _ ha => h (piece_mem ha)
      rw [load_zero he,zero_add]
      exact ih hn.2.1 (fun _ hx => hp _ (List.mem_cons_of_mem _ hx))

theorem piece_sub {p : List A} (h : p ∈ L) :
    ∃ a b, L.flatten = a ++ p ++ b := by
  obtain ⟨a,b,he⟩ := List.append_of_mem h
  exact ⟨a.flatten,b.flatten,by simp [he]⟩

theorem Short.of_member (h : Short q C m L.flatten) (hp : p ∈ L) :
    Short q C m p := by
  obtain ⟨a,b,he⟩ := piece_sub hp
  rw [he] at h
  exact h.part

theorem Short.batch_bound (h : Short q C m L.flatten) (hn : L.flatten.Nodup) (i : A) :
    load q i (batch C L) ≤ 4*m := by
  apply load_batch hn
  intro p hp
  obtain ⟨a,b,he⟩ := piece_sub hp
  rw [he,List.nodup_append,List.nodup_append] at hn
  exact (h.of_member hp).piece hn.1.2.1 i

end LinearArboricity.Fragments
