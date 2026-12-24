import LinearArboricity.Controls

/-! Read all signs from the independent variables named by the cuts. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v

variable {E : Type u} {V : Type v} {p : List (Signed E)}
    {C : Finset (Signed E)} {L : List (List (Signed E))}

noncomputable def cuts (C : Finset (Signed E)) (x : Signed E → Bool) (a : Signed E) :=
  if a ∈ C then some (x a) else none

def initial (x : Signed E → Bool) : List (Signed E) → Bool
  | [] => false
  | a :: _ => x a

def read (x : Signed E → Bool) (p : Signed E × Signed E) : Signed E :=
  (p.1.1,x p.2 == p.1.2)

variable (C : Finset (Signed E)) (x : Signed E → Bool)

theorem read_next (a b : Signed E) :
    advance (cuts C x) a (x b) = x (advanceKey C a b) := by
  by_cases h : a ∈ C <;> simp [advance,cuts,advanceKey,h]

theorem read_finish (p : List (Signed E)) (b : Signed E) :
    Signs.last (cuts C x) (x b) p = x (finish C b p) := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih => rw [Signs.last,finish,read_next,ih]

theorem read_label (p : List (Signed E)) (b : Signed E) :
    paint (cuts C x) (x b) p = (label C b p).map (read x) := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih =>
    rw [paint,read_next,ih,label,List.map_cons]
    rfl

theorem read_piece (p : List (Signed E)) :
    paint (cuts C x) (Signs.last (cuts C x) (initial x p) p) p =
      (piece C p).map (read x) := by
  cases p with
  | nil => rfl
  | cons a p => rw [initial,read_finish,read_label,piece]

theorem read_batch (L : List (List (Signed E))) :
    cutAll (cuts C x) (initial x) L = (batch C L).map (read x) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change paint (cuts C x) (Signs.last (cuts C x) (initial x p) p) p ++ cutAll (cuts C x) (initial x) L =
      (piece C p ++ batch C L).map (read x)
    rw [List.map_append,ih,read_piece]

theorem edge_values {b : E → Bool}
    (hb : ∀ a ∈ cutAll (cuts C x) (initial x) L, b a.1.1 = a.2) :
    ∀ a ∈ batch C L, b a.1.1.1 = (x a.2 == a.1.2) := by
  intro a ha
  rw [read_batch] at hb
  exact hb _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem charges_eq (g : Ends E V) (v : V) (p : List (Signed E)) :
    charges g v (cuts C x) p =
      ((p.filter (fun a => decide (a ∈ C ∧ tail g a.1 = v))).length : ℤ) := by
  induction p with
  | nil => simp [charges]
  | cons a p ih =>
    change cost g v (cuts C x) a + charges g v (cuts C x) p = _
    rw [ih]
    by_cases h : a ∈ C <;> by_cases he : tail g a.1 = v <;>
      simp [cost,cuts,h,he,add_comm]

end LinearArboricity.Fragments

/-! Every tagged edge enters or leaves a hub or the free vertex.
Counting the initial and final states avoids charging an arrival to
the wrong fragment. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v

variable {A : Type u} {W : Type v} {s t : A → W} {p a b c : List A} {x y : W}
    {q : A → Bool} {P : W → Bool} {C : Finset A} {m : ℕ}

theorem suffix_chain (h : Chain s t x (a ++ b) y) : ∃ z, Chain s t z b y := by
  induction a generalizing x with
  | nil => exact ⟨_,h⟩
  | cons d a ih =>
    rw [List.cons_append] at h
    cases h with
    | cons h => exact ih h

theorem prefix_chain (h : Chain s t x (a ++ b) y) : ∃ z, Chain s t x a z := by
  induction a generalizing x with
  | nil => exact ⟨_,.nil _⟩
  | cons d a ih =>
    rw [List.cons_append] at h
    cases h with
    | cons h =>
      obtain ⟨z,hz⟩ := ih h
      exact ⟨z,.cons hz⟩

theorem touch (h : Chain s t x p y)
    (ht : ∀ a ∈ p, q a → P (s a) ∨ P (t a)) :
    (p.filter q).length + unit P x ≤ 2 * (p.filter (P ∘ s)).length + unit P y := by
  induction h with
  | nil => simp
  | @cons a p z h ih =>
    have hh := ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
    have ha := ht a List.mem_cons_self
    unfold unit at *
    cases hq : q a <;> cases hs : P (s a) <;> cases he : P (t a) <;>
      simp [hq,hs,he] at ha hh ⊢ <;> omega

theorem Short.touches (h : Short (P ∘ s) C m p)
    (hp : Chain s t x p y) (ht : ∀ a ∈ p, q a → P (s a) ∨ P (t a)) :
    Short q C (2*m) p := by
  intro l b r he hn
  have hh := h l b r he hn
  subst p
  obtain ⟨w,hw⟩ := prefix_chain hp
  obtain ⟨z,hz⟩ := suffix_chain hw
  have hu := touch (P := P) (q := q) hz (fun a ha =>
    ht _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha)))))
  have hv : unit P w ≤ 1 := by unfold unit; split <;> decide
  omega

theorem load_le (q : A → Bool) (C : Finset A) (p : List A) (i : A) :
    load q i (piece C p) ≤ (p.filter q).length := by
  have hh : (((piece C p).filter (fun a => q a.1 && decide (a.2 = i)))).Sublist
      ((piece C p).filter (q ∘ Prod.fst)) := by
    generalize piece C p = l
    induction l with
    | nil => exact .slnil
    | cons a l ih =>
      by_cases h : a.2 = i
      · cases hq : q a.1
        · simpa [hq] using ih
        · simpa [hq,h] using ih.cons₂ a
      · cases hq : q a.1
        · simpa [hq] using ih
        · simpa [hq,h] using ih.cons a
  have he : (((piece C p).filter (q ∘ Prod.fst))).length = (p.filter q).length := by
    have he := congrArg (fun l : List A => (l.filter q).length) (piece_fst C p)
    simpa only [List.filter_map,List.length_map] using he
  exact hh.length_le.trans_eq he

theorem load_local {L : List (List A)} (hn : L.flatten.Nodup)
    (h : ∀ p ∈ L, (p.filter q).length ≤ m) (i : A) (C : Finset A) :
    load q i (batch C L) ≤ m :=
  load_batch hn i (fun p hp => (load_le q C p i).trans (h p hp))

theorem load_total {L : List (List A)} (hn : L.flatten.Nodup)
    (h : Short (P ∘ s) C m L.flatten)
    (hc : ∀ p ∈ L, ∃ x y, Chain s t x p y)
    (ht : ∀ a ∈ L.flatten, q a → P (s a) ∨ P (t a)) (i : A) :
    load q i (batch C L) ≤ 8*m := by
  apply load_batch hn
  intro p hp
  obtain ⟨x,y,hp'⟩ := hc p hp
  have hh := (h.of_member hp).touches (q := q) hp' (fun a ha =>
    ht a (List.mem_flatten.mpr ⟨p,hp,ha⟩))
  obtain ⟨a,b,he⟩ := piece_sub hp
  rw [he,List.nodup_append,List.nodup_append] at hn
  have hu := hh.piece hn.1.2.1 i
  omega

end LinearArboricity.Fragments
