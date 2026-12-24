import LinearArboricity.MarkInterval
import LinearArboricity.SumLoss

/-! Mark the subsequence of departures from hubs in the concatenation
of all the walks of one level. A segment with no mark has fewer than
2s departures from hubs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Marks

universe u v

variable {A : Type u} {J : Type v} [Fintype J] {L : List A} {m : ℕ}

def Short (q : A → Bool) (C : Finset A) (m : ℕ) (L : List A) : Prop :=
  ∀ a b c, L = a ++ b ++ c → (∀ x ∈ b, x ∉ C) → (b.filter q).length < 2*m

theorem Short.part {q : A → Bool} {C : Finset A} {a b c : List A}
    (h : Short q C m (a ++ b ++ c)) : Short q C m b := by
  intro l t r he ht
  exact h (a ++ l) t (r ++ c) (by simp [he]) ht

structure Cuts (f : A → Option J) (m : ℕ) (L : List A) (C : Finset A) : Prop where
  valid : ∀ a ∈ C, a ∈ L ∧ (f a).isSome
  gap : Short (fun a => (f a).isSome) C m L
  count : ∀ j, (C.filter (fun a => f a = some j)).card ≤
    ⌈((L.toFinset.filter (fun a => f a = some j)).card : ℝ) / m⌉₊

theorem mark_list (f : A → Option J) (hn : L.Nodup) (hm : 0 < m) :
    ∃ C, Cuts f m L C := by
  let Q := L.filter fun x => (f x).isSome
  have hh : Q.Nodup := hn.filter _
  let num := fun _ : Unit => Q.length
  let label := fun p : Unit × ℕ => Q[p.2]?.bind f
  let index := fun a => ((),Q.idxOf a)
  obtain ⟨M,hM⟩ := mark_visits num label hm
  let C := Q.toFinset.filter fun x => index x ∈ M
  have hc {x : A} (h : x ∈ C) : x ∈ Q := List.mem_toFinset.mp (mem_filter.mp h).1
  refine ⟨C,fun _ ha => List.mem_filter.mp (hc ha),?_,?_⟩
  · intro l b r he hb
    let a := l.filter fun x => (f x).isSome
    let t := b.filter fun x => (f x).isSome
    let c := r.filter fun x => (f x).isSome
    have hu : Q = a ++ t ++ c := by simp [Q,he,a,t,c]
    have hv : a.length + t.length ≤ num () := by
      unfold num
      rw [hu,List.length_append,List.length_append]
      omega
    have ha := hM.interval hm (a := a.length) hv (by
      intro i hi hi' hmem
      have hf : i < Q.length := hi'.trans_le hv
      have hw : Q[i] ∈ C := by
        refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
        unfold index
        rwa [List.idxOf_getElem hh i hf]
      refine hb Q[i] ?_ hw
      have hm' : Q[i] ∈ t := by
        have hle : i < (a ++ t).length := by simpa using hi'
        simp only [hu,List.getElem_append_left hle,List.getElem_append_right hi]
        exact List.getElem_mem _
      exact (List.mem_filter.mp hm').1)
    change t.length < _
    omega
  · intro j
    have hl : ((visits num).filter fun a => label a = some j).card ≤
        (L.toFinset.filter fun x => f x = some j).card := by
      apply card_le_card_of_surjOn index
      rintro ⟨_,i⟩ hi
      obtain ⟨hi,hj⟩ := mem_filter.mp hi
      have hh' : i < Q.length := mem_visits.mp hi
      refine ⟨Q[i],mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_filter.mp (show Q[i] ∈ Q from List.getElem_mem _)).1,?_⟩,?_⟩
      · simpa [label,List.getElem?_eq_getElem hh'] using hj
      · simp [index,List.idxOf_getElem hh i hh']
    have hc' : (M.filter fun a => label a = some j).card ≤
        ⌈(((visits num).filter fun a => label a = some j).card : ℝ) / m⌉₊ := by
      convert hM.counts (some j) using 1 <;> congr 5
    apply le_trans _ (hc'.trans
      (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))))
    apply card_le_card_of_injOn index
    · intro a ha
      obtain ⟨ha,hj⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨(mem_filter.mp ha).2,?_⟩
      simp [label,index,List.getElem?_idxOf (hc ha),hj]
    · intro x hx y hy he
      exact (List.idxOf_inj (hc (mem_filter.mp hx).1) (hc (mem_filter.mp hy).1)).mp
        (congrArg Prod.snd he)

end LinearArboricity.Fragments
