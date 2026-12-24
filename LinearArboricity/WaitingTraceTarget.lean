import LinearArboricity.WaitingTraceBoard

/-! Reconstruction of the hidden segment by the high girth bound.
Equal exposed prefixes and equal targets imply identical readings. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sequence Directions

variable {V F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {l t a b : ℕ} {x y z : F → Bool} {c : Bool}

lemma segment_unique (hg : Girth G (4*l)) (hp : b ≤ P.len) (hq : b ≤ Q.len)
    (ht : P.atV b = Q.atV b) (ha : 0 < a) (hw : b-a ≤ 2*l)
    (he : ∀ i, i ≤ a → P.atV i = Q.atV i) :
    ∀ i, i ≤ b → P.atV i = Q.atV i := by
  let R := P.segment 0 b hp
  let S := Q.segment 0 b hq
  have hr : R.len = b := by simp [R,Sequence.segment]
  have hs : S.len = b := by simp [S,Sequence.segment]
  have hu (i) : R.turn false i = P.atV i := by simp [R,turn,Sequence.segment]
  have hv (i) : S.turn false i = Q.atV i := by simp [S,turn,Sequence.segment]
  intro i
  induction i with
  | zero => exact fun _ => he _ (by omega)
  | succ i ih =>
    intro hi
    by_cases h : i+1 ≤ a
    · exact he _ h
    · rw [← hu,← hv]
      exact suffix_unique (s := 2*l) (by rwa [show 2*(2*l) = 4*l by omega])
        (hr.trans hs.symm) (by rwa [hr,hs,hu,hv]) (by omega) (by omega) (by omega)
        (by rw [hu,hv]; exact ih (by omega))

namespace Board

variable {B : Board G F}

lemma edge_agree (he : ∀ i, i ≤ b → P.atV i = Q.atV i) {i : ℕ} (hi : i < b) :
    P.edge i = Q.edge i := by
  rw [edge,edge,he _ hi.le, he _ hi]

lemma seen_agree (B : Board G F) (he : ∀ i, i ≤ b → P.atV i = Q.atV i) {a}
    (ha : a ≤ b) : seen (B.label P) a = seen (B.label Q) a :=
  image_congr (fun _ hi => congrArg B.sign (edge_agree he ((mem_range.mp hi).trans_le ha)))

lemma same_signs (B : Board G F) (he : ∀ i, i ≤ b → P.atV i = Q.atV i)
    (ha : a ≤ b) : newSigns (B.label P) a b = newSigns (B.label Q) a b := by
  rw [newSigns,newSigns,seen_agree B he ha,seen_agree B he le_rfl]

lemma prescribed (he : ∀ i, i ≤ b → P.atV i = Q.atV i)
    (ha : a ≤ b) (hb : b ≤ P.len) (hb' : b ≤ Q.len)
    (hp : B.runs (mix (newSigns (B.label P) a b) x y) c P P.len)
    (hq : B.runs (mix (newSigns (B.label Q) a b) x z) c Q Q.len) :
    ∀ f ∈ newSigns (B.label P) a b, z f = y f := by
  intro f hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_sdiff.mp hf).1
  have hi := mem_range.mp hi
  have hp := hp i (hi.trans_le hb)
  have hq := hq i (hi.trans_le hb')
  rw [← same_signs B he ha,show B.label Q i = B.label P i from
    congrArg B.sign (edge_agree he hi).symm, ← edge_agree he hi] at hq
  simpa only [mix,if_pos hf] using hq.trans hp.symm

end Board
end LinearArboricity.Terminal.Trace
