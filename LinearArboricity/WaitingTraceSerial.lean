import LinearArboricity.WaitingTraceTarget

/-! Bounded fragments supply short codes for the directed first and
target edges in a trace. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace

variable {V F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {B : Board G F} {D i j : ℕ}

noncomputable def arrows [Fintype V] (B : Board G F) (f : F) :=
  univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ B.sign s(p.1,p.2) = f

structure Serial (B : Board G F) (D : ℕ) where
  id : V → V → ℕ
  bound : ∀ u v, G.Adj u v → id u v ≤ D
  unique : ∀ u v w z, G.Adj u v → G.Adj w z → B.sign s(u,v) = B.sign s(w,z) →
    id u v = id w z → u = w ∧ v = z

lemma serial [Fintype V] (h : ∀ f, (arrows B f).card ≤ D) : Nonempty (Serial B D) := by
  let g (f : F) (p : V × V) := if hp : p ∈ arrows B f then
    (Fintype.equivFin ↥(arrows B f) ⟨p,hp⟩).val else 0
  have he (f) (p) (hp : p ∈ arrows B f) :
      g f p = (Fintype.equivFin ↥(arrows B f) ⟨p,hp⟩).val := dif_pos hp
  have ht (u v) (ha : G.Adj u v) : (u,v) ∈ arrows B (B.sign s(u,v)) :=
    mem_filter.mpr ⟨mem_univ _,ha,rfl⟩
  refine ⟨fun u v => g (B.sign s(u,v)) (u,v),?_,?_⟩
  · intro u v ha
    dsimp only
    rw [he _ _ (ht _ _ ha)]
    have hc := (Fintype.equivFin ↥(arrows B (B.sign s(u,v))) ⟨(u,v),ht _ _ ha⟩).isLt
    exact hc.le.trans (by rw [Fintype.card_coe]; exact h _)
  · intro u v w z ha hb hh he'
    dsimp only at he'
    rw [hh] at he'
    have hc : (u,v) ∈ arrows B (B.sign s(w,z)) := by rw [← hh]; exact ht _ _ ha
    rw [he _ _ hc,he _ _ (ht _ _ hb)] at he'
    have hd := (Fintype.equivFin ↥(arrows B (B.sign s(w,z)))).injective (Fin.ext he')
    exact Prod.mk.inj (congrArg Subtype.val hd)

def Serial.read (C : Serial B D) (P : Sequence G) (i : ℕ) :=
  C.id (P.atV i) (P.atV (i+1))

lemma Serial.pair (C : Serial B D) (hp : i < P.len) (hq : j < Q.len)
    (he : B.label P i = B.label Q j) (hh : C.read P i = C.read Q j) :
    P.atV i = Q.atV j ∧ P.atV (i+1) = Q.atV (j+1) :=
  C.unique _ _ _ _ (P.adj i hp) (Q.adj j hq) he hh

lemma Serial.small (C : Serial B D) (hp : i < P.len) : C.read P i ≤ D :=
  C.bound _ _ (P.adj i hp)

end LinearArboricity.Terminal.Trace
