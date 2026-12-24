import LinearArboricity.WaitingNoReturn

/-! Any collection of bounded-length walks can be indexed by a finite
type after forgetting unused coordinates beyond the last point. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V A : Type*} {G : SimpleGraph V} {m : ℕ} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A}

def encode (m : ℕ) (P : Sequence G) :=
  ((⟨min P.len m,by omega⟩ : Fin (m+1)), fun i : Fin (m+1) => P.atV (min i.val P.len))

lemma encode_eq (hl : P.len = Q.len) (he : ∀ i, i ≤ P.len → P.atV i = Q.atV i) :
    encode m P = encode m Q := by
  unfold encode
  refine Prod.ext (Fin.ext ?_) (funext fun i => ?_)
  · simp [hl]
  · simp only [← hl]
    exact he _ (min_le_right _ _)

lemma encode_injective (hp : P.len ≤ m) (hq : Q.len ≤ m)
    (h : encode m P = encode m Q) :
    P.len = Q.len ∧ ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  have hl := congrArg (fun z => z.1.val) h
  simp only [encode,min_eq_left hp,min_eq_left hq] at hl
  refine ⟨hl,?_⟩
  intro i hi
  have hh : P.atV (min i P.len) = Q.atV (min i Q.len) :=
    congrArg (fun z => z.2 ⟨i,by omega⟩) h
  rwa [min_eq_left hi,min_eq_left (show i ≤ Q.len by omega)] at hh

lemma passage_eq (hl : P.len = Q.len) (he : ∀ i, i ≤ P.len → P.atV i = Q.atV i) :
    P.passage π x ↔ Q.passage π x := by
  unfold passage
  rw [← hl]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  change π.link (P.atV i) (x (P.atV i)) (P.atV (i-1)) (P.atV (i+1)) ↔
    π.link (Q.atV i) (x (Q.atV i)) (Q.atV (i-1)) (Q.atV (i+1))
  rw [he i (by omega), he (i-1) (by omega),he (i+1) (by omega)]

def Codes (m : ℕ) (bad : Sequence G → Prop) :=
  {z : Fin (m+1) × (Fin (m+1) → V) // ∃ P, bad P ∧ encode m P = z}

noncomputable instance [Fintype V] (bad : Sequence G → Prop) : Fintype (Codes m bad) := by
  unfold Codes
  infer_instance

variable {bad : Sequence G → Prop}

noncomputable def rep (i : Codes m bad) := i.property.choose

lemma rep_bad (i : Codes m bad) : bad (rep i) := i.property.choose_spec.1
lemma rep_encode (i : Codes m bad) : encode m (rep i) = i.val := i.property.choose_spec.2

lemma rep_eq (i j : Codes m bad) (hl : (rep i).len = (rep j).len)
    (he : ∀ a, a ≤ (rep i).len → (rep i).atV a = (rep j).atV a) : i = j :=
  Subtype.ext ((rep_encode i).symm.trans ((encode_eq hl he).trans (rep_encode j)))

lemma rep_all (h : ∀ P, bad P → P.len ≤ m)
    (he : ∀ i : Codes m bad, ¬ (rep i).passage π x) (hP : bad P) :
    ¬ P.passage π x := by
  let i : Codes m bad := ⟨encode m P,P,hP,rfl⟩
  obtain ⟨hl,ht⟩ := encode_injective (h _ (rep_bad i)) (h P hP) (rep_encode i)
  exact fun hp => he i ((passage_eq hl ht).mpr hp)

end LinearArboricity.Terminal.Sequence
