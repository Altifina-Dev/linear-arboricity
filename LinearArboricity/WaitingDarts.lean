import LinearArboricity.WaitingConstruct

/-! Place the loose tag positions and auxiliary edges at ends of
raw edges. Every otherwise unused end gets a distinct free leaf. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E I J : Type*} {key : I → E}
    {node : I → Option V} {coeff : I → Bool}

abbrev Place (V E : Type*) := V ⊕ Dart E

def isHub : Place V E → Prop := Sum.elim (fun _ => True) (fun _ => False)

structure Layout (key : I → E) where
  port : I ↪ Dart E
  first : ∀ i, (port i).1 = key i

lemma layout [Fintype I] (h : ∀ e, (univ.filter fun i => key i = e).card ≤ 2) :
    Nonempty (Layout key) := by
  let T e := univ.filter fun i => key i = e
  have he (e) : Fintype.card ↥(T e) ≤ Fintype.card Bool := by
    rw [Fintype.card_coe,Fintype.card_bool]
    exact h _
  let f := fun e => Classical.choice (Function.Embedding.nonempty_of_card_le (he e))
  let mk (e) (i) (hi : key i = e) : ↥(T e) := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let b := fun i => f (key i) (mk _ i rfl)
  have hh (i j) (he : key i = key j) (hb : b i = b j) : i = j := by
    have hu : b i = f (key j) (mk _ i he) := by
      exact (show ∀ e (h : key i = e), b i = f e (mk _ i h) by rintro _ rfl; rfl) _ he
    rw [hu] at hb
    exact congrArg Subtype.val ((f (key j)).injective hb)
  refine ⟨⟨⟨fun i => (key i,b i),?_⟩,fun _ => rfl⟩⟩
  intro i j he
  exact hh i j (congrArg Prod.fst he) (congrArg Prod.snd he)

namespace Layout

variable (p : Layout key)

noncomputable def fill {A : Type*} (f : I → A) (b : Dart E → A) (e : E) (x : Bool) :=
  if h : ∃ i, p.port i = (e,x) then f h.choose else b (e,x)

lemma at_port {A : Type*} (f : I → A) (b : Dart E → A) (i : I) :
    p.fill f b (p.port i).1 (p.port i).2 = f i := by
  have h : ∃ j, p.port j = ((p.port i).1,(p.port i).2) := ⟨i,rfl⟩
  rw [fill,dif_pos h,p.port.injective h.choose_spec]

def point (node : I → Option V) (i : I) : Place V E :=
  match node i with
  | none => .inr (p.port i)
  | some v => .inl v

noncomputable def ends (node : I → Option V) :=
  p.fill (p.point node) Sum.inr

noncomputable def signs (coeff : I → Bool) :=
  p.fill coeff (fun _ => true)

lemma leaf (node : I → Option V) (a b : Dart E) (h : tail (p.ends node) a = .inr b) :
    a = b := by
  by_cases hh : ∃ i, p.port i = a
  · obtain ⟨i,rfl⟩ := hh
    rw [tail,ends,at_port,point] at h
    split at h
    · exact Sum.inr.inj h
    · contradiction
  · simpa only [tail,ends,fill,Prod.mk.eta,dif_neg hh,Sum.inr.injEq] using h

lemma tail_at {Y : Type*} {g : Ends E Y} {a : Dart E} {S : Finset E}
    {v : Y} (h : a ∈ endsAt g S v) : tail g a = v := (mem_filter.mp h).2

lemma one (node : I → Option V) (S : Finset E) (v : Place V E) (h : ¬isHub v) :
    degree (p.ends node) S v ≤ 1 := by
  cases v with
  | inl v => exact False.elim (h trivial)
  | inr b =>
    rw [← count_ends]
    exact card_le_one.mpr fun a ha c hc =>
      (p.leaf node a b (tail_at ha)).trans (p.leaf node c b (tail_at hc)).symm

lemma hub_end (a : Dart E) (v : V) :
    tail (p.ends node) a = .inl v ↔ ∃ i, p.port i = a ∧ node i = some v := by
  by_cases hh : ∃ i, p.port i = a
  · obtain ⟨i,rfl⟩ := hh
    rw [tail,ends,at_port,point]
    simp only [p.port.injective.eq_iff,exists_eq_left]
    cases node i <;> simp
  · simp only [tail,ends,fill,Prod.mk.eta,dif_neg hh,reduceCtorEq,false_iff]
    exact fun ⟨i,h,_⟩ => hh ⟨i,h⟩

end Layout
end LinearArboricity.Terminal.Links
