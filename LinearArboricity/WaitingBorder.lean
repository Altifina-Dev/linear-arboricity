import LinearArboricity.WaitingBalanced
import LinearArboricity.MarkInterval

/-! Connected sets of links as edge sets on the raw edges. Loops and
parallel links are permitted. Every connected set has at most two
outside neighbors when the maximum degree is two. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {A S R F T X Y : Finset E}
    {s : ℕ} {u v w : V} {e f : E}

noncomputable def nodes (g : Ends E V) (S : Finset E) :=
  (S ×ˢ (univ : Finset Bool)).image fun a => tail g a

lemma node (he : e ∈ S) (b : Bool) : g e b ∈ nodes g S :=
  mem_image.mpr ⟨(e,b),mem_product.mpr ⟨he,mem_univ _⟩,rfl⟩

lemma all_nodes (h : ConnectedAt g S v) {T : Finset V} (hv : v ∈ T)
    (ht : stable g S T) : nodes g S ⊆ T := by
  intro u hu
  obtain ⟨⟨e,b⟩,he,rfl⟩ := mem_image.mp hu
  exact h T hv ht _ (mem_product.mp he).1 b

lemma attach_one (h : ConnectedAt g X v) {b : Bool}
    (hu : g e b ∈ insert v (nodes g X)) : ConnectedAt g (insert e X) v := by
  intro T hv ht f hf a
  have hh : stable g X T := fun e he => ht e (mem_insert_of_mem he)
  rcases mem_insert.mp hf with hf'|hf
  · subst f
    have hb : g e b ∈ T := insert_subset hv (all_nodes h hv hh) hu
    by_cases ha : a = b
    · exact ha.symm ▸ hb
    · have heq : a = !b := by cases a <;> cases b <;> simp_all only [Bool.not_true,
        Bool.not_false,not_true_eq_false]
      exact heq.symm ▸ ht e (mem_insert_self _ _) b hb
  · exact h T hv hh _ hf _

lemma add_node {b : Bool} (hu : g e b ∈ insert v (nodes g X)) :
    insert v (nodes g (insert e X)) ⊆ insert (g e (!b)) (insert v (nodes g X)) := by
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨⟨f,a⟩,hf,rfl⟩ := mem_image.mp ht
  rcases mem_insert.mp (mem_product.mp hf).1 with hf'|hf
  · subst e
    by_cases ha : a = b
    · subst a
      exact mem_insert_of_mem hu
    · exact mem_insert.mpr (.inl (congrArg (g f) (by cases a <;> cases b <;> simp_all)))
  · exact mem_insert_of_mem (mem_insert_of_mem (node hf a))

lemma expand (h : ConnectedAt g S v) (hx : X ⊂ S) :
    ∃ e ∈ S, e ∉ X ∧ ∃ b, g e b ∈ insert v (nodes g X) := by
  by_contra! hn
  let T := insert v (nodes g X)
  have ht : stable g S T := by
    intro e he b hb
    have hu : e ∈ X := Classical.byContradiction fun h => hn e he h b hb
    exact mem_insert_of_mem (node hu _)
  exact hx.2 (fun e he => Classical.byContradiction fun hu =>
    hn e he hu false (h T (mem_insert_self _ _) ht e he false))

lemma grow (h : ConnectedAt g S v) (A : Finset E) (hs : s ≤ (S ∩ A).card) :
    ∃ X ⊆ S, ConnectedAt g X v ∧ (X ∩ A).card = s ∧
      (insert v (nodes g X)).card ≤ X.card+1 := by
  let Q := S.powerset.filter fun X => ConnectedAt g X v ∧ (X ∩ A).card ≤ s ∧
    (insert v (nodes g X)).card ≤ X.card+1
  have h0 : Q.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,by simp,by simp [nodes]⟩⟩
    exact fun _ _ _ e he => False.elim (notMem_empty e he)
  obtain ⟨X,hx,hmax⟩ := exists_max_image Q card h0
  obtain ⟨hx,hc,hn,hu⟩ := mem_filter.mp hx
  have hx := mem_powerset.mp hx
  refine ⟨X,hx,hc,le_antisymm hn ?_,hu⟩
  by_contra! hlt
  have hne : ¬ S ⊆ X := fun hh =>
    (not_lt.mpr hs) ((Subset.antisymm hh hx).symm ▸ hlt)
  obtain ⟨e,he,he',b,hb⟩ := expand h ⟨hx,hne⟩
  have hm : insert e X ∈ Q := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hx),attach_one hc hb,?_,?_⟩
    · have hsub : insert e X ∩ A ⊆ insert e (X ∩ A) := by
        intro f hf
        simp only [mem_inter,mem_insert] at hf ⊢
        tauto
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans hlt)
    · rw [card_insert_of_notMem he']
      exact (card_le_card (add_node hb)).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right hu 1))
  have := hmax _ hm
  rw [card_insert_of_notMem he'] at this
  omega

lemma node_bound (h : ConnectedAt g S v) : (nodes g S).card ≤ S.card+1 := by
  obtain ⟨X,hx,_,hh,he⟩ := grow (s := S.card) h S (by simp)
  rw [inter_eq_left.mpr hx] at hh
  have heq := eq_of_subset_of_card_le hx hh.ge
  subst X
  exact (card_le_card (subset_insert _ _)).trans he

noncomputable def border (g : Ends E V) (X S : Finset E) :=
  (S \ X).filter fun e => ∃ b, g e b ∈ nodes g X

lemma positions_at (h : e ∈ X) :
    Terminal.positions g (nodes g X) e = 2 := by
  simp [Terminal.positions,inc,sum_add_distrib,node (g := g) h]

lemma position_positive (h : e ∈ border g X S) : 1 ≤ Terminal.positions g (nodes g X) e := by
  obtain ⟨b,hb⟩ := (mem_filter.mp h).2
  refine le_trans ?_ (single_le_sum (f := inc g e) (fun _ _ => Nat.zero_le _) hb)
  cases b <;> simp [inc]

lemma border_bound (hd : ∀ v, degree g S v ≤ 2) (hx : X ⊆ S) (h : ConnectedAt g X v) :
    (border g X S).card ≤ 2 := by
  let T := nodes g X
  have hu : ∑ e ∈ S, Terminal.positions g T e ≤ T.card*2 := by
    unfold Terminal.positions
    rw [sum_comm]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := T) (fun v _ => hd v)
  have he : ∑ e ∈ X, Terminal.positions g T e = X.card*2 := by
    rw [sum_congr rfl (fun e he => positions_at (g := g) he),sum_const,smul_eq_mul]
  have hl : (border g X S).card ≤ ∑ e ∈ S \ X, Terminal.positions g T e := by
    have hh := sum_le_sum (s := border g X S) fun _ he => position_positive he
    rw [sum_const,smul_eq_mul,mul_one] at hh
    exact hh.trans (sum_le_sum_of_subset (filter_subset _ _))
  rw [← sum_sdiff hx,he] at hu
  have ht : T.card ≤ X.card+1 := node_bound h
  omega

end LinearArboricity.Terminal.Links
