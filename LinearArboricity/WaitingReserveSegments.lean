import LinearArboricity.WaitingReserveSamples

/-! A segment of length b through a fixed start vertex at position
k is specified by b local choices of at most m neighbors. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.SparsePaths
open Sequence Directions Trace Links

universe u

variable {V W : Type u} [Fintype W] {G : SimpleGraph W} {b m : ℕ}
    {P Q : Sequence G} {r : W → W → Fin m} {k : Fin b}

def Addresses (G : SimpleGraph W) (r : W → W → Fin m) :=
  ∀ v u w, G.Adj v u → G.Adj v w → r v u = r v w → u = w

lemma addresses (hm : 0 < m) (hd : ∀ v, G.degree v ≤ m) : ∃ r : W → W → Fin m, Addresses G r := by
  have he (v) : ∃ f : W → Fin m, Set.InjOn f ↑(G.neighborFinset v) := by
    have hh : Fintype.card ↥(G.neighborFinset v) ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact hd v
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
    refine ⟨fun u => if h : u ∈ G.neighborFinset v then f ⟨u,h⟩ else ⟨0,hm⟩,?_⟩
    intro u hu w hw h
    change u ∈ G.neighborFinset v at hu
    change w ∈ G.neighborFinset v at hw
    dsimp only at h
    rw [dif_pos hu,dif_pos hw] at h
    exact congrArg Subtype.val (f.injective h)
  choose r hr using he
  exact ⟨r,fun v _ _ hu hw => hr v ((mem_neighborFinset _ _ _).mpr hu)
    ((mem_neighborFinset _ _ _).mpr hw)⟩

def word (r : W → W → Fin m) (k : Fin b) (P : Sequence G) (i : Fin b) :=
  if i.val < k.val then r (P.atV (i.val+1)) (P.atV i.val)
  else r (P.atV i.val) (P.atV (i.val+1))

omit [Fintype W] in
lemma word_eq (hr : Addresses G r) (hp : P.len = b) (hq : Q.len = b)
    (hx : P.atV k.val = Q.atV k.val) (hw : word r k P = word r k Q) :
    ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  have he (n : ℕ) :
      ∀ i, i ≤ P.len → i ≤ k.val+n → k.val ≤ i+n → P.atV i = Q.atV i := by
    induction n with
    | zero =>
      intro i hi hu hv
      rwa [show i=k.val by omega]
    | succ n ih =>
      intro i hi hu hv
      rcases lt_trichotomy i k.val with h|h|h
      · have hh := ih (i+1) (by omega) (by omega) (by omega)
        have ha := congrFun hw ⟨i,by omega⟩
        simp only [word,if_pos h,hh] at ha
        exact hr _ _ _ (hh ▸ (P.adj i (by omega)).symm) (Q.adj i (by omega)).symm ha
      · rwa [h]
      · have hh := ih (i-1) (by omega) (by omega) (by omega)
        have ha := congrFun hw ⟨i-1,by omega⟩
        have hn : ¬ i-1 < k.val := by omega
        simp only [word,if_neg hn,hh,show i-1+1=i by omega] at ha
        have h1 := P.adj (i-1) (by omega)
        have h2 := Q.adj (i-1) (by omega)
        rw [show i-1+1=i by omega,hh] at h1
        rw [show i-1+1=i by omega] at h2
        exact hr _ _ _ h1 h2 ha
  exact fun i hi => he b _ hi (by omega) (by omega)

omit [Fintype W] in
lemma segment_eq {i j : Segment G b} (hr : Addresses G r)
    (hx : (rep i).atV k.val = (rep j).atV k.val)
    (hw : word r k (rep i) = word r k (rep j)) : i = j := by
  have hp : (rep i).len = b := rep_bad i
  have hq : (rep j).len = b := rep_bad j
  exact rep_eq _ _ (hp.trans hq.symm) (word_eq hr hp hq hx hw)

lemma frequency (hm : 0 < m) (hd : ∀ v, G.degree v ≤ m) (x : W) (b : ℕ) :
    (univ.filter fun i : Segment G b => x ∈ (rep i).inside).card ≤ b*m^b := by
  let T := univ.filter fun i : Segment G b => x ∈ (rep i).inside
  obtain ⟨f,hf⟩ := addresses hm hd
  have hh (i : ↥T) : ∃ k : Fin b, (rep i.val).atV k.val = x := by
    obtain ⟨k,hk,hx⟩ := mem_image.mp (mem_filter.mp i.property).2
    have hl : (rep i.val).len = b := rep_bad i.val
    exact ⟨⟨k,(mem_Ioo.mp hk).2.trans_eq hl⟩,hx⟩
  choose k hk using hh
  let code := fun i : ↥T => (k i,word f (k i) (rep i.val))
  have hi : Function.Injective code := by
    intro i j h
    obtain ⟨he,hw⟩ := (show k i = k j ∧
        word f (k i) (rep i.val) = word f (k j) (rep j.val) from Prod.mk.inj h)
    rw [he] at hw
    refine Subtype.ext (segment_eq hf ?_ hw)
    rw [← he,hk i,he,hk j]
  have hc := Fintype.card_le_of_injective code hi
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] using hc

end LinearArboricity.Terminal.SparsePaths
