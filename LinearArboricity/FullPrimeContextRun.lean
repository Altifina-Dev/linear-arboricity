import LinearArboricity.FullPrimeContextGuard

/-! Simultaneous binary levels down to the cycle threshold. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w z : Dir V}

open Transfer

variable {J : Type u} [Fintype J] {F : J → SimpleGraph V} {R : J → Bag V}

lemma local_start (h : Context G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p) (hm : 0 < (m:ℝ)) (hu : (m:ℝ) ≤ L2 p^2)
    (hk : L2 p^2/2 ≤ k) (he : 8*η ≤ 1/4)
    (hs : ∀ v, H.degree v + (row σ S v).card ≤ 2*k) (hS : Small σ S (η^4*p+100)) :
    ∃ o w, LocalGuard σ S w H H X a o η p k m 0 := by
  obtain ⟨o,ho,hq⟩ := orient h.degree
  obtain ⟨w,hw⟩ := occupy ho hq hs
  have hn := h.nonneg hd
  have hy : η^4*p+100 ≤ 8*η*k+100 := by
    have hh : η^4 ≤ η/2 :=
      by
        have hh := pow_le_pow_of_le_one hn (by linarith only [he]) (by decide : 2 ≤ 4)
        nlinarith only [he,hn,hh]
    have hl : (p:ℝ) ≤ 16*k := by exact_mod_cast h.low
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_left hl hn]
  have hx : Small σ S (8*η*k+100) :=
    ⟨fun v => (hS.site v).trans hy,fun c => (hS.cls c).trans hy⟩
  refine ⟨o,w,ho,hw,local_first h.ranks hp hd h.low hm hu,h.initial_rows hp hd,hx,fun i => ?_⟩
  have hh := (lift_projection o (all_kernel (le_refl H))).obstacles (le_refl H) X i
  refine (Nat.cast_le.mpr hh).trans ((h.blocked _).trans ?_)
  have hl : (p:ℝ) ≤ 16*k := by exact_mod_cast h.low
  simp only [blockedBound,toll,Nat.cast_zero,zero_mul,add_zero]
  linarith only [mul_le_mul_of_nonneg_left (half hp hd hk hx he w i) hn, mul_le_mul_of_nonneg_left hl hn]

theorem local_level (b : Books G H L M X A μ N s T U Y F)
    (h : Context G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hw : LargeWalk p) (hr : 6 ≤ r) (ht : Transfer.Large 6 d)
    (hj : (l:ℝ) ≤ 10*log p) (hk : L2 p^2/2 ≤ (2*n:ℕ)) (hu : 2*n ≤ p)
    (hm : 0 < (m:ℝ)) (hb : blockedBound (2*η) p l ≤ 1/64)
    (hR : Distribution S R) (he : 8*η ≤ 1/4)
    (hg : ∀ i, LocalGuard σ (R i) w H (F i) Y a o η p (2*n) m l) :
    ∃ (T' U' : SimpleGraph V) (Y' : Finset V) (F' : J × Bool → SimpleGraph V)
      (R' : J × Bool → Bag V), Distribution S R' ∧
      Books G H L M X A μ N (s+2/log p^3) T' U' Y' F' ∧
      ∀ i, LocalGuard σ (R' i) w H (F' i) Y' a o η p n m (l+1) := by
  let q := fun i => packet σ (R i) w H (F i) o (2*n)
  have hc (i) := (hg i).active he hp hd hj hk hu (b.sub i) (b.fresh h i) hb
  have huniq (i j) (e : Sym2 V) (hi : e ∈ (q i).E) (hj : e ∈ (q j).E) : i = j :=
    b.unique_in h i j e (mem_edgeFinset.mp hi) (mem_edgeFinset.mp hj)
  have hz : (0:ℝ) < (2*n:ℕ) := (by have := hp.regular.pos; positivity :
      0 < L2 p^2/2).trans_le hk
  obtain ⟨P,B,ha,hf,hb',_,hμ,ho,hnear,hc'⟩ :=
    split_packets_local ht h.scale h.previous h.ranks hd hw hp (shorter hp)
      hm hz (by norm_num : (1:ℝ)/4 ≤ 1/2) (by norm_num) b.receiver hc huniq (h.promote hd hr)
  have ha' (e) (he : e ∈ P) : ∃ i, e ∈ (F i).edgeSet := by
    obtain ⟨i,hi⟩ := hf _ he
    exact ⟨i,mem_edgeFinset.mp hi⟩
  have ha'' : Round G U P (fun _ : Empty => fun _ => 0) ∅ p B :=
    ⟨hnear,fun i => i.elim,by simp⟩
  have htt := ha''.neighbors ha (le_sup_right.trans b.receiver.sub) le_rfl
  choose C z hz hC hC' using fun i => local_divide ha (b.sub i) (hg i).directed (hg i).quota (hc' i)
  have hy : 0 ≤ blockedBound (2*η) p l := by
    have := h.nonneg hd
    unfold blockedBound toll
    positivity
  refine ⟨_,_,_,_,_,hR.map (fun i => distribute (R i) (z i)),b.add_level h ha ha' hb' hμ ho hC,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨hs,hq,hc⟩ := hC' i j
  exact (hg i).step he hp hd hj hk (b.sub i) h.ranks.sub htt hy (hb.trans (by norm_num)) hs (hz i) hq hc

theorem local_coarse (h : Context G H L M X A μ N d p k η a)
    (hp : Pool.Large p) (hd : Transfer.Large r p)
    (hw : LargeWalk p) (hr : 6 ≤ r) (ht : Transfer.Large 6 d)
    (hm : L2 p^2/2 ≤ m) (hm' : (m:ℝ) ≤ L2 p^2)
    (he : 8*η ≤ 1/4) (hs : ∀ v, H.degree v + (row σ S v).card ≤ 2*k)
    (hS : Small σ S (η^4*p+100))
    (hb : 8*(2*η) + 160/log p ≤ 1/64)
    (hn : m ≤ n) (hk : k = 2^l*n) :
    ∃ (J : Type u) (_ : Fintype J) (T U : SimpleGraph V) (Y : Finset V) (F : J → SimpleGraph V) (o : V → V → Bool)
      (R : J → Bag V) (w : Dir V), Distribution S R ∧
      Fintype.card J * n = k ∧ Books G H L M X A μ N ((l:ℝ)*(2/log p^3)) T U Y F ∧
      ∀ i, LocalGuard σ (R i) w H (F i) Y a o η p n m l := by
  have hmpos : 0 < (m:ℝ) := (by have := hp.regular.pos; positivity : 0 < L2 p^2/2).trans_le hm
  induction l generalizing n with
  | zero =>
    rw [pow_zero,one_mul] at hk
    subst n
    obtain ⟨o,w,ho⟩ := local_start h hp hd hmpos hm' (hm.trans (Nat.cast_le.mpr hn)) he hs hS
    refine ⟨ULift.{u} Unit,inferInstance,L,M,X,fun _ => H,o,fun _ => S,w,
      ⟨fun _ => Subset.refl _,fun _ hx => ⟨default,hx,fun _ _ => Subsingleton.elim _ _⟩⟩,
      by simp,?_,fun _ => ho⟩
    simpa only [Nat.cast_zero,zero_mul] using h.start
  | succ l ih =>
    have hk' : k = 2^l*(2*n) := by rw [hk,pow_succ,mul_assoc]
    obtain ⟨J,inst,T,U,Y,F,o,R,w,hR,hJ,b,hg⟩ := ih (n := 2*n) (by omega) hk'
    have hnk : 2*n ≤ k := by rw [hk']; exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hnn : 0 < m := by exact_mod_cast hmpos
    have hll : 2^l ≤ k := by
      rw [hk']
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hj := depth_bound (hll.trans h.high)
    have hbb : blockedBound (2*η) p l ≤ 1/64 := (add_le_add_left (toll_le hd hj) _).trans hb
    obtain ⟨T',U',Y',F',R',hR',b',hg'⟩ := local_level b h hp hd hw hr ht hj
      (hm.trans (Nat.cast_le.mpr (by omega))) (hnk.trans h.high) hmpos hbb hR he hg
    refine ⟨J × Bool,inferInstance,T',U',Y',F',o,R',w,hR',?_,?_,hg'⟩
    · rw [Fintype.card_prod,Fintype.card_bool,mul_assoc,hJ]
    · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact b'


end LinearArboricity.Payment.Prime.Marked
