import LinearArboricity.PaymentRemainderCost

/-! Local ranks for the actual unused graph. Its ambient graph
also contains the current receiver, so each subsequent transfer
takes place in this smaller graph. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


variable {b : Setup V} {P : Result b} {A₀ : Finset (Finset V)}

def host (s : Position b b.ks.length) := s.L ⊔ s.M ⊔ s.remaining

lemma host_le (s : Position b b.ks.length) : host s ≤ b.G :=
  sup_le s.receiver.sub s.subset

lemma in_host (s : Position b b.ks.length) : Transfer.Receiver (host s) s.L s.M s.X :=
  { s.receiver with sub := le_sup_left }

lemma host_degree_aux (G H : SimpleGraph V) (v : V) {n : ℕ}
    (hg : G.degree v ≤ 2) (hh : H.degree v ≤ 2*n) :
    (G ⊔ H).degree v ≤ 2*n+2 := by
  exact (degree_sup G H v).trans ((Nat.add_le_add hg hh).trans (by omega))

lemma host_degree (s : Position b b.ks.length) (v : V) : (host s).degree v ≤ size b := by
  have hh := host_degree_aux (s.L ⊔ s.M) s.remaining v (s.receiver.linear.2 v) (s.fit v)
  convert hh using 1
  unfold host
  congr 1
  exact Subsingleton.elim _ _

lemma host_ball (s : Position b b.ks.length) (x : V) :
    ball (host s) x (radius (size b)) ⊆ ball b.G x (radius b.d) := by
  intro y hy
  obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
  refine mem_filter.mpr ⟨mem_univ _,p.mapLe (host_le s),?_⟩
  rw [← Walk.length_edges, Terminal.sub_edges,Walk.length_edges]
  refine hp.trans (Nat.ceil_mono (pow_le_pow_left₀ (zero_le_one.trans (low_one b)) ?_ _))
  exact Real.log_le_log (zero_lt_one.trans (positive_size b)) (Nat.cast_le.mpr (small_size b))

def loose (s : Position b b.ks.length) :=
  joined (fun l : b.BodyID => s.D l \ b.Q b.last l.val) univ

lemma cover_remaining (s : Position b b.ks.length) :
    s.remaining ≤ b.remainder ⊔ reservoir b ⊔ loose s := by
  intro u v he
  rcases he with he | ⟨j,hj,he⟩
  · exact Or.inl (Or.inl he)
  by_cases hm : (b.Q b.last j.val).Adj u v
  · exact Or.inl (Or.inr ⟨_,mem_image_of_mem _ j.property,hm⟩)
  · exact Or.inr ⟨j,hj,he,hm⟩

lemma local_ranks (f : Run b P A₀) (h : Narrow b.d) (hp : Pool.Large (size b)) :
    ∃ a, Ranks (host f.last) f.last.remaining (size b) a := by
  have hs (x : V) (X : Finset V) (hx : X ⊆ ball (host f.last) x (radius (size b)))
      (hn : X.Nonempty) : ∃ v ∈ X, (degIn f.last.remaining X v:ℝ) < cutoff (size b) := by
    have hu := (card_le_card hx).trans (ball_le (host_degree f.last) _ _)
    have h1 := remainder_rows (hx.trans (host_ball f.last x))
    have h2 := reservoir_rows b ((Nat.cast_le.mpr hu).trans (ball_size b h))
    have h3 := CoverRows.by_degree (loose f.last) X (r := freeCost b) f.free
    exact (((h1.union h2).union h3).sub (cover_remaining f.last)).sparse hn
      (density_sparse b h hp)
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun x =>
    Potential.sparse_orientation _ _ _ (hs x))
  exact ⟨a,host_degree f.last,le_sup_right,fun x => (ha x).1,fun x => (ha x).2⟩

end LinearArboricity.Payment.Prime
