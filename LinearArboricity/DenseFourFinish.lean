import LinearArboricity.DenseFourTable

/-! A consumed interval can be replaced by a reserved interval
of the second component. Every other reservation stays intact.
This completes the proof of the dense extension theorem. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q n m : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {P W X : Finset (Cell n)} {i : Fin q}
    {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {g : Job n → Label n}
    {C D : Allocation q n} {t : ℕ} {s : Pivot n} {b : StrandID n} {d e : Bool}
    {z z' a r c : Label n} {k : Fin 21} {j : Batch} {R : Finset (Label n)}
    {μ δ : ℝ} {p : Fin q → V → V} {x : V}

namespace Selection

variable (h : Selection H f T I F ω g W X t C b d z z')
    (hf : OriginalOnFree H f ω C X) (hw : W ⊆ X) (hruns : Runs H f T I F ω g C W)
include h hw

lemma retained {u : StrandID n} (hu : u.2 ∈ W) (he : u.EndRun H f ω C e) :
    u.EndRun H f ω (four f ω C b d z z') e ∨ (u = b ∧ e = d) := by
  by_cases hh : u = b ∧ e = d
  · exact Or.inr hh
  left
  intro k hk
  have hn : u.pivot k ∉ switchSet b d z z' := by
    intro hs
    have hu' : u = b := (h.size_reserved hs).resolve_right (fun hs => (mem_sdiff.mp hs).2 (hw hu))
    have hd : StrandID.band d k := (mem_switchSet.mp hs).1
    apply hh
    refine ⟨hu', ?_⟩
    cases e <;> cases d <;> norm_num [StrandID.band] at hk hd ⊢ <;> omega
  exact ⟨(he k hk).1, by rw [four, if_neg hn, (he k hk).2]⟩

include hruns

lemma migrate
    (hs : Segments (joined H f T I F ω g C (f.paint ω j c)) (T (f.paint ω j c)) R
      (window f ω j c d))
    (ho : Stable (joined H f T I F ω g C (f.paint ω j c))
      (joined H f T I F ω g (four f ω C b d z z') (f.paint ω j c)) R (window f ω j c d))
    (hl : ∀ a ∈ R, (joined H f T I F ω g (four f ω C b d z z') (f.paint ω j c)).Reachable
      (window f ω j c d a 0) (window f ω j c d a 4))
    (hx : ¬Inner R (window f ω j c d) x)
    (hp : 0 < (joined H f T I F ω g C (f.paint ω j c)).degree x) :
    let D := four f ω C b d z z'
    HasRun H f ω D W (joined H f T I F ω g D) (f.paint ω j c) x ∨
      (b.paint f ω = f.paint ω j c ∧
        (joined H f T I F ω g C (f.paint ω j c)).Reachable (b.vertex f ω (stop d)) x ∧
        (joined H f T I F ω g D (f.paint ω j c)).Reachable x (b.vertex f ω (stop d))) := by
  intro D
  obtain ⟨u, e, hu, hi, he, hh⟩ := hruns _ x hp
  have hy : ¬Inner R (window f ω j c d) (u.vertex f ω (stop e)) := by
    obtain ⟨hj, hc⟩ := paint_inj hi
    rw [← hj, ← hc]
    exact window_stop d R e _
  have hn := hs.forward ho hl hh hx hy
  rcases h.retained hw hu he with hr | ⟨rfl, rfl⟩
  · exact Or.inl ⟨u, e, hu, hi, hr, hn⟩
  · exact Or.inr ⟨hi, hh.symm, hn⟩

lemma all_vertices
    (hs : Segments (joined H f T I F ω g C (f.paint ω j c)) (T (f.paint ω j c)) R
      (window f ω j c d))
    (ho : Stable (joined H f T I F ω g C (f.paint ω j c))
      (joined H f T I F ω g (four f ω C b d z z') (f.paint ω j c)) R (window f ω j c d))
    (hl : ∀ a ∈ R, (joined H f T I F ω g (four f ω C b d z z') (f.paint ω j c)).Reachable
      (window f ω j c d a 0) (window f ω j c d a 4))
    (hb : Backward (joined H f T I F ω g (four f ω C b d z z') (f.paint ω j c))
      (window f ω j c d) R)
    (hp : 0 < (joined H f T I F ω g C (f.paint ω j c)).degree x)
    (ha : b.paint f ω = f.paint ω j c → let D := four f ω C b d z z'
      HasRun H f ω D W (joined H f T I F ω g D) (f.paint ω j c) (b.vertex f ω (stop d))) :
    let D := four f ω C b d z z'
    HasRun H f ω D W (joined H f T I F ω g D) (f.paint ω j c) x := by
  intro D
  obtain ⟨y, hy, hp', hr⟩ : ∃ y, ¬Inner R (window f ω j c d) y ∧
      0 < (joined H f T I F ω g C (f.paint ω j c)).degree y ∧
      (joined H f T I F ω g D (f.paint ω j c)).Reachable x y := by
    by_cases hx : Inner R (window f ω j c d) x
    · exact hs.back hb hx
    · exact ⟨x, hx, hp, .rfl⟩
  rcases h.migrate hw hruns hs ho hl hy hp' with hh | ⟨hi, _, hh⟩
  · exact hh.move hr
  · exact (ha hi).move (hr.trans hh)

include hf

lemma primary (hr : Rerouted H f T I F ω m μ δ P g) (hp : P ⊆ X)
    (ht : Thin (joined H f T I F ω g C (b.paint f ω)) (T (b.paint f ω)))
    (hk : Thin (joined H f T I F ω g (four f ω C b d z z') (b.paint f ω)) (T (b.paint f ω)))
    (hx : 0 < (joined H f T I F ω g C (b.paint f ω)).degree x) :
    let D := four f ω C b d z z'
    HasRun H f ω D W (joined H f T I F ω g D) (b.paint f ω) x := by
  intro D
  let G := joined H f T I F ω g C (b.paint f ω)
  let K := joined H f T I F ω g D (b.paint f ω)
  let v := window f ω b.1 b.2.1 d
  have hs := h.main_paths hf ht
  have ho : Stable G K {b.2.2,z,z'} v := window_stable h hf fun _ hh hi => main_sub hh hi
  obtain ⟨hl, hm⟩ := h.main_connected hf hr hp ht hk
  refine h.all_vertices hw hruns hs ho hl (h.main_table hf).1 hx ?_
  intro _
  have hz : z ∈ ({b.2.2,z,z'} : Finset _) := by simp
  have hpz : 0 < G.degree (v z 0) := (G.degree_pos_iff_exists_adj _).mpr ⟨_, hs.paths _ hz 0⟩
  have hh := h.migrate hw hruns hs ho hl (hs.ends z).1 hpz
  exact (hh.resolve_right (fun he => h.outside_row hf (Or.inl rfl) he.2.1)).move hm

lemma secondary (hr : r = z ∨ r = z')
    (ht : Thin (joined H f T I F ω g C (auxPaint b r f ω)) (T (auxPaint b r f ω)))
    (hx : 0 < (joined H f T I F ω g C (auxPaint b r f ω)).degree x) :
    let D := four f ω C b d z z'
    HasRun H f ω D W (joined H f T I F ω g D) (auxPaint b r f ω) x := by
  intro D
  have hs := h.aux_paths hf hr ht
  obtain ⟨hb, hl⟩ := h.aux_table hf hr
  exact h.all_vertices hw hruns hs (window_stable h hf fun _ hh hi => h.aux_sub hr hh hi)
    hl hb hx fun he => (auxPaint_ne b r f ω he.symm).elim

lemma distant (hi : b.paint f ω ≠ f.paint ω j c)
    (hn : ∀ r, r = z ∨ r = z' → auxPaint b r f ω ≠ f.paint ω j c)
    (ht : Thin (joined H f T I F ω g C (f.paint ω j c)) (T (f.paint ω j c)))
    (hx : 0 < (joined H f T I F ω g C (f.paint ω j c)).degree x) :
    let D := four f ω C b d z z'
    HasRun H f ω D W (joined H f T I F ω g D) (f.paint ω j c) x := by
  intro D
  have hs := window_segments (R := ∅) d ht fun _ ha => (notMem_empty _ ha).elim
  refine h.all_vertices hw hruns hs (window_stable h hf ?_) (by simp) (by simp [Backward])
    hx (fun he => (hi he).elim)
  intro s hh he
  rcases switch_class (mem_switchSet.mp hh).2 f ω with ⟨he', _⟩ | ⟨he', _⟩
  · exact (hi (he'.symm.trans he)).elim
  · exact (hn _ (step_choice _ _ _ _) (he'.symm.trans he)).elim

lemma preserve_runs (hp : Prepared H U T I p m n μ f F)
    (hr : Rerouted H f T I F ω m μ δ P g) (hs : P ⊆ W)
    (hd : FixedDegrees H f T I F ω g C) :
    Runs H f T I F ω g (four f ω C b d z z') W := by
  intro i x hx
  have hk := h.fixed hp.coprime hf hd
  have hx' : 0 < (joined H f T I F ω g C i).degree x := by
    have := (hd.balance hp hr i x).trans (hk.balance hp hr i x).symm
    omega
  by_cases hi : b.paint f ω = i
  · subst i
    exact h.primary hf hw hruns hr (hs.trans hw) (hd.thin hp hr _) (hk.thin hp hr _) hx'
  by_cases he : ∃ r, (r = z ∨ r = z') ∧ auxPaint b r f ω = i
  · obtain ⟨r, hr', rfl⟩ := he
    exact h.secondary hf hw hruns hr' (hd.thin hp hr _) hx'
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  exact h.distant hf hw hruns hi (fun r hr he' => he ⟨r, hr, he'⟩) (hd.thin hp hr _) hx'

end Selection

theorem four_switches : FourSwitches.{u} := by
  intro V fV m n q hn H U T I p f F ω P W X g C μ δ t b d z z' hp hr hs hw hd hf hruns h
  exact ⟨four f ω C b d z z', h.fixed hp.coprime hf hd, h.free hw hf,
    h.preserve_runs hf hw hruns hp hr hs hd, four_spend b d z z', h.preserved hf⟩

theorem template_layouts : TemplateLayouts.{u} := layouts_of_four four_switches

end LinearArboricity.Dense.Template

namespace LinearArboricity.Dense

universe u

/-- Lemma 5.1, with a threshold uniform in the ambient vertex type. -/
theorem layouts : Layouts.{u} :=
  layouts_of_one_pair (one_pair_of_templates Template.template_layouts)

/-- Theorem 2.2 in the form required by the final cluster iteration. -/
theorem extension : DenseExtension.{u} := extension_of_layouts layouts

end LinearArboricity.Dense
