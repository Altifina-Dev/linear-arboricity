import LinearArboricity.DenseLatin

/-! The 11 batches and the sequence of layers of each batch in v44 §5. -/

namespace LinearArboricity.Dense.Template

abbrev Batch := Fin 11
abbrev Layer := Fin 22

def layer (j : Batch) (k : Layer) : Layer :=
  ⟨(j.val + (if k.val % 2 = 0 then 22 - k.val / 2 else (k.val + 1) / 2)) % 22,
    Nat.mod_lt _ (by decide)⟩

def consecutive (k l : Layer) : Prop :=
  k.val + 1 = l.val ∨ l.val + 1 = k.val

lemma consecutive_symm {k l} (h : consecutive k l) : consecutive l k := h.symm

lemma consecutive_ne {k l} (h : consecutive k l) : k ≠ l := by
  intro he
  subst l
  unfold consecutive at h
  omega

lemma opposite {k l} (h : consecutive k l) : k.val % 2 = 0 ↔ l.val % 2 ≠ 0 := by
  unfold consecutive at h
  omega

lemma layer_inj (j : Batch) : Function.Injective (layer j) := by
  intro k l he
  have hh := congrArg Fin.val he
  simp only [layer] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

noncomputable def order (j : Batch) : Layer ≃ Layer :=
  Equiv.ofBijective (layer j) ⟨layer_inj j, Finite.injective_iff_surjective.mp (layer_inj j)⟩

lemma layer_end (j : Batch) (k : Layer) :
    (layer j k).val % 11 = j.val ↔ k = 0 ∨ k = 21 := by
  simp only [layer, Fin.ext_iff]
  change ((j.val + _) % 22) % 11 = j.val ↔ k.val = 0 ∨ k.val = 21
  split <;> omega

lemma layer_step (j : Batch) {k l : Layer} (hne : k ≠ l) :
    ((layer j k).val + (layer j l).val) % 22 / 2 = j.val ↔ consecutive k l := by
  have hne' : k.val ≠ l.val := fun h => hne (Fin.ext h)
  simp only [layer, consecutive, Nat.mod_add_mod, Nat.add_mod_mod]
  split_ifs <;> omega

lemma position_step (j : Batch) {k l : Layer} (h : k ≠ l) :
    ((k.val + l.val) % 22) / 2 = j.val ↔
      consecutive ((order j).symm k) ((order j).symm l) := by
  have hne : (order j).symm k ≠ (order j).symm l := fun he => h ((order j).symm.injective he)
  have he := layer_step j hne
  change (((order j) ((order j).symm k)).val + ((order j) ((order j).symm l)).val) %
    22 / 2 = j.val ↔ _ at he
  simpa only [Equiv.apply_symm_apply] using he

lemma position_end (j : Batch) (k : Layer) :
    k.val % 11 = j.val ↔ (order j).symm k = 0 ∨ (order j).symm k = 21 := by
  have he := layer_end j ((order j).symm k)
  change ((order j) ((order j).symm k)).val % 11 = j.val ↔ _ at he
  simpa only [Equiv.apply_symm_apply] using he

end LinearArboricity.Dense.Template
