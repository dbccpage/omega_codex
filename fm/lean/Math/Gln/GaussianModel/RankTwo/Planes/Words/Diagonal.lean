import Gln.GaussianModel.RankTwo.Planes.Words.Defs
import Gln.GaussianModel.RankTwo.Planes.Shadows.SupermodularFlags

noncomputable section
namespace RankTwoForms.Planes.Letters.Diagonal
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Finset MeasureTheory
variable {K K' : Lin} {T : Type} [Fintype T] {X Y : T → K.Sub Unit} {P : K.Sub Unit → Prop} {Z : K.Sub T}

theorem mem_iff {x} : x ∈ diag X ↔ ∀ t, (fun _ => x t) ∈ X t := by simp [Letters.diag]

theorem eq_pi (X : T → K.Sub Unit) : diag X = (Lin.Sub.pi X).reindex (.prodPUnit T) := by ext; simp [mem_iff]

theorem inf_eq (X Y : T → K.Sub Unit) : diag X ⊓ diag Y = diag fun t => X t ⊓ Y t := by simp only [eq_pi, pi_inf, reindex_inf]
theorem sup_eq (X Y : T → K.Sub Unit) : diag X ⊔ diag Y = diag fun t => X t ⊔ Y t := by simp only [eq_pi, pi_sup, reindex_sup]
theorem top_eq : (diag fun _ : T => (⊤ : K.Sub Unit)) = ⊤ := by simp [eq_pi]
theorem bot_eq : (diag fun _ : T => (⊥ : K.Sub Unit)) = ⊥ := by simp [eq_pi]
theorem mem_class {P : Class K} (h : ∀ t, P (X t)) : P (diag X) := P.inter fun t => P.comap (h t)

def entry (t : T) (Z : K.Sub T) : K.Sub Unit := Z.map (.pull fun _ => t)

@[simp] theorem entry_diag (t) : entry t (diag X) = X t := by
  classical
  refine le_antisymm (map_le_iff.2 fun x h => by simpa using mem_iff.1 h t) fun x h => Lin.Sub.mem_map.2 ⟨Pi.single t (x ()), mem_iff.2 fun s => ?_, by simp⟩
  by_cases e : s = t
  · simpa [e]
  · simpa [e] using! (X s).zero_mem

variable (P) in
def IsDiagonalOf (Z : K.Sub T) : Prop := ∃ X : T → _, (∀ t, P (X t)) ∧ diag X = Z

theorem of_iff : IsDiagonalOf P Z ↔ (∀ t, P (entry t Z)) ∧ diag (entry · Z) = Z := ⟨by rintro ⟨X, h, rfl⟩; simpa, (⟨_, ·⟩)⟩

theorem IsDiagonalOf.mem {P : Class K} (h : IsDiagonalOf (P ·) Z) : P Z := let ⟨_, h, e⟩ := h; e ▸ mem_class h

variable [Ranked K] [Ranked K']

theorem rk_eq (X : T → K.Sub Unit) : rk (diag X) = ∑ t, rk (X t) := by simp [eq_pi]
theorem dist_eq (X Y : T → K.Sub Unit) : dist (diag X) (diag Y) = ∑ t, dist (X t) (Y t) := by simp [eq_pi]
theorem spec_eq (φ : Spec K K') (X : T → K.Sub Unit) : φ (diag X) = diag (φ <| X ·) := by simp [eq_pi]
theorem emb_eq (φ : Emb K K') (X : T → K.Sub Unit) : φ (diag X) = diag (φ <| X ·) := by simp [eq_pi]

theorem isLat_of (p : IsLat P) : IsLat (IsDiagonalOf (T := T) P) where
  bot := ⟨_, fun _ => p.bot, bot_eq⟩
  top := ⟨_, fun _ => p.top, top_eq⟩
  inf := by rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, fun t => p.inf (x t) (y t), (inf_eq ..).symm⟩
  sup := by rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, fun t => p.sup (x t) (y t), (sup_eq ..).symm⟩

theorem closed_of (c : IsClosed {X | P X}) : IsClosed {Z : K.Sub T | IsDiagonalOf P Z} := by
  simp only [of_iff, Set.ofPred_and, Set.ofPred_forall, entry, Letters.diag]
  exact (isClosed_iInter fun t => c.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_id)

def entryMap (t : T) : Flag.Map (K.Sub T) (K.Sub Unit) :=
  ⟨entry t, fun _ _ => map_mono _, by simp [entry], by rw [← top_eq, entry_diag], 1, fun a b l => by
    rw [one_mul, ← excess_of_ge₂ l, entry, entry, ← excess_of_ge₂ (Lin.Sub.map_mono _ l)]; exact excess_map_le₃ ..⟩

variable (β γ : T → GaussianFoundations.Flag (K.Sub Unit))

def glue : GaussianFoundations.Flag (K.Sub T) where
  step r := diag (β · r)
  antitone' r s l := by simp only [Letters.diag]; gcongr
  exists_law := ⟨∑ t, (β t).law, inferInstance, by simp [measureReal_def, ENNReal.toReal_sum]; simp [← measureReal_def],
    by simp [measureReal_def, ENNReal.toReal_sum]; simp [← measureReal_def, rk_eq],
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_finsetSum_measure.2 fun t _ => (β t).integrable_sq)⟩

theorem glue_apply (r) : glue β r = diag (β · r) := rfl

@[simp] theorem map_glue (t) : (glue β).map (entryMap t) = β t := GaussianFoundations.Flag.ext fun _ => entry_diag t

theorem meanOn_glue (X) : (glue β).meanOn (diag X) = ∑ t, (β t).meanOn (X t) :=
  (integrates_meanOn ..).unique (.sum _ fun _ => integrates_meanOn ..) fun r => by simp [glue_apply, inf_eq, rk_eq]

theorem dist_glue : dist (glue β) (glue γ) = ∑ t, dist (β t) (γ t) :=
  (integrates_dist ..).unique (.sum _ fun _ => integrates_dist ..) fun _ => dist_eq ..

end RankTwoForms.Planes.Letters.Diagonal
