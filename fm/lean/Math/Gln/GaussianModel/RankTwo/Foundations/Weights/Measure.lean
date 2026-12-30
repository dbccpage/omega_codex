import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

noncomputable section
namespace RankTwoForms.Weight
open Filter MeasureTheory Topology

section
variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ] {f : P → ℝ} {s : Set P}

theorem exists_ofMeasure : ∃ w : Weight P, ∀ f a, Integrable f μ ∧ ∫ z, f z ∂μ = a → w f = a :=
  exists_extension _ ⟨integrable_const 1, rfl⟩ (fun h k => ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩)
    (fun c h => ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩) fun h _ p => h.2 ▸ integral_nonneg p

def ofMeasure : Weight P := (exists_ofMeasure μ).choose

variable {μ}

theorem _root_.RankTwoForms.Bdd.integrable (b : Bdd f) (m : AEStronglyMeasurable f μ) : Integrable f μ := b.elim fun C h => .of_bound m C (.of_forall h)

theorem ofMeasure_apply (h : Integrable f μ) : ofMeasure μ f = ∫ z, f z ∂μ := (exists_ofMeasure μ).choose_spec _ _ ⟨h, rfl⟩

theorem restrict_ofMeasure_apply (m : MeasurableSet s) (h : IntegrableOn f s μ) : (ofMeasure μ).restrict s f = ∫ z in s, f z ∂μ := by
  rw [restrict_apply, ofMeasure_apply (h.integrable_indicator m), integral_indicator m]

theorem prob_ofMeasure (m : MeasurableSet s) : (ofMeasure μ).prob s = μ.real s := by simpa using restrict_ofMeasure_apply (μ := μ) m (integrable_const 1)

@[simp] theorem mass_ofMeasure : (ofMeasure μ).mass = μ.real .univ := by simpa using prob_ofMeasure (μ := μ) .univ

instance [IsProbabilityMeasure μ] : (ofMeasure μ).IsMean := ⟨by simp⟩

theorem prob_ofMeasure_le (s : Set P) : (ofMeasure μ).prob s ≤ μ.real s :=
  (prob_mono _ (subset_toMeasurable μ s)).trans_eq (by simp [prob_ofMeasure, Measure.real])

theorem ae_ofMeasure_le : (ofMeasure μ).ae ≤ MeasureTheory.ae μ := fun _ m => (prob_ofMeasure_le _).trans_eq (congrArg ENNReal.toReal m)

theorem ofMeasure_congr {g : P → ℝ} (h : f =ᵐ[μ] g) : ofMeasure μ f = ofMeasure μ g := by
  have e : (fun z => f z - g z) =ᵐ[μ] 0 := h.mono fun _ => sub_eq_zero.2
  rw [← sub_eq_zero, ← map_sub, ofMeasure_apply ((integrable_zero ..).congr e.symm), integral_eq_zero_of_ae e]

end

variable {I : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)] (𝒰 : Ultrafilter I) (μ : ∀ i, Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
  {f : ∀ i, P i → ℝ} {F G : (∀ i, P i) → ℝ}

abbrev loeb : Weight (∀ i, P i) := .ulim 𝒰 fun i => ofMeasure (μ i)

theorem ae_loeb_le : (loeb 𝒰 μ).ae ≤ typical 𝒰 μ := fun S h => le_of_forall_gt_imp_ge_of_dense (a₁ := (loeb 𝒰 μ).prob Sᶜ) fun ε e => by
  obtain ⟨B, b, h⟩ := (typical_iff_real (q := (· ∈ S))).1 h ε e
  exact (prob_mono (s := Sᶜ) (t := {x | ∀ᶠ i in 𝒰, x i ∈ B i}) _ fun x n => not_not.1 fun k => n (h x (Ultrafilter.eventually_not.2 k))).trans
    (le_of_tendsto (tendsto_prob_ulim_eventually 𝒰 _ fun i z => z ∈ B i) (b.mono fun _ => (prob_ofMeasure_le _).trans))

variable {𝒰 μ}

theorem loeb_mono (h : ∀ᶠ x in typical 𝒰 μ, F x ≤ G x) (a : Bdd F := by fun_prop) (b : Bdd G := by fun_prop) : loeb 𝒰 μ F ≤ loeb 𝒰 μ G :=
  mono_ae _ (ae_loeb_le 𝒰 μ h)

theorem loeb_congr (h : ∀ᶠ x in typical 𝒰 μ, F x = G x) (a : Bdd F := by fun_prop) (b : Bdd G := by fun_prop) : loeb 𝒰 μ F = loeb 𝒰 μ G :=
  congr_ae _ (ae_loeb_le 𝒰 μ h)

theorem tendsto_loeb (m : ∀ᶠ i in 𝒰, AEStronglyMeasurable (f i) (μ i)) (t : ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) (b : Bdd F := by fun_prop) :
    Tendsto (fun i => ∫ z, f i z ∂μ i) 𝒰 (𝓝 (loeb 𝒰 μ F)) := by
  have _ i := nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨C, h⟩ := eventually_bdd t b
  exact (tendsto_ultralimit₃ _ t b).congr' ((m.and h).mono fun i h => ofMeasure_apply (Bdd.integrable ⟨C, h.2⟩ h.1))

end RankTwoForms.Weight
