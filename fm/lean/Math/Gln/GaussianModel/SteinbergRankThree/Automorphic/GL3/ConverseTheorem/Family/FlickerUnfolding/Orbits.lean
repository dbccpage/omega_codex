import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.EquivariantIntegrals

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {Γ H : Subgroup (G k n)}

instance : SMul ↥(global k n ⊓ real k n ⊓ H) (Cosets H) := ⟨fun γ c => ⟦c.out * (⟨γ, γ.2.1.1, γ.2.2⟩ : ↥(global k n ⊓ H))⁻¹⟧⟩

theorem smul_eq_iff {γ : ↥(global k n ⊓ real k n ⊓ H)} {c c' : Cosets H} :
    γ • c = c' ↔ c'.out.1 * γ * c.out.1⁻¹ ∈ Uni k n := by
  conv_lhs => rw [← c'.out_eq]
  exact cosets_eq.trans (by simp [mul_assoc])

instance : MulAction ↥(global k n ⊓ real k n ⊓ H) (Cosets H) where
  one_smul c := smul_eq_iff.2 (by simp)
  mul_smul a b c := smul_eq_iff.2 (by
    simpa [mul_assoc] using mul_mem (smul_eq_iff.1 (rfl : a • b • c = _)) (smul_eq_iff.1 (rfl : b • c = _)))

theorem smul_out {F : G k n → ℂ} (h : IsPeriodic F) (γ : ↥(global k n ⊓ real k n ⊓ H)) (c : Cosets H) (g : G k n) :
    F ((γ • c).out.1 * (γ * g)) = F (c.out.1 * g) := by
  simpa [mul_assoc] using
    h _ ⟨mul_mem (mul_mem (γ • c).out.2.1 γ.2.1.1) ((global k n).inv_mem c.out.2.1), smul_eq_iff.1 (rfl : γ • c = _)⟩ (c.out.1 * g)

theorem integrable_tsum {X : Type*} [Countable X] {μ : Measure (G k n)} {f : X → G k n → ℂ} (mf : ∀ x, Measurable (f x))
    (fin : ∑' x, ∫⁻ g, ‖f x g‖ₑ ∂μ ≠ ∞) : Integrable (fun g => ∑' x, f x g) μ := by
  rw [← lintegral_tsum fun x => (mf x).enorm.aemeasurable] at fin
  exact ⟨(Measurable.tsum mf).aestronglyMeasurable, (lintegral_mono fun g => enorm_tsum_le_tsum_enorm).trans_lt fin.lt_top⟩

theorem tsum_indicator_eq_one {X : Type*} {S : X → Set (G k n)} {g : X → G k n} (h : ∃! x, g x ∈ S x) :
    ∑' x, (S x).indicator (1 : G k n → ℝ≥0∞) (g x) = 1 := by
  obtain ⟨x, hx, u⟩ := h
  rw [tsum_eq_single x fun y hy => Set.indicator_of_notMem (mt (u y) hy) _, Set.indicator_of_mem hx]
  rfl

variable [IsImaginaryQuadratic k]

theorem isWeight_domain (h : Γ ≤ global k n) : IsWeight Γ ((domain Γ).indicator 1) :=
  ⟨measurable_one.indicator (measurableSet_domain h), fun g => tsum_indicator_eq_one (existsUnique_domain h g)⟩

theorem dquot_eq (h : Γ ≤ global k n) (R : Set (G k n)) : dquot Γ R = (haarOn R).withDensity ((domain Γ).indicator 1) :=
  (withDensity_indicator_one (measurableSet_domain h)).symm

omit [IsImaginaryQuadratic k] in
theorem countable_of_le (h : Γ ≤ global k n) : Countable Γ := (Subgroup.inclusion_injective h).countable

variable {X : Type*} [Countable X] [MulAction Γ X] {f : X → G k n → ℂ}

theorem unfold (hΓ : Γ ≤ global k n ⊓ real k n) (mf : ∀ x, Measurable (f x)) (hf : ∀ (γ : Γ) x g, f (γ • x) (γ * g) = f x g)
    (fin : ∑' x, ∫⁻ g, ‖f x g‖ₑ ∂dquot Γ (real k n) ≠ ∞) (T : Set X) (Δ : X → Subgroup (G k n)) (le : ∀ x, Δ x ≤ Γ)
    (meet : ∀ x, ∃ γ : Γ, γ • x ∈ T) (keep : ∀ x ∈ T, ∀ γ : Γ, γ • x ∈ T ↔ γ.1 ∈ Δ x)
    (const : ∀ x ∈ T, ∀ γ : Γ, γ.1 ∈ Δ x → Δ (γ • x) = Δ x) :
    ∑' x : T, ∫⁻ g, ‖f x g‖ₑ ∂dquot (Δ x) (real k n) ≠ ∞ ∧
      ∫ g, ∑' x, f x g ∂dquot Γ (real k n) = ∑' x : T, ∫ g, f x g ∂dquot (Δ x) (real k n) := by
  have gl : Γ ≤ global k n := hΓ.trans inf_le_left
  have := countable_of_le gl
  have inv γ (h : γ ∈ Γ) := (IsClosedSub.of _ isClosed_real).isHaar.invariant γ (hΓ h).2
  let S (x : X) := {g | x ∈ T ∧ g ∈ domain (Δ x)}
  have mS (x) : MeasurableSet (S x) := (MeasurableSet.const _).inter (measurableSet_domain ((le x).trans gl))
  have mb (x) : Measurable ((S x).indicator (1 : G k n → ℝ≥0∞)) := measurable_one.indicator (mS x)
  have hb (x g) : ∑' γ : Γ, (S (γ • x)).indicator (1 : G k n → ℝ≥0∞) (γ * g) = 1 := tsum_indicator_eq_one (by
    obtain ⟨a, ha⟩ := meet x
    obtain ⟨d, hd, u⟩ := existsUnique_domain ((le (a • x)).trans gl) (a * g)
    refine ⟨⟨d, le _ d.2⟩ * a, ?_, fun γ ⟨h, h'⟩ => ?_⟩
    · simp only [S, mul_smul, keep _ ha, const _ ha ⟨d, le _ d.2⟩ d.2]
      exact ⟨d.2, by simpa [mul_assoc] using hd⟩
    · obtain ⟨γ, rfl⟩ := mul_right_surjective a γ
      simp only [mul_smul] at h h'
      rw [keep _ ha] at h
      rw [const _ ha _ h] at h'
      simp [← u ⟨γ, h⟩ (by simpa [mul_assoc] using h')])
  have yes (x : T) : (haarOn (real k n)).withDensity ((S x).indicator 1) = dquot (Δ x) (real k n) := by
    rw [withDensity_indicator_one (mS x)]; simp [S, dquot]
  have no (x) (h : x ∉ T) : (haarOn (real k n)).withDensity ((S x).indicator 1) = 0 := by
    rw [withDensity_indicator_one (mS x)]; simp [S, h]
  rw [dquot_eq gl] at fin ⊢
  rw [integral_tsum_weight inv (isWeight_domain gl) mb hb mf hf fin]
  rw [tsum_lintegral_weight inv (isWeight_domain gl) mb hb (fun x => (mf x).enorm) (by simp [hf])] at fin
  rw [← tsum_subtype_eq_of_support_subset (s := T) (Function.support_subset_iff'.2 fun x h => by simp [no x h])] at fin
  simp only [← yes]
  exact ⟨fin, (tsum_subtype_eq_of_support_subset (s := T) (Function.support_subset_iff'.2 fun x h => by simp [no x h])).symm⟩

variable (Γ) in
def stab (x : X) : Subgroup (G k n) := (MulAction.stabilizer Γ x).map Γ.subtype

theorem unfold_single (hΓ : Γ ≤ global k n ⊓ real k n) (mf : ∀ x, Measurable (f x))
    (hf : ∀ (γ : Γ) x g, f (γ • x) (γ * g) = f x g) (fin : ∑' x, ∫⁻ g, ‖f x g‖ₑ ∂dquot Γ (real k n) ≠ ∞) (x₀ : X)
    (zero : ∀ x, (∀ γ : Γ, γ • x ≠ x₀) → ∫ g, f x g ∂dquot (stab Γ x) (real k n) = 0) :
    ∫ g, ∑' x, f x g ∂dquot Γ (real k n) = ∫ g, f x₀ g ∂dquot (stab Γ x₀) (real k n) := by
  classical
  let o : X → MulAction.orbitRel.Quotient Γ X := Quotient.mk _
  have oe (x y) : o y = o x ↔ ∃ γ : Γ, γ • x = y := Quotient.eq
  have os (γ : Γ) (x) : o (γ • x) = o x := (oe ..).2 ⟨γ, rfl⟩
  let rep := Function.update Quotient.out (o x₀) x₀
  have ro (ω) : o (rep ω) = ω := by
    by_cases h : ω = o x₀
    · simp [rep, h]
    · simp [rep, h, o]
  have st (γ : Γ) (x : X) : γ.1 ∈ stab Γ x ↔ γ • x = x := Subgroup.mem_map_iff_mem Γ.subtype_injective
  have r0 : rep (o x₀) = x₀ := by simp [rep]
  rw [(unfold hΓ mf hf fin {x | rep (o x) = x} (stab Γ) (fun x => Subgroup.map_subtype_le _)
    (fun x => ((oe ..).1 (ro (o x))).imp fun γ h => by simp only [Set.mem_ofPred_eq, os]; exact h.symm)
    (fun x (h : _ = _) γ => by simp [os, st, h, eq_comm]) fun x _ γ h => by rw [(st ..).1 h]).2]
  refine tsum_eq_single (⟨x₀, r0⟩ : {x | rep (o x) = x}) fun x ne => zero x fun γ h => ne (Subtype.ext ?_)
  exact x.2.symm.trans (by rw [← os γ, h, r0])

end AutomorphicGLn.Family.FlickerUnfolding
