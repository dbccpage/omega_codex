import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Haar
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Matrix

variable {k : Type} [Field k] [NumberField k] {r s : ℕ}

instance : SecondCountableTopology (realAdeles k) := inferInstanceAs (SecondCountableTopology (realAdeles k : Set (Adele k)))

instance : SigmaFinite (volume : Measure (Fin s → Fin r → realAdeles k)) :=
  have : SigmaFinite (volume : Measure (Fin r → realAdeles k)) := Measure.pi.sigmaFinite _
  Measure.pi.sigmaFinite _

instance : (volume : Measure (Fin s → Fin r → realAdeles k)).IsAddHaarMeasure :=
  have : (volume : Measure (Fin r → realAdeles k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.pi.isAddHaarMeasure _

def matInt (Φ : Matrix (Fin s) (Fin r) (Adele k) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x : Fin s → Fin r → realAdeles k, Φ (.of fun i j => (x i j).1)

def blockWeight (r : ℕ) (g : G k s) : ℝ≥0∞ := .ofReal (absDet g ^ (-(r / 2) : ℝ))

theorem blockWeight_mul (a b : G k s) : blockWeight r (a * b) = blockWeight r a * blockWeight r b := by
  rw [blockWeight, absDet_mul, Real.mul_rpow (absDet_pos a).le (absDet_pos b).le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (absDet_pos a).le _)]
  rfl

variable (Φ : Matrix (Fin s) (Fin r) (Adele k) → ℝ≥0∞)

theorem matInt_add {c : Matrix (Fin s) (Fin r) (Adele k)} (hc : ∀ i j, c i j ∈ realAdeles k) :
    matInt (fun x => Φ (c + x)) = matInt Φ :=
  lintegral_add_left_eq_self (μ := volume) (fun x : Fin s → Fin r → realAdeles k => Φ (.of fun i j => (x i j).1))
    fun i j => ⟨c i j, hc i j⟩

variable [IsImaginaryQuadratic k]

theorem matInt_mul_right {h : G k r} (hh : h ∈ real k r) :
    matInt (fun x : Matrix (Fin s) (Fin r) (Adele k) => Φ (x * h.1)) = blockWeight s h * matInt Φ := by
  obtain ⟨a, ha⟩ := hh
  have det : ideleNorm a.1.det.1 = absDet h := by
    rw [← ha]
    exact congrArg ideleNorm ((realAdeles k).subtype.map_det a.1)
  have cont (a : GL (Fin r) (realAdeles k)) : Continuous fun x : Fin r → realAdeles k => x ᵥ* a.1 :=
    continuous_id.matrix_vecMul continuous_const
  let T : (Fin s → Fin r → realAdeles k) ≃ₜ (Fin s → Fin r → realAdeles k) := .piCongrRight fun _ =>
    ⟨⟨(· ᵥ* a.1), (· ᵥ* a⁻¹.1), fun x => by simp only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one],
      fun x => by simp only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]⟩, cont a, cont a⁻¹⟩
  have w : blockWeight s h = ENNReal.ofReal (√(absDet h))⁻¹ ^ s := by
    rw [← ENNReal.ofReal_pow (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (absDet_pos h).le, ← Real.rpow_mul_natCast (absDet_pos h).le, blockWeight]
    congr 2
    ring
  have w0 : blockWeight s h ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (absDet_pos h) _)).ne'
  have w1 : blockWeight s h ≠ ∞ := ENNReal.ofReal_ne_top
  have e : volume = (blockWeight s h)⁻¹ • volume.map T := Measure.pi_eq fun S hS => by
    have : T ⁻¹' Set.univ.pi S = Set.univ.pi fun i => (· ᵥ* a.1) ⁻¹' S i := rfl
    rw [Measure.smul_apply, T.measurableEmbedding.map_apply, this, volume_pi_pi]
    simp only [← Measure.map_apply (cont a).measurable (hS _), map_vecMul_volume_real, det, Measure.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← w, ENNReal.inv_mul_cancel_left w0 w1]
  conv_rhs => rw [matInt, e, lintegral_smul_measure, smul_eq_mul, ENNReal.mul_inv_cancel_left w0 w1, T.measurableEmbedding.lintegral_map]
  refine lintegral_congr fun x => congrArg Φ (Matrix.ext fun i j => ?_)
  subst ha
  exact ((realAdeles k).subtype.map_vecMul a.1 (x i) j).symm

theorem matInt_mul_left {g : G k s} (hg : g ∈ real k s) :
    matInt (fun x : Matrix (Fin s) (Fin r) (Adele k) => Φ (g.1 * x)) = blockWeight r g * matInt Φ := by
  let T : (Fin r → Fin s → realAdeles k) ≃ₜ+ (Fin s → Fin r → realAdeles k) :=
    { toFun x i j := x j i, invFun x i j := x j i, map_add' _ _ := rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have := T.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, volume = c • volume.map T := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have e (Φ : Matrix (Fin s) (Fin r) (Adele k) → ℝ≥0∞) : matInt Φ = c * matInt fun x => Φ xᵀ := by
    rw [matInt, hc, lintegral_smul_measure]
    exact congrArg (c • ·) (T.toHomeomorph.measurableEmbedding.lintegral_map _)
  rw [e, e Φ, mul_left_comm, show blockWeight r g = blockWeight r (transp g) by simp only [blockWeight, absDet_transp],
    ← matInt_mul_right _ (transp_mem_real hg)]
  simp only [Matrix.transpose_mul]
  rfl

end AutomorphicGLn.Family.Haar
