import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial KaehlerDifferential
open scoped TensorProduct

theorem exists_dual_of_injective {K F σ : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
    [DecidableEq σ] (y : σ → F) (hy : Function.Injective (aeval (R := K) y)) (i : σ) :
    ∃ l : Ω[F⁄K] →ₗ[F] F, ∀ j, l (D K F (y j)) = if i = j then 1 else 0 := by
  let P := MvPolynomial σ K
  let _ : Algebra P F := (aeval (R := K) y).toRingHom.toAlgebra
  have : IsScalarTower K P F := .of_algebraMap_eq fun c => ((aeval (R := K) y).commutes c).symm
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective P F).mpr hy
  let E := FractionRing P
  let _ : Algebra E F := FractionRing.liftAlgebra P F
  have : IsScalarTower P E F := FractionRing.isScalarTower_liftAlgebra P F
  have : Algebra.EssFiniteType P F := .of_comp K P F
  have : Algebra.EssFiniteType E F := .of_comp P E F
  have : CharZero E := algebraRat.charZero E
  have : Algebra.FormallySmooth P E := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallySmooth P F := .comp P E F
  have hinj : LinearMap.ker (mapBaseChange K P F) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange K P F z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
    exact zero_mem _
  obtain ⟨r, hr⟩ := (mapBaseChange K P F).exists_leftInverse_of_injective hinj
  refine ⟨LinearMap.liftBaseChange F (Algebra.linearMap P F ∘ₗ (pderiv (R := K) i).liftKaehlerDifferential) ∘ₗ r, fun j => ?_⟩
  have h1 : D K F (y j) = mapBaseChange K P F (1 ⊗ₜ D K P (X j)) := by
    rw [mapBaseChange_tmul, map_D, one_smul]
    congr 1
    exact (aeval_X y j).symm
  have h2 := LinearMap.congr_fun hr (1 ⊗ₜ D K P (X j))
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
  rw [LinearMap.comp_apply, h1, h2, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D, pderiv_X, Pi.single_apply, Algebra.linearMap_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm, map_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

theorem exists_lift_residueField {B N : Type} [CommRing B] [AddCommGroup N] [Module B N] [Module.Finite B N]
    [Module.Projective B N] (𝔭 : Ideal B) [𝔭.IsPrime] (l : N →ₗ[B] 𝔭.ResidueField) :
    ∃ s ∉ 𝔭, ∃ l' : N →ₗ[B] B, ∀ z, algebraMap B 𝔭.ResidueField (l' z) = algebraMap B 𝔭.ResidueField s * l z := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective B N
  obtain ⟨⟨s, hs⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (B ⧸ 𝔭))
    fun k : Fin n => l (f (Pi.single k 1))
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hb' : ∀ k, ∃ b : B, algebraMap B 𝔭.ResidueField b = algebraMap B 𝔭.ResidueField s * l (f (Pi.single k 1)) := by
    intro k
    obtain ⟨b, hb⟩ := hb k
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b, hb.trans (Algebra.smul_def _ _)⟩
  choose b hb' using hb'
  refine ⟨s, fun h => nonZeroDivisors.ne_zero hs (Ideal.Quotient.eq_zero_iff_mem.mpr h),
    Fintype.linearCombination B b ∘ₗ g, fun z => ?_⟩
  have h1 : z = f (∑ k, g z k • Pi.single k 1) := by
    rw [← pi_eq_sum_univ' (g z)]
    exact (LinearMap.congr_fun hfg z).symm
  conv_rhs => rw [h1]
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul, map_mul, hb',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; ring

theorem lGenericSmooth_of : LGenericSmooth := by
  intro K B σ _ _ _ _ _ _ x
  classical
  let J : Ideal B :=
    { carrier := {s | ∀ i, ∃ d : Derivation K B B, ∀ j, d (x j) = if i = j then s else 0}
      zero_mem' := fun i => ⟨0, by simp⟩
      add_mem' := fun {s t} hs ht i => by
        obtain ⟨d, hd⟩ := hs i
        obtain ⟨e, he⟩ := ht i
        exact ⟨d + e, fun j => by rw [Derivation.add_apply, hd, he]; split_ifs <;> simp⟩
      smul_mem' := fun c s hs i => by
        obtain ⟨d, hd⟩ := hs i
        exact ⟨c • d, fun j => by rw [Derivation.smul_apply, hd]; split_ifs <;> simp⟩ }
  have hJ : ¬ Disjoint (J : Set B) ((nonZeroDivisors (MvPolynomial σ K)).map (aeval (R := K) x) : Submonoid B) := by
    intro H
    obtain ⟨𝔭, h𝔭, hle, hd⟩ := J.exists_le_prime_disjoint _ H
    have : Algebra.EssFiniteType K 𝔭.ResidueField := .comp K B _
    have hy : Function.Injective (aeval (R := K) fun j => algebraMap B 𝔭.ResidueField (x j)) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      by_contra h0
      replace hh := Ideal.algebraMap_residueField_eq_zero.mp ((aeval_algebraMap_apply 𝔭.ResidueField x h).symm.trans hh)
      exact Set.disjoint_left.mp hd hh ⟨h, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩
    choose l hl using exists_dual_of_injective _ hy
    choose s hs l' hl' using fun i => exists_lift_residueField 𝔭
      ((l i).restrictScalars B ∘ₗ KaehlerDifferential.map K K B 𝔭.ResidueField)
    let A : Matrix σ σ B := Matrix.of fun i j => l' i (D K B (x j))
    have hA : A.map (algebraMap B 𝔭.ResidueField) = Matrix.diagonal fun i => algebraMap B 𝔭.ResidueField (s i) := by
      ext i j
      refine (hl' i _).trans ?_
      rw [LinearMap.comp_apply, map_D, LinearMap.restrictScalars_apply, hl,
        Matrix.diagonal_apply]
      split_ifs <;> simp
    have hdet : A.det ∉ 𝔭 := by
      rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det, RingHom.mapMatrix_apply, hA, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ h => hs i (Ideal.algebraMap_residueField_eq_zero.mp h)
    refine hdet (hle fun i => ⟨(∑ k, A.adjugate i k • l' k).compDer (D K B), fun j => ?_⟩)
    have := congrFun (congrFun (Matrix.adjugate_mul A) i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [← this]
    change (∑ k, A.adjugate i k • l' k) (D K B (x j)) = _
    rw [LinearMap.sum_apply]
    rfl
  obtain ⟨_, hs, h, hh, rfl⟩ := Set.not_disjoint_iff.mp hJ
  refine ⟨h, nonZeroDivisors.ne_zero hh, fun χ hχ w => ?_⟩
  choose d hd using hs
  have hc : χ (aeval x h) = eval (χ ∘ x) h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  refine ⟨∑ i, (w i / eval (χ ∘ x) h) • (χ.toLinearMap ∘ₗ (d i).toLinearMap), fun a b => ?_, funext fun j => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz,
      AlgHom.toLinearMap_apply, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      AlgHom.toLinearMap_apply, smul_eq_mul, hd]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [ite_eq_right hi, map_zero, mul_zero]) (by simp), ite_eq_left rfl, hc,
      div_mul_cancel₀ _ hχ]

end AbelianMotives.ClassicalResults₂.Cv
