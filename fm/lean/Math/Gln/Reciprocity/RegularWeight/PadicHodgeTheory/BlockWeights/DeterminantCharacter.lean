import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.RankTwoIdentities
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.TowerAscent
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace DeterminantCharacterProperties

def determinantCharacter₂ {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) : G → (Ol p)ˣ := fun g => Matrix.GeneralLinearGroup.det (r g)

def DetDeRhamPolarized : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
  (π : Cusp K (Fin 2)), Fd K → Aut K ι 1 μ r π → Irr (Gal K) (gen r) → IsSymmetricallyPolarised K 1 r →
    ∃ a : (Qb →+* Ql p) → ℤ, IsRep (Gal K) (c1 (determinantCharacter₂ r)) ∧ AutomorphyLifting.UnrAe K (c1 (determinantCharacter₂ r)) ∧
      IsPotCrystallineWithWeights K (fun j => {a j}) (c1 (determinantCharacter₂ r)) ∧ IsPolarisedOnTraces K 2 (c1 (determinantCharacter₂ r))

def Tow : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) (θ : G → (Ol p)ˣ) (e : ℤ) (P : Ideal Zb),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P → IsRep (Gal K) (c1 θ) → ChW ι K P θ e →
    EvF K P fun N φ => ‖ι ((θ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ^ (-(e : ℝ) / 2)

def DetPotCrystalline : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
  (π : Cusp K (Fin 2)), Fd K → Aut K ι 1 μ r π → Irr (Gal K) (gen r) → IsSymmetricallyPolarised K 1 r →
    ∃ a : (Qb →+* Ql p) → ℤ, IsPotCrystallineWithWeights K (fun j => {a j}) (c1 (determinantCharacter₂ r))

def DetPolarizationIdentity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (r : Rep 2 (Ol p)), Fd K → IsRep (Gal K) r → IsSymmetricallyPolarised K 1 r →
  IsPolarisedOnTraces K 2 (c1 (determinantCharacter₂ r))

def DetPotCrystallineSingleWeight : Prop := AlgebraicCharacterPurity.Hyp → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ν : HodgeTateWeightFamily p) (r : Rep 2 (Ol p)),
  IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → (∀ j, (ν j).card = 2) → IsPotCrystallineWithWeights K ν r →
    ∃ a : (Qb →+* Ql p) → ℤ, IsPotCrystallineWithWeights K (fun j => {a j}) (c1 (determinantCharacter₂ r))

def DetWeightAutomorphic : Prop := AlgebraicCharacterPurity.Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (r : Rep 2 (Ol p)) (π : Cusp K (Fin 2)) (P : Ideal Zb) (ν : HodgeTateWeightFamily p), RankTwoPurityPremises ι K μ r π P → (∀ j, (ν j).card = 2) →
    IsPotCrystallineWithWeights K ν r → EvF K P fun N φ => ‖ι (gen r φ).val.det‖ = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹

theorem detCharacter_coe {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) (g : G) :
    (((determinantCharacter₂ r g : Ol p)) : Ql p) = (gen r g).val.det := by
  simp only [determinantCharacter₂, gen, Matrix.GeneralLinearGroup.map]
  exact RingHom.map_det (algebraMap (Ol p) (Ql p)) (r g).val

end DeterminantCharacterProperties
open DeterminantCharacterProperties AlgebraicCharacterPurity in
theorem detW_of (hH : AlgebraicCharacterPurity.Hyp) (hP : AlgebraicCharacterPurity.CharacterPurityAwayFromP) (hD : DetDeRhamPolarized) (hT : Tow) : DeterminantPureWeightTwo := by
  intro p _ ι K _ μ r π P hPr
  obtain ⟨hK, hA, hI, hS, hPm, hpP⟩ := hPr
  obtain ⟨a, hR, hU, hC, hT2⟩ := hD p ι K μ r π hK hA hI hS
  obtain ⟨χ, hχ⟩ := AlgebraicCharacterPurity.deRhamCharacterAutomorphic_holds hH p ι K 2 a (determinantCharacter₂ r) hK hR hU hC hT2
  have hW := hP hH p ι K 2 a (determinantCharacter₂ r) hK χ hχ P hPm hpP
  obtain ⟨N, hKN, hN, hE⟩ := hT p ι K (determinantCharacter₂ r) 2 P inferInstance hPm hpP hR hW
  refine ⟨N, hKN, hN, fun N' h1 h2 φ hφ => ?_⟩
  have := hE N' h1 h2 φ hφ
  beta_reduce at this ⊢
  rw [detCharacter_coe] at this
  rw [this]
  norm_num [Real.rpow_neg_one]
end DeRhamReciprocity.F.DeterminantWeightTameSpherical
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace RankOneDiagonalPowers
open WeilDeligneTheory WeilDeligneTheory.T

theorem weil_deg_one₂ (x : Pt) : deg x.k x.P 1 = 0 :=
  (WeilDeligneTheory.weil.ker x 1 (one_mem _)).1.2 (one_mem _)

theorem weil_deg_pow (x : Pt) {a : G} (ha : a ∈ x.W) : ∀ n : ℕ, deg x.k x.P (a ^ n) = n * deg x.k x.P a
  | 0 => by simp [weil_deg_one₂]
  | n + 1 => by
    rw [pow_succ, WeilDeligneTheory.weil.mul x _ (pow_mem ha n) _ ha, weil_deg_pow x ha n]
    push_cast; ring

theorem c1_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {θ : G → (Ol p)ˣ} (h : IsHom H (c1 θ)) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : θ (a * b) = θ a * θ b := by
  have := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (h a ha b hb)
  simp [c1, TensorProductLifting.dg, Matrix.mul_apply] at this
  exact Units.ext (by simpa using this)

theorem c1_one {p : ℕ} [Fact p.Prime] {θ : G → (Ol p)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) h
  simp [c1, TensorProductLifting.dg] at this
  exact Units.ext (by simpa using this)

theorem c1_pow {p : ℕ} [Fact p.Prime] {H : Subgroup G} {θ : G → (Ol p)ˣ} (h : IsHom H (c1 θ)) {a : G}
    (ha : a ∈ H) : ∀ n : ℕ, θ (a ^ n) = θ a ^ n
  | 0 => by
    have e := c1_mul h (one_mem H) (one_mem H)
    simp only [mul_one] at e
    simpa using (mul_eq_left.1 e.symm)
  | n + 1 => by rw [pow_succ, c1_mul h (pow_mem ha n) ha, c1_pow h ha n, pow_succ]

theorem gal_le {K N : Fld} (h : K ≤ N) : Gal N ≤ Gal K := fun _ hg =>
  (mem_fixingSubgroup_iff G).2 fun z hz => (mem_fixingSubgroup_iff G).1 hg z (h hz)

end RankOneDiagonalPowers
open RankOneDiagonalPowers WeilDeligneTheory WeilDeligneTheory.T in
theorem tow_holds : Tow := by
  intro p _ ι K θ e P hK hPm hpP hR hW
  obtain ⟨N, hKN, hN, hU, hE⟩ := hW
  refine ⟨N, hKN, hN, fun N' h1 h2 φ hφ => ?_⟩
  let x := ptP N hN P hPm
  let y := ptP N' h2 P hPm
  obtain ⟨hyW, f, -, hq, hdeg, -⟩ := WeilDeligneTheory.weil.sub x y ⟨h1, rfl⟩
  have hφy : φ ∈ y.W := (WeilDeligneTheory.weil.mem y φ).2 ⟨1, hφ.1, 1, 0, by norm_num, fun z => by simp only [pow_zero, pow_one]; exact hφ.2 z⟩
  have d1 : deg y.k y.P φ = 1 := ((WeilDeligneTheory.weil.ker y φ hφy).2).2 hφ
  have hφx : φ ∈ x.W := (hyW ▸ hφy).1
  have dx : deg x.k x.P φ = f := by rw [hdeg φ hφy, d1]; ring
  obtain ⟨hPhi, dPhi, -, -⟩ := WeilDeligneTheory.weil.phi x
  have h0 : (Phi x.k x.P)⁻¹ ∈ x.W := inv_mem hPhi
  have d0 : deg x.k x.P (Phi x.k x.P)⁻¹ = 1 := by
    have := WeilDeligneTheory.weil.mul x _ hPhi _ h0
    rw [mul_inv_cancel, weil_deg_one₂, dPhi] at this; linarith
  have F0 : IsFrob N P (Phi x.k x.P)⁻¹ := ((WeilDeligneTheory.weil.ker x _ h0).2).1 d0
  have hi : ((Phi x.k x.P)⁻¹ ^ f)⁻¹ * φ ∈ x.W := mul_mem (inv_mem (pow_mem h0 f)) hφx
  have di : deg x.k x.P (((Phi x.k x.P)⁻¹ ^ f)⁻¹ * φ) = 0 := by
    have := WeilDeligneTheory.weil.mul x _ (pow_mem h0 f) _ hi
    rw [mul_inv_cancel_left, dx, weil_deg_pow x h0, d0] at this; linarith
  have hiI := ((WeilDeligneTheory.weil.ker x _ hi).1).1 di
  have ti := c1_one (hU _ hiI)
  have g0 : (Phi x.k x.P)⁻¹ ∈ Gal K := gal_le hKN F0.1
  have gi : ((Phi x.k x.P)⁻¹ ^ f)⁻¹ * φ ∈ Gal K := gal_le hKN hiI.2
  have tφ : θ φ = θ (Phi x.k x.P)⁻¹ ^ f := by
    have e1 : φ = (Phi x.k x.P)⁻¹ ^ f * (((Phi x.k x.P)⁻¹ ^ f)⁻¹ * φ) := (mul_inv_cancel_left _ _).symm
    rw [e1, c1_mul hR.1 (pow_mem g0 f) gi, ti, mul_one, c1_pow hR.1 g0]
  have n0 := hE _ F0
  have hq' : GaloisComparison.qq N' P = GaloisComparison.qq N P ^ f := hq
  beta_reduce
  rw [tφ, hq', Units.val_pow_eq_pow_val]
  have c : (((θ (Phi x.k x.P)⁻¹ : Ol p) ^ f : Ol p) : Ql p) = ((θ (Phi x.k x.P)⁻¹ : Ol p) : Ql p) ^ f := by simp
  rw [c, map_pow, norm_pow, n0]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ f, ← Real.rpow_mul (by positivity),
    mul_comm]
end DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace DeterminantCharacterBasic

theorem detCharacter_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : determinantCharacter₂ r (a * b) = determinantCharacter₂ r a * determinantCharacter₂ r b := by
  simp [determinantCharacter₂, h a ha b hb, map_mul]

theorem isRep_detCharacter {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsRep H r) : IsRep H (c1 (determinantCharacter₂ r)) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [c1, TensorProductLifting.dg, detCharacter_mul h.1 ha hb]
  · have hd : ContinuousOn (fun g => (gen r g).val.det) H := (continuous_id.matrix_det).comp_continuousOn h.2
    have hD : Continuous fun x : Ql p => Matrix.diagonal fun _ : Fin 1 => x :=
      Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)
    have e : (fun g => ((gen (c1 (determinantCharacter₂ r)) g).val : Matrix (Fin 1) (Fin 1) (Ql p))) =
        fun g => Matrix.diagonal fun _ : Fin 1 => (gen r g).val.det := by
      funext g
      ext i j
      fin_cases i; fin_cases j
      simp only [gen, c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map]
      simpa [Matrix.GeneralLinearGroup.map, gen] using detCharacter_coe r g
    rw [e]
    exact hD.comp_continuousOn hd

theorem unramified_detCharacter {p : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb} {r : Rep 2 (Ol p)} (h : Unram K P r) :
    Unram K P (c1 (determinantCharacter₂ r)) := fun g hg => by
  ext i j
  fin_cases i; fin_cases j
  simp [c1, TensorProductLifting.dg, determinantCharacter₂, h g hg]

end DeterminantCharacterBasic
open DeterminantCharacterBasic in
theorem detDeRhamPolarized_of (h1 : DetPotCrystalline) (h2 : DetPolarizationIdentity) : DetDeRhamPolarized := by
  intro p _ ι K _ μ r π hK hA hI hS
  obtain ⟨a, ha⟩ := h1 p ι K μ r π hK hA hI hS
  obtain ⟨B, hB⟩ := hA.att.2
  exact ⟨a, isRep_detCharacter hA.att.1, ⟨B, fun P hP hO => unramified_detCharacter (hB P hP hO).2.1⟩, ha, h2 p K r hK hA.att.1 hS⟩
end DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace DeterminantCharacterConjugation

theorem cyclotomicChar_mul₂ {p : ℕ} [Fact p.Prime] (a b : G) : eps p (a * b) = eps p a * eps p b := by
  have : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  simp [eps, this]

theorem cyclotomicChar_one {p : ℕ} [Fact p.Prime] : eps p 1 = 1 := by
  have : (1 : G).toRingEquiv = 1 := rfl
  simp [eps, this]

theorem cyclotomicChar_conj₂ {p : ℕ} [Fact p.Prime] (h g : G) : eps p (h * g * h⁻¹) = eps p g := by
  rw [cyclotomicChar_mul₂, cyclotomicChar_mul₂, mul_comm (eps p h) (eps p g), mul_assoc, ← cyclotomicChar_mul₂, mul_inv_cancel, cyclotomicChar_one, mul_one]

theorem det_generic_ne_zero {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) (x : G) : (gen r x).val.det ≠ 0 := by
  rw [← detCharacter_coe]
  intro h0
  exact (determinantCharacter₂ r x).ne_zero (by exact_mod_cast h0)

theorem det_generic_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : (gen r (a * b)).val.det = (gen r a).val.det * (gen r b).val.det := by
  rw [← detCharacter_coe, ← detCharacter_coe, ← detCharacter_coe, DeterminantCharacterBasic.detCharacter_mul h ha hb]
  simp

theorem det_generic_one {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) :
    (gen r 1).val.det = 1 := by
  have e := det_generic_mul h (one_mem H) (one_mem H)
  rw [mul_one] at e
  exact mul_left_cancel₀ (det_generic_ne_zero r 1) (e.symm.trans (mul_one _).symm)

theorem det_generic_inv {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) {a : G} (ha : a ∈ H) :
    (gen r a⁻¹).val.det = ((gen r a).val.det)⁻¹ := by
  have e := det_generic_mul h ha (inv_mem ha)
  rw [mul_inv_cancel, det_generic_one h] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem tr1 {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) (x : G) :
    (gen (c1 (determinantCharacter₂ r)) x).val.trace = (gen r x).val.det := by
  rw [← detCharacter_coe]
  simp [Matrix.trace, gen, c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map]

theorem exists_complex_conjugation (j : Qb →+* ℂ) : ∃ c : G, ∀ z, j (c z) = (starRingEnd ℂ) (j z) := by
  let _ := j.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨c.restrictNormal Qb, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩

end DeterminantCharacterConjugation
open DeterminantCharacterConjugation in
theorem detPolarizationIdentity_holds : DetPolarizationIdentity := by
  intro p _ K r hK hR hS s hs hs' g hg
  let j : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_complex_conjugation j
  have hcc : c * c = 1 := AlgEquiv.ext fun z => j.injective (by simp [AlgEquiv.mul_apply, hc])
  have hcK : c ∉ Gal K := hK.1.cx c ⟨j, hc⟩
  have hcF : c ∈ Gal (kp K) := by
    refine (mem_fixingSubgroup_iff G).2 fun z hz => ?_
    have hz' : z ∈ kp K := hz
    rw [kp] at hz'
    have h3 : z ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := (IntermediateField.mem_inf.1 hz').2
    exact (IntermediateField.mem_fixedField_iff _ z).1 h3 c (Subgroup.subset_closure (show GreenbergWilesCohomology.Conj c from ⟨j, hc⟩))
  have hh : c * s ∈ Gal K := hK.1.two c hcF s hs hcK hs'
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have esi : s * g * s⁻¹ = c * ((c * s) * g * (c * s)⁻¹) * c := by
    rw [mul_inv_rev, hci]
    have e0 : c * (c * s * g * (s⁻¹ * c)) * c = (c * c) * s * g * s⁻¹ * (c * c) := by group
    rw [e0, hcc, one_mul, mul_one]
  have hg' : (c * s) * g * (c * s)⁻¹ ∈ Gal K := mul_mem (mul_mem hh hg) (inv_mem hh)
  obtain ⟨J, -, hJ, hrel⟩ := hS c ⟨j, hc⟩
  have e1 := congrArg Matrix.det (hrel _ hg')
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e1
  have Dg' : (gen r ((c * s) * g * (c * s)⁻¹)).val.det = (gen r g).val.det := by
    rw [det_generic_mul hR.1 (mul_mem hh hg) (inv_mem hh), det_generic_mul hR.1 hh hg, det_generic_inv hR.1 hh]
    field_simp [det_generic_ne_zero r (c * s)]
  rw [Dg', cyclotomicChar_conj₂] at e1
  norm_num at e1
  rw [tr1, tr1, esi, det_generic_inv hR.1 hg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  apply mul_left_cancel₀ (det_generic_ne_zero r g)
  rw [mul_inv_cancel₀ (det_generic_ne_zero r g)]
  apply mul_right_cancel₀ hJ
  rw [mul_inv_rev]
  linear_combination e1
end DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
end
end
section

open scoped Matrix
noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
namespace SymmetricSquareKronecker
variable {F : Type} [Field F]

def sym2 (A : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 3) (Fin 3) F :=
  !![A 0 0 ^ 2, A 0 0 * A 0 1, A 0 1 ^ 2;
    2 * A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, 2 * A 0 1 * A 1 1;
    A 1 0 ^ 2, A 1 0 * A 1 1, A 1 1 ^ 2]

def kr (A : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) F :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A A)

def fS (v : Fin (2 * 2) → F) : Fin 3 → F := ![v 0, v 1 + v 2, v 3]
def fD (v : Fin (2 * 2) → F) : Fin 1 → F := ![v 1 - v 2]

theorem det_sym2 (A : Matrix (Fin 2) (Fin 2) F) : (sym2 A).det = A.det ^ 3 := by
  simp [sym2, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

theorem kronecker_self_apply (A : Matrix (Fin 2) (Fin 2) F) (v : Fin (2 * 2) → F) :
    kr A *ᵥ v = ![A 0 0 * A 0 0 * v 0 + A 0 0 * A 0 1 * v 1 + A 0 1 * A 0 0 * v 2 + A 0 1 * A 0 1 * v 3,
      A 0 0 * A 1 0 * v 0 + A 0 0 * A 1 1 * v 1 + A 0 1 * A 1 0 * v 2 + A 0 1 * A 1 1 * v 3,
      A 1 0 * A 0 0 * v 0 + A 1 0 * A 0 1 * v 1 + A 1 1 * A 0 0 * v 2 + A 1 1 * A 0 1 * v 3,
      A 1 0 * A 1 0 * v 0 + A 1 0 * A 1 1 * v 1 + A 1 1 * A 1 0 * v 2 + A 1 1 * A 1 1 * v 3] := by
  ext i
  fin_cases i <;>
  simp [kr, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> rfl

theorem eqS (A : Matrix (Fin 2) (Fin 2) F) (v : Fin (2 * 2) → F) : fS (kr A *ᵥ v) = sym2 A *ᵥ fS v := by
  rw [kronecker_self_apply]
  ext i
  fin_cases i <;> simp [fS, sym2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem eqD (A : Matrix (Fin 2) (Fin 2) F) (v : Fin (2 * 2) → F) :
    fD (kr A *ᵥ v) = Matrix.diagonal (fun _ => A.det) *ᵥ fD v := by
  rw [kronecker_self_apply]
  ext i
  fin_cases i
  simp [fD, Matrix.det_fin_two, Matrix.mulVec, dotProduct]
  ring

theorem f30 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
theorem f31 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
theorem f32 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
theorem f10 (h : 0 < 1) : (⟨0, h⟩ : Fin 1) = 0 := rfl

def dd : Fin 2 → ℕ := ![3, 1]

def gS (w : (i : Fin 2) → Fin (dd i) → F) : Fin (2 * 2) → F :=
  let a : Fin 3 → F := w 0
  let b : Fin 1 → F := w 1
  ![a 0, (a 1 + b 0) / 2, (a 1 - b 0) / 2, a 2]

def fE (v : Fin (2 * 2) → F) : (i : Fin 2) → Fin (dd i) → F := fun i =>
  match i with
  | 0 => fS v
  | 1 => fD v

theorem auxFamily_zero (v : Fin (2 * 2) → F) (k : Fin 3) : fE v 0 k = fS v k := rfl
theorem auxFamily_one (v : Fin (2 * 2) → F) (k : Fin 1) : fE v 1 k = fD v k := rfl

variable [CharZero F] in
def ee : (Fin (2 * 2) → F) ≃ₗ[F] (i : Fin 2) → Fin (dd i) → F where
  toFun := fE
  invFun := gS
  map_add' v w := by
    funext i
    fin_cases i
    · show fS (v + w) = fS v + fS w
      ext k; fin_cases k <;> simp [fS] <;> ring
    · show fD (v + w) = fD v + fD w
      ext k; fin_cases k; simp [fD]; ring
  map_smul' c v := by
    funext i
    fin_cases i
    · show fS (c • v) = c • fS v
      ext k; fin_cases k <;> simp [fS] <;> ring
    · show fD (c • v) = c • fD v
      ext k; fin_cases k; simp [fD]; ring
  left_inv v := by
    funext k
    fin_cases k <;> simp [gS, fE, fS, fD] <;> ring
  right_inv w := by
    funext i
    fin_cases i
    · show fS (gS w) = (w 0 : Fin 3 → F)
      ext k; fin_cases k <;> simp [fS, gS] <;> ring
    · show fD (gS w) = (w 1 : Fin 1 → F)
      ext k; fin_cases k; simp [fD, gS]; ring

end SymmetricSquareKronecker
end DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace TensorSquareDecomposition
open SymmetricSquareKronecker

def sR {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) : Rep 3 (Ql p) := fun g =>
  Matrix.GeneralLinearGroup.mkOfDetNeZero (sym2 (gen r g).val)
    (by rw [det_sym2]; exact pow_ne_zero _ (DeterminantCharacterConjugation.det_generic_ne_zero r g))

def sg {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) : (i : Fin 2) → Rep (dd i) (Ql p) := fun i =>
  match i with
  | 0 => sR r
  | 1 => gen (c1 (determinantCharacter₂ r))

theorem c1_gen {p : ℕ} [Fact p.Prime] (r : Rep 2 (Ol p)) (g : G) :
    ((gen (c1 (determinantCharacter₂ r)) g).val : Matrix (Fin 1) (Fin 1) (Ql p)) = Matrix.diagonal fun _ => (gen r g).val.det := by
  ext i j
  fin_cases i; fin_cases j
  simp only [gen, c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map]
  simpa [Matrix.GeneralLinearGroup.map, gen] using detCharacter_coe r g

theorem isSum {p : ℕ} [Fact p.Prime] {K : Fld} {r : Rep 2 (Ol p)}
    (hT : RegularReciprocity.IsTens (Gal K) (gen r) (gen r) (gen (tn r r))) : RegularReciprocity.IsSum (Gal K) (gen (tn r r)) (sg r) := by
  refine ⟨ee, fun g hg v i => ?_⟩
  have e1 : ((gen (tn r r) g).val : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Ql p)) = kr (gen r g).val := hT g hg
  fin_cases i
  · show fS ((gen (tn r r) g).val *ᵥ v) = (sR r g).val *ᵥ fS v
    rw [e1, eqS]
    rfl
  · show fD ((gen (tn r r) g).val *ᵥ v) = (gen (c1 (determinantCharacter₂ r)) g).val *ᵥ fD v
    rw [e1, eqD, c1_gen]

end TensorSquareDecomposition
open TensorSquareDecomposition in
theorem detPotCrystallineSingleWeight_holds : DetPotCrystallineSingleWeight := by
  intro hH p _ K _ ν r hR hU hc hP
  obtain ⟨hW, hB, -⟩ := hH
  have fK : FiniteDimensional ℚ K := inferInstance
  have B2 := (hB p 2 K fK).1 r
  have gr : RegularReciprocity.Geo .pcr K ν (gen r) := (B2.2.2.2.2.2.2.2.2.1 ν).1 ⟨hR, hU, hP, hc⟩
  have hT := B2.2.2.2.2.2.2.2.2.2 2 r
  have gt := hW.hodge.tens p 2 2 .pcr K ν ν (gen r) (gen r) (gen (tn r r)) fK hT gr gr
  have gd := (hW.hodge.kind p (2 * 2) .pcr K _ (gen (tn r r)) fK).2 gt
  obtain ⟨ν', hν'⟩ := hW.hodge.subD p (2 * 2) K (Fin 2) SymmetricSquareKronecker.dd _ (gen (tn r r)) (sg r) fK (isSum hT) gd
  have g1 : RegularReciprocity.Geo .dR K (ν' 1) (gen (c1 (determinantCharacter₂ r))) := hν' 1
  have gp := hW.hodge.char p K (ν' 1) (gen (c1 (determinantCharacter₂ r))) fK g1
  obtain ⟨-, -, hq, hcd⟩ := (((hB p 1 K fK).1 (c1 (determinantCharacter₂ r))).2.2.2.2.2.2.2.2.1 (ν' 1)).2 gp
  have ex : ∀ j, ∃ a, ν' 1 j = {a} := fun j => Multiset.card_eq_one.1 (hcd j)
  choose a ha using ex
  refine ⟨a, ?_⟩
  have : ν' 1 = fun j => {a j} := funext ha
  rw [← this]
  exact hq
end DeRhamReciprocity.F.DeterminantWeightTameSpherical.DeterminantCharacterProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace DeterminantCharacterProperties

open DeterminantCharacterBasic in
theorem detWeightAutomorphic_of (hPur : AlgebraicCharacterPurity.CharacterPurityAwayFromP) : DetWeightAutomorphic := by
  intro hH p _ ι K _ μ r π P ν hPr hc hPc
  obtain ⟨hK, hA, -, hS, hPm, hpP⟩ := hPr
  obtain ⟨B, hB⟩ := hA.att.2
  have hU : AutomorphyLifting.UnrAe K r := ⟨B, fun P hP hO => (hB P hP hO).2.1⟩
  obtain ⟨a, ha⟩ := detPotCrystallineSingleWeight_holds hH p K ν r hA.att.1 hU hc hPc
  have hR := isRep_detCharacter hA.att.1
  have hU' : AutomorphyLifting.UnrAe K (c1 (determinantCharacter₂ r)) := ⟨B, fun P hP hO => unramified_detCharacter (hB P hP hO).2.1⟩
  obtain ⟨χ, hχ⟩ := AlgebraicCharacterPurity.deRhamCharacterAutomorphic_holds hH p ι K 2 a (determinantCharacter₂ r) hK hR hU' ha (detPolarizationIdentity_holds p K r hK hA.att.1 hS)
  have hW := hPur hH p ι K 2 a (determinantCharacter₂ r) hK χ hχ P hPm hpP
  obtain ⟨N, hKN, hN, hE⟩ := tow_holds p ι K (determinantCharacter₂ r) 2 P inferInstance hPm hpP hR hW
  refine ⟨N, hKN, hN, fun N' h1 h2 φ hφ => ?_⟩
  have := hE N' h1 h2 φ hφ
  beta_reduce at this ⊢
  rw [detCharacter_coe] at this
  rw [this]
  norm_num [Real.rpow_neg_one]

end DeterminantCharacterProperties

theorem detW_of' (hH : AlgebraicCharacterPurity.Hyp) (hPur : AlgebraicCharacterPurity.CharacterPurityAwayFromP) (hD : DeterminantCharacterProperties.DetPotCrystalline) : DeterminantPureWeightTwo :=
  detW_of hH hPur (DeterminantCharacterProperties.detDeRhamPolarized_of hD DeterminantCharacterProperties.detPolarizationIdentity_holds) DeterminantCharacterProperties.tow_holds
end DeRhamReciprocity.F.DeterminantWeightTameSpherical

end
end
