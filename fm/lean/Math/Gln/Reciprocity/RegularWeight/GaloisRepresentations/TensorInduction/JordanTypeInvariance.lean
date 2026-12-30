import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.WeightMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.AgreementOnSubgroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.GenericityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TypesByRanks
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace JordanTypeConjugationDual
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_isOpen_le_of_jordanType {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : TyL J H ρ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H := by
  obtain ⟨r, -, U, W, hU, hle, -⟩ := h
  exact ⟨U, hU, hle⟩

theorem rank_conj {F : Type} [Field F] (Y : GL (Fin n) F) {N N' : Matrix (Fin n) (Fin n) F}
    (h : N' * Y.val = Y.val * N) (d : ℕ) : (N ^ d).rank = (N' ^ d).rank := by
  have s : SemiconjBy Y.val N N' := h.symm
  have s2 := s.pow_right d
  have hu : IsUnit Y.val.det := Matrix.isUnits_det_units Y
  calc (N ^ d).rank = (Y.val * N ^ d).rank := (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu).symm
    _ = (N' ^ d * Y.val).rank := by rw [s2.eq]
    _ = (N' ^ d).rank := Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu

theorem rk_eq (hW : T.WeilDeligneLaws p) {J J' : Matrix (Fin n) (Fin n) ℤ} {U : Subgroup (Γ p)} {ρ : LRep p n}
    (h : TyL J U ρ) (h' : TyL J' U ρ) (d : ℕ) : rkJ J d = rkJ J' d := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  obtain ⟨Y, hY, -⟩ := hW.uq n U ρ r _ r' _ hr hr'
  have n1 := (hW.str n U ρ r _ hr).1
  rw [← ((hW.jordanForm (Qp p) n _ 0 n1).2.2 J).2 d, ← ((hW.jordanForm (Qp p) n _ 0 n1).2.2 J').2 d]
  exact rank_conj Y hY d

theorem rank_pow_eq_of_jordanType_conj (hW : T.WeilDeligneLaws p) (hP : T.PurityLaws p) (ι : Qp p ≃+* ℂ) {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n}
    {J J' : Matrix (Fin n) (Fin n) ℤ} (s : Γ p) (Y : GL (Fin n) (Qp p))
    (e : ∀ g ∈ H', ρ' g = Y * ρ (s⁻¹ * g * s) * Y⁻¹) (h : TyL J H ρ) (h' : TyL J' H' ρ') (d : ℕ) :
    rkJ J d = rkJ J' d := by
  obtain ⟨U₀, o₀, l₀⟩ := exists_isOpen_le_of_jordanType h
  obtain ⟨U₁, o₁, l₁⟩ := exists_isOpen_le_of_jordanType h'
  let U : Subgroup (Γ p) := U₁ ⊓ U₀.comap (MulAut.conj s⁻¹).toMonoidHom
  have hc : Continuous fun g : Γ p => s⁻¹ * g * s⁻¹⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hU : IsOpen (U : Set (Γ p)) := o₁.inter (o₀.preimage hc)
  have mU : ∀ g ∈ U, s⁻¹ * g * s ∈ U₀ := fun g hg => by simpa using hg.2
  have a := (hP.res ι 0 n H U ρ ρ' Y s hU (fun g hg => l₀ (mU g hg)) (fun g hg => e g (l₁ hg.1))).2.2 J h
  have b := (hP.res ι 0 n H' U ρ' ρ' 1 1 hU (fun g hg => by simpa using l₁ hg.1) (fun g _ => by simp)).2.2 J' h'
  exact rk_eq hW a b d

theorem twistedDual_val (e : ℤ) (ρ : LRep p n) (g : Γ p) :
    (duL e ρ g).val = ((epsL g ^ (-e) : (Qp p)ˣ) : Qp p) • (ρ g)⁻¹.valᵀ := by
  rw [duL, Units.val_mul, Matrix.smul_eq_diagonal_mul]
  rfl

theorem jordanType_du (hW : T.WeilDeligneLaws p) (hP : T.PurityLaws p) (ι : Qp p ≃+* ℂ) {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n}
    {J J' : Matrix (Fin n) (Fin n) ℤ} (e₀ : ℤ) (s : Γ p) (Y : GL (Fin n) (Qp p))
    (e : ∀ g ∈ H', ρ' g = Y * duL e₀ ρ (s⁻¹ * g * s) * Y⁻¹) (h : TyL J H ρ) (h' : TyL J' H' ρ') (d : ℕ) :
    rkJ J d = rkJ J' d :=
  rank_pow_eq_of_jordanType_conj hW hP ι s Y e ((hP.dual ι 0 n H ρ (duL e₀ ρ) e₀ fun g _ => twistedDual_val e₀ ρ g).2.2 J h) h' d

end JordanTypeConjugationDual
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace SymmetricMonodromyType
variable {p n : ℕ} [Fact p.Prime]

theorem geo {K : Fld} {P P' : Ideal Zb} {j j' : Qb →+* Qp p} (hP : P.IsMaximal) (hS : Same (PolarisedDeformation.kp K) P P')
    (hj : Ind j P) (hj' : Ind j' P') :
    ∃ (g : G) (γ : Γ p), g ∈ Gal (PolarisedDeformation.kp K) ∧ ∀ δ, res j' δ = g * res j (γ⁻¹ * δ * γ) * g⁻¹ := by
  obtain ⟨g, hg, rfl⟩ := hS
  obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal hP hj (Ind.smul hj')
  refine ⟨g, γ, hg, fun δ => ?_⟩
  rw [← LarsenPink.res_conj hγ δ, res_comp]
  group

theorem mem_in {K : Fld} (hK : PolarisedDeformation.Fd K) {P' : Ideal Zb} {j j' : Qb →+* Qp p} {g : G} {γ : Γ p}
    (hg : g ∈ Gal (PolarisedDeformation.kp K)) (e : ∀ δ, res j' δ = g * res j (γ⁻¹ * δ * γ) * g⁻¹) (hj' : Ind j' P') {δ : Γ p}
    (hδ : δ ∈ localGaloisComap j' K P') : res j (γ⁻¹ * δ * γ) ∈ Gal K := by
  have := PolarisedDeformation.mh1.conj_mem_gal_of_cm_kp hK.1 (inv_mem hg) ((LarsenPink.mem_localGaloisSubgroup_iff hj').1 hδ)
  rw [e δ] at this
  simpa [mul_assoc] using this

theorem gen_mul {H : Subgroup G} {R : Rep n (Ol p)} (h : IsHom H R) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen R (a * b) = gen R a * gen R b := by
  simp only [gen]
  rw [h a ha b hb, map_mul]

theorem gen_conj {H : Subgroup G} {R : Rep n (Ol p)} (h : IsHom H R) {a x : G} (ha : a ∈ H) (hx : x ∈ H) :
    gen R (a * x * a⁻¹) = gen R a * gen R x * (gen R a)⁻¹ := by
  have h1 : gen R 1 = 1 := by
    have e := gen_mul h (one_mem H) (one_mem H)
    rw [one_mul] at e
    exact (mul_eq_left.1 e.symm)
  have hi : gen R a⁻¹ = (gen R a)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← gen_mul h ha (inv_mem ha), mul_inv_cancel, h1])
  rw [gen_mul h (mul_mem ha hx) (inv_mem ha), gen_mul h ha hx, hi]

theorem isJordanTypeUniform_of (hW : T.WeilDeligneLaws p) (hP : T.PurityLaws p) {K : Fld} {r : Rep n (Ol p)} (hK : PolarisedDeformation.Fd K)
    (hr : IsRep (Gal K) r)
    (out : ∀ g ∈ Gal (PolarisedDeformation.kp K), g ∉ Gal K → ∀ (P : Ideal Zb) (j : Qb →+* Qp p) (H : Subgroup (Γ p))
      (J : Matrix (Fin n) (Fin n) ℤ), Ind j P → H ≤ localGaloisComap j K P → TyL J H (localPullbackRep j r) →
      ∃ (Y : GL (Fin n) (Qp p)) (τ : LRep p n), TyL J H τ ∧
        ∀ z, res j z ∈ Gal K → gen r (g * res j z * g⁻¹) = Y * τ z * Y⁻¹) : IsJordanTypeUniform K r := by
  intro P P' j j' H H' J J' hPm _ _ hS hj hj' hH hH' hT hT' d
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  obtain ⟨g, γ, hg, e⟩ := geo hPm hS hj hj'
  by_cases hgK : g ∈ Gal K
  · refine JordanTypeConjugationDual.rank_pow_eq_of_jordanType_conj hW hP ι γ (gen r g) (fun δ hδ => ?_) hT hT' d
    show gen r (res j' δ) = _
    rw [e δ, gen_conj hr.1 hgK (mem_in hK hg e hj' (hH' hδ))]
    rfl
  · obtain ⟨Y, τ, hτ, hY⟩ := out g hg hgK P j H J hj hH hT
    refine JordanTypeConjugationDual.rank_pow_eq_of_jordanType_conj hW hP ι γ Y (fun δ hδ => ?_) hτ hT' d
    show gen r (res j' δ) = _
    rw [e δ, hY _ (mem_in hK hg e hj' (hH' hδ))]

end SymmetricMonodromyType
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge DeRhamReciprocity DeRhamReciprocity.F

noncomputable section
namespace SemistableCompatibility
namespace PolarisedOuterConjugate
variable {p n : ℕ} [Fact p.Prime]

theorem split {K : Fld} (hK : PolarisedDeformation.Fd K) {g : G} (hg : g ∈ Gal (PolarisedDeformation.kp K)) (hgK : g ∉ Gal K) :
    ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c ∧ c * g ∈ Gal K ∧ ∀ x : G, g * x * g⁻¹ = c * ((c * g) * x * (c * g)⁻¹) * c := by
  obtain ⟨c, hc⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have hh : c * g ∈ Gal K := hK.1.two c (DworkFamily.BrauerDescentCMFields.conj_mem hc) g hg (hK.1.cx c hc) hgK
  have cc : c * c = 1 := PolarisationIsoInvariance.complexConj_mul_self₄ (by obtain ⟨φ, e⟩ := hc; exact ⟨φ, e⟩)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  refine ⟨c, hc, hh, fun x => ?_⟩
  rw [show (c * g) * x * (c * g)⁻¹ = c * (g * x * g⁻¹) * c⁻¹ by group, ci]
  simp only [← mul_assoc, cc, one_mul]
  rw [mul_assoc _ c c, cc, mul_one]

theorem out_self {K : Fld} {r : Rep n (Ol p)} (hK : PolarisedDeformation.Fd K) (hr : IsRep (Gal K) r) (hs : SelfConjugateMonodromy.IsConjugateInvariantRep K r) :
    ∀ g ∈ Gal (PolarisedDeformation.kp K), g ∉ Gal K → ∀ (P : Ideal Zb) (j : Qb →+* Qp p) (H : Subgroup (Γ p))
      (J : Matrix (Fin n) (Fin n) ℤ), Ind j P → H ≤ localGaloisComap j K P → TyL J H (localPullbackRep j r) →
      ∃ (Y : GL (Fin n) (Qp p)) (τ : LRep p n), TyL J H τ ∧
        ∀ z, res j z ∈ Gal K → gen r (g * res j z * g⁻¹) = Y * τ z * Y⁻¹ := by
  intro g hg hgK P j H J _ _ hT
  obtain ⟨c, hc, hh, e⟩ := split hK hg hgK
  obtain ⟨X, hX⟩ := hs c hc
  refine ⟨X * gen r (c * g), localPullbackRep j r, hT, fun z hz => ?_⟩
  rw [e, hX _ (mul_mem (mul_mem hh hz) (inv_mem hh)), SymmetricMonodromyType.gen_conj hr.1 hh hz]
  show _ = _ * gen r (res j z) * _
  group

def transposeInverseHom : GL (Fin n) (Qp p) →* GL (Fin n) (Qp p) where
  toFun := W.inverseTransposeGL
  map_one' := Units.ext (by simp [W.inverseTransposeGL])
  map_mul' a b := Units.ext (by simp [W.inverseTransposeGL, Matrix.transpose_mul])

theorem transposeInverseHom_val (X : GL (Fin n) (Qp p)) : (transposeInverseHom X).val = (X⁻¹).valᵀ := rfl

theorem pol_solve {F : Type} [Field F] (B C : GL (Fin n) F) (Jm : Matrix (Fin n) (Fin n) F) (hJ : Jm.det ≠ 0)
    (t : F) (ht : t ≠ 0) (h : t • (B.valᵀ * Jm * C.val) = Jm) :
    C.val = t⁻¹ • (Jm⁻¹ * (B⁻¹).valᵀ * Jm) := by
  have hu : IsUnit Jm.det := isUnit_iff_ne_zero.2 hJ
  have h1 : B.valᵀ * Jm * C.val = t⁻¹ • Jm := by
    calc B.valᵀ * Jm * C.val = t⁻¹ • (t • (B.valᵀ * Jm * C.val)) := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • Jm := by rw [h]
  have h2 : (B⁻¹).valᵀ * B.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc C.val = Jm⁻¹ * ((B⁻¹).valᵀ * (B.valᵀ * Jm * C.val)) := by
        rw [← Matrix.mul_assoc (B⁻¹).valᵀ, ← Matrix.mul_assoc (B⁻¹).valᵀ, h2, Matrix.one_mul,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = t⁻¹ • (Jm⁻¹ * (B⁻¹).valᵀ * Jm) := by
        rw [h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]


theorem out_pol {K : Fld} {e : ℤ} {r : Rep n (Ol p)} (hK : PolarisedDeformation.Fd K) (hr : IsRep (Gal K) r) (polarization_condition : IsSymmetricallyPolarised K e r)
    (ι : Qp p ≃+* ℂ) (hP : T.PurityLaws p) :
    ∀ g ∈ Gal (PolarisedDeformation.kp K), g ∉ Gal K → ∀ (P : Ideal Zb) (j : Qb →+* Qp p) (H : Subgroup (Γ p))
      (J : Matrix (Fin n) (Fin n) ℤ), Ind j P → H ≤ localGaloisComap j K P → TyL J H (localPullbackRep j r) →
      ∃ (Y : GL (Fin n) (Qp p)) (τ : LRep p n), TyL J H τ ∧
        ∀ z, res j z ∈ Gal K → gen r (g * res j z * g⁻¹) = Y * τ z * Y⁻¹ := by
  intro g hg hgK P j H J _ _ hT
  obtain ⟨c, hc, hh, ec⟩ := split hK hg hgK
  obtain ⟨Jm, -, hJ, hpc⟩ := polarization_condition c (by obtain ⟨φ, h⟩ := hc; exact ⟨φ, h⟩)
  have hJu : IsUnit Jm := (Matrix.isUnit_iff_isUnit_det Jm).2 (isUnit_iff_ne_zero.2 hJ)
  refine ⟨hJu.unit⁻¹ * transposeInverseHom (gen r (c * g)), duL e (localPullbackRep j r),
    (hP.dual ι 0 n H _ _ e fun g _ => JordanTypeConjugationDual.twistedDual_val e _ g).2.2 J hT, fun z hz => ?_⟩
  have hy : (c * g) * res j z * (c * g)⁻¹ ∈ Gal K := mul_mem (mul_mem hh hz) (inv_mem hh)
  have hB := SymmetricMonodromyType.gen_conj hr.1 hh hz
  have he : eps p ((c * g) * res j z * (c * g)⁻¹) = eps p (res j z) := by
    have h1 := DworkFamily.PolarisedTypeConjugation.eps_mul'' (l := p) (c * g) (c * g)⁻¹
    rw [mul_inv_cancel, DworkFamily.PolarisedTypeConjugation.eps_one'] at h1
    rw [DworkFamily.PolarisedTypeConjugation.eps_mul'', DworkFamily.PolarisedTypeConjugation.eps_mul'', mul_right_comm, ← h1, one_mul]
  have hpy := hpc _ hy
  rw [show ((n : ℤ) - 1 - ((n : ℤ) - 1 - e)) = e by ring] at hpy
  have hC := pol_solve _ _ Jm hJ _ (zpow_ne_zero e (DworkFamily.PolarisedTypeConjugation.eps_ne' _)) hpy
  rw [ec]
  apply Units.ext
  rw [hC]
  have hBi : (gen r ((c * g) * res j z * (c * g)⁻¹))⁻¹ = gen r (c * g) * (gen r (res j z))⁻¹ * (gen r (c * g))⁻¹ := by
    rw [hB]; group
  have hz' : localPullbackRep j r z = gen r (res j z) := rfl
  have hu : ((epsL z ^ (-e) : (Qp p)ˣ) : Qp p) = (eps p ((c * g) * res j z * (c * g)⁻¹) ^ e)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, he, PadicHodge.eps_res, zpow_neg]
  rw [hBi, ← hu, show (hJu.unit⁻¹ * transposeInverseHom (gen r (c * g)))⁻¹ = transposeInverseHom (gen r (c * g))⁻¹ * hJu.unit by
    rw [mul_inv_rev, inv_inv, map_inv]]
  simp only [Units.val_mul, transposeInverseHom_val, inv_inv, JordanTypeConjugationDual.twistedDual_val, hz', Matrix.coe_units_inv, IsUnit.unit_spec,
    Matrix.transpose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end PolarisedOuterConjugate
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility

theorem tyPolH (hL : T.SemistableLocalLaws) (_hA : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) : SelfConjugateMonodromy.PolarisedMonodromyTypeSymm := by
  intro p n _ K e r hK hr polarization_condition
  obtain ⟨-, hW, -, hP, -⟩ := hL p
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  exact SymmetricMonodromyType.isJordanTypeUniform_of hW hP hK hr (PolarisedOuterConjugate.out_pol hK hr polarization_condition ι hP)

theorem tyExtH (hL : T.SemistableLocalLaws) (_hA : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) : SelfConjugateMonodromy.SelfConjugateMonodromyTypeSymm := by
  intro p n _ K r hK hr hs
  obtain ⟨-, hW, -, hP, -⟩ := hL p
  exact SymmetricMonodromyType.isJordanTypeUniform_of hW hP hK hr (PolarisedOuterConjugate.out_self hK hr hs)

end SemistableCompatibility

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace InducedBasisNumbering
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime]

def inducedBasisNumbering₂ (n D d₂ c : ℕ) (h : n * c = 2 * n * d₂ * D) : Fin (n * c) ≃ (Fin (2 * n) × Fin d₂) × Fin D :=
  (finCongr h).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))

def eOne (c : ℕ) : Fin c ≃ Fin c × Fin 1 := (Equiv.prodUnique (Fin c) (Fin 1)).symm

theorem inducedRep_of_isInd {c : ℕ} {L M : Fld} {σ : Fin c → G} {θ : G → (Ol p)ˣ} {W : Rep c (Ol p)}
    (h : TensorProductLifting.IsInd L M σ θ W) : IsInducedInBasis L M σ (eOne c) (c1 θ) W := by
  intro g hg s t
  rw [h g hg s t]
  simp [eOne, c1, TensorProductLifting.dg]

theorem galOver_of {L M : Fld} (h : GalOver (kp L) M) (le : L ≤ M) : GalOver L M :=
  ⟨le, fun g hg k hk => h.2 g (IntermediateField.fixingSubgroup_antitone inf_le_left hg) k hk⟩

theorem unrW {c : ℕ} {L M : Fld} {σ : Fin c → G} {θ : G → (Ol p)ˣ} {W : Rep c (Ol p)} (hL : Fd L) (hM : Fd M)
    (hg : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (h : TensorProductLifting.IsInd L M σ θ W) (hθ : IsRep (Gal M) (c1 θ))
    (hu : AutomorphyLifting.UnrAe M (c1 θ)) : AutomorphyLifting.UnrAe L W :=
  InducedUnramified₂.inducedUnramifiedAlmostEverywhere_holds p c 1 L M (Fin c) σ (eOne c) (c1 θ) W hL hM hg hR (inducedRep_of_isInd h) hθ hu

theorem deRhamWeights_induced₂ {c : ℕ} {L M : Fld} {σ : Fin c → G} {θ : G → (Ol p)ˣ} {W : Rep c (Ol p)}
    {a : (Qb →+* Ql p) → ℤ} (fL : FiniteDimensional ℚ L) (hR : IsCosetRepresentativeSystem L M σ) (h : TensorProductLifting.IsInd L M σ θ W)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M) (hθ : IsPotCrystallineWithWeights M (fun j => {a j}) (c1 θ)) :
    DrW L (fun j => Finset.univ.val.map fun i => a (j.comp (σ i : Qb →+* Qb))) W := by
  intro P hP hp
  have := N.InducedRepProperties.InducedDeRham.deRham_induced L M σ (eOne c) (c1 θ) W hR (inducedRep_of_isInd h) hspl (fun j => {a j})
    (fun Q hQ hq => (hθ Q hQ hq).2) P hP hp fL
  have e : (fun j => Finset.univ.val.map fun i => a (j.comp (σ i : Qb →+* Qb))) = inducedWeights σ (fun j => {a j}) := by
    funext j
    change _ = ∑ i, ({a (j.comp (σ i : Qb →+* Qb))} : Multiset ℤ)
    rw [Finset.sum_eq_multiset_sum]
    have h := Multiset.sum_map_singleton (Finset.univ.val.map fun i => a (j.comp (σ i : Qb →+* Qb)))
    rw [Multiset.map_map] at h
    exact h.symm
  rw [e]
  exact this

theorem deRhamWeights_tensor₂ {n m : ℕ} {K : Fld} {μ ν : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {W : Rep m (Ol p)} (h : DrW K μ r)
    (h' : DrW K ν W) : DrW K (fun j => multisetSumset (μ j) (ν j)) (tn r W) :=
  fun P hP hp => PolarisedDeformation.kf.deRham_tensor (h P hP hp) (h' P hP hp)

theorem pair_cases {a b x y : ℤ} (h : ({x, y} : Multiset ℤ) = {a, b}) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ ({a, b} : Multiset ℤ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    simp only [Multiset.insert_eq_cons] at h
    simpa using (Multiset.cons_inj_right x).1 h
  · right
    refine ⟨rfl, ?_⟩
    rw [Multiset.pair_comm a x] at h
    simp only [Multiset.insert_eq_cons] at h
    simpa using (Multiset.cons_inj_right x).1 h

theorem map_fin2 (f : Fin 2 → ℤ) : Finset.univ.val.map f = ({f 0, f 1} : Multiset ℤ) := by
  rw [Fin.univ_val_map]
  simp [List.ofFn_succ]
  rfl

theorem map_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℤ) :
    Finset.univ.val.map (fun u => g (e u)) = Finset.univ.val.map g := by
  have h : (Finset.univ.map e.toEmbedding) = Finset.univ := Finset.map_univ_equiv e
  rw [← h, Finset.map_val, Multiset.map_map]
  rfl

theorem symPowerProductWeights₂_eq {s D : ℕ} {k : Fin s → ℕ} (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (c : ℤ) (a b : Fin s → ℤ)
    (aw : Fin s → Fin 2 → ℤ) (hw : ∀ t, Finset.univ.val.map (aw t) = {a t, b t}) :
    (Finset.univ : Finset (∀ t, Fin (k t + 1))).val.map
      (fun x => c + ∑ t, (((k t : ℤ) - ((x t : ℕ) : ℤ)) * a t + ((x t : ℕ) : ℤ) * b t)) =
    Finset.univ.val.map fun u => c + ∑ t, ((((k t - (eZ u t : ℕ) : ℕ) : ℤ) * aw t 0 + ((eZ u t : ℕ) : ℤ) * aw t 1)) := by
  classical
  set g : (∀ t, Fin (k t + 1)) → ℤ := fun x => c + ∑ t, ((((k t - (x t : ℕ) : ℕ) : ℤ) * aw t 0 +
    ((x t : ℕ) : ℤ) * aw t 1)) with hg
  show _ = Finset.univ.val.map (fun u => g (eZ u))
  rw [map_equiv eZ g]
  have hc : ∀ t, (aw t 0 = a t ∧ aw t 1 = b t) ∨ (aw t 0 = b t ∧ aw t 1 = a t) :=
    fun t => pair_cases ((map_fin2 _).symm.trans (hw t))
  let φ : (∀ t, Fin (k t + 1)) ≃ (∀ t, Fin (k t + 1)) :=
    Equiv.piCongrRight fun t => if aw t 0 = a t ∧ aw t 1 = b t then Equiv.refl _ else Fin.revPerm
  rw [← map_equiv φ g]
  congr 1
  funext x
  simp only [hg]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hx : ((x t : ℕ)) ≤ k t := Nat.lt_succ_iff.mp (x t).2
  by_cases h : aw t 0 = a t ∧ aw t 1 = b t
  · have e : (φ x t) = x t := by simp [φ, h]
    rw [e, h.1, h.2]
    push_cast [hx]
    ring
  · have h' := (hc t).resolve_left h
    have e : ((φ x t : ℕ)) = k t - (x t : ℕ) := by simp [φ, h, Fin.val_rev]
    rw [e, h'.1, h'.2]
    have e2 : ((k t - (k t - (x t : ℕ)) : ℕ) : ℤ) = ((x t : ℕ) : ℤ) := by omega
    have e3 : ((k t - (x t : ℕ) : ℕ) : ℤ) = (k t : ℤ) - ((x t : ℕ) : ℤ) := by omega
    rw [e2, e3]
    ring

end InducedBasisNumbering
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace ProductTypeAndWeightsCast
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F InducedBasisNumbering
variable {p : ℕ} [Fact p.Prime]

theorem map_fin1 (f : Fin 1 → ℤ) : Finset.univ.val.map f = ({f 0} : Multiset ℤ) := by
  rw [Fin.univ_val_map]
  simp [List.ofFn_succ]

theorem deRhamWeights_product {s D : ℕ} {M : Fld} {θ : G → (Ol p)ˣ} {Yb : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} (hP : IsPrd (Gal M) θ Yb k eZ Z) (hR : IsRep (Gal M) Z)
    {aθ : (Qb →+* Ql p) → ℤ} {a b : Fin s → (Qb →+* Ql p) → ℤ} (h0 : IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ))
    (h : ∀ t, DrW M (fun j => {a t j, b t j}) (Yb t)) : DrW M (symPowerProductWeights₂ aθ a b k) Z := by
  intro Q hQ hq
  refine ProductDeRhamWeights.deRham_symmetricPowerProduct_at_place SymmetricPowerProduct.symPowerProductMultiplicative_holds hP hR (h0 Q hQ hq).2 (fun t => h t Q hQ hq) ?_
  intro j _ a0 aw h0' hw
  have ha0 : a0 0 = aθ j := by
    rw [map_fin1] at h0'
    exact Multiset.singleton_inj.1 h0'
  rw [ha0]
  exact symPowerProductWeights₂_eq eZ (aθ j) (fun t => a t j) (fun t => b t j) aw hw

theorem deRhamWeights_induced {N D : ℕ} {I : Type} [Fintype I] {L M : Fld} {σ : I → G} {e : Fin N ≃ I × Fin D} {Z : Rep D (Ol p)}
    {B : Rep N (Ol p)} {ν : HodgeTateWeightFamily p} (fL : FiniteDimensional ℚ L) (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M) (hZ : DrW M ν Z) :
    DrW L (inducedWeights σ ν) B :=
  fun P hP hp => DeRhamReciprocity.N.InducedRepProperties.InducedDeRham.deRham_induced L M σ e Z B hR hB hspl ν (fun Q hQ hq => hZ Q hQ hq) P hP hp fL

theorem symPowerProductJordanType_cast {s s' D : ℕ} (hs : s' = s) (M : Fld) (P : Ideal Zb) {Y' : Fin s' → Rep 2 (Ol p)}
    {Y : Fin s → Rep 2 (Ol p)} {k' : Fin s' → ℕ} {k : Fin s → ℕ} (hY : ∀ t, Y' t = Y (Fin.cast hs t))
    (hk : ∀ t, k' t = k (Fin.cast hs t)) : symPowerProductJordanType M P Y' k' D = symPowerProductJordanType M P Y k D := by
  subst hs
  have eOne : Y' = Y := funext fun t => by simpa using hY t
  have e2 : k' = k := funext fun t => by simpa using hk t
  rw [eOne, e2]

theorem symPowerProductWeights₂_cast {s s' : ℕ} (hs : s' = s) (aθ : (Qb →+* Ql p) → ℤ) {a' b'' : Fin s' → (Qb →+* Ql p) → ℤ}
    {a b : Fin s → (Qb →+* Ql p) → ℤ} {k' : Fin s' → ℕ} {k : Fin s → ℕ} (ha : ∀ t, a' t = a (Fin.cast hs t))
    (hb : ∀ t, b'' t = b (Fin.cast hs t)) (hk : ∀ t, k' t = k (Fin.cast hs t)) :
    symPowerProductWeights₂ aθ a' b'' k' = symPowerProductWeights₂ aθ a b k := by
  subst hs
  have eOne : a' = a := funext fun t => by simpa using ha t
  have e2 : b'' = b := funext fun t => by simpa using hb t
  have e3 : k' = k := funext fun t => by simpa using hk t
  rw [eOne, e2, e3]

end ProductTypeAndWeightsCast
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace InducedDataNumbering
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

theorem smul_max (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem prime_notMem_smul {p : ℕ} (g : G) {P : Ideal Zb} (h : (p : Zb) ∉ P) : (p : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [this]
  exact h

theorem ncDim {n D d₂ c : ℕ} (hd : d₂ = 2 * (2 * D) * n ^ 2) (hc : c = 2 * n * D * (2 * (2 * D) * n)) :
    n * c = 2 * n * d₂ * D := by
  subst hd hc; ring

def inducedDataNumbering₂ {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) : Fin (n * d.c) ≃ (Fin (2 * n) × Fin d.d₂) × Fin d.D :=
  InducedBasisNumbering.inducedBasisNumbering₂ n d.D d.d₂ d.c (ncDim d.hd d.hc)

theorem dat2_of (hH : InducedTensorData.Hyp) (hQ : T.SymmetricPowerProductSign) (hZ : InducedTensorStatements₂.JordanTypeSymmetricPowerTensor) (hJ : InducedTensorStatements₂.JordanTypeTensorInduced) (hP : TensorInducedUnramified.TensorInducedPolarisedOfGalois) {p n : ℕ} [Fact p.Prime]
    {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop} (hn : 1 < n)
    (hreg : DworkFamily.IsRegularHodgeTate n μ) (d : St4 ι K Y e μ r b) {dv : Ideal Zb → ℕ} (w : CharacterWeightData d dv) (θ θ' : G → (Ol p)ˣ)
    (hθ : letI := d.nM''; ∃ χ : Cusp d.M'' (Fin 1), CharacterDataTowerLift.TowerCharacterProperties ι d.M'' w.wθ w.aθ θ χ)
    (hθ' : letI := d.nM'; ∃ χ' : Cusp d.M' (Fin 1), CharacterDataTowerLift.TowerCharacterProperties ι d.M' (AutomorphyLifting.E.hf (n * d.c) - e) w.a' θ' χ')
    (Z : Rep d.D (Ol p)) (B : Rep (n * d.c) (Ol p)) (W : Rep d.c (Ol p))
    (hZp : IsPrd (Gal d.M'') θ d.Yb d.k d.eZ Z) (hZr : IsRep (Gal d.M'') Z)
    (hBi : IsInducedInBasis d.L d.M'' (productCosetRepresentatives d.σM d.σ₂) (inducedDataNumbering₂ d) Z B) (hBr : IsRep (Gal d.L) B)
    (hWi : TensorProductLifting.IsInd d.L d.M' d.σ' θ' W) (hWr : IsRep (Gal d.L) W)
    (hrel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P B (tn r W)) :
    Nonempty (SemistableTensorInductionData ι K Y e μ r b) := by
  let _ := d.nL
  let _ := d.nM''
  let _ := d.nM'
  obtain ⟨χ, cθ⟩ := hθ
  obtain ⟨χ', cθ'⟩ := hθ'
  have fL : FiniteDimensional ℚ d.L := d.fdL.1.fd
  have fM'' : FiniteDimensional ℚ d.M'' := d.fdM.1.fd
  have fM' : FiniteDimensional ℚ d.M' := d.fd'.1.fd
  have hLM' : d.L ≤ d.M' := CharacterDataTowerLift.le_of_tower₄ d.secondTower
  have galL' : GalOver d.L d.M' := InducedBasisNumbering.galOver_of d.galW hLM'
  have hmem : ∀ i, d.σ' i ∈ Gal d.L := fun i => (d.mem' i).1
  have rps' : IsCosetRepresentativeSystem d.L d.M' d.σ' := ⟨hmem, d.reps'⟩
  have cosetRepresentatives : IsCosetRepresentativeSystem d.L d.M'' (productCosetRepresentatives d.σM d.σ₂) := EmbeddingIndexInjective.cosetRepresentatives_prod d.le.1 d.le.2 d.representativesTower d.secondCosetRepresentatives
  have hYM : ∀ t, IsRep (Gal d.M'') (d.Yb t) := fun t => AutomorphyLiftingStatement.IsRep.mono (d.rep t) (Gal_anti d.le.2)
  have spl'' : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc d.L Q ≤ Gal d.M'' :=
    fun Q hQ hq => (d.spl Q hQ hq).2.trans inf_le_left
  have spl' : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc d.L Q ≤ Gal d.M' :=
    fun Q hQ hq => (d.spl Q hQ hq).2.trans inf_le_right
  have polZ := hQ p d.s d.D d.M'' d.Yb d.w d.ε θ w.wθ d.k d.eZ Z d.fdM d.pol cθ.pol hZp d.sgn
  have unrθ' : AutomorphyLifting.UnrAe d.M' (c1 θ') := TensorInducedUnramified.unramified_ae_of_attached₂ cθ'.aut.att
  have unrW := InducedBasisNumbering.unrW d.fdL d.fd' galL' rps' hWi cθ'.rep unrθ'
  obtain ⟨hTr, -, -, hTu, -⟩ := hH.auxiliaryHypothesis₃ p n d.c d.L r r W d.fdL d.repr d.repr hWr
  have irr := IrreducibleDeRham.irreducible_tensor_of_nodup_weights hH.irrfil hH.comparisonAwayFromP p n d.c d.L d.M' d.σ' θ' w.a' μ r W (by omega) d.fdL d.fd' galL'
    d.mem' d.reps' d.repr d.unr d.dr hreg d.irr' cθ'.rep unrθ' cθ'.pcr hWi hWr
    (fun j => by rw [← w.nu j]; exact (w.wt j).2)
  have dr : DrW d.L (fun j => multisetSumset (μ j) (w.ν j)) (tn r W) := by
    have eOne : (fun j => multisetSumset (μ j) (w.ν j)) = fun j => multisetSumset (μ j)
        (Finset.univ.val.map fun i => w.a' (j.comp (d.σ' i : Qb →+* Qb))) := funext fun j => by rw [w.nu j]
    rw [eOne]
    exact InducedBasisNumbering.deRhamWeights_tensor₂ d.dr (InducedBasisNumbering.deRhamWeights_induced₂ fL rps' hWi spl' cθ'.pcr)
  have deRhamSumWeights : DrW d.L (fun j => multisetSumset (μ j) (w.ν j)) B := by
    have eOne : (fun j => multisetSumset (μ j) (w.ν j)) = inducedWeights (productCosetRepresentatives d.σM d.σ₂) (symPowerProductWeights₂ w.aθ d.a d.b' d.k) :=
      funext fun j => (w.wt j).1
    rw [eOne]
    exact ProductTypeAndWeightsCast.deRhamWeights_induced fL cosetRepresentatives hBi spl'' (ProductTypeAndWeightsCast.deRhamWeights_product hZp hZr cθ.pcr d.drY)
  refine ⟨{ c := d.c, L := d.L, M := d.M, M'' := d.M'', M' := d.M', I := (Fin (2 * n) × Fin d.d₂),
            «σ» := productCosetRepresentatives d.σM d.σ₂, s := d.s, Yb := d.Yb, πY := d.πY, w := d.w, a := d.a, b' := d.b', θ := θ, χ := χ,
            wθ := w.wθ, aθ := w.aθ, k := d.k, D := d.D, eZ := d.eZ, eB := inducedDataNumbering₂ d, Z := Z, B := B, σ' := d.σ', θ' := θ',
            a' := w.a', χ' := χ', W := W, ν := w.ν,
            core := ⟨d.fdL, d.fdM, d.le, d.galM, d.gal, d.gal', cosetRepresentatives, d.cyc, d.rep, d.aut, d.big, d.sep, d.pos, cθ.aut,
              cθ.pcr, w.ch, fun P hP hp => ⟨(d.pure P hP hp).1, (cθ.off P hP hp).2, (d.pure P hP hp).2⟩⟩,
            prd := hZp, ind := hBi, repB := hBr, repZ := hZr, polZ := polZ, odd := d.odd, hw := w.hw, wt := w.wt,
            cpos := InducedFromCosetRepresentatives.pos_of_existsUnique_coset d.reps', extL := d.extL, extM := d.extM,
            fil := ⟨d.fd', d.secondTower, d.galW, hmem, d.reps', hWi, hWr, cθ'.aut, cθ'.sph, cθ'.pcr, w.nu⟩,
            rep := hTr, unr := hTu d.unr unrW, irr := irr, dr := dr, deRhamSumWeights := deRhamSumWeights, rel := hrel, jt := ?_,
            pol := fun hb => hP hH.auxiliaryHypothesis₃ hH.symmetricPairingInduction p n d.c ι d.L d.M' d.σ' θ' w.a' χ' e r W d.fdL d.fd' d.galW galL' hmem d.reps'
              d.repr d.irr' (d.polarisedCondition hb) cθ'.aut cθ'.pol hWi hWr }⟩
  intro P hP hp
  obtain ⟨β, hβ, hsum⟩ := d.jt P hP hp
  refine ⟨fun x => symPowerProductJordanType d.M'' ((productCosetRepresentatives d.σM d.σ₂ x)⁻¹ • P) d.Yb d.k d.D, ?_, fun x => ?_⟩
  · rw [← hsum]
    exact hJ hH.jordanTypeFirst p n d.c d.L d.M' d.σ' θ' r W P β fL fM' galL' hmem d.reps' hWi hWr d.repr cθ'.rep
      (fun Q hQ hq => (cθ'.off Q hQ hq).1) hP hp hβ
  · exact hZ hH.jordanTypeFirst p d.s d.D d.M'' P θ d.Yb d.k d.eZ Z fM'' hP hp hZp hZr cθ.rep hYM
      (fun Q hQ hq => (cθ.off Q hQ hq).1) (productCosetRepresentatives d.σM d.σ₂ x)⁻¹
      (d.pure _ (smul_max _ hP) (prime_notMem_smul _ hp)).2

end InducedDataNumbering
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace KroneckerConjugationTensor
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

theorem res_comp_inv (j : Qb →+* Ql p) (τ : G) (γ : Γ p) : res j γ = τ * res (j.comp (τ : Qb →+* Qb)) γ * τ⁻¹ := by
  rw [RestrictionConjugate.res_conj]; group

theorem genericFibre_conj_val {D : ℕ} {M : Fld} {Z₀ : Rep D (Ol p)} (h : IsRep (Gal M) Z₀) {c m : G} (hc : c ∈ Gal M)
    (hm : m ∈ Gal M) : (gen Z₀ (c⁻¹ * m * c)).val = (gen Z₀ c)⁻¹.val * (gen Z₀ m).val * (gen Z₀ c).val := by
  have h1 : Z₀ (c⁻¹ * m * c) = Z₀ c⁻¹ * Z₀ m * Z₀ c := by
    rw [h.1 _ (mul_mem (inv_mem hc) hm) _ hc, h.1 _ (inv_mem hc) _ hm]
  have h2 := RepresentativePlaceTransfer.gen_inv h hc
  simp only [gen] at h2 ⊢
  rw [h1, map_mul, map_mul, h2]
  rfl

theorem b_block {n D c d₂ s : ℕ} {L' M'' Mn : Fld} {σx : Fin (2 * n) × Fin d₂ → G}
    {e : Fin (n * c) ≃ (Fin (2 * n) × Fin d₂) × Fin D} {Yb : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {θ : G → (Ol p)ˣ} {Z Z₀ : Rep D (Ol p)} {B : Rep (n * c) (Ol p)}
    (hR : IsCosetRepresentativeSystem L' M'' σx) (hg : GalOver L' M'') (hB : IsInducedInBasis L' M'' σx e Z B) (hZ : IsPrd (Gal M'') θ Yb k eZ Z)
    (hZ₀ : IsPrd (Gal Mn) 1 Yb k eZ Z₀) (hle : Gal M'' ≤ Gal Mn) {g : G} (hgM : g ∈ Gal M'') :
    (gen B g).val = InducedBlockDiagonal.bdiag e (fun x => (algebraMap (Ol p) (Ql p) (θ ((σx x)⁻¹ * g * σx x) : Ol p)) •
      (gen Z₀ ((σx x)⁻¹ * g * σx x)).val) := by
  ext s t
  have hin : ∀ x, (σx x)⁻¹ * g * σx x ∈ Gal M'' := fun x => by
    have := hg.2 (σx x)⁻¹ (inv_mem (hR.1 x)) g hgM
    simpa using this
  simp only [gen, Matrix.GeneralLinearGroup.map, InducedBlockDiagonal.bdiag]
  change algebraMap (Ol p) (Ql p) ((B g).val s t) = _
  rw [InducedBlockDiagonal.ind_block hR hg hB hgM s t]
  split_ifs with hx
  · rw [InducedBlockDiagonal.val_eq_smul_of_isPrd hZ hZ₀ hle (hin _)]
    simp [Matrix.map_apply]
  · simp

theorem conj_bd {R : Type} [CommRing R] {N D : ℕ} {I : Type} [Fintype I] (e : Fin N ≃ I × Fin D)
    (C : I → GL (Fin D) R) (a : I → R) (X : I → Matrix (Fin D) (Fin D) R) :
    (InducedBlockDiagonal.blockDiagUnit e C).val * InducedBlockDiagonal.bdiag e (fun x => a x • ((C x)⁻¹.val * X x * (C x).val)) *
      (InducedBlockDiagonal.blockDiagUnit e C)⁻¹.val = InducedBlockDiagonal.bdiag e (fun x => a x • X x) := by
  change InducedBlockDiagonal.bdiag e (fun x => (C x).val) * _ * InducedBlockDiagonal.bdiag e (fun x => (C x)⁻¹.val) = _
  rw [InducedBlockDiagonal.bd_mul, InducedBlockDiagonal.bd_mul]
  congr 1
  funext x
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [← mul_assoc, Units.mul_inv, one_mul]
  rw [mul_assoc, Units.mul_inv, mul_one]

theorem bd_entry {R : Type} [CommRing R] {N D : ℕ} {I J : Type} (e : Fin N ≃ I × Fin D) (κ : I ≃ J)
    (a : I → R) (X : J → Matrix (Fin D) (Fin D) R) (s t : Fin N) :
    InducedBlockDiagonal.bdiag e (fun x => a x • X (κ x)) s t =
      if ((e.trans (Equiv.prodCongr κ (Equiv.refl _))) s).1 = ((e.trans (Equiv.prodCongr κ (Equiv.refl _))) t).1
      then a (κ.symm ((e.trans (Equiv.prodCongr κ (Equiv.refl _))) s).1) *
        X ((e.trans (Equiv.prodCongr κ (Equiv.refl _))) s).1 ((e.trans (Equiv.prodCongr κ (Equiv.refl _))) s).2
          ((e.trans (Equiv.prodCongr κ (Equiv.refl _))) t).2
      else 0 := by
  simp only [InducedBlockDiagonal.bdiag, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Matrix.smul_apply, smul_eq_mul]

theorem kronecker_mul_kronecker_fin {R : Type} [CommRing R] {a b : ℕ} (X X' : Matrix (Fin a) (Fin a) R) (Y Y' : Matrix (Fin b) (Fin b) R) :
    reindexedKronecker₂ X Y * reindexedKronecker₂ X' Y' = reindexedKronecker₂ (X * X') (Y * Y') := by
  simp [reindexedKronecker₂, Matrix.mul_kronecker_mul]

theorem kronecker_one_one {R : Type} [CommRing R] {a b : ℕ} : reindexedKronecker₂ (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp [reindexedKronecker₂]

def kroneckerOneUnit {R : Type} [CommRing R] {a : ℕ} (b : ℕ) (A : GL (Fin a) R) : GL (Fin (a * b)) R :=
  ⟨reindexedKronecker₂ A.val 1, reindexedKronecker₂ A⁻¹.val 1, by rw [kronecker_mul_kronecker_fin]; simp [kronecker_one_one], by rw [kronecker_mul_kronecker_fin]; simp [kronecker_one_one]⟩

theorem kronecker_conj_left_eq_conj_kroU {R : Type} [CommRing R] {a b : ℕ} (A : GL (Fin a) R) (X : Matrix (Fin a) (Fin a) R)
    (Y : Matrix (Fin b) (Fin b) R) : reindexedKronecker₂ (A⁻¹.val * X * A.val) Y = (kroneckerOneUnit b A⁻¹).val * reindexedKronecker₂ X Y * (kroneckerOneUnit b A⁻¹)⁻¹.val := by
  have h1 : (kroneckerOneUnit b A⁻¹).val = reindexedKronecker₂ A⁻¹.val 1 := rfl
  have h2 : (kroneckerOneUnit b A⁻¹)⁻¹.val = reindexedKronecker₂ A.val 1 := by
    change reindexedKronecker₂ (A⁻¹)⁻¹.val 1 = _
    rw [inv_inv]
  rw [h1, h2, kronecker_mul_kronecker_fin, kronecker_mul_kronecker_fin, one_mul, mul_one]

theorem r_tensor {n c : ℕ} {L' M' : Fld} {σ'' : Fin c → G} {θ' : G → (Ol p)ˣ} {r : Rep n (Ol p)} {W : Rep c (Ol p)}
    (hR : IsCosetRepresentativeSystem L' M' σ'') (hg : GalOver L' M') (hW : TensorProductLifting.IsInd L' M' σ'' θ' W) {g : G} (hgM : g ∈ Gal M') :
    (gen (tn r W) g).val = reindexedKronecker₂ (gen r g).val
      (Matrix.diagonal fun z => algebraMap (Ol p) (Ql p) (θ' ((σ'' z)⁻¹ * g * σ'' z) : Ol p)) := by
  rw [DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.generic_tensor_eq_reindex_kronecker]
  have hd := InducedBlockDiagonal.ind_diag hR hg hW hgM
  have : (gen W g).val = Matrix.diagonal fun z => algebraMap (Ol p) (Ql p) (θ' ((σ'' z)⁻¹ * g * σ'' z) : Ol p) := by
    simp only [gen, Matrix.GeneralLinearGroup.map]
    change (W g).val.map _ = _
    rw [hd, Matrix.diagonal_map (map_zero _)]
  rw [this]
  rfl

end KroneckerConjugationTensor
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace LocalKroneckerDecomposition
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

theorem b_sharp {n D c d₂ s : ℕ} {L₀ M₀ M₀'' L' M'' Mn : Fld} {σM₀ σM' : Fin (2 * n) → G}
    {σ₂₀ σ₂' : Fin d₂ → G} {Yb : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)}
    {θ : G → (Ol p)ˣ} {Z Z₀ : Rep D (Ol p)} {B : Rep (n * c) (Ol p)}
    {eB : Fin (n * c) ≃ (Fin (2 * n) × Fin d₂) × Fin D}
    (rM : IsCosetRepresentativeSystem L₀ M₀ σM₀) (r2 : IsCosetRepresentativeSystem M₀ M₀'' σ₂₀) (le1 : L₀ ≤ M₀) (le2 : M₀ ≤ M₀'') (gM : GalOver L₀ M₀)
    (c1 : ∀ i, (σM₀ i)⁻¹ * σM' i ∈ Gal M₀) (c2 : ∀ y, (σ₂₀ y)⁻¹ * σ₂' y ∈ Gal M₀'')
    (cosetRepresentatives : IsCosetRepresentativeSystem L' M'' (productCosetRepresentatives σM' σ₂')) (gal : GalOver L' M'') (hMM : Gal M'' ≤ Gal M₀'')
    (hB : IsInducedInBasis L' M'' (productCosetRepresentatives σM' σ₂') eB Z B) (hZ : IsPrd (Gal M'') θ Yb k eZ Z)
    (hZ₀ : IsPrd (Gal Mn) 1 Yb k eZ Z₀) (hMn : Gal M'' ≤ Gal Mn) (rep₀ : IsRep (Gal M₀) Z₀)
    {τ : G} (hτ : τ ∈ Gal L₀) (j₀ : Qb →+* Ql p) :
    ∃ (κ : Fin (2 * n) × Fin d₂ ≃ Fin (2 * n) × Fin d₂) (Y : GL (Fin (n * c)) (Qp p)),
      (∀ x, (productCosetRepresentatives σM₀ σ₂₀ (κ x))⁻¹ * (τ * productCosetRepresentatives σM' σ₂' x) ∈ Gal M₀'') ∧
      ∀ γ, res (j₀.comp (τ : Qb →+* Qb)) γ ∈ Gal M'' → ∀ s t,
        (Y * localPullbackRep (j₀.comp (τ : Qb →+* Qb)) B γ * Y⁻¹).val s t =
          if ((eB.trans (Equiv.prodCongr κ (Equiv.refl _))) s).1 = ((eB.trans (Equiv.prodCongr κ (Equiv.refl _))) t).1
          then (LocalCharacterClusters.lchar (j₀.comp (τ : Qb →+* Qb))
              (productCosetRepresentatives σM' σ₂' (κ.symm ((eB.trans (Equiv.prodCongr κ (Equiv.refl _))) s).1)) θ γ : Qp p) *
            (localPullbackRep j₀ (cjR (σM₀ ((eB.trans (Equiv.prodCongr κ (Equiv.refl _))) s).1.1) Z₀) γ).val
              ((eB.trans (Equiv.prodCongr κ (Equiv.refl _))) s).2 ((eB.trans (Equiv.prodCongr κ (Equiv.refl _))) t).2
          else 0 := by
  obtain ⟨κ, hκ⟩ := RepresentativeMatching.match2 rM r2 le1 le2 c1 c2 hτ
  set σx := productCosetRepresentatives σM' σ₂' with hσx
  have gML : Gal M₀ ≤ Gal L₀ := Gal_anti le1
  have gMM : Gal M₀'' ≤ Gal M₀ := Gal_anti le2
  set cx : Fin (2 * n) × Fin d₂ → G := fun x => (σM₀ (κ x).1)⁻¹ * (τ * σx x) with hcx
  have hcxM : ∀ x, cx x ∈ Gal M₀ := fun x => by
    have h1 := gMM (hκ x)
    have h2 : σ₂₀ (κ x).2 ∈ Gal M₀ := r2.1 _
    have := mul_mem h2 h1
    simpa [productCosetRepresentatives, cx, mul_assoc] using this
  refine ⟨κ, InducedBlockDiagonal.blockDiagUnit eB (fun x => gen Z₀ (cx x)), hκ, fun γ hγ s t => ?_⟩
  set g := res (j₀.comp (τ : Qb →+* Qb)) γ with hg
  have hh : res j₀ γ = τ * g * τ⁻¹ := KroneckerConjugationTensor.res_comp_inv j₀ τ γ
  have hgM0 : g ∈ Gal M₀ := gMM (hMM hγ)
  have hhM : res j₀ γ ∈ Gal M₀ := by
    rw [hh]
    have := gM.2 τ hτ g hgM0
    exact this
  have hmM : ∀ i, (σM₀ i)⁻¹ * res j₀ γ * σM₀ i ∈ Gal M₀ := fun i => by
    have := gM.2 (σM₀ i)⁻¹ (inv_mem (rM.1 i)) _ hhM
    simpa using this
  have key : ∀ x, (σx x)⁻¹ * g * σx x = (cx x)⁻¹ * ((σM₀ (κ x).1)⁻¹ * res j₀ γ * σM₀ (κ x).1) * cx x := by
    intro x
    rw [hh]
    simp only [cx]
    group
  have hB' := KroneckerConjugationTensor.b_block cosetRepresentatives gal hB hZ hZ₀ hMn hγ
  have hpull : (localPullbackRep (j₀.comp (τ : Qb →+* Qb)) B γ).val = (gen B g).val := rfl
  rw [Units.val_mul, Units.val_mul, hpull, hB']
  have hconj : ∀ x, (gen Z₀ ((σx x)⁻¹ * g * σx x)).val =
      (gen Z₀ (cx x))⁻¹.val * (localPullbackRep j₀ (cjR (σM₀ (κ x).1) Z₀) γ).val * (gen Z₀ (cx x)).val := by
    intro x
    rw [key x, KroneckerConjugationTensor.genericFibre_conj_val rep₀ (hcxM x) (hmM _)]
    rfl
  simp only [hconj]
  rw [KroneckerConjugationTensor.conj_bd, KroneckerConjugationTensor.bd_entry eB κ _ (fun i => (localPullbackRep j₀ (cjR (σM₀ i.1) Z₀) γ).val) s t]
  simp [LocalCharacterClusters.lchar]
  rfl

theorem r_flat {n c : ℕ} {L₀ L' M' : Fld} {σ'' : Fin c → G} {θ' : G → (Ol p)ˣ} {r : Rep n (Ol p)}
    {W : Rep c (Ol p)} (rpsW : IsCosetRepresentativeSystem L' M' σ'') (galW : GalOver L' M') (hW : TensorProductLifting.IsInd L' M' σ'' θ' W)
    (hr : IsRep (Gal L₀) r) (hLL : L₀ ≤ L') {τ : G} (hτ : τ ∈ Gal L₀) (j₀ : Qb →+* Ql p) :
    ∃ Yr : GL (Fin (n * c)) (Qp p), ∀ γ, res (j₀.comp (τ : Qb →+* Qb)) γ ∈ Gal M' →
      (Yr⁻¹ * localPullbackRep (j₀.comp (τ : Qb →+* Qb)) (tn r W) γ * Yr).val =
        reindexedKronecker₂ (localPullbackRep j₀ r γ).val (dgL (fun z => LocalCharacterClusters.lchar (j₀.comp (τ : Qb →+* Qb)) (σ'' z) θ') γ).val := by
  refine ⟨KroneckerConjugationTensor.kroneckerOneUnit c (gen r τ)⁻¹, fun γ hγ => ?_⟩
  set g := res (j₀.comp (τ : Qb →+* Qb)) γ with hg
  have hh : res j₀ γ = τ * g * τ⁻¹ := KroneckerConjugationTensor.res_comp_inv j₀ τ γ
  have hgL : g ∈ Gal L₀ := Gal_anti (hLL.trans galW.1) hγ
  have hhL : res j₀ γ ∈ Gal L₀ := by rw [hh]; exact mul_mem (mul_mem hτ hgL) (inv_mem hτ)
  have eOne : g = τ⁻¹ * res j₀ γ * τ := by rw [hh]; group
  have hpull : (localPullbackRep (j₀.comp (τ : Qb →+* Qb)) (tn r W) γ).val = (gen (tn r W) g).val := rfl
  have hrg : (gen r g).val = (gen r τ)⁻¹.val * (localPullbackRep j₀ r γ).val * (gen r τ).val := by
    rw [eOne, KroneckerConjugationTensor.genericFibre_conj_val hr hτ hhL]
    rfl
  have hdg : (dgL (fun z => LocalCharacterClusters.lchar (j₀.comp (τ : Qb →+* Qb)) (σ'' z) θ') γ).val =
      Matrix.diagonal fun z => algebraMap (Ol p) (Ql p) (θ' ((σ'' z)⁻¹ * g * σ'' z) : Ol p) := by
    simp [dgL, LocalCharacterClusters.lchar]
    intro i; rfl
  rw [Units.val_mul, Units.val_mul, hpull, KroneckerConjugationTensor.r_tensor rpsW galW hW hγ, hrg, hdg, KroneckerConjugationTensor.kronecker_conj_left_eq_conj_kroU]
  simp only [← mul_assoc, Units.inv_mul, one_mul]
  rw [mul_assoc, Units.inv_mul, mul_one]

end LocalKroneckerDecomposition
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace LocalWeightShift
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

theorem comp_mul (γ s : Γ p) (j : Qb →+* Ql p) :
    ((γ * s : Γ p) : Qp p →+* Qp p).comp j = ((γ : Qp p →+* Qp p).comp j).comp (res j s : Qb →+* Qb) := by
  ext x
  show (γ * s) (j x) = γ (j ((res j s) x))
  rw [res_spec]
  rfl

theorem embedding_comp_galois_mul (j : Qb →+* Ql p) (A m : G) :
    j.comp ((A * m : G) : Qb →+* Qb) = (j.comp (A : Qb →+* Qb)).comp (m : Qb →+* Qb) := by
  ext x; rfl

theorem conj_of (hTr : PadicHodge.T.Trans p) {P₀ : Ideal Zb} {j₀ j : Qb →+* Ql p} (h₀ : Ind j₀ P₀) (h : Ind j P₀) :
    ∃ γ : Γ p, j = (γ : Qp p →+* Qp p).comp j₀ := by
  obtain ⟨γ, hγ⟩ := hTr.conj P₀ j₀ j h₀ h
  exact ⟨γ, RingHom.ext hγ⟩

theorem wt_shift {M : Fld} {a : (Qb →+* Ql p) → ℤ} (ha : ∀ j, ∀ g ∈ Gal M, a (j.comp (g : Qb →+* Qb)) = a j)
    (j : Qb →+* Ql p) {A B : G} (h : A⁻¹ * B ∈ Gal M) : a (j.comp (B : Qb →+* Qb)) = a (j.comp (A : Qb →+* Qb)) := by
  have e : B = A * (A⁻¹ * B) := by group
  rw [e, embedding_comp_galois_mul, ha _ _ h]

theorem core_local (hS : T.SemistableLocalLaws) (hL : T.HodgeTateDeRhamProperties p) (hTr : PadicHodge.T.Trans p) {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ}
    {μ : HodgeTateWeightFamily p} {n : ℕ} {r : Rep n (Ol p)} {b : Prop} (d : St4 ι K Y e μ r b) {dv : Ideal Zb → ℕ} (w : CharacterWeightData d dv)
    {P₀ : Ideal Zb} (hP₀ : P₀.IsMaximal) (hp₀ : (p : Zb) ∈ P₀) {j₀ : Qb →+* Ql p} (hj₀ : Ind j₀ P₀)
    {J : Matrix (Fin n) (Fin n) ℤ} {G₀ : ℕ}
    (hG : LocalCharacterClusters.LocalRelationConclusion p n d.D (2 * d.D) d.c (Fin (2 * n)) (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r)
      (fun i => localPullbackRep j₀ (cjR (d.σM i) d.Z₀)) J (fun γ => μ ((γ : Qp p →+* Qp p).comp j₀))
      (fun i γ => symPowerProductWeights₂ 0 d.a d.b' d.k (((γ : Qp p →+* Qp p).comp j₀).comp (d.σM i : Qb →+* Qb))) (w.u P₀) G₀)
    (hGG : G₀ ≤ w.G)
    (hLT : ∀ δ : Γ p → ℤ, (∀ γ, ∀ s ∈ localGaloisComap j₀ d.L P₀, δ (γ * s) = δ γ) → (∀ γ, (dv P₀ : ℤ) ∣ δ γ) →
      ∃ δc : Γ p → (Qp p)ˣ, Crys (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧ IsIntegralRepOn (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧
        ∀ γ, HasHT (localGaloisComap j₀ d.L P₀) (ch1 δc) γ {δ γ})
    {L' M'' M' Mn : Fld} [FiniteDimensional ℚ L'] {σM' : Fin (2 * n) → G} {σ₂' : Fin d.d₂ → G}
    {σ'' : Fin d.c → G} {eZ' : Fin d.D ≃ ∀ t, Fin (d.k t + 1)} {θ θ' : G → (Ol p)ˣ}
    {Z : Rep d.D (Ol p)} {B : Rep (n * d.c) (Ol p)} {W : Rep d.c (Ol p)}
    (hLL : d.L ≤ L') (hMM : d.M'' ≤ M'') (hMn : Gal M'' ≤ Gal Mn)
    (gal'' : GalOver L' M'') (galW : GalOver L' M') (cosetRepresentatives : IsCosetRepresentativeSystem L' M'' (productCosetRepresentatives σM' σ₂')) (rpsW : IsCosetRepresentativeSystem L' M' σ'')
    (spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L' P ≤ Gal M'' ⊓ Gal M')
    (hc1 : ∀ i, (d.σM i)⁻¹ * σM' i ∈ Gal d.M) (hc2 : ∀ y, (d.σ₂ y)⁻¹ * σ₂' y ∈ Gal d.M'')
    (hc3 : ∀ z, (d.σ' z)⁻¹ * σ'' z ∈ Gal d.M')
    (hZp : IsPrd (Gal M'') θ d.Yb d.k eZ' Z) (hZ₀ : IsPrd (Gal Mn) 1 d.Yb d.k eZ' d.Z₀)
    (hBi : IsInducedInBasis L' M'' (productCosetRepresentatives σM' σ₂') (InducedDataNumbering.inducedDataNumbering₂ d) Z B) (hWi : TensorProductLifting.IsInd L' M' σ'' θ' W)
    (θcr : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.D.cris 1 p M'' Q (c1 θ))
    (θdr : IsPotCrystallineWithWeights M'' (fun j => {w.aθ j}) (c1 θ))
    (θ'cr : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.D.cris 1 p M' Q (c1 θ'))
    (θ'dr : IsPotCrystallineWithWeights M' (fun j => {w.a' j}) (c1 θ')) {τ : G} (hτ : τ ∈ Gal d.L) :
    ∃ (κ : Fin (2 * n) × Fin d.d₂ ≃ Fin (2 * n) × Fin d.d₂) (Yb Yr : GL (Fin (n * d.c)) (Qp p)),
      (∀ γ ∈ localGaloisComap (j₀.comp (τ : Qb →+* Qb)) L' (τ⁻¹ • P₀), ∀ s t,
        (Yb * localPullbackRep (j₀.comp (τ : Qb →+* Qb)) B γ * Yb⁻¹).val s t =
          if ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _)) s).1 =
            ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _)) t).1
          then (LocalCharacterClusters.lchar (j₀.comp (τ : Qb →+* Qb))
              (productCosetRepresentatives σM' σ₂' (κ.symm ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _)) s).1)) θ γ : Qp p) *
            (localPullbackRep j₀ (cjR (d.σM ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _)) s).1.1) d.Z₀) γ).val
              ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _)) s).2
              ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _)) t).2
          else 0) ∧
      (∀ γ ∈ localGaloisComap (j₀.comp (τ : Qb →+* Qb)) L' (τ⁻¹ • P₀),
        (Yr⁻¹ * localPullbackRep (j₀.comp (τ : Qb →+* Qb)) (tn r W) γ * Yr).val =
          reindexedKronecker₂ (localPullbackRep j₀ r γ).val (dgL (fun z => LocalCharacterClusters.lchar (j₀.comp (τ : Qb →+* Qb)) (σ'' z) θ') γ).val) ∧
      PhiModuleTheory.P.Chr (localGaloisComap (j₀.comp (τ : Qb →+* Qb)) L' (τ⁻¹ • P₀))
        (fun z => LocalCharacterClusters.lchar (j₀.comp (τ : Qb →+* Qb)) (σ'' z) θ')
        (fun γ z => w.a' (((γ : Qp p →+* Qp p).comp (j₀.comp (τ : Qb →+* Qb))).comp (σ'' z : Qb →+* Qb))) ∧
      OrbitConnected (reindexedKronecker₂ J 1) (fun γ => Yb * localPullbackRep (j₀.comp (τ : Qb →+* Qb)) B γ * Yb⁻¹)
        (fun γ => Yr⁻¹ * localPullbackRep (j₀.comp (τ : Qb →+* Qb)) (tn r W) γ * Yr) := by
  classical
  obtain ⟨δ₁, δ₂, hδinv, hδdv, hgrid, j₁', j₂', hj₁', hj₂', hcl1, hcl2⟩ := w.grd P₀ hP₀ hp₀
  have fL0 : FiniteDimensional ℚ d.L := d.fdL.1.fd
  set j₁ := j₀.comp (τ : Qb →+* Qb) with hj₁def
  set P := τ⁻¹ • P₀ with hPdef
  have hj₁ : Ind j₁ P := RestrictionConjugate.ind_conj j₀ τ P₀ hj₀
  have hP : P.IsMaximal := RestrictionConjugate.max_inv τ hP₀
  have hp : (p : Zb) ∈ P := RestrictionConjugate.nat_mem_inv τ p hp₀
  set H' := localGaloisComap j₁ L' P with hH'def
  have o' : IsOpen (H' : Set (Γ p)) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj₁
  have hsp : ∀ γ ∈ H', res j₁ γ ∈ Gal M'' ∧ res j₁ γ ∈ Gal M' := fun γ hγ =>
    Subgroup.mem_inf.1 (spl P hP hp (Subgroup.mem_comap.1 hγ))
  have hle' : H' ≤ localGaloisComap j₀ d.L P₀ := by
    intro γ hγ
    have h1 := Subgroup.mem_comap.1 hγ
    obtain ⟨hd, hg⟩ := Subgroup.mem_inf.1 h1
    refine Subgroup.mem_comap.2 (Subgroup.mem_inf.2 ⟨?_, ?_⟩)
    · rw [KroneckerConjugationTensor.res_comp_inv j₀ τ γ]
      exact (RestrictionConjugate.mem_dec_inv τ _ P₀).1 hd
    · rw [KroneckerConjugationTensor.res_comp_inv j₀ τ γ]
      exact mul_mem (mul_mem hτ (Gal_anti hLL hg)) (inv_mem hτ)
  obtain ⟨κ, Yb, hκ, hBs⟩ := LocalKroneckerDecomposition.b_sharp d.representativesTower d.secondCosetRepresentatives d.le.1 d.le.2 d.galM hc1 hc2 cosetRepresentatives gal''
    (Gal_anti hMM) hBi hZp hZ₀ hMn d.rep₀ hτ j₀
  obtain ⟨Yr, hR⟩ := LocalKroneckerDecomposition.r_flat rpsW galW hWi d.repr hLL hτ j₀
  have rpsW0 : IsCosetRepresentativeSystem d.L d.M' d.σ' := ⟨fun i => (d.mem' i).1, d.reps'⟩
  obtain ⟨φ, hφ⟩ := RepresentativeMatching.match1 rpsW0 hc3 (Gal_anti (CharacterDataTowerLift.le_of_tower₄ d.secondTower)) hτ
  have hcomp : ∀ (γ : Γ p) (A : G), (((γ : Qp p →+* Qp p).comp j₁).comp (A : Qb →+* Qb)) =
      ((γ : Qp p →+* Qp p).comp j₀).comp ((τ * A : G) : Qb →+* Qb) := fun γ A => by ext x; rfl
  have wθl : ∀ x (γ : Γ p), w.aθ (((γ : Qp p →+* Qp p).comp j₁).comp (productCosetRepresentatives σM' σ₂' x : Qb →+* Qb)) =
      w.aθ (((γ : Qp p →+* Qp p).comp j₀).comp (productCosetRepresentatives d.σM d.σ₂ (κ x) : Qb →+* Qb)) := fun x γ => by
    rw [hcomp]; exact wt_shift w.inv _ (hκ x)
  have wη : ∀ z (γ : Γ p), w.a' (((γ : Qp p →+* Qp p).comp j₁).comp (σ'' z : Qb →+* Qb)) =
      w.a' (((γ : Qp p →+* Qp p).comp j₀).comp (d.σ' (φ z) : Qb →+* Qb)) := fun z γ => by
    rw [hcomp]; exact wt_shift w.inv' _ (hφ z)
  have lθ : ∀ x, Crys H' (ch1 (LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' x) θ)) ∧
      ∀ γ, HasHT H' (ch1 (LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' x) θ)) γ
        {w.aθ (((γ : Qp p →+* Qp p).comp j₁).comp (productCosetRepresentatives σM' σ₂' x : Qb →+* Qb))} := fun x => by
    rw [LocalCharacterClusters.ch1_lchar]
    exact LocalCharacterClusters.localChar_crystalline_conj hL hP hp (cosetRepresentatives.1 x) gal'' ((spl P hP hp).trans inf_le_left) θcr θdr hj₁
  have lη : ∀ z, Crys H' (ch1 (LocalCharacterClusters.lchar j₁ (σ'' z) θ')) ∧
      ∀ γ, HasHT H' (ch1 (LocalCharacterClusters.lchar j₁ (σ'' z) θ')) γ
        {w.a' (((γ : Qp p →+* Qp p).comp j₁).comp (σ'' z : Qb →+* Qb))} := fun z => by
    rw [LocalCharacterClusters.ch1_lchar]
    exact LocalCharacterClusters.localChar_crystalline_conj hL hP hp (rpsW.1 z) galW ((spl P hP hp).trans inf_le_right) θ'cr θ'dr hj₁
  have iθ : ∀ x, IsIntegralRepOn H' (ch1 (LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' x) θ)) := fun x => by
    rw [LocalCharacterClusters.ch1_lchar]; exact GoodStepChainRepresentative.integral_pullback₂ _ _ _
  have iη : ∀ z, IsIntegralRepOn H' (ch1 (LocalCharacterClusters.lchar j₁ (σ'' z) θ')) := fun z => by
    rw [LocalCharacterClusters.ch1_lchar]; exact GoodStepChainRepresentative.integral_pullback₂ _ _ _
  have chθ : ∀ i, CrystallineCharacterClusters H' (fun y => LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' (κ.symm (i, y))) θ)
      (fun y γ => w.aθ (((γ : Qp p →+* Qp p).comp j₀).comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb))) := by
    intro i
    refine LocalCharacterClusters.charClusters_of_separated hL le_rfl o' _ _ (fun y => ⟨(lθ _).1, iθ _, fun γ => ?_⟩) ?_
    · have := (lθ (κ.symm (i, y))).2 γ
      rwa [wθl, Equiv.apply_symm_apply] at this
    · obtain ⟨S, a1, a2, hi1, hi2, hS1, hS2, in1, in2⟩ := w.clθ P₀ hP₀ hp₀ i
      obtain ⟨g1, rfl⟩ := conj_of hTr hj₀ hi1
      obtain ⟨g2, rfl⟩ := conj_of hTr hj₀ hi2
      exact ⟨S, g1, g2, hS1, by convert hS2, in1, in2⟩
  have chη : CrystallineCharacterClusters H' (fun z => LocalCharacterClusters.lchar j₁ (σ'' z) θ')
      (fun z γ => w.a' (((γ : Qp p →+* Qp p).comp j₀).comp (d.σ' (φ z) : Qb →+* Qb))) := by
    refine LocalCharacterClusters.charClusters_of_separated hL le_rfl o' _ _ (fun z => ⟨(lη z).1, iη z, fun γ => ?_⟩) ?_
    · have := (lη z).2 γ
      rwa [wη] at this
    · obtain ⟨S, a1, a2, hi1, hi2, ⟨x1, hx1⟩, ⟨x2, hx2⟩, in1, in2⟩ := w.clη P₀ hP₀ hp₀
      obtain ⟨g1, rfl⟩ := conj_of hTr hj₀ hi1
      obtain ⟨g2, rfl⟩ := conj_of hTr hj₀ hi2
      refine ⟨Finset.univ.filter (fun z => φ z ∈ S), g1, g2, ⟨φ.symm x1, by simpa using hx1⟩,
        ⟨φ.symm x2, by simpa using hx2⟩, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact in1 _ hx _ hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact in2 _ hx _ hy
  have hsL : ∀ s ∈ localGaloisComap j₀ d.L P₀, res j₀ s ∈ Gal d.L := fun s hs =>
    (Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hs)).2
  have hδ0 : ∀ (δ : (Qb →+* Ql p) → ℤ), (∀ j, ∀ g ∈ Gal d.L, δ (j.comp (g : Qb →+* Qb)) = δ j) →
      ∀ γ, ∀ s ∈ localGaloisComap j₀ d.L P₀, δ (((γ * s : Γ p) : Qp p →+* Qp p).comp j₀) = δ ((γ : Qp p →+* Qp p).comp j₀) :=
    fun δ hδ γ s hs => by rw [comp_mul]; exact hδ _ _ (hsL s hs)
  obtain ⟨δc₁, cr1, in1, ht1⟩ := hLT (fun γ => δ₁ ((γ : Qp p →+* Qp p).comp j₀))
    (hδ0 δ₁ fun j g hg => (hδinv j g hg).1) (fun γ => (hδdv _).1)
  obtain ⟨δc₂, cr2, in2, ht2⟩ := hLT (fun γ => δ₂ ((γ : Qp p →+* Qp p).comp j₀))
    (hδ0 δ₂ fun j g hg => (hδinv j g hg).2) (fun γ => (hδdv _).2)
  have R1 := LocalCharacterClusters.restr hL hle' o' (ρ := ch1 δc₁)
  have R2 := LocalCharacterClusters.restr hL hle' o' (ρ := ch1 δc₂)
  have hnu : ∀ (γ : Γ p), (Finset.univ.val.map fun z =>
      w.a' (((γ : Qp p →+* Qp p).comp j₀).comp (d.σ' (φ z) : Qb →+* Qb))) = w.ν ((γ : Qp p →+* Qp p).comp j₀) := by
    intro γ
    rw [w.nu]
    exact InducedBasisNumbering.map_equiv φ (fun z => w.a' (((γ : Qp p →+* Qp p).comp j₀).comp (d.σ' z : Qb →+* Qb)))
  have hRel := hG w.G hGG w.even (Fin d.d₂) (Fin d.c) H'
    (fun i y => LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' (κ.symm (i, y))) θ)
    (fun i y γ => w.aθ (((γ : Qp p →+* Qp p).comp j₀).comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb)))
    (fun z => LocalCharacterClusters.lchar j₁ (σ'' z) θ')
    (fun z γ => w.a' (((γ : Qp p →+* Qp p).comp j₀).comp (d.σ' (φ z) : Qb →+* Qb)))
    (fun γ => δ₁ ((γ : Qp p →+* Qp p).comp j₀)) (fun γ => δ₂ ((γ : Qp p →+* Qp p).comp j₀)) δc₁ δc₂
    ((InducedDataNumbering.inducedDataNumbering₂ d).trans (Equiv.prodCongr κ (Equiv.refl _))) (Equiv.refl _)
    (fun γ => Yb * localPullbackRep j₁ B γ * Yb⁻¹) (fun γ => Yr⁻¹ * localPullbackRep j₁ (tn r W) γ * Yr) hle' o' chθ chη
    (fun γ s hs => ⟨hδ0 δ₁ (fun j g hg => (hδinv j g hg).1) γ s (hle' hs),
      hδ0 δ₂ (fun j g hg => (hδinv j g hg).2) γ s (hle' hs)⟩)
    ⟨R1.1 cr1, R1.2.2.2.2 in1, fun γ => R1.2.2.2.1 (hL.cris_dR _ _ _ cr1) γ _ (ht1 γ)⟩
    ⟨R2.1 cr2, R2.2.2.2.2 in2, fun γ => R2.2.2.2.1 (hL.cris_dR _ _ _ cr2) γ _ (ht2 γ)⟩
    (fun i γ => (hgrid _ (PullbackCompositeEmbedding.ind_comp γ hj₀)).1 i)
    (fun γ => by rw [hnu]; exact (hgrid _ (PullbackCompositeEmbedding.ind_comp γ hj₀)).2)
    (fun γ => by rw [hnu]; exact (w.wt _).2)
    (by
      obtain ⟨g1, rfl⟩ := conj_of hTr hj₀ hj₁'
      obtain ⟨g2, rfl⟩ := conj_of hTr hj₀ hj₂'
      exact ⟨g1, g2, hcl1, hcl2⟩)
    (fun γ hγ s t => by rw [hBs γ (hsp γ hγ).1 s t]; split_ifs <;> rfl) (fun γ hγ => hR γ (hsp γ hγ).2)
  exact ⟨κ, Yb, Yr, fun γ hγ s t => hBs γ (hsp γ hγ).1 s t, fun γ hγ => hR γ (hsp γ hγ).2,
    fun z => ⟨(lη z).1, (lη z).2⟩, hRel⟩

end LocalWeightShift
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace IntegralLocalCharacterConj
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

theorem integral_diagonalRep_localChar (H : Subgroup (Γ p)) (j : Qb →+* Ql p) {c : ℕ} (σ : Fin c → G) (θ : G → (Ol p)ˣ) :
    IsIntegralRepOn H (dgL fun z => LocalCharacterClusters.lchar j (σ z) θ) := fun g _ a b => by
  rw [TensorReindexEntries.diagonalRep_apply]
  split_ifs
  · exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (θ _).val.2
  · simp

theorem nice_conj (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {J : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (h : ConjugationStepCharacters.Nice J ρ) (e : ∀ g, ρ' g = X * ρ g * X⁻¹) (i' : ∀ H, IsIntegralRepOn H ρ') : ConjugationStepCharacters.Nice J ρ' := by
  obtain ⟨H, s, t, -⟩ := h
  have R := RestrictedTypeWeight.res1 hL X s.1.1 le_rfl (fun g _ => e g)
  exact ⟨H, R.1 s, R.2.2.1 J t, i' H⟩

theorem core_goal (hS : T.SemistableLocalLaws) (hL : T.HodgeTateDeRhamProperties p) (hR3 : T.RelationConjugationSumLaws p) (hTr : PadicHodge.T.Trans p) {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ}
    {μ : HodgeTateWeightFamily p} {n : ℕ} {r : Rep n (Ol p)} {b : Prop} (d : St4 ι K Y e μ r b) {dv : Ideal Zb → ℕ} (w : CharacterWeightData d dv)
    {P₀ : Ideal Zb} (hP₀ : P₀.IsMaximal) (hp₀ : (p : Zb) ∈ P₀) {j₀ : Qb →+* Ql p} (hj₀ : Ind j₀ P₀)
    {J : Matrix (Fin n) (Fin n) ℤ} {G₀ : ℕ}
    (hG : LocalCharacterClusters.LocalRelationConclusion p n d.D (2 * d.D) d.c (Fin (2 * n)) (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r)
      (fun i => localPullbackRep j₀ (cjR (d.σM i) d.Z₀)) J (fun γ => μ ((γ : Qp p →+* Qp p).comp j₀))
      (fun i γ => symPowerProductWeights₂ 0 d.a d.b' d.k (((γ : Qp p →+* Qp p).comp j₀).comp (d.σM i : Qb →+* Qb))) (w.u P₀) G₀)
    (hGG : G₀ ≤ w.G)
    (hLT : ∀ δ : Γ p → ℤ, (∀ γ, ∀ s ∈ localGaloisComap j₀ d.L P₀, δ (γ * s) = δ γ) → (∀ γ, (dv P₀ : ℤ) ∣ δ γ) →
      ∃ δc : Γ p → (Qp p)ˣ, Crys (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧ IsIntegralRepOn (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧
        ∀ γ, HasHT (localGaloisComap j₀ d.L P₀) (ch1 δc) γ {δ γ})
    {L' M'' M' Mn : Fld} [FiniteDimensional ℚ L'] {σM' : Fin (2 * n) → G} {σ₂' : Fin d.d₂ → G}
    {σ'' : Fin d.c → G} {eZ' : Fin d.D ≃ ∀ t, Fin (d.k t + 1)} {θ θ' : G → (Ol p)ˣ}
    {Z : Rep d.D (Ol p)} {B : Rep (n * d.c) (Ol p)} {W : Rep d.c (Ol p)}
    (hLL : d.L ≤ L') (hMM : d.M'' ≤ M'') (hMn : Gal M'' ≤ Gal Mn)
    (gal'' : GalOver L' M'') (galW : GalOver L' M') (cosetRepresentatives : IsCosetRepresentativeSystem L' M'' (productCosetRepresentatives σM' σ₂')) (rpsW : IsCosetRepresentativeSystem L' M' σ'')
    (spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L' P ≤ Gal M'' ⊓ Gal M')
    (hc1 : ∀ i, (d.σM i)⁻¹ * σM' i ∈ Gal d.M) (hc2 : ∀ y, (d.σ₂ y)⁻¹ * σ₂' y ∈ Gal d.M'')
    (hc3 : ∀ z, (d.σ' z)⁻¹ * σ'' z ∈ Gal d.M')
    (hZp : IsPrd (Gal M'') θ d.Yb d.k eZ' Z) (hZ₀ : IsPrd (Gal Mn) 1 d.Yb d.k eZ' d.Z₀)
    (hBi : IsInducedInBasis L' M'' (productCosetRepresentatives σM' σ₂') (InducedDataNumbering.inducedDataNumbering₂ d) Z B) (hWi : TensorProductLifting.IsInd L' M' σ'' θ' W)
    (θcr : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.D.cris 1 p M'' Q (c1 θ))
    (θdr : IsPotCrystallineWithWeights M'' (fun j => {w.aθ j}) (c1 θ))
    (θ'cr : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.D.cris 1 p M' Q (c1 θ'))
    (θ'dr : IsPotCrystallineWithWeights M' (fun j => {w.a' j}) (c1 θ')) (hsr : SSt (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r)) (htr : TyL J (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r))
    (hpX : ∀ i, IsWeilDelignePure ι (∑ t, (d.k t : ℤ) * d.w t) (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ (cjR (d.σM i) d.Z₀))) {wθ : ℤ}
    (θpu : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, Ind j Q →
      ∃ H ≤ localGaloisComap j M'' Q, IsWeilDelignePureZeroMonodromy ι wθ H (localPullbackRep j (c1 θ)))
    {τ : G} (hτ : τ ∈ Gal d.L) : PullbackCompositeEmbedding.IsLocallyConnectedSemistablePure ι (j₀.comp (τ : Qb →+* Qb)) B (tn r W) := by
  obtain ⟨κ, Yb, Yr, hBs, hR, hChr, hRel⟩ := LocalWeightShift.core_local hS hL hTr d w hP₀ hp₀ hj₀ hG hGG hLT hLL hMM hMn
    gal'' galW cosetRepresentatives rpsW spl hc1 hc2 hc3 hZp hZ₀ hBi hWi θcr θdr θ'cr θ'dr hτ
  obtain ⟨hN, hD, hRL, hPu, hBl, -, -⟩ := hS p
  have hW := PadicHodge.weilDeligneProperties_holds p
  set j₁ := j₀.comp (τ : Qb →+* Qb) with hj₁def
  set P := τ⁻¹ • P₀ with hPdef
  have hj₁ : Ind j₁ P := RestrictionConjugate.ind_conj j₀ τ P₀ hj₀
  have hP : P.IsMaximal := RestrictionConjugate.max_inv τ hP₀
  have hp : (p : Zb) ∈ P := RestrictionConjugate.nat_mem_inv τ p hp₀
  set H' := localGaloisComap j₁ L' P with hH'def
  have o' : IsOpen (H' : Set (Γ p)) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj₁
  have hle' : H' ≤ localGaloisComap j₀ d.L P₀ := by
    intro γ hγ
    have h1 := Subgroup.mem_comap.1 hγ
    obtain ⟨hd, hg⟩ := Subgroup.mem_inf.1 h1
    refine Subgroup.mem_comap.2 (Subgroup.mem_inf.2 ⟨?_, ?_⟩)
    · rw [KroneckerConjugationTensor.res_comp_inv j₀ τ γ]
      exact (RestrictionConjugate.mem_dec_inv τ _ P₀).1 hd
    · rw [KroneckerConjugationTensor.res_comp_inv j₀ τ γ]
      exact mul_mem (mul_mem hτ (Gal_anti hLL hg)) (inv_mem hτ)
  obtain ⟨sη, tη⟩ := RestrictedTypeWeight.semistable_and_type_zero_of_crystalline hN hW hD (TwistHodgeTateWeights.crystalline_diagonalRep hL o' hChr)
  have Rr := RestrictedTypeWeight.localConditions_restrict_subgroup (ρ := localPullbackRep j₀ r) hL o' hle'
  have T0 := TensorRepresentationFamily.semistable_and_type_tensorRepRight hL hN hD o' le_rfl sη tη (Rr.1 hsr) (Rr.2.2.1 J htr)
  rw [AttachedMonodromyNilpotent.kronecker_zero_eq_zero, add_zero] at T0
  have heqR : ∀ g ∈ H', (fun γ => Yr⁻¹ * localPullbackRep j₁ (tn r W) γ * Yr) g =
      1 * TensorRepresentationFamily.tensorRepRight (localPullbackRep j₀ r) (dgL fun z => LocalCharacterClusters.lchar j₁ (σ'' z) θ') g * 1⁻¹ := fun g hg => by
    simp only [one_mul, inv_one, mul_one]; exact Units.ext (hR g hg)
  have RR := RestrictedTypeWeight.res1 hL 1 o' le_rfl heqR
  have niceR : ConjugationStepCharacters.Nice (reindexedKronecker₂ J 1) (fun γ => Yr⁻¹ * localPullbackRep j₁ (tn r W) γ * Yr) :=
    ⟨H', RR.1 T0.1, RR.2.2.1 _ T0.2, fun g hg a b => by
      rw [hR g hg]
      exact TensorRepresentationFamily.norm_kro_le_one (GoodStepChainRepresentative.integral_pullback₂ j₀ r H' g hg) (integral_diagonalRep_localChar H' j₁ σ'' θ' g hg) a b⟩
  have hcj := hR3.cj _ _ _ _ Yr hRel
  have hcR : cjL Yr (fun γ => Yr⁻¹ * localPullbackRep j₁ (tn r W) γ * Yr) = localPullbackRep j₁ (tn r W) := by
    funext g; simp only [cjL]; group
  rw [hcR] at hcj
  have niceRR : ConjugationStepCharacters.Nice (reindexedKronecker₂ J 1) (localPullbackRep j₁ (tn r W)) :=
    nice_conj hL Yr niceR (fun g => by group) (fun H => GoodStepChainRepresentative.integral_pullback₂ _ _ H)
  obtain ⟨H3, s3, t3, i3⟩ := ConjugationStepCharacters.nice_rel hL hN niceRR (hRL.symm _ _ _ _ hcj)
  have eB1 : ∀ g ∈ H3, localPullbackRep j₁ B g = (Yr * Yb)⁻¹ * cjL Yr (fun γ => Yb * localPullbackRep j₁ B γ * Yb⁻¹) g *
      ((Yr * Yb)⁻¹)⁻¹ := fun g _ => by simp only [cjL]; group
  have RB := RestrictedTypeWeight.res1 hL (Yr * Yb)⁻¹ s3.1.1 le_rfl eB1
  have s1 := RB.1 s3
  have t1 := RB.2.2.1 _ t3
  have step := ConjugationStepCharacters.cstep hL s1 t1 (GoodStepChainRepresentative.integral_pullback₂ j₁ B H3) s3.1.1 (Yr * Yb) i3
    (fun g _ => by simp only [cjL]; group)
  have rel := step.trans hcj
  have hpx : ∀ x : Fin (2 * n) × Fin d.d₂, ∃ H ≤ localGaloisComap (j₁.comp (productCosetRepresentatives σM' σ₂' x : Qb →+* Qb)) M''
      ((productCosetRepresentatives σM' σ₂' x)⁻¹ • P), IsWeilDelignePureZeroMonodromy ι wθ H (localPullbackRep (j₁.comp (productCosetRepresentatives σM' σ₂' x : Qb →+* Qb)) (c1 θ)) :=
    fun x => θpu _ (RestrictionConjugate.max_inv _ hP) (RestrictionConjugate.nat_mem_inv _ p hp) _ (RestrictionConjugate.ind_conj j₁ _ P hj₁)
  choose Hx hHx using hpx
  have oHx : ∀ x, IsOpen (Hx x : Set (Γ p)) := fun x => by
    obtain ⟨r0, hw, -⟩ := (hHx x).2; exact hw.1.1
  set Hp : Subgroup (Γ p) := H' ⊓ ⨅ x, Hx x with hHp
  have oHp : IsOpen (Hp : Set (Γ p)) :=
    o'.inter (by
      show IsOpen ((⨅ x, Hx x : Subgroup (Γ p)) : Set (Γ p))
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite oHx)
  have hp1 : Hp ≤ H' := inf_le_left
  have hp2 : ∀ x, Hp ≤ Hx x := fun x => inf_le_right.trans (iInf_le _ x)
  have pθ : ∀ x, IsWeilDelignePureZeroMonodromy ι wθ Hp (ch1 (LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' x) θ)) := fun x => by
    have h := (hHx x).2
    rw [RestrictionConjugate.localPullback_comp_eq_conjRep, ← LocalCharacterClusters.ch1_lchar] at h
    exact (hPu.res ι wθ 1 (Hx x) Hp _ _ 1 1 oHp (fun g hg => by simpa using hp2 x hg)
      (fun g _ => by simp)).2.1 h
  have pX : ∀ i, IsWeilDelignePure ι (∑ t, (d.k t : ℤ) * d.w t) Hp (localPullbackRep j₀ (cjR (d.σM i) d.Z₀)) := fun i =>
    (hPu.res ι _ _ (localGaloisComap j₀ d.L P₀) Hp _ _ 1 1 oHp (fun g hg => by simpa using hle' (hp1 hg))
      (fun g _ => by simp)).1 (hpX i)
  have hblk : IsBlk (Hp : Set (Γ p)) (InducedDataNumbering.inducedDataNumbering₂ d)
      (fun x => CharacterTwistPurity.charTwist (LocalCharacterClusters.lchar j₁ (productCosetRepresentatives σM' σ₂' x) θ) (localPullbackRep j₀ (cjR (d.σM (κ x).1) d.Z₀)))
      (fun γ => Yb * localPullbackRep j₁ B γ * Yb⁻¹) := fun g hg s t => by
    rw [hBs g (hp1 hg) s t]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply, CharacterTwistPurity.charTwist_val, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  have pBs := (hBl _ _ _ Hp (InducedDataNumbering.inducedDataNumbering₂ d) _ _ oHp hblk).2.2.2.1 ι _ fun x =>
    CharacterTwistPurity.pure_charTwist hPu (pθ x) (pX _)
  have pB1 : IsWeilDelignePure ι _ Hp (localPullbackRep j₁ B) :=
    (hPu.res ι _ _ Hp Hp _ _ Yb⁻¹ 1 oHp (by simp) (fun g _ => by simp only [inv_one, one_mul, mul_one]; group)).1 pBs
  have o4 : IsOpen ((H3 ⊓ Hp : Subgroup (Γ p)) : Set (Γ p)) := s3.1.1.inter oHp
  have R4 := RestrictedTypeWeight.localConditions_restrict_subgroup (ρ := localPullbackRep j₁ B) hL o4 inf_le_left
  exact ⟨reindexedKronecker₂ J 1, H3 ⊓ Hp, _, R4.1 s1, R4.2.2.1 _ t1,
    (hPu.res ι _ _ Hp (H3 ⊓ Hp) _ _ 1 1 o4 (fun g hg => by simpa using hg.2) (fun g _ => by simp)).1 pB1, rel⟩

end IntegralLocalCharacterConj
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace PlaceRepresentativeData
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

theorem under_smul {k : Fld} [NumberField k] {Q : Ideal Zb} {h : G} (hh : h ∈ Gal k) :
    (h • Q).under (𝓞 k) = Q.under (𝓞 k) := by
  ext a
  simp only [Ideal.under, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : h⁻¹ • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a :=
    RingOfIntegers.ext (mem_Gal.1 (inv_mem hh) _ (a : k).2)
  rw [e]

theorem d_pos {s D : ℕ} {k : Fin s → ℕ} (e : Fin D ≃ ∀ t, Fin (k t + 1)) : 0 < D :=
  Fin.pos (e.symm fun _ => 0)

def HasRepresentativePlaceData {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {n : ℕ} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) (dv : Ideal Zb → ℕ) (G₀ : (Ideal Zb → Fin (2 * n) → ℤ) → ℕ) (P : Ideal Zb) : Prop :=
  ∃ (P₀ : Ideal Zb) (j₀ : Qb →+* Ql p) (τ : G) (J : Matrix (Fin n) (Fin n) ℤ), P₀.IsMaximal ∧ (p : Zb) ∈ P₀ ∧
    Ind j₀ P₀ ∧ τ ∈ Gal d.L ∧ τ⁻¹ • P₀ = P ∧ SSt (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r) ∧
    TyL J (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r) ∧
    (∀ i, IsWeilDelignePure ι (∑ t, (d.k t : ℤ) * d.w t) (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ (cjR (d.σM i) d.Z₀))) ∧
    (∀ δ : Γ p → ℤ, (∀ γ, ∀ s ∈ localGaloisComap j₀ d.L P₀, δ (γ * s) = δ γ) → (∀ γ, (dv P₀ : ℤ) ∣ δ γ) →
      ∃ δc : Γ p → (Qp p)ˣ, Crys (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧ IsIntegralRepOn (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧
        ∀ γ, HasHT (localGaloisComap j₀ d.L P₀) (ch1 δc) γ {δ γ}) ∧
    ∀ u : Ideal Zb → Fin (2 * n) → ℤ, ∃ G₁ ≤ G₀ u, LocalCharacterClusters.LocalRelationConclusion p n d.D (2 * d.D) d.c (Fin (2 * n))
      (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r) (fun i => localPullbackRep j₀ (cjR (d.σM i) d.Z₀)) J
      (fun γ => μ ((γ : Qp p →+* Qp p).comp j₀))
      (fun i γ => symPowerProductWeights₂ 0 d.a d.b' d.k (((γ : Qp p →+* Qp p).comp j₀).comp (d.σM i : Qb →+* Qb))) (u P₀) G₁

theorem g0_ex (hL : T.HodgeTateDeRhamProperties p) (hTr : PadicHodge.T.Trans p) (hLR : T.LocRel2 p) (hLT : T.ExistsCrystallineCharacter p) {ι : Ql p ≃+* ℂ}
    {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {n : ℕ} {r : Rep n (Ol p)} {b : Prop} (hn : 1 < n) (d : St4 ι K Y e μ r b) :
    ∃ (dv : Ideal Zb → ℕ) (G₀ : (Ideal Zb → Fin (2 * n) → ℤ) → ℕ), (∀ P, 0 < dv P) ∧
      (∀ P, ∀ g ∈ Gal d.L, dv (g • P) = dv P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasRepresentativePlaceData d dv G₀ P := by
  classical
  let _ := d.nL
  have fL : FiniteDimensional ℚ d.L := d.fdL.1.fd
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 d.L)) := {w | ((p : 𝓞 d.L)) ∈ w.asIdeal} with hSdef
  have hSf : S.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((p : 𝓞 d.L))}) (by simpa using hp0)).subset
      fun w hw => Ideal.dvd_span_singleton.2 hw
  have : Fintype S := hSf.fintype
  have hD0 : 0 < 2 * d.D * n := Nat.mul_pos (Nat.mul_pos two_pos (d_pos d.eZ)) (by omega)
  have key : ∀ w : S, ∃ (P₀ : Ideal Zb) (j₀ : Qb →+* Ql p) (J : Matrix (Fin n) (Fin n) ℤ) (dd : ℕ), 0 < dd ∧
      ((∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ P.under (𝓞 d.L) = w.1.asIdeal) →
        P₀.IsMaximal ∧ (p : Zb) ∈ P₀ ∧ P₀.under (𝓞 d.L) = w.1.asIdeal ∧ Ind j₀ P₀ ∧
        SSt (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r) ∧ TyL J (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r) ∧
        (∀ i, IsWeilDelignePure ι (∑ t, (d.k t : ℤ) * d.w t) (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ (cjR (d.σM i) d.Z₀))) ∧
        (∀ δ : Γ p → ℤ, (∀ γ, ∀ s ∈ localGaloisComap j₀ d.L P₀, δ (γ * s) = δ γ) → (∀ γ, (dd : ℤ) ∣ δ γ) →
          ∃ δc : Γ p → (Qp p)ˣ, Crys (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧ IsIntegralRepOn (localGaloisComap j₀ d.L P₀) (ch1 δc) ∧
            ∀ γ, HasHT (localGaloisComap j₀ d.L P₀) (ch1 δc) γ {δ γ}) ∧
        ∀ v : Fin (2 * n) → ℤ, ∃ G₁, LocalCharacterClusters.LocalRelationConclusion p n d.D (2 * d.D) d.c (Fin (2 * n))
          (localGaloisComap j₀ d.L P₀) (localPullbackRep j₀ r) (fun i => localPullbackRep j₀ (cjR (d.σM i) d.Z₀)) J
          (fun γ => μ ((γ : Qp p →+* Qp p).comp j₀))
          (fun i γ => symPowerProductWeights₂ 0 d.a d.b' d.k (((γ : Qp p →+* Qp p).comp j₀).comp (d.σM i : Qb →+* Qb))) v G₁) := by
    intro w
    by_cases hex : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ P.under (𝓞 d.L) = w.1.asIdeal
    · obtain ⟨P₀, hm, hp, hu⟩ := hex
      obtain ⟨j₀, hj⟩ := hTr.ex P₀ hm hp
      obtain ⟨J, JX, sr, ir, tr, hrk, hX⟩ := d.atp P₀ j₀ hm hp hj
      obtain ⟨dd, hdd, hLTd⟩ := hLT d.L P₀ j₀ fL hm hp hj
      have hdX : ∀ i, ∀ j, Ind j P₀ → DeR (localGaloisComap j d.L P₀) (localPullbackRep j (cjR (d.σM i) d.Z₀)) ∧
          HasHT (localGaloisComap j d.L P₀) (localPullbackRep j (cjR (d.σM i) d.Z₀)) 1
            ((fun j => symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))) j) := fun i j hj' => by
        obtain ⟨_, _, -, -, -, -, h⟩ := d.atp P₀ j hm hp hj'
        exact ⟨(h i).2.2.2.2.1, (h i).2.2.2.2.2⟩
      have hdd' : ((dd.toNat : ℕ) : ℤ) = dd := Int.toNat_of_nonneg hdd.le
      refine ⟨P₀, j₀, J, dd.toNat, by omega, fun _ => ⟨hm, hp, hu, hj, sr, tr, fun i => (hX i).2.2.2.1,
        fun δ h1 h2 => hLTd δ h1 (by rw [← hdd']; exact h2), fun v => ?_⟩⟩
      exact LocalCharacterClusters.exists_localRelationConclusion hLR v sr ir tr
        (fun γ => PullbackCompositeEmbedding.ht_all hL (fun j hj' => (d.dr P₀ hm hp).2 j hj') hj γ)
        (fun i => ⟨(hX i).1, (hX i).2.1, (hX i).2.2.1, fun γ => PullbackCompositeEmbedding.ht_all hL (hdX i) hj γ⟩) hD0 hrk
    · exact ⟨⊥, (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom, 0, 1, one_pos, fun h => (hex h).elim⟩
  choose P₀f j₀f Jf ddf hdd hfacts using key
  choose G1f hG1f using fun (w : S) (h : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧
    P.under (𝓞 d.L) = w.1.asIdeal) (v : Fin (2 * n) → ℤ) => (hfacts w h).2.2.2.2.2.2.2.2 v
  have wmem : ∀ P : Ideal Zb, (p : Zb) ∈ P → ((p : 𝓞 d.L)) ∈ P.under (𝓞 d.L) := fun P hp => by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
  have wne : ∀ P : Ideal Zb, (p : Zb) ∈ P → P.under (𝓞 d.L) ≠ ⊥ := fun P hp h => by
    have := wmem P hp
    rw [h, Ideal.mem_bot] at this
    exact hp0 (by exact_mod_cast this)
  let wOf : ∀ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P → S := fun P h =>
    ⟨⟨P.under (𝓞 d.L), (have := h.1.isPrime; inferInstance), wne P h.2⟩, wmem P h.2⟩
  have smulp : ∀ (g : G) {P : Ideal Zb}, (p : Zb) ∈ P → (p : Zb) ∈ g • P := fun g P h => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
    rw [this]; exact h
  refine ⟨fun P => if h : P.IsMaximal ∧ (p : Zb) ∈ P then ddf (wOf P h) else 1,
    fun u => Finset.univ.sup fun w : S => if h : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧
      P.under (𝓞 d.L) = w.1.asIdeal then G1f w h (u (P₀f w)) else 0, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs with h
    · exact hdd _
    · exact one_pos
  · intro P g hg
    have iff : (g • P).IsMaximal ∧ (p : Zb) ∈ g • P ↔ P.IsMaximal ∧ (p : Zb) ∈ P := by
      constructor
      · intro h
        have h1 := InducedDataNumbering.smul_max g⁻¹ h.1
        have h2 := smulp g⁻¹ h.2
        rw [inv_smul_smul] at h1 h2
        exact ⟨h1, h2⟩
      · intro h; exact ⟨InducedDataNumbering.smul_max g h.1, smulp g h.2⟩
    dsimp only
    by_cases h : P.IsMaximal ∧ (p : Zb) ∈ P
    · rw [dif_pos (iff.2 h), dif_pos h]
      congr 1
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (under_smul hg))
    · rw [dif_neg (mt iff.1 h), dif_neg h]
  · intro P hP hp
    set w := wOf P ⟨hP, hp⟩ with hwdef
    have hex : ∃ P' : Ideal Zb, P'.IsMaximal ∧ (p : Zb) ∈ P' ∧ P'.under (𝓞 d.L) = w.1.asIdeal := ⟨P, hP, hp, rfl⟩
    obtain ⟨hm0, hp0', hu0, hj0, sr, tr, hpX, hLTd, -⟩ := hfacts w hex
    have := hm0.isPrime
    have := hP.isPrime
    obtain ⟨g, hg, hPg⟩ := CharactersWithLocalConditions.trans_primes d.L (P₀f w) P hu0
    have hw0 : wOf (P₀f w) ⟨hm0, hp0'⟩ = w := Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext hu0)
    refine ⟨P₀f w, j₀f w, g⁻¹, Jf w, hm0, hp0', hj0, inv_mem hg, by rw [inv_inv, hPg], sr, tr, hpX, ?_,
      fun u => ⟨G1f w hex (u (P₀f w)), ?_, hG1f w hex (u (P₀f w))⟩⟩
    · intro δ h1 h2
      refine hLTd δ h1 fun γ => ?_
      have := h2 γ
      dsimp only at this
      rw [dif_pos ⟨hm0, hp0'⟩, hw0] at this
      exact this
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun w : S => if h : ∃ P : Ideal Zb, P.IsMaximal ∧
        (p : Zb) ∈ P ∧ P.under (𝓞 d.L) = w.1.asIdeal then G1f w h (u (P₀f w)) else 0) (Finset.mem_univ w))
      rw [dif_pos hex]

end PlaceRepresentativeData
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F PadicHodge PH

theorem fh5 : T.WeightsAndCharactersStep := by
  intro hH hWC hBc _hRT hS hQ hZ hJ hP hMX hCP hTr hTow hLTC hLL hLR p n _ ι K Y e μ r b hn hK hAv hreg d
  obtain ⟨hLR2, hR3⟩ := hLR p
  obtain ⟨dv, G₀, hdv, hdvi, hrep⟩ := PlaceRepresentativeData.g0_ex (hLL p) (hTr p) hLR2 (hLTC p) hn d
  obtain ⟨w, hGw⟩ := hWC p n ι K Y e μ r b d dv G₀ hn hreg hdv hdvi
  let _ := d.nM''
  let _ := d.nM'
  have splM'' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl d.M'' P := fun P hP hp =>
    CharacterDataTowerLift.spl_up (d.le.1.trans d.le.2) (d.spl P hP hp).1 ((d.spl P hP hp).2.trans inf_le_left)
  have splM' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl d.M' P := fun P hP hp =>
    CharacterDataTowerLift.spl_up (CharacterDataTowerLift.le_of_tower₄ d.secondTower) (d.spl P hP hp).1 ((d.spl P hP hp).2.trans inf_le_right)
  obtain ⟨θ, χ, N, aθ, pθ, cθ, fN, twθ⟩ := hH.chr0 p ι d.M'' w.wθ w.aθ d.fdM splM'' w.weightsAdmissible
  obtain ⟨θ', χ', N', aθ', pθ', cθ', fN', twθ'⟩ :=
    hH.chr0 p ι d.M' (AutomorphyLifting.E.hf (n * d.c) - e) w.a' d.fd' splM' w.weight_admissible
  have fNN : FiniteDimensional ℚ ↥((N ⊔ N' : Fld)) := by
    have := fN; have := fN'; exact IntermediateField.finiteDimensional_sup N N'
  obtain ⟨d', w', hs, hD, h₂, hLL', hMM', hM'M', hc, twL, twM'', twM', hY, hZ₀, hc1, hc2, hc3, hu, haθ, ha',
    hwθ, hG, hloc⟩ := hBc hTow hH.bcx p n ι K Y e μ r b d dv w (N ⊔ N') hn hAv fNN
  let _ := d'.nM''
  let _ := d'.nM'
  have hloc'' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc d'.M'' P ≤ Gal N := fun P hP hp =>
    (CrystallineTensorStep.loc_mono (d'.le.1.trans d'.le.2)).trans
      ((hloc P hP hp).trans (IntermediateField.fixingSubgroup_antitone le_sup_left))
  have hloc' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc d'.M' P ≤ Gal N' := fun P hP hp =>
    (CrystallineTensorStep.loc_mono (CharacterDataTowerLift.le_of_tower₄ d'.secondTower)).trans
      ((hloc P hP hp).trans (IntermediateField.fixingSubgroup_antitone le_sup_right))
  obtain ⟨χ₁, cP⟩ := CharacterDataTowerLift.exists_towerCharacterProperties hH hCP d.fdM d'.fdM twM'' aθ pθ cθ twθ hloc''
  obtain ⟨χ₂, cP'⟩ := CharacterDataTowerLift.exists_towerCharacterProperties hH hCP d.fd' d'.fd' twM' aθ' pθ' cθ' twθ' hloc'
  obtain ⟨q0, q1, q2, q3, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63, q64, q65, q66, q67, q68, q69⟩ := d'
  change q15 = d.s at hs
  change q7 = d.D at hD
  change q8 = d.d₂ at h₂
  change q9 = d.c at hc
  subst hs hD h₂ hc
  obtain rfl : q24 = d.Z₀ := eq_of_heq hZ₀
  obtain rfl : q16 = d.Yb := funext fun t => (hY t).1
  obtain rfl : q22 = d.k := funext fun t => (hY t).2.1
  obtain rfl : q19 = d.a := funext fun t => (hY t).2.2.1
  obtain rfl : q20 = d.b' := funext fun t => (hY t).2.2.2.1
  obtain rfl : q18 = d.w := funext fun t => (hY t).2.2.2.2
  have fL₁ : FiniteDimensional ℚ q0 := q25.1.fd
  have fM₁ : FiniteDimensional ℚ q2 := q26.1.fd
  have fW₁ : FiniteDimensional ℚ q3 := q54.1.fd
  have hLM₁ : q0 ≤ q2 := q27.1.trans q27.2
  have hLW₁ : q0 ≤ q3 := CharacterDataTowerLift.le_of_tower₄ q55
  have cosetRepresentatives : IsCosetRepresentativeSystem q0 q2 (productCosetRepresentatives q12 q13) := EmbeddingIndexInjective.cosetRepresentatives_prod q27.1 q27.2 q32 q33
  have rpsW : IsCosetRepresentativeSystem q0 q3 q14 := ⟨fun i => (q57 i).1, q58⟩
  have galW : GalOver q0 q3 := InducedBasisNumbering.galOver_of q56 hLW₁
  have hYM : ∀ t, IsRep (Gal q2) (d.Yb t) := fun t => AutomorphyLiftingStatement.IsRep.mono (q35 t) (Gal_anti q27.2)
  obtain ⟨⟨Z, hZp, hZr, B, hBi, hBr⟩, -⟩ := hH.productAndInducedReps p d.s d.D (n * d.c) d.c q0 q2 (Fin (2 * n) × Fin d.d₂)
    (productCosetRepresentatives q12 q13) θ d.Yb d.k q23 (InducedDataNumbering.inducedDataNumbering₂ d) q14 fL₁ hLM₁ fM₁ cosetRepresentatives cP.rep hYM
  obtain ⟨-, hW⟩ := hH.productAndInducedReps p 0 1 (d.c * 1) d.c q0 q3 (Fin d.c) q14 θ' Fin.elim0 (fun t => Fin.elim0 t)
    (Equiv.ofUnique _ _) finProdFinEquiv.symm q14 fL₁ hLW₁ fW₁ rpsW cP'.rep (fun t => Fin.elim0 t)
  obtain ⟨W, hWi, hWr⟩ := hW rpsW
  have hPu : T.PurityLaws p := (hS p).2.2.2.1
  have θpu : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, Ind j Q →
      ∃ H ≤ localGaloisComap j q2 Q, IsWeilDelignePureZeroMonodromy ι w.wθ H (localPullbackRep j (c1 θ)) := fun Q hQ hq j hj =>
    hMX p 1 ι q2 w.wθ (fun j => {w.aθ j}) (c1 θ) χ₁ one_pos q26 cP.aut (WeightFamilyOverP.irr_one _ _) Q hQ hq
      (cP.sph Q hQ hq) j hj
  have hrel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P B (tn r W) := by
    intro P hP hp j hj
    obtain ⟨P₀, j₀, τ, J, hm0, hp0, hj0, hτ, hτP, sr, tr, hpX, hLTd, hG1⟩ := hrep P hP hp
    obtain ⟨G₁, hG₁le, hLRB⟩ := hG1 w.u
    have goal := IntegralLocalCharacterConj.core_goal hS (hLL p) hR3 (hTr p) d w hm0 hp0 hj0 hLRB (hG₁le.trans hGw) hLTd
      hLL' hMM' (Gal_anti q27.2) q30 galW cosetRepresentatives rpsW (fun P hP hp => (q52 P hP hp).2) hc1 (fun y => hc2 y)
      (fun z => hc3 z z rfl) hZp q49 hBi hWi cP.cris cP.pcr cP'.cris cP'.pcr sr tr hpX θpu hτ
    have hind : Ind (j₀.comp (τ : Qb →+* Qb)) P := by
      rw [← hτP]; exact RestrictionConjugate.ind_conj j₀ τ P₀ hj0
    obtain ⟨γ, rfl⟩ := LocalWeightShift.conj_of (hTr p) hind hj
    exact PullbackCompositeEmbedding.goal_comp (hLL p) hR3 hPu γ goal
  exact InducedDataNumbering.dat2_of hH hQ hZ hJ hP hn hreg _ w' θ θ' (by rw [haθ, hwθ]; exact ⟨χ₁, cP⟩)
    (by rw [ha']; exact ⟨χ₂, cP'⟩) Z B W hZp hZr hBi hBr hWi hWr hrel

end SemistableCompatibility

end
end
