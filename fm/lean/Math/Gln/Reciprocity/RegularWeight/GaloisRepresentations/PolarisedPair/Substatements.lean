import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.PolarisedWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace GrothendieckMonodromyStatements
variable {p n : ℕ} [Fact p.Prime]

def DualUnip : Prop := ∀ (p n : ℕ) [Fact p.Prime] (u : GL (Fin n) (Ql p)), IsNilpotent (u.val - 1) →
  ∃ Y : GL (Fin n) (Ql p), Y.val * (u⁻¹).valᵀ = u.val * Y.val
def GrothendieckMonodromyUnipotent : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ (N : Fld) (τ : G), FiniteDimensional ℚ N ∧
    τ ∈ Ine P ⊓ Gal K ⊓ Gal N ∧ IsNilpotent ((gen r τ).val - 1) ∧
    ∀ Y : GL (Fin n) (Ql p), Y.val * ((gen r τ)⁻¹).valᵀ = (gen r τ).val * Y.val →
      ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, Y.val * ((gen r g)⁻¹).valᵀ = (gen r g).val * Y.val

def RegularPotCrystallineDictionary : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n) (r : Rep n (Ol p)),
  1 < n → Fd K → RegularReciprocity.St.RegGeom .pcr K μ ρ → RegularReciprocity.St.IrrInf K ρ → IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) →
  AutomorphyLifting.UnrAe K r ∧ IsPotCrystallineWithWeights K μ r ∧ DworkFamily.IsRegularHodgeTate n μ ∧ IsIrreducibleOnCyclotomicTower K r
def PolarisedClassCrystalline : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
  (r : Rep n (Ol p)), 1 < n → Fd K → RegularReciprocity.St.RegGeom .pcr K μ ρ → RegularReciprocity.St.IrrInf K ρ → RegularReciprocity.clsPol p n ι μ K ρ →
  IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) μ ∧ IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r
def PureSymmetricMonodromyClass : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
  (r : Rep n (Ol p)), 1 < n → Fd K → RegularReciprocity.St.RegGeom .pcr K μ ρ → RegularReciprocity.St.IrrInf K ρ → RegularReciprocity.clsSym p n ι μ K ρ →
  IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → ∃ e : ℤ, AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ ∧ ConjugateMonodromyAgrees K r
end GrothendieckMonodromyStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace RegularCrystallineDictionary
open GrothendieckMonodromyStatements

theorem irrInf_iso {p n : ℕ} [Fact p.Prime] {K : Fld} {ρ ρ' : DworkFamily.St.Rep p n} (X : GL (Fin n) (Ql p))
    (hX : ∀ g ∈ Gal K, ρ' g = X * ρ g * X⁻¹) (h : RegularReciprocity.St.IrrInf K ρ) : RegularReciprocity.St.IrrInf K ρ' := by
  intro V hV
  have c : ∀ g ∈ Gal K, X.val * (ρ g).val = (ρ' g).val * X.val := by
    intro g hg; rw [hX g hg]; simp [Matrix.mul_assoc]
  rcases h (V.comap (Matrix.mulVecLin X.val)) (fun g hg he v hv => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, c g hg, ← Matrix.mulVec_mulVec]
      exact hV g hg he _ hv) with h0 | h1
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    have m : (X⁻¹).val *ᵥ w ∈ V.comap (Matrix.mulVecLin X.val) := by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hw
    rw [h0, Submodule.mem_bot] at m
    have e := congrArg (X.val *ᵥ ·) m
    simpa [Matrix.mulVec_mulVec] using e
  · right
    rw [eq_top_iff]
    intro w _
    have m : (X⁻¹).val *ᵥ w ∈ V.comap (Matrix.mulVecLin X.val) := h1 ▸ Submodule.mem_top
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at m
    exact m

theorem geoCr : RegularPotCrystallineDictionary := by
  intro T p n _ μ K ρ r hn hK hreg hirr hr hiso
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨b1, -⟩ := T.brG p n K fK
  obtain ⟨X, hX⟩ := hiso
  have hG : RegularReciprocity.Geo .pcr K μ (gen r) :=
    T.win.hodge.iso p n .pcr K μ ρ (gen r) fK ⟨X, hX⟩ (RegularReciprocity.regGeom_iff.1 hreg).1
  obtain ⟨-, hu, hpc, -⟩ := ((b1 r).2.2.2.2.2.2.2.2.1 μ).2 hG
  exact ⟨hu, hpc, fun j => hreg.reg j, ((b1 r).2.2.2.2.1 (by omega) hr).2 (irrInf_iso X hX hirr)⟩
end RegularCrystallineDictionary
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace PolarisationIsoInvariance
open GrothendieckMonodromyStatements
variable {p n : ℕ} [Fact p.Prime]

theorem det_ne (Y : GL (Fin n) (Ql p)) : Y.val.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det Y.inv_mul
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem complexConj_mul_self₄ {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, h⟩ := hc
  exact AlgEquiv.ext fun x => φ.injective (by rw [AlgEquiv.mul_apply, h, h, Complex.conj_conj, AlgEquiv.one_apply])

theorem polarised_of_conj {K : Fld} (hK : Fd K) {ρ ρ' : DworkFamily.St.Rep p n} (X : GL (Fin n) (Ql p))
    (hX : ∀ g ∈ Gal K, ρ' g = X * ρ g * X⁻¹) (h : RegularReciprocity.IsSymmetricPairingPolarised K ρ) : RegularReciprocity.IsSymmetricPairingPolarised K ρ' := by
  intro c hc
  obtain ⟨J, s, hJ⟩ := h c hc
  have hc' : AutomorphicRepresentationsGL.IsCx c := by obtain ⟨φ, e⟩ := hc; exact ⟨φ, fun z => by rw [e z]; rfl⟩
  have a2 : X⁻¹.val * X.val = 1 := X.inv_mul
  have a2t : X.valᵀ * X⁻¹.valᵀ = 1 := by rw [← Matrix.transpose_mul, a2, Matrix.transpose_one]
  have d : (X⁻¹.valᵀ * J.val * X⁻¹.val).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (det_ne _) (det_ne _)) (det_ne _)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, ?_, fun g hg => ?_⟩
  · show (X⁻¹.valᵀ * J.val * X⁻¹.val)ᵀ = X⁻¹.valᵀ * J.val * X⁻¹.val
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s, Matrix.mul_assoc]
  · show (ρ' g).valᵀ * (X⁻¹.valᵀ * J.val * X⁻¹.val) * (ρ' (c * g * c)).val = _ • (X⁻¹.valᵀ * J.val * X⁻¹.val)
    have e := hJ g hg
    rw [hX g hg, hX _ (IsomorphismInvariance.conj_mem hK hc' hg)]
    simp only [Units.val_mul, Matrix.transpose_mul]
    set a := (ρ g).val
    set b := (ρ (c * g * c)).val
    have : X⁻¹.valᵀ * (aᵀ * X.valᵀ) * (X⁻¹.valᵀ * J.val * X⁻¹.val) * (X.val * b * X⁻¹.val) =
        X⁻¹.valᵀ * (aᵀ * J.val * b) * X⁻¹.val := by
      calc _ = X⁻¹.valᵀ * aᵀ * (X.valᵀ * X⁻¹.valᵀ) * J.val * (X⁻¹.val * X.val) * b * X⁻¹.val := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [a2, a2t]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [this, e]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
end PolarisationIsoInvariance
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace CrystallinePolarisedWeights
open GrothendieckMonodromyStatements PolarisationIsoInvariance
variable {p n : ℕ} [Fact p.Prime]

theorem conjSelfDual_of_isSymmetricallyPolarised {K : Fld} {r : Rep n (Ol p)} (h : IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r) : UnitarySimilitudeShimura.IsConjugateSelfDual K r := by
  intro c hc
  obtain ⟨J, -, hd, hJ⟩ := (IsomorphismInvariance.pol_iff K _ r).1 h c hc
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hd
  have hJJi : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hu
  have hJiJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hu
  have di : (J⁻¹).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hJJi
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (complexConj_mul_self₄ hc)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ di, fun g hg => ?_⟩
  show eps p g ^ (n - 1) • ((gen r (c * g * c⁻¹)).val * J⁻¹ * (gen r g).valᵀ) = J⁻¹
  rw [ci]
  set A := (gen r g).val
  set B := (gen r (c * g * c)).val
  set M := ((gen r g)⁻¹).valᵀ
  have hMA : M * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have e0 := hJ g hg
  have e1 : J⁻¹ * M * (Aᵀ * J * B) = B := by
    calc J⁻¹ * M * (Aᵀ * J * B) = J⁻¹ * (M * Aᵀ) * J * B := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hMA, Matrix.mul_one, hJiJ, Matrix.one_mul]
  have hB : eps p g ^ AutomorphyLifting.E.hf n • B = J⁻¹ * M * J := by
    rw [← e1, ← Matrix.mul_smul, e0]
  have hz : eps p g ^ (n - 1) = eps p g ^ AutomorphyLifting.E.hf n := (zpow_natCast _ _).symm
  rw [hz, ← Matrix.smul_mul, ← Matrix.smul_mul, hB]
  calc J⁻¹ * M * J * J⁻¹ * Aᵀ = J⁻¹ * M * (J * J⁻¹) * Aᵀ := by simp only [Matrix.mul_assoc]
    _ = J⁻¹ := by rw [hJJi, Matrix.mul_one, Matrix.mul_assoc, hMA, Matrix.mul_one]

theorem wPolCr : PolarisedClassCrystalline := by
  intro T p n _ ι μ K ρ r hn hK hreg hirr hcls hr hiso
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨b1, -⟩ := T.brG p n K fK
  obtain ⟨-, hpc, -, -⟩ := RegularCrystallineDictionary.geoCr T p n μ K ρ r hn hK hreg hirr hr hiso
  obtain ⟨X, hX⟩ := hiso
  have hP0 : RegularReciprocity.IsSymmetricPairingPolarised K (gen r) := polarised_of_conj hK X hX hcls
  have hps : IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r := ((b1 r).2.2.2.2.2.2.1).2 hP0
  have hirr' : Irr (Gal K) (gen r) := ((b1 r).2.2.1).2 fun V hV =>
    RegularCrystallineDictionary.irrInf_iso X hX hirr V fun g hg _ v hv => hV g hg v hv
  haveI := fK
  haveI : NumberField K := ⟨⟩
  have hpl := PolarisedDeformation.kc.pol_of hK.1 hr (conjSelfDual_of_isSymmetricallyPolarised hps)
  exact ⟨AutomorphyLifting.X.wtEx p n K r μ (by omega) hK.1 hr hirr' hpl fun P hP hp => (hpc P hP hp).2, hps⟩
end CrystallinePolarisedWeights
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace CrystallineSymmetricMonodromy
open GrothendieckMonodromyStatements
variable {p n : ℕ} [Fact p.Prime]

theorem conjugateMonodromyAgrees_of_conj {K : Fld} (hK : Fd K) {ρ : DworkFamily.St.Rep p n} {r : Rep n (Ol p)} (Y : GL (Fin n) (Ql p))
    (hY : ∀ g ∈ Gal K, gen r g = Y * ρ g * Y⁻¹) (h : RegularReciprocity.St.SymMon K ρ) : ConjugateMonodromyAgrees K r := by
  intro c hc P hP hp
  have hcx : AutomorphicRepresentationsGL.IsCx c := hc
  obtain ⟨L, -, fL, X, hX⟩ := h c (by obtain ⟨φ, e⟩ := hc; exact ⟨φ, fun z => by rw [e z]; rfl⟩) P hP hp
  refine ⟨L, (Y * X * Y⁻¹)⁻¹, fL, fun g hg => ?_⟩
  have gI : g ∈ Ine P := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).1
  have gK : g ∈ Gal K := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).2
  have gL : g ∈ Gal L := (Subgroup.mem_inf.1 hg).2
  show gen r g = _ * gen r (c * g * c) * _
  rw [hY _ (IsomorphismInvariance.conj_mem hK hcx gK), hX g (Subgroup.mem_inf.2 ⟨gI, gL⟩), hY g gK]
  group

theorem wOk_of (T : SharedTransferHypotheses) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {K : Fld} (hK : Fd K) {ρ : DworkFamily.St.Rep p n}
    (hG : RegularReciprocity.Geo .pcr K μ ρ) {w : ℤ} (hw : ∀ j j' : Qb →+* Ql p, (∀ x, ι (j' x) = star (ι (j x))) →
      μ j' = (μ j).map (w - ·)) : AutomorphyLifting.X.IsConjugateSymmetricWeights K w μ := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have up : ∀ τ : Qb →+* Ql p, ∀ g ∈ Gal K, μ (τ.comp (g : Qb →+* Qb)) = μ τ := fun τ g hg =>
    (T.win.hodge.uniq p n .pcr .pcr K μ μ ρ fK hG hG).2 _ τ fun x hx => by
      show τ (g x) = τ x
      rw [mem_Gal.1 hg x hx]
  intro τ
  refine ⟨up τ, fun s hs hs' => ?_⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (ι.toRingHom.comp τ)
  have cm := hK.1
  have hcK : c ∉ Gal K := cm.cx c ⟨_, hc⟩
  have hcF : c ∈ Gal (kp K) := PolarisedDeformation.kb.conj_mem ⟨_, hc⟩
  have hh : c⁻¹ * s ∈ Gal K := cm.two _ (inv_mem hcF) _ hs (fun h => hcK (inv_mem_iff.1 h)) hs'
  have e : τ.comp (s : Qb →+* Qb) = (τ.comp (c : Qb →+* Qb)).comp ((c⁻¹ * s : G) : Qb →+* Qb) := by
    ext x
    show τ (s x) = τ (c ((c⁻¹ * s) x))
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply c c⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
  rw [e, up _ _ hh]
  exact hw τ _ fun x => by simpa using hc x

theorem wSymCr : PureSymmetricMonodromyClass := by
  intro T p n _ ι μ K ρ r hn hK hreg hirr hcls hr hiso
  obtain ⟨⟨w, hw⟩, hsm⟩ := hcls
  obtain ⟨Y, hY⟩ := hiso
  exact ⟨w, wOk_of T hK (RegularReciprocity.regGeom_iff.1 hreg).1 hw, conjugateMonodromyAgrees_of_conj hK Y hY hsm⟩
end CrystallineSymmetricMonodromy
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace TowerKeepingPolarisation
variable {p n : ℕ} [Fact p.Prime]

theorem exists_tower_keeping_pair (T : SharedTransferHypotheses) {K : Fld} {S S' : Rep n (Ol p)} (hK : Fd K) (hS : IsRep (Gal K) S)
    (hS' : IsRep (Gal K) S') : ∃ (L : Fld) (_ : NumberField L), K ≤ L ∧ FieldTower₃ K L ∧ Fd L ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p n L ∧
      FramedDeformation.IsBracketStable.Keeps K L S S' := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨Y, av, -⟩ := T.avoidFieldsTransfer.1 K K hK fK
  have reps : ∀ b : Bool, IsRep (Gal K) (bif b then S else S') := by
    intro b; cases b
    · exact hS'
    · exact hS
  obtain ⟨Y₀, av₀, -, keep⟩ := T.frattiniAvoidField₂ p K Bool (fun _ => n) (fun b => bif b then S else S') Y hK reps av.fin
  obtain ⟨L, twr, -, dj, bf, -⟩ := (AutomorphyLifting.T.bfF (PolarisedDeformation.K.fl AutomorphicTensorProduct.quad') p n K Fact.out).2.2 Y₀ hK av₀.fin av₀.gal
  have fL : FiniteDimensional ℚ L := bf.fd.1.fd
  have nf : NumberField L := ⟨⟩
  have hKL : K ≤ L := DworkFamily.BrauerDescentCMFields.le_of_tower₁₃ twr
  refine ⟨L, nf, hKL, twr, bf.fd, bf, fun g hg => ?_⟩
  obtain ⟨h, hh, he, -, hρ⟩ := keep L hKL fL dj g hg
  exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩

theorem polarised_pair_of_tower_keeps {K L : Fld} {S S' : Rep n (Ol p)} (hS : IsRep (Gal K) S) (hS' : IsRep (Gal K) S')
    (unr : AutomorphyLifting.UnrAe K S) (cg : ResiduallyCongruentWithPairings True K (AutomorphyLifting.E.hf n) S S') (span : RegularElementsSpan₂ K S S')
    (off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P S S' ∧ IsPotentiallyGenericAt K P S') (hKL : K ≤ L)
    (fdL : FiniteDimensional ℚ L) (kp : FramedDeformation.IsBracketStable.Keeps K L S S') : FramedDeformation.PolarisedHypothesesAwayFromEll L S S' := by
  have hLK : Gal L ≤ Gal K := AutomorphicRepresentationsGL.gal_anti hKL
  obtain ⟨c, X, X', cc, ip, ip', hres⟩ := cg.2 trivial
  refine ⟨FramedDeformation.RepresentationMonotone.rep_mono hS hLK, FramedDeformation.RepresentationMonotone.rep_mono hS' hLK, ?_, fun g hg => cg.1 g (hLK hg),
    ⟨c, X⁻¹, X'⁻¹, cc, FramedDeformation.InversePolarization.isSymmetricPerfectPairing_inv hLK ip, FramedDeformation.InversePolarization.isSymmetricPerfectPairing_inv hLK ip', fun i j => by
      exact FramedDeformation.InversePolarization.close_inv hres i j⟩, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := unr
    exact ⟨B, fun P hP hO g hg => hB P hP hO g
      (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hLK (Subgroup.mem_inf.1 hg).2⟩)⟩
  · rw [eq_top_iff, ← span.1]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨⟨hgK, he⟩, hsep⟩, rfl⟩
    obtain ⟨h, hL, heps, hR, hR'⟩ := kp g hgK
    refine ⟨h, ⟨FramedDeformation.CyclotomicMembership.mem_cyclotomicTowerGroup hL (heps.trans he), ?_⟩, ?_⟩
    · simp only [gen, hR']; exact hsep
    · simp only [gen, hR]
  · rw [eq_top_iff, ← span.2]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨⟨hgK, he⟩, hsep⟩, rfl⟩
    obtain ⟨h, hL, heps, hR, hR'⟩ := kp g hgK
    refine ⟨h, ⟨FramedDeformation.CyclotomicMembership.mem_cyclotomicTowerGroup hL (heps.trans he), ?_⟩, ?_⟩
    · simp only [gen, hR']; exact hsep
    · simp only [gen, hR']
  · intro P hP hl
    obtain ⟨hM, hG⟩ := off P hP hl
    refine ⟨?_, fun N fN T hT => ?_⟩
    · obtain ⟨N, X, fN, hX⟩ := hM
      refine ⟨X, N, fN, fun g hg => ?_⟩
      obtain ⟨h1, hN⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨hI, hLg⟩ := Subgroup.mem_inf.1 h1
      have e := hX g (Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hI, hLK hLg⟩, hN⟩)
      rw [e]
      simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    · have := fN
      have := fdL
      refine hG (N ⊔ L) T inferInstance fun g hg => hT g ?_
      obtain ⟨hloc, hNL⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨hD, -⟩ := Subgroup.mem_inf.1 hloc
      exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hD, AutomorphicRepresentationsGL.gal_anti le_sup_right hNL⟩,
        AutomorphicRepresentationsGL.gal_anti le_sup_left hNL⟩
end TowerKeepingPolarisation
end DeRhamReciprocity
end
end
