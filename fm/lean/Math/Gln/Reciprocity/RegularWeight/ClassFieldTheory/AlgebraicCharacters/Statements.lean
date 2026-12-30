import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.WeakTensorSupports
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.PrescribedNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.NumberFields.Towers.InertCyclicStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinFormalism
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity

def Hyp : Prop := AutomorphicTransferInputs₂ ∧ BrG ∧ AutomorphicNotionsComparison ∧ AutPol ∧ AutomorphyLifting.E.GaloisRepresentationExistsEveryRank ∧ AutomorphyLifting.E.At ∧ PolarisedDeformation.K.Fl ∧ PolarisedDeformation.K.Up ∧ PolarisedDeformation.K.Lo ∧ PolarisedDeformation.K.Kill ∧
  AutomorphyLifting.T.Tow ∧ WeilDeligneTheory.CMCharacterExistence ∧ (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.Trans p) ∧ BcX

def CharacterPurityAwayFromP : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ), Fd K → ∀ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ChW ι K P θ e

def DeRhamCharacterAutomorphic : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ), Fd K →
  IsRep (Gal K) (c1 θ) → AutomorphyLifting.UnrAe K (c1 θ) → IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) → IsPolarisedOnTraces K e (c1 θ) →
    ∃ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ

def GaloisCharacterExists : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ), Fd K → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K P) →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e (fun j => {a j}) → ∃ (θ : G → (Ol p)ˣ) (N : Fld), IsRep (Gal K) (c1 θ) ∧ AutomorphyLifting.UnrAe K (c1 θ) ∧
    IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) ∧ IsPolarisedOnTraces K e (c1 θ) ∧ IsSymmetricallyPolarised K e (c1 θ) ∧ FiniteDimensional ℚ N ∧
    ∀ (K' : Fld), FieldTower₃ K K' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N →
      PadicHodge.D.cris 1 p K' P (c1 θ)

def SphericalOfCrystalline : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp K (Fin 1)), Aut K ι e (fun j => {a j}) (c1 θ) χ →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris 1 p K P (c1 θ) → Sph χ P

def CharacterOverSplitTower : Prop := Hyp → AlgebraicCharacterPure → AlgebraicCharactersSplitOverP → ExistsCrystallineAlgebraicCharacter

theorem characterTransfer_of (h1 : CharacterPurityAwayFromP) (h2 : DeRhamCharacterAutomorphic) (h3 : GaloisCharacterExists) (h4 : SphericalOfCrystalline) (h5 : CharacterOverSplitTower) : TrC := by
  intro a b c d e f g h i j k l m n
  have H : Hyp := ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
  have cp : AlgebraicCharacterPure := fun p _ ι K _ e w θ hK => ⟨h1 H p ι K e w θ hK, h2 H p ι K e w θ hK⟩
  have c0 : AlgebraicCharactersSplitOverP := by
    intro p _ ι K _ e w hK hS hW
    obtain ⟨θ, N, hR, hU, hP, hT, hS', hN, hC⟩ := h3 H p K e w hK hS hW
    obtain ⟨χ, hχ⟩ := h2 H p ι K e w θ hK hR hU hP hT
    refine ⟨θ, χ, N, hχ, hS', hP, hN, fun K' _ χ' hKK' hA P hPm hpP hl => ?_⟩
    have hc := hC K' hKK' P hPm hpP hl
    exact ⟨h4 H p ι K' e w θ χ' hA P hPm hpP hc, hc⟩
  exact ⟨cp, c0, h5 H cp c0⟩

end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace WeightZeroPurityStatements

def PureAtSplitPlaces : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ), Fd K → ∀ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → Spl K P → ChW ι K P θ e

def LongWeylElementProperties : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ), Fd K → ∀ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ →
    ∃ (π₀ : Cusp K (Fin 1)) (R₀ : Rep 1 (Ol p)), IsUnitaryConjSelfDual π₀ ∧ π₀.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₀ ι 0 R₀ ∧
      ∀ g ∈ Gal K, (gen R₀ g).val 0 0 = ((θ g : Ol p) : Ql p) ^ 2 * eps p g ^ e
def LG0 : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K], Fd K →
  ∀ (π₀ : Cusp K (Fin 1)) (R₀ : Rep 1 (Ol p)), IsUnitaryConjSelfDual π₀ → π₀.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π₀ ι 0 R₀ →
    ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∉ P → Spl K P →
      (∃ m : ℕ, 0 < m ∧ ∀ g ∈ Ine P ⊓ Gal K, (gen R₀ g).val 0 0 ^ m = 1) ∧
      ∀ g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W, ‖ι ((gen R₀ g).val 0 0)‖ = 1
def FiniteExponentInertiaCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (θ : G → (Ol p)ˣ) (P : Ideal Zb) (m : ℕ),
  IsRep (Gal K) (c1 θ) → P.IsMaximal → (p : Zb) ∉ P → 0 < m →
    (∀ g ∈ Ine P ⊓ Gal K, ((θ g : Ol p) : Ql p) ^ m = 1) →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, θ g = 1

end WeightZeroPurityStatements
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace PurityFromSplitPlaces

theorem spl_ex (hFl : PolarisedDeformation.K.Fl) {K : Fld} (hK : Fd K) {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ Spl K₁ P := by
  obtain ⟨K₁, h1, h2, -, -, h5⟩ := hFl.1 K (kp K) {P} (fun _ => ⊥) hK hK.1.tr.1
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
    ⟨fun Q hQ => (Finset.mem_singleton.1 hQ) ▸ hP,
      fun Q hQ Q' hQ' _ => (Finset.mem_singleton.1 hQ).trans (Finset.mem_singleton.1 hQ').symm⟩
    (fun Q _ => ⟨inferInstance, fun g _ h _ => Gal_bot _⟩)
  exact ⟨K₁, h1, h2, by simpa using (h5 P (Finset.mem_singleton_self P) 1 (one_mem _)).1⟩

theorem pur_of_pureAtSplitPlaces (h : WeightZeroPurityStatements.PureAtSplitPlaces) : CharacterPurityAwayFromP := by
  intro H p _ ι K _ e a θ hK χ hA P hPm hp
  have H' := H
  obtain ⟨-, -, -, -, -, -, hFl, -, -, -, -, -, -, hBc⟩ := H'
  obtain ⟨K₁, t, f, s⟩ := spl_ex hFl hK hPm
  have le : K ≤ K₁ := PolarisedDeformation.hu.le_of_fieldTower₂ t
  haveI : FiniteDimensional ℚ K₁ := f.1.fd
  letI : NumberField K₁ := CharactersWithLocalConditions.nf K₁
  obtain ⟨χ₁, hA₁, -⟩ := hBc p 1 ι K K₁ e _ (c1 θ) χ one_pos hK f le hA (PolarisedDeformation.hi.irr_one _ _)
  obtain ⟨N, hN, fN, hU, hF⟩ := h H p ι K₁ e a θ f χ₁ hA₁ P hPm hp s
  exact ⟨N, le.trans hN, fN, hU, hF⟩

end PurityFromSplitPlaces
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace PurityAtSplitPlaces

theorem sq_wt {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (e : ℤ) (h : x ^ 2 * q ^ e = 1) : x = q ^ (-(e : ℝ) / 2) := by
  have h1 : x ^ 2 = (q ^ (-(e : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq.le]
    have : x ^ 2 = (q ^ e)⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this, ← Real.rpow_intCast, ← Real.rpow_neg hq.le]
    congr 1; push_cast; ring
  exact (pow_left_inj₀ hx (Real.rpow_nonneg hq.le _) two_ne_zero).1 h1

theorem pureAtSplitPlaces_of_lG0_finI (h1 : WeightZeroPurityStatements.LongWeylElementProperties) (h2 : WeightZeroPurityStatements.LG0) (h3 : WeightZeroPurityStatements.FiniteExponentInertiaCharacter) : WeightZeroPurityStatements.PureAtSplitPlaces := by
  intro H p _ ι K _ e a θ hK χ hA P hPm hp hS
  obtain ⟨π₀, R₀, hc, hra, hat, hR⟩ := h1 H p ι K e a θ hK χ hA
  obtain ⟨⟨m, hm, hI⟩, hW⟩ := h2 H p ι K hK π₀ R₀ hc hra hat P hPm hp hS
  have hI' : ∀ g ∈ Ine P ⊓ Gal K, ((θ g : Ol p) : Ql p) ^ (2 * m) = 1 := by
    intro g hg
    have h := hI g hg
    rw [hR g hg.2, PolarisedDeformation.quotientKrullDim.cyclotomic_eq_one_on_inertia hPm hp hg, one_zpow, mul_one] at h
    rw [pow_mul]; exact h
  obtain ⟨N, fN, hN⟩ := h3 p K θ P (2 * m) hA.att.1 hPm hp (by omega) hI'
  haveI := fd_sup (inferInstance : FiniteDimensional ℚ K) fN
  letI : NumberField (K ⊔ N : Fld) := CharactersWithLocalConditions.nf _
  refine ⟨K ⊔ N, le_sup_left, inferInstance, fun g hg => ?_, fun φ hφ => ?_⟩
  · have := mem_Gal_sup.1 hg.2
    exact PolarisedDeformation.quotientKrullDim.c1_one θ (hN g ⟨⟨hg.1, this.1⟩, this.2⟩)
  · let x := AutomorphicRepresentationsGL.ptk K P hPm
    let y := AutomorphicRepresentationsGL.ptk (K ⊔ N : Fld) P hPm
    have m1 : φ ∈ y.W := Subgroup.subset_closure hφ
    have mx : φ ∈ x.W := by
      have e1 := (WeilDeligneTheory.weil.sub x y ⟨le_sup_left, rfl⟩).1
      have : φ ∈ x.W ⊓ Gal y.k := e1 ▸ m1
      exact this.1
    have d1 : WeilDeligneTheory.deg y.k y.P φ = 1 := ((WeilDeligneTheory.weil.ker y φ m1).2).2 hφ
    have he : eps p φ = (GaloisComparison.qq (K ⊔ N : Fld) P : Ql p) := by
      have := AutomorphicRepresentationsGL.La.eps_W y hp m1
      rw [d1, zpow_one] at this
      exact this
    have hw := hW φ mx
    rw [hR φ (mem_Gal_sup.1 hφ.1).1, he, map_mul, map_zpow₀, map_pow, map_natCast, norm_mul, norm_pow,
      norm_zpow, Complex.norm_natCast] at hw
    have q1 : 1 < GaloisComparison.qq (K ⊔ N : Fld) P := (WeilDeligneTheory.weil.phi y).2.2.1
    exact sq_wt (norm_nonneg _) (by exact_mod_cast (by omega : 0 < GaloisComparison.qq (K ⊔ N : Fld) P)) e hw

end PurityAtSplitPlaces
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace RankOneLocalGlobal
variable {p : ℕ} [Fact p.Prime]

theorem gl_fin_one_pow_apply {A : Type} [CommRing A] (M : GL (Fin 1) A) (m : ℕ) :
    ((M ^ m : GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A) 0 0 = ((M : Matrix (Fin 1) (Fin 1) A) 0 0) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem semisimple_of_rank_one (H : Subgroup G) (r : Rep 1 (Ql p)) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r := by
  intro V hV
  rcases PolarisedDeformation.hi.irr_one H r V hV with h | h
  · exact ⟨⊤, fun _ _ _ _ => trivial, h ▸ isCompl_bot_top⟩
  · exact ⟨⊥, fun _ _ v hv => by simp [(Submodule.mem_bot _).1 hv], h ▸ isCompl_top_bot⟩

theorem lg0 : WeightZeroPurityStatements.LG0 := by
  intro H p _ ι K _ hK π₀ R₀ hc hra hat P hP hp hS
  obtain ⟨-, -, -, -, hG, -, -, -, -, -, -, -, -, -⟩ := H
  have hC := (hG p 1 K ι π₀ one_pos hK hc hra).2 R₀ hat (semisimple_of_rank_one _ _)
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π₀
  have hu : κ.cusp.Unitary := hc.1
  let ξ : Fin 1 → BaseChangeAndInduction.Chr (pt K P hP) := fun _ => κ.loc (pt K P hP).v
  have hsupp : LocalHarmonicAnalysis.LinkedSegments.supp (clP κ.cusp P hP) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) := by
    show LocalHarmonicAnalysis.LinkedSegments.supp (x := WeilDeligneTheory.ptV K _) (AutomorphicTensorProduct.localComponentClass κ.cusp _) = _
    rw [BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, (BaseChangeAndInduction.cuspidal_charClass (κ.loc_cont _)).supp]
    rfl
  obtain ⟨⟨m, hm, hI⟩, hT⟩ := ((hC.2 P hP hp).2 hS).2 ξ (fun _ => κ.loc_cont _) hsupp
    (fun _ _ => (PolarisedDeformation.kd2.nu_ne _ (t := 1) (by simp) _).symm)
  refine ⟨⟨m, hm, fun g hg => ?_⟩, fun g hg => ?_⟩
  · have h1 : (gen R₀ g) ^ m = 1 := by
      simp only [gen]; rw [← map_pow, hI g hg, map_one]
    rw [← gl_fin_one_pow_apply, h1]; rfl
  · have h := hT ⟨g, hg⟩
    rw [Matrix.trace_fin_one, Fin.sum_univ_one] at h
    rw [h, show ((1 : ℂ) - ((1 : ℕ) : ℂ)) / 2 = 0 by simp, BaseChangeAndInduction.nu_zero, DefiniteUnitaryGroup.weilCharacter_apply]
    simp only [MonoidHom.mul_apply, MonoidHom.one_apply, Units.val_mul, Units.val_one, _root_.mul_one]
    exact PolarisedDeformation.quotientKrullDim.norm_loc κ hu _ _

end RankOneLocalGlobal
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace RootsOfUnitySeparation

theorem roots_of_unity_separated_from_one {F : Type} [NormedField F] {m : ℕ} (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : F, z ^ m = 1 → ‖z - 1‖ < r → z = 1 := by
  classical
  let S : Finset F := (Polynomial.nthRoots m (1 : F)).toFinset
  let T : Finset ℝ := insert 1 ((S.filter (· ≠ 1)).image fun z => ‖z - 1‖)
  refine ⟨T.min' (Finset.insert_nonempty _ _), ?_, fun z hz hlt => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨w, hw, rfl⟩
    · exact one_pos
    · exact norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hw).2)
  · by_contra hne
    have hT : ‖z - 1‖ ∈ T := Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨z, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hm).2 hz), hne⟩, rfl⟩)
    exact absurd (T.min'_le _ hT) (not_le.2 hlt)

theorem finiteExponentInertiaCharacter₂ : WeightZeroPurityStatements.FiniteExponentInertiaCharacter := by
  intro p _ K θ P m hr hP hp hm h
  obtain ⟨r, r0, hr1⟩ := roots_of_unity_separated_from_one (F := Ql p) hm
  have s1 : c1 θ 1 = 1 := by
    have := hr.1 1 (one_mem _) 1 (one_mem _)
    rw [_root_.mul_one] at this
    exact left_eq_mul.1 this
  have t1 : ((θ 1 : Ol p) : Ql p) = 1 := by
    rw [← PolarisedDeformation.quotientKrullDim.c1_val θ 1]; simp [gen, s1]
  have c : ContinuousWithinAt (fun g => ((θ g : Ol p) : Ql p)) (Gal K) 1 := by
    have := (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).continuousAt.comp_continuousWithinAt
      (hr.2 1 (one_mem _))
    refine this.congr (fun g _ => ?_) ?_
    · exact (PolarisedDeformation.quotientKrullDim.c1_val θ g).symm
    · exact (PolarisedDeformation.quotientKrullDim.c1_val θ 1).symm
  have ev : ∀ᶠ g in nhdsWithin (1 : G) (Gal K), ‖((θ g : Ol p) : Ql p) - 1‖ < r := by
    have := c.tendsto
    rw [t1] at this
    simpa [dist_eq_norm] using this.eventually (Metric.ball_mem_nhds _ r0)
  obtain ⟨U, hU, sU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ev
  obtain ⟨N, fN, hN⟩ := LocalLiftingRing.nhds_Gal hU
  refine ⟨N, fN, fun g hg => Units.ext (Subtype.ext ?_)⟩
  have := hr1 _ (h g hg.1) (sU ⟨hN hg.2, hg.1.2⟩)
  simpa using this

end RootsOfUnitySeparation
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace WeightZeroPurityStatements
namespace CharacterFiniteBadPlaces

theorem entry_eq {p : ℕ} [Fact p.Prime] (θ : G → (Ol p)ˣ) (g : G) :
    (gen (c1 θ) g).val 0 0 = ((θ g : Ol p) : Ql p) := by
  simp [AutomorphyLiftingStatement.gen, PolarisedDeformation.c1, TensorProductLifting.dg]

theorem val_one {p : ℕ} [Fact p.Prime] (K : Fld) (θ : G → (Ol p)ˣ) (h : IsRep (Gal K) (c1 θ)) :
    θ 1 = 1 := by
  have h1 := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (h.1 1 (one_mem _) 1 (one_mem _))
  simp [PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.mul_apply] at h1
  exact Units.ext (by simpa using h1)

theorem finite_bad {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : 0 < m) :
    IsClosed {z : Ql p | z ^ m = 1 ∧ z ≠ 1} := by
  apply Set.Finite.isClosed
  apply Set.Finite.subset ((Polynomial.nthRoots m (1 : Ql p)).toFinset.finite_toSet)
  intro z hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots hm).2 hz.1

end CharacterFiniteBadPlaces

end WeightZeroPurityStatements
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace WeightZeroPurityStatements
namespace RankOneIrreducibleCyclotomic

theorem irreducible_of_rank_one {A : Type} [Field A] (H : Subgroup G) (r : Rep 1 A) : Irr H r := by
  intro V _
  by_cases h : V = ⊥
  · exact .inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hv1 : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
  refine eq_top_iff.2 fun w _ => ?_
  have : w = (w 0 / v 0) • v := funext fun i => by
    rw [Subsingleton.elim i 0]; simp [div_mul_cancel₀ _ hv1]
  rw [this]; exact V.smul_mem _ hv

theorem emb_ext {K : Fld} (ψ : K →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ a : K, φ a = ψ a := by
  let := ψ.toAlgebra
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[K] ℂ), fun a => (IsAlgClosed.lift : Qb →ₐ[K] ℂ).commutes a⟩

theorem regularAlgebraic_gl1_of_inf_int {K : Fld} [NumberField K] (π : Cusp K (Fin 1))
    (h : ∀ τ : K →+* ℂ, ∃ z : ℤ, π.inf τ = {(z : ℂ)}) : π.IsRegularAlgebraic := by
  choose z hz using h
  refine ⟨fun τ _ => -z τ, fun τ => ⟨fun i j _ => by rw [Subsingleton.elim i j], ?_⟩⟩
  rw [hz τ]
  simp [AutomorphicRepresentationsGL.rhoB]

def cyclotomicUnitZPow (p : ℕ) [Fact p.Prime] (c : ℤ) (g : G) : (Ol p)ˣ := WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ c

theorem coe_cyclotomicUnitZPow {p : ℕ} [Fact p.Prime] (c : ℤ) (g : G) :
    ((cyclotomicUnitZPow p c g : Ol p) : Ql p) = eps p g ^ c := by
  have h1 : ((cyclotomicUnitZPow p c g : Ol p) : Ql p) = ((WeilDeligneTheory.A.uq p (cyclotomicUnitZPow p c g) : (Ql p)ˣ) : Ql p) := rfl
  rw [h1, cyclotomicUnitZPow, map_zpow, Units.val_zpow_eq_zpow_val]
  have h2 : ((WeilDeligneTheory.A.uq p (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g) : (Ql p)ˣ) : Ql p) = ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) : Ql p) := rfl
  rw [h2, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem eps_ne {p : ℕ} [Fact p.Prime] (g : G) : eps p g ≠ 0 := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter (l := p) g]
  have h2 : ((WeilDeligneTheory.A.uq p (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g) : (Ql p)ˣ) : Ql p) = ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) : Ql p) := rfl
  rw [← h2]; exact Units.ne_zero _

end RankOneIrreducibleCyclotomic
end WeightZeroPurityStatements
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace GaloisCharacterFromLocal

def LocalCrystallineCharacterExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (a : (Qb →+* Ql p) → ℤ),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∈ P → (∀ j, ∀ g ∈ Gal K, a (j.comp (g : Qb →+* Qb)) = a j) →
  ∃ ψ : G → (Ol p)ˣ, IsRep (loc K P) (c1 ψ) ∧ PadicHodge.D.cris 1 p K P (c1 ψ) ∧ PadicHodge.D.dR 1 p K P (c1 ψ) fun j => {a j}

def GaloisCharacterOfLocal : Prop := Hyp → LocalCrystallineCharacterExists → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ), Fd K → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K P) →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e (fun j => {a j}) → ∃ (θ : G → (Ol p)ˣ) (N : Fld), IsRep (Gal K) (c1 θ) ∧ AutomorphyLifting.UnrAe K (c1 θ) ∧
    IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) ∧ IsPolarisedOnTraces K e (c1 θ) ∧ IsSymmetricallyPolarised K e (c1 θ) ∧ FiniteDimensional ℚ N ∧
    ∀ (K' : Fld), FieldTower₃ K K' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N →
      PadicHodge.D.cris 1 p K' P (c1 θ)

def CharacterAutomorphicEven : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ), Even e → Fd K →
  IsRep (Gal K) (c1 θ) → AutomorphyLifting.UnrAe K (c1 θ) → IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) → IsPolarisedOnTraces K e (c1 θ) →
    ∃ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ

theorem galCh_of (h : GaloisCharacterOfLocal) (hl : LocalCrystallineCharacterExists) : GaloisCharacterExists := fun H p _ K _ e a => h H hl p K e a

end GaloisCharacterFromLocal
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace TwistedCharacterConjugation
open WeilDeligneTheory.A

variable {l : ℕ} [Fact l.Prime]

theorem eps_ne0 (g : G) : eps l g ≠ 0 := by
  rw [← coe_integralCyclotomicCharacter, ← coe_integralUnit_inclusion]; exact Units.ne_zero _

theorem val_tw (g : G) (e : ℤ) (y : (Ol l)ˣ) :
    (((integralCyclotomicCharacter₂ l g ^ (-e) * y⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = eps l g ^ (-e) * (((y : Ol l) : Ql l))⁻¹ := by
  rw [← coe_integralUnit_inclusion, map_mul, map_zpow, map_inv, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    coe_integralUnit_inclusion, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter]

theorem val_inv (y : (Ol l)ˣ) : (((y⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = (((y : Ol l) : Ql l))⁻¹ := by
  rw [← coe_integralUnit_inclusion, map_inv, Units.val_inv_eq_inv_val, coe_integralUnit_inclusion]

theorem unit_rel {x y : (Ol l)ˣ} {g : G} {e : ℤ}
    (h : eps l g ^ e * (((x : Ol l) : Ql l) * ((y : Ol l) : Ql l)) = 1) : x = integralCyclotomicCharacter₂ l g ^ (-e) * y⁻¹ := by
  apply uq_injective
  apply Units.ext
  have hy : ((y : Ol l) : Ql l) ≠ 0 := by rw [← coe_integralUnit_inclusion]; exact Units.ne_zero _
  have he : eps l g ^ e ≠ 0 := zpow_ne_zero _ (eps_ne0 g)
  rw [map_mul, map_zpow, map_inv]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter, zpow_neg]
  field_simp
  first | linear_combination h | linear_combination -h

theorem tr_c1 (θ : G → (Ol l)ˣ) (g : G) : (gen (c1 θ) g).val.trace = ((θ g : Ol l) : Ql l) := by
  simp [gen, TensorProductLifting.dg, Matrix.trace]

theorem gen_one {n : ℕ} {R : Rep n (Ol l)} {g : G} (h : gen R g = 1) : R g = 1 := by
  apply Units.ext
  ext i j
  have := congrArg (fun M : GL (Fin n) (Ql l) => M.val i j) h
  simp only [gen] at this
  by_cases e : i = j
  · subst e; simpa [Matrix.GeneralLinearGroup.map] using this
  · simpa [Matrix.GeneralLinearGroup.map, Matrix.one_apply, e] using this

theorem le_and_cmField_of_tower {K K' : Fld} (h : FieldTower₃ K K') (hK : Fd K) : K ≤ K' ∧ Fd K' := by
  induction h with
  | refl => exact ⟨le_rfl, hK⟩
  | tail _ st ih =>
    obtain ⟨d, s⟩ := st
    exact ⟨ih.1.trans s.2.2.2.1, s.2.1⟩

theorem complexConj_mem_gal_of_totallyReal₂ {F : Fld} (hF : TR F) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c ∈ Gal F ∧ c * c = 1 := by
  obtain ⟨φ, h⟩ := hc
  have := hF.2
  exact ⟨mem_Gal.2 fun x hx => φ.injective ((h x).trans (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1
    (IsTotallyReal.isReal (.mk (φ.comp (algebraMap F Qb))))) ⟨x, hx⟩)), by ext z; exact φ.injective (by simp [h])⟩

theorem complexConj_not_mem_gal_of_imaginaryQuadratic {E₀ : Fld} (hE : ImaginaryQuadratic E₀) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c ∉ Gal E₀ := by
  obtain ⟨d, δ, d0, hδ, rfl⟩ := hE
  obtain ⟨φ, h⟩ := hc
  intro m
  have f : c δ = δ := mem_Gal.1 m δ (IntermediateField.mem_adjoin_simple_self ℚ δ)
  have h1 := h δ
  rw [f] at h1
  have h2 : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ]; simp
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ δ = r := ⟨(φ δ).re, (Complex.conj_eq_iff_re.1 h1.symm).symm⟩
  rw [hr] at h2
  have h3 : (r ^ 2 : ℝ) = -(d : ℝ) := by exact_mod_cast h2
  have : (0 : ℝ) < d := by exact_mod_cast d0
  nlinarith [sq_nonneg r]

end TwistedCharacterConjugation
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
open GaloisCharacterFromLocal
namespace GaloisCharacterExistence
open WeilDeligneTheory.A TwistedCharacterConjugation

theorem galoisCharacterOfLocal_holds : GaloisCharacterOfLocal := by
  intro H hloc p _ K _ e a hK hS hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, hPH, -⟩ := H
  obtain ⟨hL, hX⟩ := hPH p
  obtain ⟨E₀, hE, le, -⟩ := hK.2.1
  have E := PolarisedDeformation.hs.sup_eq hK hE le
  have hF : TR (kp K) := hK.1.tr
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have w1 : ∀ j : Qb →+* Ql p, ∀ g ∈ Gal K, a (j.comp (g : Qb →+* Qb)) = a j := fun j g hg =>
    Multiset.singleton_inj.1 ((hW j).1 g hg)
  have w2 : ∀ j : Qb →+* Ql p, ∀ s ∈ Gal (kp K), s ∉ Gal K → a (j.comp (s : Qb →+* Qb)) = e - a j :=
    fun j s hs sn => by
      have := (hW j).2 s hs sn
      simpa using this
  have mK : ∀ s ∈ Gal (kp K), s ∉ Gal K → s ∉ Gal E₀ := fun s hs sn m =>
    sn (by rw [← E]; exact mem_Gal_sup.2 ⟨hs, m⟩)
  obtain ⟨T, rT, mT, cT⟩ := PolarisedDeformation.hf.reps_ex (kp K) hF.1 {Q | Q.IsMaximal ∧ (p : Zb) ∈ Q} {p}
    fun Q hQ => ⟨hQ.1, fun o => o p (Finset.mem_singleton_self p) Fact.out hQ.2⟩
  have hT : ∀ u ∈ T, u.IsMaximal ∧ (p : Zb) ∈ u := fun u hu => mT u hu
  choose! ψ hψ using fun u (hu : u ∈ T) => hloc p K u a fK (hT u hu).1 (hT u hu).2 w1
  obtain ⟨θ, a1, a2, a3, a4⟩ := CharacterWithPrescribedNorm.exists_crystalline_character_conj_norm hA hX hL hF hE (fun u : T => u.1) (fun u => ψ u.1) e
    (fun u => ⟨(hT u.1 u.2).1, fun g hg => Gal_anti le (hS u.1 (hT u.1 u.2).1 (hT u.1 u.2).2 hg)⟩)
    (fun u u' s => Subtype.ext (rT.2 _ u.2 _ u'.2 s))
    (fun Q hQ hpQ => by
      obtain ⟨u, hu, g, hg, rfl⟩ := cT Q ⟨hQ, hpQ⟩
      exact ⟨⟨u, hu⟩, g, hg, rfl⟩)
    (fun u => by rw [E]; exact ⟨(hψ u.1 u.2).1, fun _ => (hψ u.1 u.2).2.1⟩)
  rw [E] at a1 a2 a3 a4
  have chK : TensorProductLifting.IsCh (Gal K) θ := isRep_rankOne_iff_isWeilCharacter.1 a1
  have chLoc : ∀ Q, TensorProductLifting.IsCh (AutomorphyLiftingStatement.loc K Q) θ := fun Q =>
    ⟨fun x hx y hy => chK.1 x hx.2 y hy.2, chK.2.mono fun _ h => h.2⟩
  have θ1 : θ 1 = 1 := by
    have := chK.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have θinv : ∀ g ∈ Gal K, θ g⁻¹ = (θ g)⁻¹ := fun g hg => by
    have := chK.1 g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, θ1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have rel : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, θ (s * g * s⁻¹) = integralCyclotomicCharacter₂ p g ^ (-e) * (θ g)⁻¹ :=
    fun s hs sn g hg => unit_rel (by
      have := a2 s hs (mK s hs sn) g hg
      rwa [mul_comm (((θ g : Ol p) : Ql p))] at this)
  refine ⟨θ, K, a1, ?_, fun Q hQ hpQ => ⟨⟨K, le_rfl, fK, a3 Q hQ hpQ⟩, ?_⟩, ?_, ?_, fK,
    fun K' hKK' Q hQ hpQ _ => DeRhamCharacterTwist.cris_up hX hL (a3 Q hQ hpQ) (le_and_cmField_of_tower hKK' hK).1 (le_and_cmField_of_tower hKK' hK).2.1.fd⟩
  · obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.unramifiedAlmostEverywhere_character (WeilDeligneTheory.chrFin one_pos) fK a1
    exact ⟨B, fun Q hQ o g hg => gen_one (hB Q hQ o g hg)⟩
  · obtain ⟨u, hu, g, hg, rfl⟩ := cT Q ⟨hQ, hpQ⟩
    have dRu : PadicHodge.deRhamWithHodgeTateWeights 1 p K u (WeilDeligneTheory.r1 θ) fun j => {a j} :=
      DeRhamCharacterTwist.dR_of_eqOn_II hX hL (hψ u hu).2.2 (chLoc u) fun x hx => a4 ⟨u, hu⟩ x hx
    by_cases gK : g ∈ Gal K
    · have := DeRhamCharacterTwist.deRham_character_conj₂ hX hL (a' := θ) dRu g fK
        (fun x hx => mul_mem (mul_mem (inv_mem gK) hx.2) gK) fun x hx => (hom_conj chK.1 gK hx.2).symm
      simp only [w1 _ g gK] at this
      exact this
    · have d1 := DeRhamCharacterTwist.deRham_character_conj₂ hX hL (a' := fun x => θ (g⁻¹ * x * g)) dRu g fK
        (fun x hx => by simpa using PolarisedDeformation.hf.conj_mem_gal_of_cm₃ hK.1 (inv_mem hg) hx.2) fun x hx => rfl
      have d2 := DeRhamCharacterTwist.dR_epsO_zpow_mul_inv hX hL d1 e
      have wj : ∀ j : Qb →+* Ql p, e - a (j.comp (g : Qb →+* Qb)) = a j := fun j => by
        rw [w2 j g hg gK]; ring
      simp only [wj] at d2
      refine DeRhamCharacterTwist.dR_of_eqOn_II hX hL d2 (chLoc _) fun x hx => ?_
      have h := rel g⁻¹ (inv_mem hg) (fun m => gK (by simpa using inv_mem m)) x hx.2
      rw [inv_inv] at h
      show θ x = integralCyclotomicCharacter₂ p x ^ (-e) * (θ (g⁻¹ * x * g))⁻¹
      rw [h, mul_inv, inv_inv, mul_inv_cancel_left]
  · intro s hs sn g hg
    rw [tr_c1, tr_c1, θinv g hg, rel s hs sn g hg, val_tw, val_inv, ← mul_assoc, ← zpow_add₀ (eps_ne0 g),
      add_neg_cancel, zpow_zero, one_mul]
  · unfold IsSymmetricallyPolarised AutomorphicRepresentationsGL.PolOddE
    intro c hc
    refine ⟨1, Matrix.isSymm_one, by simp, fun g hg => ?_⟩
    have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (complexConj_mem_gal_of_totallyReal₂ hF hc).2
    have := a2 c (complexConj_mem_gal_of_totallyReal₂ hF hc).1 (complexConj_not_mem_gal_of_imaginaryQuadratic hE hc) g hg
    rw [hcc] at this
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [gen, TensorProductLifting.dg, Matrix.mul_apply] using this

end GaloisCharacterExistence
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AlgebraicCharacterPurity
namespace CharacterAutomorphy

theorem deRhamCharacterAutomorphic₂ : DeRhamCharacterAutomorphic := by
  intro H p _ ι K _ e a θ hK hR hU hP hT
  obtain ⟨hWI, hBG, hBA, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have B := hBG p 1 K fK
  have B1 := B.1 (c1 θ)
  obtain ⟨hNC, hSg, -⟩ := B.2.2.1 hK
  have nice : RegularReciprocity.Nice K := by
    obtain ⟨i, h⟩ := hNC
    exact ⟨i, Or.inr h⟩
  have geo : RegularReciprocity.Geo .pcr K (fun j => {a j}) (gen (c1 θ)) :=
    (B1.2.2.2.2.2.2.2.2.1 (fun j => {a j})).1 ⟨hR, hU, hP, fun j => Multiset.card_singleton _⟩
  have geoD : RegularReciprocity.Geo .dR K (fun j => {a j}) (gen (c1 θ)) :=
    ⟨geo.rep, geo.unr, fun Q hQ hpQ => ⟨trivial, (geo.loc Q hQ hpQ).2⟩, geo.card⟩
  obtain ⟨π0, w, hMt, hWt⟩ := hWI.laws.char K nice p ι _ _ geoD
  have rR := B1.1.1 hR
  have rU := B1.2.1.1 hU
  have CM := (hWI.calc'.m K nice p ι 1 {π0} w (gen (c1 θ)) rR rU).2 hMt
  have hrk : RegularReciprocity.W0.rk π0 = 1 := by
    have := CM.1
    simpa [RegularReciprocity.World.rank] using this
  have tmp : RegularReciprocity.World.IsTemperedAlmostEverywhere₂ (W := RegularReciprocity.W0) {π0} := by
    obtain ⟨-, ⟨Bs, hBs⟩, h3, -⟩ := hWI.laws.bas K nice π0
    refine ⟨Bs, fun Q hQ o z hz => ?_⟩
    obtain ⟨c, -, n1⟩ := h3 Q hQ (hBs Q hQ o)
    simp only [RegularReciprocity.World.satI, Multiset.singleton_bind] at hz
    rw [hrk] at c
    obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 c
    rw [hy] at hz n1
    rw [Multiset.mem_singleton.1 hz]
    simpa using n1
  have hPT : RegularReciprocity.PolTr K ι e 1 (gen (c1 θ)) := (B1.2.2.2.2.2.2.2.1 ι e hK hR).1 hT
  obtain ⟨we, hPF⟩ := CM.2.2.2.2.2.2.2.2.2 e 1 hSg one_pos tmp hPT
  subst we
  have BA := hBA hWI.laws p 1 ι K nice
  obtain ⟨χ, hn, u, rfl⟩ := BA.1 π0 hrk
  have C := BA.2 χ hn u
  refine ⟨χ, ⟨(C.2.2.2.1 hK).2 hPF, (C.2.2.2.2 e (c1 θ)).2 ⟨hR, hU, hMt⟩,
    fun j => ⟨Multiset.nodup_singleton _, Multiset.card_singleton _⟩, fun j => ?_⟩⟩
  rw [C.2.2.1]
  have := hWt j
  simpa [RegularReciprocity.World.isobaricInfinityType] using this

end CharacterAutomorphy
end AlgebraicCharacterPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.InductionSingleComponent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.InductionSymmetricPowerStatements

theorem nice_of (hG : BrG) (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (hK : Fd K) : RegularReciprocity.Nice K := by
  obtain ⟨⟨_, hc⟩, -⟩ := (hG p 0 K inferInstance).2.2.1 hK
  exact ⟨inferInstance, Or.inr hc⟩

theorem sgn_of (hG : BrG) (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (hK : Fd K) : RegularReciprocity.IsConstantSignCharacter K 1 :=
  ((hG p 0 K inferInstance).2.2.1 hK).2.1

theorem le_of (hG : BrG) (p : ℕ) [Fact p.Prime] (L M : Fld) [NumberField L] (h : GalOver L M) : L ≤ M :=
  (((hG p 0 L inferInstance).2.2.2.1 M).1.1 h).1

theorem comp_symm {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (φ : Qb →+* ℂ) :
    ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ := by
  ext x; simp

theorem symm_comp {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (j : Qb →+* Ql p) :
    ι.symm.toRingHom.comp (ι.toRingHom.comp j) = j := by
  ext x; simp

theorem isobaric_infinityType_singleton {k : Fld} (s : RegularReciprocity.W0.C k) (φ : Qb →+* ℂ) :
    RegularReciprocity.World.isobaricInfinityType ({s} : RegularReciprocity.W0.I k) φ = RegularReciprocity.W0.inf s φ := by
  simp [RegularReciprocity.World.isobaricInfinityType]

theorem isobaric_spherical_singleton {k : Fld} (s : RegularReciprocity.W0.C k) (P : Ideal Zb) :
    RegularReciprocity.World.isobaricSpherical ({s} : RegularReciprocity.W0.I k) P ↔ RegularReciprocity.W0.sph s P := by
  simp [RegularReciprocity.World.isobaricSpherical]

end DeRhamReciprocity.F.InductionSingleComponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AutomorphicInductionTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.InductionSymmetricPowerStatements DeRhamReciprocity.F.InductionSingleComponent

theorem inductionTransfer_of (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hAP : AutPol) (hU : InducedUnramifiedAlmostEverywhere) (hP : InducedTracePolarised) : IndX := by
  intro p N d _ ι L M _ _ I _ σ e w ν Z B π hd hL hM hLM hR hI hBr hAut hnd hirr
  have nL := nice_of hG p L hL
  have nM := nice_of hG p M hM
  have hle := le_of hG p L M hLM
  have u := hAut.conjSelfDual₂.1
  obtain ⟨-, hBM⟩ := hA hW.laws p d ι M nM
  obtain ⟨-, hsph, hinf, -, hatt⟩ := hBM π hd u
  obtain ⟨hZr, hZu, hZm⟩ := (hatt w Z).1 hAut.att
  obtain ⟨hTotalCycleRep, hZunr, -, -, -, -, -, -, -, -⟩ := (hG p d M inferInstance).1 Z
  obtain ⟨hBrep, hBunr, hBirr, -, -, -, -, hBpol, -, -⟩ := (hG p N L inferInstance).1 B
  have hBu : AutomorphyLifting.UnrAe L B := hU p N d L M I σ e Z B hL hM hLM hR hI hZr hZu
  have hBP : IsPolarisedOnTraces L w B :=
    hP p N d L M I σ e Z B w hL hM hLM hR hI hZr hBr (hAP p d ι M w ν Z π hd hM hAut).1
  obtain ⟨A, hAI⟩ := hW.laws.ai L M nL nM hle {RegularReciprocity.ofUnitaryCuspForm π hd u}
  have hInd : RegularReciprocity.IsInd L M σ (gen Z) (gen B) := (hG p N L inferInstance).2.2.2.2 M I d σ e Z B hle hR hI hZr.1
  obtain ⟨-, hMtZ⟩ := hW.calc'.m M nM p ι d {RegularReciprocity.ofUnitaryCuspForm π hd u} w (gen Z) (hTotalCycleRep.1 hZr) (hZunr.1 hZu)
  obtain ⟨-, -, -, -, -, -, -, -, hAIc, -⟩ := hMtZ hZm
  have hMtB : RegularReciprocity.World.FrobeniusSatakeMatch ι A w (gen B) := (hAIc L I σ N (gen B) A nL hle (hBrep.1 hBr) hInd).1 hAI
  have hinfA : ∀ j : Qb →+* Ql p, RegularReciprocity.World.isobaricInfinityType A (ι.toRingHom.comp j) =
      (inducedWeights σ ν j).map fun a : ℤ => (w : ℂ) / 2 - a := by
    intro j
    rw [hW.laws.inductionInfinityType₂ L M nL nM hle {RegularReciprocity.ofUnitaryCuspForm π hd u} A hAI I σ hR]
    have h1 : ∀ i, RegularReciprocity.World.isobaricInfinityType ({RegularReciprocity.ofUnitaryCuspForm π hd u} : RegularReciprocity.W0.I M) ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) =
        (ν (j.comp (σ i : Qb →+* Qb))).map fun a : ℤ => (w : ℂ) / 2 - a := by
      intro i
      rw [isobaric_infinityType_singleton, ← hinf, RingHom.comp_assoc]
      exact hAut.inf _
    rw [Finset.sum_congr rfl fun i _ => h1 i, inducedWeights]
    exact (map_sum (Multiset.mapAddMonoidHom fun a : ℤ => (w : ℂ) / 2 - a) _ _).symm
  have hinfA' : ∀ φ : Qb →+* ℂ, RegularReciprocity.World.isobaricInfinityType A φ =
      (inducedWeights σ ν (ι.symm.toRingHom.comp φ)).map fun a : ℤ => (w : ℂ) / 2 - a := by
    intro φ
    conv_lhs => rw [← comp_symm ι φ]
    exact hinfA _
  have hAlg : RegularReciprocity.World.Alg A w := by
    intro j z hz
    rw [hinfA'] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨a, rfl⟩
  have hReg : RegularReciprocity.World.Reg A := by
    intro φ
    rw [hinfA']
    refine (hnd _).map ?_
    intro a b h
    exact_mod_cast sub_right_injective h
  obtain ⟨i0, -, -⟩ := hR.2 1 (one_mem _)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by subst h0; exact (e.symm (i0, ⟨0, hd⟩)).elim0
  obtain ⟨hca, -⟩ := hW.calc'.a L nL
  obtain ⟨-, -, -, -, -, hTA, -⟩ := hca A
  obtain ⟨-, hMtB'⟩ := hW.calc'.m L nL p ι N A w (gen B) (hBrep.1 hBr) (hBunr.1 hBu)
  obtain ⟨hrk, -, -, -, -, -, -, -, -, hPF⟩ := hMtB' hMtB
  have hPolF : RegularReciprocity.World.IsConjugateSelfDualTwist A 1 :=
    (hPF w 1 (sgn_of hG p L hL) hN (hTA w hAlg).1 ((hBpol ι w hL hBr).1 hBP)).2
  obtain ⟨-, hcu⟩ := hW.cusp p ι True hW.laws.gal L A w nL hAlg hReg fun _ => ⟨1, sgn_of hG p L hL, hPolF⟩
  obtain ⟨t, rfl⟩ := hcu N (gen B) hN (hBrep.1 hBr) (hBunr.1 hBu) (hBirr.1 hirr) hMtB
  have hrkt : RegularReciprocity.W0.rk t = N := by simpa [RegularReciprocity.World.rank] using hrk
  obtain ⟨hsurj, hBL⟩ := hA hW.laws p N ι L nL
  obtain ⟨Ψ, hn, u', rfl⟩ := hsurj t hrkt
  obtain ⟨-, hsphL, hinfL, hcsdL, hattL⟩ := hBL Ψ hn u'
  have hcard : N = Fintype.card I * d := by simpa [Fintype.card_prod] using Fintype.card_congr e
  refine ⟨Ψ, ⟨(hcsdL hL).2 hPolF, (hattL w B).2 ⟨hBr, hBu, hMtB⟩, ?_, ?_⟩, ?_⟩
  · intro j
    refine ⟨hnd j, ?_⟩
    rw [inducedWeights, Multiset.card_sum]
    simp [(hAut.reg _).2, hcard]
  · intro j
    rw [hinfL, ← isobaric_infinityType_singleton]
    exact hinfA j
  · intro P hP h
    rw [hsphL, ← isobaric_spherical_singleton]
    exact hW.laws.aix L M nL nM hle {RegularReciprocity.ofUnitaryCuspForm π hd u} _ hAI P hP fun g hg =>
      ⟨(h g hg).1, (isobaric_spherical_singleton _ _).2 ((hsph _).1 (h g hg).2)⟩

end DeRhamReciprocity.F.AutomorphicInductionTransfer
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerMatrixWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem symMat_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) :
    (symMat k x).map f = symMat k (x.map f) := by
  ext i j
  simp only [Matrix.map_apply, symMat]
  rw [← Polynomial.coeff_map]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

theorem symMat_one {A : Type} [CommRing A] (k : ℕ) : symMat k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  simp [symMat, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

theorem adm_cm (K : Type) [Field K] [NumberField K] [IsCMField K] : SolubleTowers.Admissible K := by
  refine SolubleTowers.TowerEquivalences.adm (F := NumberField.maximalRealSubfield K) (K := K) (L := K) (isSolvable_of_comm fun x y => ?_)
  have hc := NumberField.IsCMField.zpowers_complexConj_eq_top K
  have hx : x ∈ Subgroup.zpowers (NumberField.IsCMField.complexConj K) := hc ▸ Subgroup.mem_top x
  have hy : y ∈ Subgroup.zpowers (NumberField.IsCMField.complexConj K) := hc ▸ Subgroup.mem_top y
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact zpow_mul_comm _ m n

theorem place (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ v : RamanujanSelberg.Pl K, v.asIdeal = P.under (𝓞 K) := by
  haveI : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 K), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField K)⟩, rfl⟩

theorem max_smul (g : G) {R : Ideal Zb} (h : R.IsMaximal) : (g • R).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem off_smul (g : G) {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) : Off B (g • P) := fun p a b c => h p a b (by
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 c
  rwa [show g⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p] at this)

theorem off_left {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P :=
  fun p hp => h p (Finset.mem_union_left _ hp)

theorem off_right {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B' P :=
  fun p hp => h p (Finset.mem_union_right _ hp)

section sums
variable {k : Fld} {J : Type} (g : J → RegularReciprocity.W0.C k)

theorem isobaric_satake_sum (s : Finset J) (P : Ideal Zb) :
    RegularReciprocity.World.satI (∑ i ∈ s, ({g i} : RegularReciprocity.W0.I k)) P = ∑ i ∈ s, RegularReciprocity.W0.sat (g i) P := by
  induction s using Finset.induction_on with
  | empty => simp [RegularReciprocity.World.satI]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [RegularReciprocity.World.satI, Multiset.add_bind]

theorem isobaric_infinityType_sum (s : Finset J) (φ : Qb →+* ℂ) :
    RegularReciprocity.World.isobaricInfinityType (∑ i ∈ s, ({g i} : RegularReciprocity.W0.I k)) φ = ∑ i ∈ s, RegularReciprocity.W0.inf (g i) φ := by
  induction s using Finset.induction_on with
  | empty => simp [RegularReciprocity.World.isobaricInfinityType]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [RegularReciprocity.World.isobaricInfinityType, Multiset.add_bind]

theorem isobaric_spherical_sum (s : Finset J) (P : Ideal Zb) (h : ∀ i ∈ s, RegularReciprocity.W0.sph (g i) P) :
    RegularReciprocity.World.isobaricSpherical (∑ i ∈ s, ({g i} : RegularReciprocity.W0.I k)) P := by
  intro π hπ
  obtain ⟨i, hi, hπ⟩ := Multiset.mem_sum.1 hπ
  rw [Multiset.mem_singleton.1 hπ]
  exact h i hi
end sums

def symPowerSatake (k : ℕ) (α β : ℂ) : Multiset ℂ := (Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j

theorem symPowerSatake_inv (k : ℕ) (α β : ℂ) : symPowerSatake k α⁻¹ β⁻¹ = (symPowerSatake k α β).map (·⁻¹) := by
  simp only [symPowerSatake, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, inv_pow, mul_inv]

theorem symPowerWeights_nodup (k : ℕ) {a b : ℤ} (h : a ≠ b) : (symPowerWeights k a b).Nodup := by
  refine (Multiset.nodup_range _).map ?_
  intro i i' e
  have e' : ((i : ℤ) - i') * (b - a) = 0 := by linear_combination e
  have := (mul_eq_zero.1 e').resolve_right (sub_ne_zero.2 h.symm)
  exact_mod_cast sub_eq_zero.1 this

end DeRhamReciprocity.F.SymmetricPowerMatrixWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.InductionSymmetricPowerStatements DeRhamReciprocity.F.InductionSingleComponent DeRhamReciprocity.F.SymmetricPowerMatrixWeights

theorem symmetricPowerTransfer_of (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hC : SymPowerCharpoly) (hS : SymIn) : SymX := by
  intro p k _ ι K _ w a b Y S π hK hAut hSym hSr hirr
  have nK := nice_of hG p K hK
  obtain ⟨⟨_, hcm⟩, -⟩ := (hG p 0 K inferInstance).2.2.1 hK
  have h2 : (0 : ℕ) < 2 := by norm_num
  have u := hAut.conjSelfDual₂.1
  obtain ⟨-, hB2⟩ := hA hW.laws p 2 ι K nK
  obtain ⟨hrk2, hsph, hinf, hcsd, hatt⟩ := hB2 π h2 u
  obtain ⟨hYr, hYu, hYm⟩ := (hatt w Y).1 hAut.att
  obtain ⟨φ, hφc, hφs, hφi⟩ := hW.laws.up K 2 (RegularReciprocity.ofUnitaryCuspForm π h2 u) (Or.inr hcm) hrk2
  obtain ⟨S', -, hSU, hSs, hSi⟩ := hS K (adm_cm K) ⟨2, h2, φ, hφc⟩ rfl k
  choose g hgr hgs hgi using fun i =>
    hW.laws.down K (S'.f i).n (S'.f i).φ (Or.inr hcm) (S'.f i).pos (S'.f i).cusp
  obtain ⟨-, hae, hcard, -, -⟩ := hW.laws.bas K nK (RegularReciprocity.ofUnitaryCuspForm π h2 u)
  have key : ∀ P, P.IsMaximal → RegularReciprocity.W0.sph (RegularReciprocity.ofUnitaryCuspForm π h2 u) P → ∀ α β, RegularReciprocity.W0.sat (RegularReciprocity.ofUnitaryCuspForm π h2 u) P = {α, β} →
      RegularReciprocity.World.isobaricSpherical (∑ i, ({g i} : RegularReciprocity.W0.I K)) P ∧ RegularReciprocity.World.satI (∑ i, ({g i} : RegularReciprocity.W0.I K)) P = symPowerSatake k α β := by
    intro P hP hsP α β hab
    obtain ⟨v, hv⟩ := place K P hP
    have h1 := hφs P v hP hv hsP
    rw [hab] at h1
    obtain ⟨bb, hbb, hsum⟩ := hSs v α β h1
    have hgP := fun i => hgs i P v (bb i) hP hv (hbb i)
    refine ⟨isobaric_spherical_sum g _ P fun i _ => (hgP i).1, ?_⟩
    rw [isobaric_satake_sum, symPowerSatake, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hgP i).2, hSU i]
    simp
  have hMt : RegularReciprocity.World.FrobeniusSatakeMatch ι (∑ i, ({g i} : RegularReciprocity.W0.I K)) (k * w) (gen S) := by
    obtain ⟨B1, hB1⟩ := hYm
    obtain ⟨B2, hB2⟩ := hae
    refine ⟨B1 ∪ B2, fun P hP hoff f hf => ?_⟩
    have hsP := hB2 P hP (off_right hoff)
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 ((hcard P hP hsP).1.trans hrk2)
    have hY := hB1 P hP (off_left hoff) f hf
    simp only [RegularReciprocity.World.satI, Multiset.singleton_bind, hab, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] at hY
    have hfK : f⁻¹ ∈ Gal K := inv_mem hf.1
    have hSv : (gen S f⁻¹).val = symMat k (gen Y f⁻¹).val := by
      change RingHom.mapMatrix (algebraMap (Ol p) (Ql p)) (S f⁻¹).val =
        symMat k (RingHom.mapMatrix (algebraMap (Ol p) (Ql p)) (Y f⁻¹).val)
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hSym _ hfK, symMat_map]
    rw [hSv, hC _ k _ _ _ hY, (key P hP hsP α β hab).2, Polynomial.map_multiset_prod, symPowerSatake, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hj)
    set c : ℂ := (Real.sqrt (DworkFamily.St.qN K P) : ℂ)
    have hc : (c ^ w) ^ k = (c ^ w) ^ (k - j) * (c ^ w) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    have e1 : c ^ ((k : ℤ) * w) * (α ^ (k - j) * β ^ j) = (c ^ w * α) ^ (k - j) * (c ^ w * β) ^ j := by
      rw [mul_comm (k : ℤ) w, zpow_mul, zpow_natCast, hc]
      ring
    simp only [Function.comp_apply]
    rw [e1]
    simp [Polynomial.map_sub, map_mul, map_pow]
  have hSu : AutomorphyLifting.UnrAe K S := by
    obtain ⟨B0, hB0⟩ := hYu
    refine ⟨B0, fun P hP hoff x hx => Units.ext ?_⟩
    rw [hSym x (Subgroup.mem_inf.1 hx).2, hB0 P hP hoff x hx, Units.val_one, symMat_one, Units.val_one]
  have hinfA : ∀ j : Qb →+* Ql p, RegularReciprocity.World.isobaricInfinityType (∑ i, ({g i} : RegularReciprocity.W0.I K)) (ι.toRingHom.comp j) =
      (symPowerWeights k (a j) (b j)).map fun m : ℤ => (((k : ℤ) * w : ℤ) : ℂ) / 2 - m := by
    intro j
    have h1 := hφi (ι.toRingHom.comp j)
    rw [← hinf, hAut.inf j] at h1
    have h1' : RamanujanSelberg.HasInfinitesimalCharacter ((ι.toRingHom.comp j).comp (algebraMap K Qb)) φ {(w : ℂ) / 2 - a j, (w : ℂ) / 2 - b j} := by
      simpa using h1
    obtain ⟨bb, hbb, hsum⟩ := hSi _ _ _ h1'
    rw [isobaric_infinityType_sum, Finset.sum_congr rfl fun i _ => hgi i _ (bb i) (hbb i)]
    have e2 : ∑ i, bb i = ∑ i, (bb i).map fun z => z + (S'.x i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hSU i]
      simp
    rw [e2, ← hsum, symPowerWeights, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hinfA' : ∀ φ' : Qb →+* ℂ, RegularReciprocity.World.isobaricInfinityType (∑ i, ({g i} : RegularReciprocity.W0.I K)) φ' =
      (symPowerWeights k (a (ι.symm.toRingHom.comp φ')) (b (ι.symm.toRingHom.comp φ'))).map
        fun m : ℤ => (((k : ℤ) * w : ℤ) : ℂ) / 2 - m := by
    intro φ'
    conv_lhs => rw [← comp_symm ι φ']
    exact hinfA _
  have hne : ∀ j, a j ≠ b j := fun j => by simpa using (hAut.reg j).1
  have hAlg : RegularReciprocity.World.Alg (∑ i, ({g i} : RegularReciprocity.W0.I K)) (k * w) := by
    intro j z hz
    rw [hinfA'] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, rfl⟩
  have hReg : RegularReciprocity.World.Reg (∑ i, ({g i} : RegularReciprocity.W0.I K)) := by
    intro φ'
    rw [hinfA']
    refine (symPowerWeights_nodup k (hne _)).map ?_
    intro m m' h
    exact_mod_cast sub_right_injective h
  have hPs : RegularReciprocity.World.IsConjugateSelfDualTwist {RegularReciprocity.ofUnitaryCuspForm π h2 u} 1 := (hcsd hK).1 hAut.conjSelfDual₂
  have hPolF : RegularReciprocity.World.IsConjugateSelfDualTwist (∑ i, ({g i} : RegularReciprocity.W0.I K)) 1 := by
    intro c hc
    obtain ⟨B1, hB1⟩ := hPs c hc
    obtain ⟨B2, hB2⟩ := hae
    refine ⟨B1 ∪ B2, fun P hP hoff f hf => ?_⟩
    have hsP := hB2 P hP (off_right hoff)
    have hsc := hB2 (c • P) (max_smul c hP) (off_smul c (off_right hoff))
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 ((hcard P hP hsP).1.trans hrk2)
    have h1 := hB1 P hP (off_left hoff) f hf
    simp only [RegularReciprocity.World.satI, Multiset.singleton_bind, hab] at h1
    have hab' : RegularReciprocity.W0.sat (RegularReciprocity.ofUnitaryCuspForm π h2 u) (c • P) = {α⁻¹, β⁻¹} := by rw [h1]; simp
    rw [(key _ (max_smul c hP) hsc _ _ hab').2, (key P hP hsP α β hab).2, symPowerSatake_inv]
    simp
  obtain ⟨hSrep, hSunr, hSirr, -, -, -, -, -, -, -⟩ := (hG p (k + 1) K inferInstance).1 S
  obtain ⟨-, hcu⟩ := hW.cusp p ι True hW.laws.gal K _ (k * w) nK hAlg hReg fun _ => ⟨1, sgn_of hG p K hK, hPolF⟩
  obtain ⟨-, hMtS'⟩ := hW.calc'.m K nK p ι (k + 1) _ (k * w) (gen S) (hSrep.1 hSr) (hSunr.1 hSu)
  obtain ⟨hrk, -⟩ := hMtS' hMt
  obtain ⟨t, ht⟩ := hcu (k + 1) (gen S) (Nat.succ_pos k) (hSrep.1 hSr) (hSunr.1 hSu) (hSirr.1 hirr) hMt
  have hrkt : RegularReciprocity.W0.rk t = k + 1 := by rw [ht] at hrk; simpa [RegularReciprocity.World.rank] using hrk
  obtain ⟨hsurj, hBL⟩ := hA hW.laws p (k + 1) ι K nK
  obtain ⟨Ψ, hn, u', rfl⟩ := hsurj t hrkt
  obtain ⟨-, hsphL, hinfL, hcsdL, hattL⟩ := hBL Ψ hn u'
  refine ⟨Ψ, ⟨(hcsdL hK).2 (by rw [← ht]; exact hPolF), (hattL _ S).2 ⟨hSr, hSu, by rw [← ht]; exact hMt⟩, ?_, ?_⟩, ?_⟩
  · exact fun j => ⟨symPowerWeights_nodup k (hne j), by simp [symPowerWeights]⟩
  · intro j
    rw [hinfL, ← isobaric_infinityType_singleton, ← ht]
    exact hinfA j
  · intro P hP hπP
    have hsP := (hsph P).1 hπP
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 ((hcard P hP hsP).1.trans hrk2)
    rw [hsphL, ← isobaric_spherical_singleton, ← ht]
    exact (key P hP hsP α β hab).1

end DeRhamReciprocity.F.SymmetricPowerTransfer
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.InductionSymmetricAssembly
open DeRhamReciprocity.F.InductionSymmetricPowerStatements

theorem inductionSymmetricPowerTransfer_of (hU : InducedUnramifiedAlmostEverywhere) (hP : InducedTracePolarised) (hC : SymPowerCharpoly) : DeRhamReciprocity.F.TrB := fun hW hG hA hAP =>
  ⟨DeRhamReciprocity.F.AutomorphicInductionTransfer.inductionTransfer_of hW hG hA hAP hU hP, DeRhamReciprocity.F.SymmetricPowerTransfer.symmetricPowerTransfer_of hW hG hA hC⟩

end DeRhamReciprocity.F.InductionSymmetricAssembly
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerMultiplicative

variable {A : Type} [CommRing A]

def uu (x : Matrix (Fin 2) (Fin 2) A) : A[X] := C (x 0 0) + C (x 1 0) * X
def vv (x : Matrix (Fin 2) (Fin 2) A) : A[X] := C (x 0 1) + C (x 1 1) * X

theorem symMat_apply (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) (i j : Fin (k + 1)) :
    DeRhamReciprocity.F.symMat k x i j = ((uu x) ^ (k - j.val) * (vv x) ^ j.val).coeff i.val := rfl

theorem natDegree_fst_linearForm_le_one (x : Matrix (Fin 2) (Fin 2) A) : (uu x).natDegree ≤ 1 := by
  unfold uu; compute_degree!

theorem natDegree_snd_linearForm_le_one (x : Matrix (Fin 2) (Fin 2) A) : (vv x).natDegree ≤ 1 := by
  unfold vv; compute_degree!

theorem deg_pow (p : A[X]) (hp : p.natDegree ≤ 1) (a : ℕ) : (p ^ a).natDegree ≤ a :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left a hp)

def phi (x : Matrix (Fin 2) (Fin 2) A) : MvPolynomial (Fin 2) A →ₐ[A] A[X] := MvPolynomial.aeval ![vv x, uu x]

theorem hom_lin (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) (P : A[X]) (hP : P.natDegree ≤ k) :
    phi x (homogenize P k) = ∑ l ∈ Finset.range (k + 1), C (P.coeff l) * ((uu x) ^ (k - l) * (vv x) ^ l) := by
  conv_lhs => rw [P.as_sum_range' (k + 1) (Nat.lt_succ_of_le hP)]
  rw [homogenize_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← C_mul_X_pow_eq_monomial, homogenize_C_mul, homogenize_X_pow (Nat.le_of_lt_succ (Finset.mem_range.1 hl))]
  simp [phi]
  ring

theorem hom_pow (p : A[X]) (hp : p.natDegree ≤ 1) (a : ℕ) : homogenize (p ^ a) a = (homogenize p 1) ^ a := by
  induction a with
  | zero => simp [homogenize_one]
  | succ a ih => rw [pow_succ, homogenize_mul _ _ (deg_pow p hp a) hp, ih, pow_succ]

theorem subst_homogenize_fst_linearForm (x y : Matrix (Fin 2) (Fin 2) A) : phi x (homogenize (uu y) 1) = uu (x * y) := by
  simp [uu, vv, phi, homogenize_add, homogenize_C, homogenize_C_mul, homogenize_X, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem subst_homogenize_snd_linearForm (x y : Matrix (Fin 2) (Fin 2) A) : phi x (homogenize (vv y) 1) = vv (x * y) := by
  simp [uu, vv, phi, homogenize_add, homogenize_C, homogenize_C_mul, homogenize_X, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem col (k j : ℕ) (hj : j ≤ k) (x y : Matrix (Fin 2) (Fin 2) A) :
    (uu (x * y)) ^ (k - j) * (vv (x * y)) ^ j = phi x (homogenize ((uu y) ^ (k - j) * (vv y) ^ j) k) := by
  have h : homogenize ((uu y) ^ (k - j) * (vv y) ^ j) k =
      homogenize ((uu y) ^ (k - j)) (k - j) * homogenize ((vv y) ^ j) j := by
    rw [← homogenize_mul _ _ (deg_pow _ (natDegree_fst_linearForm_le_one y) _) (deg_pow _ (natDegree_snd_linearForm_le_one y) _), Nat.sub_add_cancel hj]
  rw [h, hom_pow _ (natDegree_fst_linearForm_le_one y), hom_pow _ (natDegree_snd_linearForm_le_one y), map_mul, map_pow, map_pow, subst_homogenize_fst_linearForm, subst_homogenize_snd_linearForm]

theorem symMat_mul (k : ℕ) (x y : Matrix (Fin 2) (Fin 2) A) :
    DeRhamReciprocity.F.symMat k (x * y) = DeRhamReciprocity.F.symMat k x * DeRhamReciprocity.F.symMat k y := by
  ext i j
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  have hd : ((uu y) ^ (k - j.val) * (vv y) ^ j.val).natDegree ≤ k := by
    refine natDegree_mul_le.trans ?_
    have := Nat.add_le_add (deg_pow _ (natDegree_fst_linearForm_le_one y) (k - j.val)) (deg_pow _ (natDegree_snd_linearForm_le_one y) j.val)
    omega
  rw [symMat_apply, col k j.val hj, hom_lin k x _ hd, finset_sum_coeff, Matrix.mul_apply]
  rw [Finset.sum_range (fun l => coeff (C (((uu y) ^ (k - j.val) * (vv y) ^ j.val).coeff l) *
    ((uu x) ^ (k - l) * (vv x) ^ l)) i.val)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_C_mul, symMat_apply, symMat_apply, mul_comm]

end DeRhamReciprocity.F.SymmetricPowerMultiplicative
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerTriangular
open DeRhamReciprocity.F.SymmetricPowerMultiplicative

variable {A : Type} [Field A]

theorem symMat_one' (k : ℕ) : DeRhamReciprocity.F.symMat k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  simp [DeRhamReciprocity.F.symMat, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

theorem charpoly_symMat_conj (k : ℕ) (P Q T : Matrix (Fin 2) (Fin 2) A) (h : Q * P = 1) :
    (DeRhamReciprocity.F.symMat k (P * T * Q)).charpoly = (DeRhamReciprocity.F.symMat k T).charpoly := by
  rw [symMat_mul, symMat_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← symMat_mul, h, symMat_one',
    Matrix.one_mul]

def pr (k : ℕ) (a b : A) : A[X] := ((Multiset.range (k + 1)).map fun j : ℕ => X - C (a ^ (k - j) * b ^ j)).prod

theorem symPowerPoly_eq_prod (k : ℕ) (a b : A) : pr k a b = ∏ j ∈ Finset.range (k + 1), (X - C (a ^ (k - j) * b ^ j)) := rfl

theorem pr_swap (k : ℕ) (a b : A) : pr k a b = pr k b a := by
  rw [symPowerPoly_eq_prod, symPowerPoly_eq_prod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have e1 : k + 1 - 1 - j = k - j := by omega
  have e2 : k - (k - j) = j := by omega
  rw [e1, e2, mul_comm]

theorem tri (k : ℕ) (T : Matrix (Fin 2) (Fin 2) A) (hT : T 1 0 = 0) :
    (DeRhamReciprocity.F.symMat k T).charpoly = pr k (T 0 0) (T 1 1) := by
  have hv : ∀ j : ℕ, (vv T ^ j).natDegree ≤ j := fun j => deg_pow _ (natDegree_snd_linearForm_le_one T) j
  have hu : uu T = C (T 0 0) := by simp [uu, hT]
  have hup : (DeRhamReciprocity.F.symMat k T).IsUpperTriangular := by
    intro i j hij
    rw [symMat_apply, hu, ← C_pow, coeff_C_mul]
    have hlt : (vv T ^ j.val).natDegree < i.val := (hv j.val).trans_lt hij
    rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  rw [Matrix.charpoly_of_isUpperTriangular _ hup, symPowerPoly_eq_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [symMat_apply, hu, ← C_pow, coeff_C_mul]
  have := coeff_pow_of_natDegree_le (m := j.val) (natDegree_snd_linearForm_le_one T)
  rw [mul_one] at this
  rw [this]
  simp [vv]

end DeRhamReciprocity.F.SymmetricPowerTriangular
end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerCharpoly
open DeRhamReciprocity.F.SymmetricPowerMultiplicative DeRhamReciprocity.F.SymmetricPowerTriangular

theorem symPowerCharpoly_holds : DeRhamReciprocity.F.InductionSymmetricPowerStatements.SymPowerCharpoly := by
  intro A _ _ k x α β hx
  have h2 := Matrix.charpoly_fin_two x
  rw [hx] at h2
  have e0 := congrArg (Polynomial.eval 0) h2
  have e1 := congrArg (Polynomial.eval 1) h2
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_add] at e0 e1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at e0 e1
  have htr : x 0 0 + x 1 1 = α + β := by linear_combination e1 - e0
  have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = α * β := by linear_combination -e0
  have hroot : α ^ 2 - (x 0 0 + x 1 1) * α + (x 0 0 * x 1 1 - x 0 1 * x 1 0) = 0 := by
    rw [htr, hdet]; ring
  change _ = pr k α β
  by_cases hc : x 1 0 = 0
  · rw [tri k x hc]
    rw [hc, mul_zero, sub_zero] at hdet
    have hq : (x 0 0 - α) * (x 0 0 - β) = 0 := by linear_combination x 0 0 * htr - hdet
    rcases mul_eq_zero.1 hq with h | h
    · have ha : x 0 0 = α := sub_eq_zero.1 h
      have hd : x 1 1 = β := by linear_combination htr - ha
      rw [ha, hd]
    · have ha : x 0 0 = β := sub_eq_zero.1 h
      have hd : x 1 1 = α := by linear_combination htr - ha
      rw [ha, hd, pr_swap]
  · set P : Matrix (Fin 2) (Fin 2) A := !![α - x 1 1, 1; x 1 0, 0] with hP
    set Q : Matrix (Fin 2) (Fin 2) A := !![0, (x 1 0)⁻¹; 1, (x 1 1 - α) * (x 1 0)⁻¹] with hQ
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two, hc] <;> field_simp <;> ring
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two, hc] <;> field_simp <;> ring
    have hxT : x = P * (Q * x * P) * Q := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    have h10 : (Q * x * P) 1 0 = 0 := by
      simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      field_simp
      linear_combination (-1 : A) * hroot
    have h00 : (Q * x * P) 0 0 = α := by
      simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      field_simp
      ring
    have h11 : (Q * x * P) 1 1 = β := by
      simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      field_simp
      linear_combination htr
    rw [hxT, charpoly_symMat_conj k P Q _ hQP, tri k _ h10, h00, h11]

end DeRhamReciprocity.F.SymmetricPowerCharpoly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.InductionSymmetricPowerStatements.ConjugationTraceCyclotomic
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

lemma trGen {p a : ℕ} [Fact p.Prime] (R : Rep a (Ol p)) (g : G) :
    (gen R g).val.trace = algebraMap (Ol p) (Ql p) (R g).val.trace :=
  (AddMonoidHom.map_trace (algebraMap (Ol p) (Ql p)) _).symm

lemma epsMul (p : ℕ) [Fact p.Prime] (g h : G) : eps p (g * h) = eps p g * eps p h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

lemma epsConj (p : ℕ) [Fact p.Prime] (g s : G) : eps p (g⁻¹ * s * g) = eps p s := by
  rw [epsMul, epsMul, mul_right_comm, ← epsMul, inv_mul_cancel]
  have : eps p 1 = 1 := by
    have h : (1 : G).toRingEquiv = 1 := rfl
    simp only [eps, h, map_one, Units.val_one, PadicInt.coe_one]
  rw [this, one_mul]

lemma homOne {a : ℕ} {A : Type} [CommRing A] {H : Subgroup G} {r : Rep a A} (h : IsHom H r) :
    r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at this
  exact mul_left_cancel (a := r 1) (by rw [mul_one]; exact this.symm)

lemma trConj {a : ℕ} {A : Type} [CommRing A] {H : Subgroup G} {r : Rep a A} (h : IsHom H r)
    {m x : G} (hm : m ∈ H) (hx : x ∈ H) : (r (m⁻¹ * x * m)).val.trace = (r x).val.trace := by
  have hi : r m⁻¹ = (r m)⁻¹ := by
    have := h m⁻¹ (H.inv_mem hm) m hm
    rw [inv_mul_cancel, homOne h] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [h _ (H.mul_mem (H.inv_mem hm) hx) _ hm, h _ (H.inv_mem hm) _ hx, hi, Units.val_mul, Units.val_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

lemma trInd {A I : Type} [CommRing A] [Fintype I] {N d : ℕ} {L M : Fld} {σ : I → G} {e : Fin N ≃ I × Fin d}
    {Z : Rep d A} {B : Rep N A} (h : IsInducedInBasis L M σ e Z B) {g : G} (hg : g ∈ Gal L) :
    (B g).val.trace = ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal M then (Z ((σ i)⁻¹ * g * σ i)).val.trace else 0 := by
  rw [Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, h g hg, Equiv.apply_symm_apply]
  split_ifs <;> simp [Matrix.trace]

lemma normCM {F L : Fld} (hc : CM F L) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L := by
  have hLF : Gal L ≤ Gal F := Gal_anti hc.le
  by_cases hsL : s ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem hsL hg) ((Gal L).inv_mem hsL)
  · have h1 : s * g ∉ Gal L := fun h => hsL (by simpa using (Gal L).mul_mem h ((Gal L).inv_mem hg))
    have h2 : s⁻¹ ∉ Gal L := fun h => hsL (by simpa using (Gal L).inv_mem h)
    exact hc.two _ ((Gal F).mul_mem hs (hLF hg)) _ ((Gal F).inv_mem hs) h1 h2

lemma conj_mem_gal_realSubfield {c : G} (hc : GreenbergWilesCohomology.Conj c) (K : Fld) : c ∈ Gal (kp K) := by
  refine mem_Gal.2 fun x hx => ?_
  have hx' : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := (inf_le_right : kp K ≤ _) hx
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx' c (Subgroup.subset_closure hc)

lemma existsConj : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨j⟩ : Nonempty (Qb →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let _ := j.toRingHom.toAlgebra
  exact ⟨c.restrictNormal Qb, j.toRingHom, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩

end DeRhamReciprocity.F.InductionSymmetricPowerStatements.ConjugationTraceCyclotomic
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.InductionSymmetricPowerStatements.InducedPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.InductionSymmetricPowerStatements.ConjugationTraceCyclotomic

lemma conjIff {F M : Fld} (hc : CM F M) {c y : G} (hcF : c ∈ Gal F) :
    c * y * c⁻¹ ∈ Gal M ↔ y ∈ Gal M := by
  constructor
  · intro h
    have := normCM hc ((Gal F).inv_mem hcF) h
    simpa [mul_assoc] using this
  · exact normCM hc hcF

theorem inducedTracePolarised₂ : InducedTracePolarised := by
  intro p N d _ L M I _ σ e Z B w hL hM hLM hR hB hZ hBr hP s hs hsL g hg
  obtain ⟨c, hc⟩ := existsConj
  have hcM : c ∈ Gal (kp M) := conj_mem_gal_realSubfield hc M
  have hcL : c ∈ Gal (kp L) := conj_mem_gal_realSubfield hc L
  have hcnM : c ∉ Gal M := hM.1.cx c hc
  have hcnL : c ∉ Gal L := hL.1.cx c hc
  have hLF : Gal L ≤ Gal (kp L) := Gal_anti hL.1.le
  have hmem : ∀ i, s⁻¹ * σ i * c ∈ Gal L := fun i => by
    have h1 : σ i * c ∉ Gal L := fun h => hcnL (by simpa using (Gal L).mul_mem ((Gal L).inv_mem (hR.1 i)) h)
    have h2 : s⁻¹ ∉ Gal L := fun h => hsL (by simpa using (Gal L).inv_mem h)
    have := hL.1.two _ ((Gal _).inv_mem hs) _ ((Gal _).mul_mem (hLF (hR.1 i)) hcL) h2 h1
    simpa [mul_assoc] using this
  choose j hj using fun i => (hR.2 _ (hmem i)).exists
  have hinj : Function.Injective j := by
    intro i i' hii
    have h1 := hj i
    have h2 := hj i'
    rw [hii] at h1
    have h3 : c⁻¹ * ((σ i')⁻¹ * σ i) * c ∈ Gal M := by
      have := (Gal M).mul_mem ((Gal M).inv_mem h2) h1
      convert this using 1
      group
    have h4 : (σ i')⁻¹ * σ i ∈ Gal M := by
      have := normCM hM.1 hcM h3
      simpa [mul_assoc] using this
    have h5 : (σ i)⁻¹ * σ i ∈ Gal M := by simp
    exact ((hR.2 _ (hR.1 i)).unique h4 h5).trans rfl |>.symm
  have hbij : Function.Bijective j := Finite.injective_iff_bijective.1 hinj
  have hsg : s * g * s⁻¹ ∈ Gal L := normCM hL.1 hs hg
  rw [trGen, trGen, trInd hB hsg, trInd hB ((Gal L).inv_mem hg), map_sum, map_sum, Finset.mul_sum]
  conv_rhs => rw [← (Equiv.ofBijective j hbij).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.ofBijective_apply]
  set m := (σ (j i))⁻¹ * (s⁻¹ * σ i * c) with hm
  set x := (σ (j i))⁻¹ * g * σ (j i) with hx
  have hmM : m ∈ Gal M := hj i
  have e1 : (σ i)⁻¹ * (s * g * s⁻¹) * σ i = c * (m⁻¹ * x * m) * c⁻¹ := by
    simp only [hm, hx]; group
  have e2 : (σ (j i))⁻¹ * g⁻¹ * σ (j i) = x⁻¹ := by simp only [hx]; group
  rw [e1, e2, conjIff hM.1 hcM]
  by_cases hxM : x ∈ Gal M
  · have hh : m⁻¹ * x * m ∈ Gal M := (Gal M).mul_mem ((Gal M).mul_mem ((Gal M).inv_mem hmM) hxM) hmM
    rw [if_pos hh, if_pos ((Gal M).inv_mem hxM)]
    have key := hP c hcM hcnM _ hh
    rw [trGen, trGen] at key
    have e3 : (m⁻¹ * x * m)⁻¹ = m⁻¹ * x⁻¹ * m := by group
    have e4 : eps p (m⁻¹ * x * m) = eps p g := by
      rw [epsConj, hx, epsConj]
    rw [e3, trConj hZ.1 hmM ((Gal M).inv_mem hxM), e4] at key
    exact key
  · have hh : m⁻¹ * x * m ∉ Gal M := fun h => hxM (by
      have := (Gal M).mul_mem ((Gal M).mul_mem hmM h) ((Gal M).inv_mem hmM)
      simpa [mul_assoc] using this)
    rw [if_neg hh, if_neg (fun h => hxM (by simpa using (Gal M).inv_mem h)), map_zero, mul_zero]

end DeRhamReciprocity.F.InductionSymmetricPowerStatements.InducedPolarisation
end
end
section

namespace DeRhamReciprocity.F.InductionSymmetricPowerStatements

theorem inducedTracePolarised_holds : InducedTracePolarised := InducedPolarisation.inducedTracePolarised₂

end DeRhamReciprocity.F.InductionSymmetricPowerStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.RegularAlgebraicPotUnramified
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def RegularAlgebraicOfAutomorphic : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι (AutomorphyLifting.E.hf n) μ r π → π.IsRegularAlgebraic
def CharacterPotentiallyUnramified : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (r : Rep 1 (Ol p)) (P : Ideal Zb), FiniteDimensional ℚ K →
  IsRep (Gal K) r → P.IsMaximal → (p : Zb) ∉ P → ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧ Unram N P r
end DeRhamReciprocity.F.RegularAlgebraicPotUnramified
end
end
