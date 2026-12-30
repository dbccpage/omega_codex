import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CochainAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.SquareZeroRing
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Reduction
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.HeightInvariance
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace PerfectPairingCharacterModule
section pair
variable {Λ Γ N N' : Type} [CommRing Λ] [Group Γ] [AddCommGroup N] [Module Λ N] [AddCommGroup N']
  (m : ℕ) [NeZero m] (B : N →+ N' →+ ZMod m)
def pairingCharacter : N' →+ CharacterModule N where
  toFun w := (DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m).comp (B.flip w)
  map_zero' := by ext v; show DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m (B v 0) = 0; rw [map_zero, map_zero]
  map_add' w w' := by
    ext v; show DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m (B v (w + w')) = DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m (B v w) + DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m (B v w'); rw [map_add, map_add]
theorem pairingCharacter_apply (w : N') (v : N) : pairingCharacter m B w v = DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m (B v w) := rfl
theorem chOf_bijective (hN : ∀ v : N, m • v = 0) (hB : Function.Bijective fun w : N' => B.flip w) :
    Function.Bijective (pairingCharacter m B) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun w h => ?_
    have h1 : B.flip w = B.flip 0 := by
      ext v
      have := DFunLike.congr_fun h v
      rw [pairingCharacter_apply] at this
      rw [map_zero, AddMonoidHom.zero_apply, AddMonoidHom.flip_apply]
      exact DualEmbeddingDimensionShift.eps_inj m (this.trans (map_zero _).symm)
    exact hB.1 h1
  · intro ψ
    have hv : ∀ v, ∃ z, DualEmbeddingDimensionShift.zmodToRatAddCircle₂ m z = ψ v := fun v =>
      DualEmbeddingDimensionShift.eps_range m (ψ v) (by rw [← map_nsmul, hN, map_zero])
    choose f hf using hv
    let fA : N →+ ZMod m :=
      { toFun := f
        map_zero' := DualEmbeddingDimensionShift.eps_inj m (by rw [hf, map_zero, map_zero])
        map_add' := fun v v' => DualEmbeddingDimensionShift.eps_inj m (by rw [hf, map_add, map_add, hf, hf]) }
    obtain ⟨w, hw⟩ := hB.2 fA
    refine ⟨w, ?_⟩
    ext v
    rw [pairingCharacter_apply, ← hf v]
    exact congrArg _ (DFunLike.congr_fun hw v)
end pair
section rep
variable {Λ Γ N N' : Type} [CommRing Λ] [Group Γ] [AddCommGroup N] [Module Λ N] [AddCommGroup N']
  {m : ℕ} [NeZero m] (B : N →+ N' →+ ZMod m) [Module (ZMod m) N'] [Module (ZMod m) (CharacterModule N)]
  (ρ : Representation Λ Γ N) (ρ' : Representation (ZMod m) Γ N')
theorem chOf_equivariant (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) (γ : Γ) (w : N') :
    pairingCharacter m B (ρ' γ w) = DualTorsionRepresentation.characterContragredientRep (m := m) ρ γ (pairingCharacter m B w) := by
  ext v
  rw [DualTorsionRepresentation.characterContragredientRep_apply, pairingCharacter_apply, pairingCharacter_apply, ← hB γ (ρ γ⁻¹ v) w]
  congr 2
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
variable {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (ι : Γ →* 𝒢) {T' : Type} [CommRing T'] [Algebra (ZMod m) T']
  (a' : (ArithmeticGroupCohomology.Level.triv (ZMod m) K).Act T')
def pairingCharacterFn (F : ArithmeticGroupCohomology.Fn a' N') : ArithmeticGroupCohomology.Fn a' (CharacterModule N) :=
  ⟨fun g => pairingCharacter m B (ArithmeticGroupCohomology.Fn.val (a := a') F g), fun k g => by
    refine Eq.trans ?_ (one_smul (ZMod m) _).symm
    show pairingCharacter m B (ArithmeticGroupCohomology.Fn.val (a := a') F (g * k.1)) = pairingCharacter m B (ArithmeticGroupCohomology.Fn.val (a := a') F g)
    rw [CosetRepresentativeEquiv.fn_inv a' F g k.1 k.2]⟩
theorem pairingCharacterFn_val (F : ArithmeticGroupCohomology.Fn a' N') (g : 𝒢) : ArithmeticGroupCohomology.Fn.val (a := a') (pairingCharacterFn B a' F) g = pairingCharacter m B (ArithmeticGroupCohomology.Fn.val (a := a') F g) := rfl
def pairingCharacterCoefHom : AutomorphicCohomology.coefficientModule a' ρ' ι →+ AutomorphicCohomology.coefficientModule a' (DualTorsionRepresentation.characterContragredientRep (m := m) ρ) ι where
  toFun F := pairingCharacterFn B a' F
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero (pairingCharacter m B)
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add (pairingCharacter m B) _ _
theorem pairingCharacterCoefHom_bijective (hN : ∀ v : N, m • v = 0) (hB : Function.Bijective fun w : N' => B.flip w) :
    Function.Bijective (pairingCharacterCoefHom B ρ ρ' ι a') := by
  have hc := chOf_bijective m B hN hB
  constructor
  · intro F F' h
    refine ArithmeticGroupCohomology.Fn.ext (a := a') fun g => hc.1 ?_
    have := congrArg (fun G : ArithmeticGroupCohomology.Fn a' (CharacterModule N) => ArithmeticGroupCohomology.Fn.val (a := a') G g) h
    exact this
  · intro G
    let e := AddEquiv.ofBijective (pairingCharacter m B) hc
    refine ⟨(⟨fun g => e.symm (ArithmeticGroupCohomology.Fn.val (a := a') G g), fun k g => by
      refine Eq.trans ?_ (one_smul (ZMod m) _).symm
      show e.symm (ArithmeticGroupCohomology.Fn.val (a := a') G (g * k.1)) = e.symm (ArithmeticGroupCohomology.Fn.val (a := a') G g)
      rw [CosetRepresentativeEquiv.fn_inv a' G g k.1 k.2]⟩ : ArithmeticGroupCohomology.Fn a' N'), ArithmeticGroupCohomology.Fn.ext (a := a') fun g => ?_⟩
    show pairingCharacter m B (e.symm _) = _
    exact e.apply_symm_apply _
theorem pairingCharacterCoefHom_equivariant (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) (γ : Γ) (F : ArithmeticGroupCohomology.Fn a' N') :
    pairingCharacterCoefHom B ρ ρ' ι a' ((AutomorphicCohomology.coefficientModule a' ρ' ι).ρ γ F) = (AutomorphicCohomology.coefficientModule a' (DualTorsionRepresentation.characterContragredientRep (m := m) ρ) ι).ρ γ (pairingCharacterCoefHom B ρ ρ' ι a' F) :=
  ArithmeticGroupCohomology.Fn.ext (a := a') fun g => chOf_equivariant B ρ ρ' hB γ _
theorem pairingCharacterCoefHom_smul (t' : T') (F : ArithmeticGroupCohomology.Fn a' N') :
    pairingCharacterCoefHom B ρ ρ' ι a' (t' • F) = t' • pairingCharacterCoefHom B ρ ρ' ι a' F := by
  refine ArithmeticGroupCohomology.Fn.ext (a := a') fun g => ?_
  show pairingCharacter m B (ArithmeticGroupCohomology.Fn.val (a := a') (t' • F) g) = ArithmeticGroupCohomology.Fn.val (a := a') (t' • pairingCharacterFn B a' F) g
  rw [ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Fn.smul_val, CochainKillingCriterion.transl_eq', CochainKillingCriterion.transl_eq']
  let u := (pairingCharacter m B).toZModLinearMap m
  show u _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul]; rfl
end rep
end PerfectPairingCharacterModule
end IntegralDuality
namespace IntegralDuality
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
namespace PerfectPairingCharacterModule
variable {Λ T Γ 𝒢 N N' Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [AddCommGroup N'] [MulAction Γ Y] {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T)
  (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) {m : ℕ} [NeZero m] [Module (ZMod m) N']
  [Module (ZMod m) (CharacterModule N)] (ρ' : Representation (ZMod m) Γ N') {T' : Type} [CommRing T']
  [Algebra (ZMod m) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod m) K).Act T') (B : N →+ N' →+ ZMod m) (r j : ℕ)
  (e : groupHomology (Rep.of (Top.finRho (Cos ι K) ρ)) r ≃ₗ[Λ] Hcs 𝒮 (funRep (Cos ι K) (Rep.of ρ)) j)
theorem kill_gen (hN : ∀ v : N, m • v = 0) (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w)
    (hbij : Function.Bijective fun w : N' => B.flip w) {n : ℕ} (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    (he : ∀ φ F G, Top.IsKer ρ φ → X.Bd φ → Top.IsFinsuppKernelMap φ F → Top.IsFunctionKernelMap φ G → ∀ x,
      e (groupHomology.map (MonoidHom.id Γ) F r x) = (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr.map G j (e x))
    (t : T) (t' : T') (c : 𝒢 → ℤ) (hA : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a.op t) g = (c g : Λ))
    (hA' : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a'.op t') g = (c g⁻¹ : ZMod m)) (hK : ∀ y : AutomorphicCohomology.coefficientCohomology a' ρ' ι r, t' • y = 0) :
    ∀ x : Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) j, t • x = 0 := by
  obtain ⟨F, hG1, hG2⟩ := MultiplicativelyClosedKillers.good_gen a ρ ι 𝒮 a' r j e hN X hX he t t' c hA hA'
  have k1 := (CochainKillingCriterion.kills_iff (AutomorphicCohomology.coefficientModule a' ρ' ι) r t').1 hK
  let E := AddEquiv.ofBijective (pairingCharacterCoefHom B ρ ρ' ι a') (pairingCharacterCoefHom_bijective B ρ ρ' ι a' hN hbij)
  have hE : ∀ v, E v = pairingCharacterCoefHom B ρ ρ' ι a' v := fun v => rfl
  have k2 := CochainKillingCriterion.killsCohomologyOnCochains_of_bijective (CochainKillingCriterion.repAddMonoidHom (AutomorphicCohomology.coefficientModule a' (DualTorsionRepresentation.characterContragredientRep (m := m) ρ) ι).ρ)
    (CochainKillingCriterion.repAddMonoidHom (AutomorphicCohomology.coefficientModule a' ρ' ι).ρ) (fun v => t' • v) (fun v => t' • v) E.symm.toAddMonoidHom E.symm.bijective
    (fun γ v => E.injective (by
      show E (E.symm _) = E ((AutomorphicCohomology.coefficientModule a' ρ' ι).ρ γ (E.symm v))
      rw [E.apply_symm_apply, hE, pairingCharacterCoefHom_equivariant B ρ ρ' ι a' hB, ← hE, E.apply_symm_apply]; rfl))
    (fun v => E.injective (by
      show E (E.symm _) = E (t' • E.symm v)
      rw [E.apply_symm_apply, hE, pairingCharacterCoefHom_smul, ← hE, E.apply_symm_apply])) r k1
  have k3 := CochainKillingCriterion.killsCohomologyOnCochains_of_bijective (CochainKillingCriterion.repAddMonoidHom (ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))).ρ)
    (CochainKillingCriterion.repAddMonoidHom (AutomorphicCohomology.coefficientModule a' (DualTorsionRepresentation.characterContragredientRep (m := m) ρ) ι).ρ) (ContragredientCharacterModule.chMap F).hom (fun v => t' • v)
    (DualTorsionRepresentation.finsuppCharacterToCoef ρ ι a') (DualTorsionRepresentation.finsuppCharacterToCoef_bijective ρ ι a') (fun γ ψ => DualTorsionRepresentation.finsuppCharacterToCoef_equivariant ρ ι a' γ ψ) hG2 r k2
  have k4 := CochainKillingCriterion.map_eq_zero_of_killsCohomologyOnCochains _ (ContragredientCharacterModule.chMap F) r k3
  have k5 := (uctKill Λ Γ (Rep.of (Top.finRho (Cos ι K) ρ)) F r).1.2 k4
  intro x
  obtain ⟨y, hy⟩ := CoefficientEquivalenceCochains.exists_relCl (𝒜 := InvariantDownwardFamily.all.fr) (ℬ := 𝒮.fr) (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) x
  have h1 := hG1 x (e.symm y) (by rwa [e.apply_symm_apply])
  rw [k5] at h1
  have h2 : e ((0 : groupHomology (Rep.of (Top.finRho (Cos ι K) ρ)) r ⟶ _).hom (e.symm y)) = 0 := by
    rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  rw [h2] at h1
  exact CoefficientEquivalenceCochains.eq_zero_of_relCl_zero _ h1
end PerfectPairingCharacterModule
end IntegralDuality
end
end
section
open ArithmeticGroupCohomology.Top (Cos)
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem dualK : FixedLevelDuality := by
  intro Λ T Γ 𝒢 N N' Y _ _ _ _ _ _ _ _ _ K a ρ ι 𝒮 n p k _ ρ' T' _ _ a' B G I' hG hp hN hB hbij hS j hj hK
  obtain ⟨X, hX⟩ := hG
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  let _ : Module (ZMod (p ^ k)) (CharacterModule N) := AddCommGroup.zmodModule fun ψ => by
    ext v; show (p ^ k) • ψ v = 0; rw [← map_nsmul, hN, map_zero]
  obtain ⟨r, hr, rfl⟩ : ∃ r, r ≤ n ∧ j = n - r := ⟨n - j, Nat.sub_le _ _, by omega⟩
  rw [show n - (n - r) = r by omega] at hK
  obtain ⟨e, he⟩ := ((Top.dual Γ Y (Cos ι K) Λ N 𝒮 n X ρ) r).2 hr
  have hgen : ∀ t ∈ G, ∀ x : Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) (n - r), t • x = 0 := fun t ht => by
    obtain ⟨t', ht', c, hc⟩ := hS t ht
    exact PerfectPairingCharacterModule.kill_gen a ρ ι 𝒮 ρ' a' B r (n - r) e hN hB hbij X hX he t t' c (fun g => (hc g).1)
      (fun g => by simpa using (hc g).2) (hK t' ht')
  have hle : Ideal.span G ≤ Module.annihilator T (Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) (n - r)) :=
    Ideal.span_le.2 fun t ht => Module.mem_annihilator.2 (hgen t ht)
  intro s hs x
  exact Module.mem_annihilator.1 (hle hs) x
end IntegralDuality
end
end
section
open Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace PositiveDefiniteCell

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

abbrev Mxn (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

abbrev hermitianSubspace (n : ℕ) : Submodule ℝ (Mxn n) := selfAdjoint.submodule ℝ (Mxn n)

theorem star_I_smul {n : ℕ} (X : Mxn n) : star (Complex.I • X) = -(Complex.I • star X) := by
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]

def skewLin (n : ℕ) : skewAdjoint (Mxn n) ≃ₗ[ℝ] selfAdjoint (Mxn n) where
  toFun X := ⟨Complex.I • X.1, by
    rw [selfAdjoint.mem_iff, star_I_smul, skewAdjoint.mem_iff.1 X.2, smul_neg, neg_neg]⟩
  invFun Y := ⟨(-Complex.I) • Y.1, by
    rw [skewAdjoint.mem_iff, neg_smul, star_neg, star_I_smul, selfAdjoint.mem_iff.1 Y.2, neg_neg]⟩
  map_add' X Y := Subtype.ext (smul_add _ _ _)
  map_smul' r X := Subtype.ext (smul_comm _ _ _)
  left_inv X := Subtype.ext (by
    show (-Complex.I) • Complex.I • X.1 = X.1
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])
  right_inv Y := Subtype.ext (by
    show Complex.I • (-Complex.I) • Y.1 = Y.1
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul])

theorem finrank_herm (n : ℕ) : Module.finrank ℝ (hermitianSubspace n) = n ^ 2 := by
  have d := StarModule.decomposeProdAdjoint ℝ (Mxn n)
  have : Module.Finite ℝ (selfAdjoint (Mxn n) × skewAdjoint (Mxn n)) := Module.Finite.equiv d
  have : Module.Finite ℝ (selfAdjoint (Mxn n)) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (skewAdjoint (Mxn n))) fun x => ⟨(x, 0), rfl⟩
  have : Module.Finite ℝ (skewAdjoint (Mxn n)) :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (selfAdjoint (Mxn n)) _) fun x => ⟨(0, x), rfl⟩
  have e1 := d.finrank_eq
  have e2 := (skewLin n).finrank_eq
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_prod, e2] at e1
  simp only [Fintype.card_fin] at e1
  have e3 : Module.finrank ℝ (hermitianSubspace n) = Module.finrank ℝ (selfAdjoint (Mxn n)) := rfl
  rw [e3, sq]
  linarith

def posCone (n : ℕ) : Set (hermitianSubspace n) := {A | A.1.PosDef}

theorem posCone_open (n : ℕ) : IsOpen (posCone n) := by
  rw [isOpen_iff_mem_nhds]
  intro B hB
  have hA : ∀ A : hermitianSubspace n, A.1.IsHermitian := fun A => A.2
  have ht : ∀ i j, Tendsto (fun A : ↥(hermitianSubspace n) => (A : Mxn n) i j) (𝓝 B) (𝓝 ((B : Mxn n) i j)) := fun i j =>
    (continuous_subtype_val.matrix_elem i j).tendsto B
  obtain ⟨c, hc, hev⟩ := UnitaryCusps.ComplexMatrixInequalities.eventually_low (ι := Fin n) hB hA ht
  filter_upwards [hev] with A hA'
  have := hA'.add_posSemidef (UnitaryCusps.ComplexMatrixInequalities.smul_one_posSemidef hc.le)
  show A.1.PosDef
  simpa using this

theorem posCone_convex (n : ℕ) : Convex ℝ (posCone n) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ => ?_
  show ((a • x + b • y : hermitianSubspace n) : Mxn n).PosDef
  simp only [Submodule.coe_add, Submodule.coe_smul]
  exact (PosDef.smul hx ha).add (PosDef.smul hy hb)

def hermitianOne (n : ℕ) : hermitianSubspace n := ⟨1, (selfAdjoint.mem_iff).2 (star_one _)⟩

theorem hermitianOne_mem_posCone (n : ℕ) : hermitianOne n ∈ posCone n := PosDef.one

def posSub (n : ℕ) : {A : Mxn n // A.PosDef} ≃ₜ posCone n where
  toFun A := ⟨⟨A.1, A.2.1⟩, A.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem cellPosN (n : ℕ) : Nonempty ({A : Mxn n // A.PosDef} ≃ₜ (Fin (n ^ 2) → ℝ)) := by
  obtain ⟨e⟩ := UniformisedCohomology.convexCellThm (hermitianSubspace n) (posCone n) (posCone_open n) (posCone_convex n)
    ⟨_, hermitianOne_mem_posCone n⟩
  rw [finrank_herm] at e
  exact ⟨(posSub n).trans e⟩

def hermitianHomeomorphEuclidean (n : ℕ) : hermitianSubspace n ≃ₜ (Fin (n ^ 2) → ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_herm, Module.finrank_fin_fun]) :
    hermitianSubspace n ≃L[ℝ] (Fin (n ^ 2) → ℝ)).toHomeomorph

def skewSub (n : ℕ) : {X : Mxn n // Xᴴ = -X} ≃ₜ hermitianSubspace n where
  toFun X := ⟨Complex.I • X.1, by
    show star (Complex.I • X.1) = Complex.I • X.1
    rw [star_I_smul]
    show -(Complex.I • X.1ᴴ) = _
    rw [X.2, smul_neg, neg_neg]⟩
  invFun Y := ⟨(-Complex.I) • Y.1, by
    show ((-Complex.I) • Y.1)ᴴ = -((-Complex.I) • Y.1)
    have h : star Y.1 = Y.1 := selfAdjoint.mem_iff.1 Y.2
    have := star_I_smul Y.1
    rw [h] at this
    show star ((-Complex.I) • Y.1) = -((-Complex.I) • Y.1)
    rw [neg_smul, star_neg, this, neg_neg]⟩
  left_inv X := Subtype.ext (by
    show (-Complex.I) • Complex.I • X.1 = X.1
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])
  right_inv Y := Subtype.ext (by
    show Complex.I • (-Complex.I) • Y.1 = Y.1
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul])
  continuous_toFun := (continuous_subtype_val.const_smul Complex.I).subtype_mk _
  continuous_invFun := (continuous_subtype_val.const_smul (-Complex.I)).subtype_mk _

theorem cellSkewN (n : ℕ) : Nonempty ({X : Mxn n // Xᴴ = -X} ≃ₜ (Fin (n ^ 2) → ℝ)) :=
  ⟨(skewSub n).trans (hermitianHomeomorphEuclidean n)⟩

end PositiveDefiniteCell
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace PositiveDefiniteCell

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

variable (ι N) in
def PosDefTuplesDetProdOne : Type := {Q : ι → Mxn N // (∀ w, (Q w).PosDef) ∧ ∏ w, (Q w).det = 1}

instance : TopologicalSpace (PosDefTuplesDetProdOne ι N) := instTopologicalSpaceSubtype

variable (ι N) in
abbrev Vsp : Type := ι → hermitianSubspace N

variable (ι N) in
def trL : Vsp ι N →ₗ[ℝ] ℝ where
  toFun x := ∑ w, ((x w : Mxn N).trace).re
  map_add' x y := by simp [Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Matrix.trace_smul, Finset.mul_sum]

theorem realTraceSum_apply (x : Vsp ι N) : trL ι N x = ∑ w, ((x w : Mxn N).trace).re := rfl

theorem trace_re_pos {A : Mxn N} (hA : A.PosDef) (hN : 0 < N) : 0 < A.trace.re := by
  have h1 := UnitaryCusps.ComplexMatrixInequalities.diag_le_trace hA.posSemidef ⟨0, hN⟩
  have h2 := hA.diag_pos (i := ⟨0, hN⟩)
  exact lt_of_lt_of_le (Complex.pos_iff.1 h2).1 h1

def hq (Q : PosDefTuplesDetProdOne ι N) : Vsp ι N := fun w => ⟨Q.1 w, (Q.2.1 w).1⟩

theorem realTraceSum_pos_of_posDefDetOne [Nonempty ι] (hN : 0 < N) (Q : PosDefTuplesDetProdOne ι N) : 0 < trL ι N (hq Q) :=
  Finset.sum_pos (fun w _ => trace_re_pos (Q.2.1 w) hN) Finset.univ_nonempty

variable (ι N) in
def slc : Type := {x : Vsp ι N // (∀ w, (x w : Mxn N).PosDef) ∧ trL ι N x = 1}

instance : TopologicalSpace (slc ι N) := instTopologicalSpaceSubtype

def dP (x : Vsp ι N) : ℂ := ∏ w, (x w : Mxn N).det

theorem det_rsmul (t : ℝ) (A : Mxn N) : (t • A).det = (t : ℂ) ^ N * A.det := by
  rw [← Complex.coe_smul, Matrix.det_smul, Fintype.card_fin]

theorem dP_smul (t : ℝ) (x : Vsp ι N) : dP (t • x) = (t : ℂ) ^ (N * Fintype.card ι) * dP x := by
  simp only [dP, Pi.smul_apply, Submodule.coe_smul, det_rsmul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, pow_mul]

theorem dP_pos {x : Vsp ι N} (hx : ∀ w, (x w : Mxn N).PosDef) : 0 < dP x :=
  Finset.prod_pos fun w _ => (hx w).det_pos

theorem eq_re_of_pos {z : ℂ} (hz : 0 < z) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [(Complex.pos_iff.1 hz).2])

theorem rpow_pow_inv {d : ℝ} (hd : 0 < d) {m : ℕ} (hm : 0 < m) : (d ^ (-(1 / (m : ℝ)))) ^ m = d⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
  have : -(1 / (m : ℝ)) * m = -1 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [this, Real.rpow_neg_one]

theorem pow_rpow_inv {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) : ((s⁻¹) ^ m) ^ (-(1 / (m : ℝ))) = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hs).le]
  have : (m : ℝ) * -(1 / (m : ℝ)) = -1 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [this, Real.rpow_neg_one, inv_inv]

variable (ι N) in
abbrev cardMulExponent : ℕ := N * Fintype.card ι

def tS (x : Vsp ι N) : ℝ := (dP x).re ^ (-(1 / (cardMulExponent ι N : ℝ)))

theorem auxQuantity_pos {x : Vsp ι N} (hx : ∀ w, (x w : Mxn N).PosDef) : 0 < tS x :=
  Real.rpow_pos_of_pos (Complex.pos_iff.1 (dP_pos hx)).1 _

theorem cardMulExponent_pos [Nonempty ι] (hN : 0 < N) : 0 < cardMulExponent ι N := Nat.mul_pos hN Fintype.card_pos

def scaleToDetProdOne [Nonempty ι] (hN : 0 < N) (x : slc ι N) : PosDefTuplesDetProdOne ι N :=
  ⟨fun w => tS x.1 • (x.1 w : Mxn N), fun w => PosDef.smul (x.2.1 w) (auxQuantity_pos x.2.1), by
    have h := dP_smul (tS x.1) x.1
    simp only [dP, Pi.smul_apply, Submodule.coe_smul] at h
    rw [h]
    have hd := (Complex.pos_iff.1 (dP_pos x.2.1)).1
    have e := eq_re_of_pos (dP_pos x.2.1)
    rw [show (∏ w, (x.1 w : Mxn N).det) = dP x.1 from rfl, e]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, tS, rpow_pow_inv hd (cardMulExponent_pos hN),
      inv_mul_cancel₀ hd.ne', Complex.ofReal_one]⟩

def scaleToTraceSumOne [Nonempty ι] (hN : 0 < N) (Q : PosDefTuplesDetProdOne ι N) : slc ι N :=
  ⟨(trL ι N (hq Q))⁻¹ • hq Q, fun w => PosDef.smul (Q.2.1 w) (inv_pos.2 (realTraceSum_pos_of_posDefDetOne hN Q)), by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (realTraceSum_pos_of_posDefDetOne hN Q).ne']⟩

theorem hq_scaleToDetProdOne [Nonempty ι] (hN : 0 < N) (x : slc ι N) : hq (scaleToDetProdOne hN x) = tS x.1 • x.1 := rfl

theorem detProduct_eq_one_of_posDefDetOne (Q : PosDefTuplesDetProdOne ι N) : dP (hq Q) = 1 := Q.2.2

theorem continuous_posDefDetOneTuples_toHermitian : Continuous (hq : PosDefTuplesDetProdOne ι N → Vsp ι N) :=
  continuous_pi fun w => ((continuous_apply w).comp continuous_subtype_val).subtype_mk _

theorem cont_dP : Continuous (dP : Vsp ι N → ℂ) :=
  continuous_finsetProd _ fun w _ => (continuous_subtype_val.comp (continuous_apply w)).matrix_det

def scaleH [Nonempty ι] (hN : 0 < N) : PosDefTuplesDetProdOne ι N ≃ₜ slc ι N where
  toFun := scaleToTraceSumOne hN
  invFun := scaleToDetProdOne hN
  left_inv Q := by
    have hs := realTraceSum_pos_of_posDefDetOne hN Q
    have e1 : dP (scaleToTraceSumOne hN Q).1 = (((trL ι N (hq Q))⁻¹ ^ cardMulExponent ι N : ℝ) : ℂ) := by
      rw [scaleToTraceSumOne, dP_smul, detProduct_eq_one_of_posDefDetOne, mul_one, Complex.ofReal_pow]
    have e2 : tS (scaleToTraceSumOne hN Q).1 = trL ι N (hq Q) := by
      rw [tS, e1, Complex.ofReal_re, pow_rpow_inv hs (cardMulExponent_pos hN)]
    refine Subtype.ext (funext fun w => ?_)
    show tS (scaleToTraceSumOne hN Q).1 • ((trL ι N (hq Q))⁻¹ • Q.1 w) = Q.1 w
    rw [e2, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  right_inv x := by
    have ht := auxQuantity_pos x.2.1
    refine Subtype.ext ?_
    show (trL ι N (hq (scaleToDetProdOne hN x)))⁻¹ • hq (scaleToDetProdOne hN x) = x.1
    rw [hq_scaleToDetProdOne, map_smul, x.2.2, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  continuous_toFun := by
    have c1 : Continuous fun Q : PosDefTuplesDetProdOne ι N => trL ι N (hq Q) :=
      (trL ι N).continuous_of_finiteDimensional.comp continuous_posDefDetOneTuples_toHermitian
    exact ((c1.inv₀ fun Q => (realTraceSum_pos_of_posDefDetOne hN Q).ne').smul continuous_posDefDetOneTuples_toHermitian).subtype_mk _
  continuous_invFun := by
    have c0 : Continuous fun x : slc ι N => x.1 := continuous_subtype_val
    have c1 : Continuous fun x : slc ι N => tS x.1 :=
      (Complex.continuous_re.comp (cont_dP.comp c0)).rpow_const fun x =>
        Or.inl (Complex.pos_iff.1 (dP_pos x.2.1)).1.ne'
    exact (continuous_pi fun w => c1.smul (continuous_subtype_val.comp ((continuous_apply w).comp c0))).subtype_mk _

variable (ι N) in
def pZ : Vsp ι N := fun _ => ((cardMulExponent ι N : ℝ))⁻¹ • hermitianOne N

theorem realTraceSum_basePoint_eq_one [Nonempty ι] (hN : 0 < N) : trL ι N (pZ ι N) = 1 := by
  have hm : ((cardMulExponent ι N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (cardMulExponent_pos (ι := ι) hN).ne'
  rw [realTraceSum_apply]
  simp only [pZ, hermitianOne, Submodule.coe_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ]
  simp only [cardMulExponent, Nat.cast_mul] at hm ⊢
  simp
  field_simp

variable (ι N) in
def uS : Set (LinearMap.ker (trL ι N)) := {k | ∀ w, ((k : Vsp ι N) + pZ ι N) w ∈ posCone N}

theorem isOpen_traceKerSlice : IsOpen (uS ι N) := by
  have hW : IsOpen (⋂ w, (fun p : Vsp ι N => p w) ⁻¹' posCone N) :=
    isOpen_iInter_of_finite fun w => (posCone_open N).preimage (continuous_apply w)
  have e : uS ι N = (fun k : LinearMap.ker (trL ι N) => (k : Vsp ι N) + pZ ι N) ⁻¹'
      (⋂ w, (fun p : Vsp ι N => p w) ⁻¹' posCone N) := by
    ext k
    simp only [uS, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_iInter]
  rw [e]
  exact hW.preimage (continuous_subtype_val.add continuous_const)

theorem convex_traceKerSlice : Convex ℝ (uS ι N) := by
  intro k hk l hl a b ha hb hab
  have e : ((a • k + b • l : LinearMap.ker (trL ι N)) : Vsp ι N) + pZ ι N =
      a • ((k : Vsp ι N) + pZ ι N) + b • ((l : Vsp ι N) + pZ ι N) := by
    have : a • ((k : Vsp ι N) + pZ ι N) + b • ((l : Vsp ι N) + pZ ι N) =
        a • (k : Vsp ι N) + b • (l : Vsp ι N) + (a + b) • pZ ι N := by module
    rw [this, hab, one_smul]
    rfl
  intro w
  rw [e]
  exact posCone_convex N (hk w) (hl w) ha hb hab

theorem zero_mem_traceKerSlice [Nonempty ι] (hN : 0 < N) : (0 : LinearMap.ker (trL ι N)) ∈ uS ι N := by
  intro w
  show (((0 : Vsp ι N) + pZ ι N) w : Mxn N).PosDef
  rw [zero_add]
  have hm : (0 : ℝ) < (cardMulExponent ι N : ℝ) := by exact_mod_cast cardMulExponent_pos (ι := ι) hN
  exact PosDef.smul (hermitianOne_mem_posCone N) (inv_pos.2 hm)

def shiftF [Nonempty ι] (hN : 0 < N) (x : slc ι N) : uS ι N := by
  refine ⟨⟨x.1 - pZ ι N, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, x.2.2, realTraceSum_basePoint_eq_one hN, sub_self]
  · intro w
    show ((x.1 - pZ ι N + pZ ι N) w : Mxn N).PosDef
    rw [sub_add_cancel]
    exact x.2.1 w

def shiftB [Nonempty ι] (hN : 0 < N) (k : uS ι N) : slc ι N := by
  refine ⟨k.1.1 + pZ ι N, k.2, ?_⟩
  rw [map_add, LinearMap.mem_ker.1 k.1.2, realTraceSum_basePoint_eq_one hN, zero_add]

def shiftH [Nonempty ι] (hN : 0 < N) : slc ι N ≃ₜ uS ι N where
  toFun := shiftF hN
  invFun := shiftB hN
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))
  continuous_toFun := ((continuous_subtype_val.sub continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).subtype_mk _

theorem finrank_ker [Nonempty ι] (hN : 0 < N) :
    Module.finrank ℝ (LinearMap.ker (trL ι N)) = Fintype.card ι * N ^ 2 - 1 := by
  have h1 := (trL ι N).finrank_range_add_finrank_ker
  have hs : LinearMap.range (trL ι N) = ⊤ :=
    LinearMap.range_eq_top.2 fun t => ⟨t • pZ ι N, by rw [map_smul, realTraceSum_basePoint_eq_one hN, smul_eq_mul, mul_one]⟩
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at h1
  simp only [finrank_herm, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  generalize Fintype.card ι * N ^ 2 = M at h1 ⊢
  omega

variable (ι N) in
def kerFlat :
    LinearMap.ker (trL ι N) ≃L[ℝ] (Fin (Module.finrank ℝ (LinearMap.ker (trL ι N))) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (E := LinearMap.ker (trL ι N))
    (F := Fin (Module.finrank ℝ (LinearMap.ker (trL ι N))) → ℝ) (by simp only [Module.finrank_fin_fun]; try rfl)

theorem posDefDetOneTuples_homeomorph_euclidean [Nonempty ι] (hN : 0 < N) :
    Nonempty (PosDefTuplesDetProdOne ι N ≃ₜ (Fin (Fintype.card ι * N ^ 2 - 1) → ℝ)) := by
  have ho : IsOpen ((kerFlat ι N).symm ⁻¹' uS ι N) := isOpen_traceKerSlice.preimage (kerFlat ι N).symm.continuous
  have hc : Convex ℝ ((kerFlat ι N).symm ⁻¹' uS ι N) :=
    convex_traceKerSlice.linear_preimage (kerFlat ι N).symm.toLinearEquiv.toLinearMap
  have hn : ((kerFlat ι N).symm ⁻¹' uS ι N).Nonempty :=
    ⟨kerFlat ι N 0, by
      show (kerFlat ι N).symm (kerFlat ι N 0) ∈ uS ι N
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact zero_mem_traceKerSlice hN⟩
  obtain ⟨e⟩ := UniformisedCohomology.convexCellThm _ _ ho hc hn
  rw [Module.finrank_fin_fun] at e
  have e2 : uS ι N ≃ₜ ((kerFlat ι N).symm ⁻¹' uS ι N) :=
    (kerFlat ι N).toHomeomorph.subtype fun k => by
      show k ∈ uS ι N ↔ (kerFlat ι N).symm (kerFlat ι N k) ∈ uS ι N
      rw [ContinuousLinearEquiv.symm_apply_apply]
  have f := (((scaleH hN).trans (shiftH hN)).trans e2).trans e
  rw [finrank_ker hN] at f
  exact ⟨f⟩

end PositiveDefiniteCell
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.UnitarySymmetricSpace₂.PositiveDefiniteCell
variable {r : ℕ}

abbrev ComplexBlockMatrix (r : ℕ) : Type := Matrix (UnitaryLift.EvenUnitaryIndex r) (UnitaryLift.EvenUnitaryIndex r) ℂ

def mkBlk (A X : Mxn r) : ComplexBlockMatrix r := fromBlocks A (A * X) (Xᴴ * A) (A⁻¹ + Xᴴ * A * X)

theorem cont_inv {Y : Type} [TopologicalSpace Y] {f : Y → Mxn r} (hf : Continuous f)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => (f y)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

theorem posDef_diagBlk {A D : Mxn r} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D : ComplexBlockMatrix r).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian
  · have key : star x ⬝ᵥ ((fromBlocks A 0 0 D : ComplexBlockMatrix r) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [key]
    by_cases h1 : x ∘ Sum.inl = (0 : Fin r → ℂ)
    · have h2 : x ∘ Sum.inr ≠ (0 : Fin r → ℂ) := fun h2 => hx (by
        funext i
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      rw [h1]
      simpa using hD.dotProduct_mulVec_pos h2
    · by_cases h2 : x ∘ Sum.inr = (0 : Fin r → ℂ)
      · rw [h2]
        simpa using hA.dotProduct_mulVec_pos h1
      · exact add_pos (hA.dotProduct_mulVec_pos h1) (hD.dotProduct_mulVec_pos h2)

theorem posDef_mkBlk {A X : Mxn r} (hA : A.PosDef) : (mkBlk A X).PosDef := by
  have hD := posDef_diagBlk hA hA.inv
  have hL : Function.Injective (fromBlocks 1 X 0 1 : ComplexBlockMatrix r).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp))
  have := hD.conjTranspose_mul_mul_same hL
  convert this using 1
  simp [mkBlk, fromBlocks_multiply, fromBlocks_conjTranspose, add_comm]

theorem blk_sq {A Ai X : Mxn r} (hi : A * Ai = 1) (hj : Ai * A = 1) (hX : Xᴴ = -X) :
    (fromBlocks A (A * X) (Xᴴ * A) (Ai + Xᴴ * A * X) : ComplexBlockMatrix r) * UnitaryLift.EvenFormMatrix r ℂ *
      fromBlocks A (A * X) (Xᴴ * A) (Ai + Xᴴ * A * X) = UnitaryLift.EvenFormMatrix r ℂ := by
  rw [hX]
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · noncomm_ring
  · linear_combination (norm := noncomm_ring) hi
  · linear_combination (norm := noncomm_ring) hj
  · linear_combination (norm := noncomm_ring) hj * X - X * hi

theorem mkBlk_sq {A X : Mxn r} (hA : A.PosDef) (hX : Xᴴ = -X) :
    mkBlk A X * UnitaryLift.EvenFormMatrix r ℂ * mkBlk A X = UnitaryLift.EvenFormMatrix r ℂ := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  exact blk_sq (mul_nonsing_inv A hu) (nonsing_inv_mul A hu) hX

theorem blk_rel {A B C : Mxn r}
    (h : (fromBlocks A B Bᴴ C : ComplexBlockMatrix r) * UnitaryLift.EvenFormMatrix r ℂ * fromBlocks A B Bᴴ C = UnitaryLift.EvenFormMatrix r ℂ) :
    B * A + A * Bᴴ = 0 ∧ B * B + A * C = 1 := by
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at h
  rw [fromBlocks_inj] at h
  exact ⟨h.1, h.2.1⟩

theorem blk_core {A B C Ai : Mxn r} (hi : A * Ai = 1) (hj : Ai * A = 1) (hs : Aiᴴ = Ai)
    (h1 : B * A + A * Bᴴ = 0) (h2 : B * B + A * C = 1) :
    (Ai * B)ᴴ = -(Ai * B) ∧
      (fromBlocks A (A * (Ai * B)) ((Ai * B)ᴴ * A) (Ai + (Ai * B)ᴴ * A * (Ai * B)) : ComplexBlockMatrix r) =
        fromBlocks A B Bᴴ C := by
  have sk : Bᴴ * Ai = -(Ai * B) := by
    linear_combination (norm := noncomm_ring) Ai * h1 * Ai - (Ai * B) * hi - hj * (Bᴴ * Ai)
  have e1 : A * (Ai * B) = B := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  have e2 : (Ai * B)ᴴ * A = Bᴴ := by
    rw [conjTranspose_mul, hs, Matrix.mul_assoc, hj, Matrix.mul_one]
  have e3 : Ai + Bᴴ * (Ai * B) = C := by
    rw [← Matrix.mul_assoc, sk]
    linear_combination (norm := noncomm_ring) -(Ai * h2) + hj * C
  refine ⟨by rw [conjTranspose_mul, hs, sk], ?_⟩
  rw [e1, e2, e3]

theorem blk_facts {Q : ComplexBlockMatrix r} (hQ : Q.PosDef) (h : Q * UnitaryLift.EvenFormMatrix r ℂ * Q = UnitaryLift.EvenFormMatrix r ℂ) :
    Q.toBlocks₁₁.PosDef ∧ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂)ᴴ = -(Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) ∧
      mkBlk Q.toBlocks₁₁ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) = Q := by
  have hA : Q.toBlocks₁₁.PosDef := hQ.submatrix Sum.inl_injective
  have e21 : Q.toBlocks₁₂ᴴ = Q.toBlocks₂₁ := by
    ext i j
    exact hQ.isHermitian.apply _ _
  have e : (fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂ : ComplexBlockMatrix r) = Q := by
    rw [e21, fromBlocks_toBlocks]
  have hu : IsUnit Q.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  obtain ⟨h1, h2⟩ := blk_rel (A := Q.toBlocks₁₁) (B := Q.toBlocks₁₂) (C := Q.toBlocks₂₂) (by rw [e]; exact h)
  have hs : (Q.toBlocks₁₁⁻¹)ᴴ = Q.toBlocks₁₁⁻¹ := by
    rw [conjTranspose_nonsing_inv, hA.isHermitian.eq]
  obtain ⟨c1, c2⟩ := blk_core (mul_nonsing_inv _ hu) (nonsing_inv_mul _ hu) hs h1 h2
  exact ⟨hA, c1, c2.trans e⟩

def cellBlk : {Q : ComplexBlockMatrix r // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix r ℂ * Q = UnitaryLift.EvenFormMatrix r ℂ} ≃ₜ
    {A : Mxn r // A.PosDef} × {X : Mxn r // Xᴴ = -X} where
  toFun Q := (⟨Q.1.toBlocks₁₁, (blk_facts Q.2.1 Q.2.2).1⟩,
    ⟨Q.1.toBlocks₁₁⁻¹ * Q.1.toBlocks₁₂, (blk_facts Q.2.1 Q.2.2).2.1⟩)
  invFun v := ⟨mkBlk v.1.1 v.2.1, posDef_mkBlk v.1.2, mkBlk_sq v.1.2 v.2.2⟩
  left_inv Q := Subtype.ext (blk_facts Q.2.1 Q.2.2).2.2
  right_inv v := by
    obtain ⟨⟨A, hA⟩, ⟨X, hX⟩⟩ := v
    have hj := nonsing_inv_mul A ((isUnit_iff_isUnit_det _).1 hA.isUnit)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (mkBlk A X).toBlocks₁₁ = A
      simp only [mkBlk, toBlocks_fromBlocks₁₁]
    · show (mkBlk A X).toBlocks₁₁⁻¹ * (mkBlk A X).toBlocks₁₂ = X
      simp only [mkBlk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
      rw [← Matrix.mul_assoc, hj, Matrix.one_mul]
  continuous_toFun := by
    have c1 : Continuous fun Q : {Q : ComplexBlockMatrix r // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix r ℂ * Q = UnitaryLift.EvenFormMatrix r ℂ} =>
        Q.1.toBlocks₁₁ := continuous_matrix fun i j => continuous_subtype_val.matrix_elem _ _
    have c2 : Continuous fun Q : {Q : ComplexBlockMatrix r // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix r ℂ * Q = UnitaryLift.EvenFormMatrix r ℂ} =>
        Q.1.toBlocks₁₂ := continuous_matrix fun i j => continuous_subtype_val.matrix_elem _ _
    exact (c1.subtype_mk _).prodMk
      (((cont_inv c1 fun Q => (blk_facts Q.2.1 Q.2.2).1.det_pos.ne').matrix_mul c2).subtype_mk _)
  continuous_invFun := by
    have a : Continuous fun v : {A : Mxn r // A.PosDef} × {X : Mxn r // Xᴴ = -X} => v.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have x : Continuous fun v : {A : Mxn r // A.PosDef} × {X : Mxn r // Xᴴ = -X} => v.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk (Continuous.matrix_fromBlocks a (a.matrix_mul x)
      (x.matrix_conjTranspose.matrix_mul a) ((cont_inv a fun v => v.1.2.det_pos.ne').add
        ((x.matrix_conjTranspose.matrix_mul a).matrix_mul x))) _

end UnitaryCusps.UnitarySymmetricSpace₂.PositiveDefiniteCell
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace PositiveDefiniteCell

def cellPiH {ι Y V : Type} [TopologicalSpace Y] [TopologicalSpace V] (p : Y → Prop)
    (e : {y // p y} ≃ₜ V) : {Q : ι → Y // ∀ w, p (Q w)} ≃ₜ (ι → V) where
  toFun Q w := e ⟨Q.1 w, Q.2 w⟩
  invFun v := ⟨fun w => (e.symm (v w)).1, fun w => (e.symm (v w)).2⟩
  left_inv Q := Subtype.ext (funext fun w => by simp)
  right_inv v := funext fun w => by simp
  continuous_toFun := continuous_pi fun w => e.continuous.comp
    (((continuous_apply w).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun w => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_apply w))) _

theorem cellOne (r : ℕ) : Nonempty ({Q : ComplexBlockMatrix r // Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix r ℂ * Q = UnitaryLift.EvenFormMatrix r ℂ} ≃ₜ
    (Fin (r ^ 2) → ℝ) × (Fin (r ^ 2) → ℝ)) := by
  obtain ⟨e1⟩ := cellPosN r
  obtain ⟨e2⟩ := cellSkewN r
  exact ⟨cellBlk.trans (e1.prodCongr e2)⟩

theorem cellAll (ι : Type) [Fintype ι] (r : ℕ) :
    Nonempty ({Q : ι → ComplexBlockMatrix r // ∀ w, (Q w).PosDef ∧ Q w * UnitaryLift.EvenFormMatrix r ℂ * Q w = UnitaryLift.EvenFormMatrix r ℂ} ≃ₜ
      (Fin (2 * r ^ 2 * Fintype.card ι) → ℝ)) := by
  obtain ⟨e⟩ := cellOne r
  have e1 := cellPiH (ι := ι) (fun Q : ComplexBlockMatrix r => Q.PosDef ∧ Q * UnitaryLift.EvenFormMatrix r ℂ * Q = UnitaryLift.EvenFormMatrix r ℂ) e
  have h : Module.finrank ℝ (ι → (Fin (r ^ 2) → ℝ) × (Fin (r ^ 2) → ℝ)) = 2 * r ^ 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod]
    ring
  have e2 : (ι → (Fin (r ^ 2) → ℝ) × (Fin (r ^ 2) → ℝ)) ≃L[ℝ] (Fin (2 * r ^ 2 * Fintype.card ι) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [h, Module.finrank_fin_fun])
  exact ⟨e1.trans e2.toHomeomorph⟩

end PositiveDefiniteCell
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂

theorem unitary_cell_holds : UnitaryCellProperty := by
  intro _ E _ _ _
  exact PositiveDefiniteCell.cellAll (AutomorphicRepresentationsGL.CP E) _

theorem generalLinear_cell_holds : GeneralLinearCellProperty := by
  intro E _ _ _ N hN
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have : Nonempty (AutomorphicRepresentationsGL.CP E) := ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
  exact PositiveDefiniteCell.posDefDetOneTuples_homeomorph_euclidean (ι := AutomorphicRepresentationsGL.CP E) hN

end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open Matrix Topology NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.PositiveDefiniteChart
open UnitaryCusps.InverseQuadraticConcavity (Msq)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

instance finDimCol : FiniteDimensional ℝ (ColumnBlockMatrix n) := inferInstanceAs (FiniteDimensional ℝ (Fin n → Fin 1 → ℂ))

instance finDimSq : FiniteDimensional ℝ (Msq n) := inferInstanceAs (FiniteDimensional ℝ (Fin n → Fin n → ℂ))

abbrev ChartSpace (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Type := AutomorphicRepresentationsGL.CP E → Msq n × ColumnBlockMatrix n × ℝ

def chartG (Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1)) : ChartSpace E n := fun w => (chartA (Q.1 w), chartU (Q.1 w), chartT (Q.1 w))

variable (E n) in
def chartImage : Set (ChartSpace E n) := {p | (∀ w, (p w).1.PosDef) ∧ ∑ w, (p w).2.2 = 0}

theorem chartG_mem (Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1)) : chartG Q ∈ chartImage E n := by
  refine ⟨fun w => chartA_posDef (Q.2.1 w), ?_⟩
  have hre : ∀ w, (((Q.1 w).det.re : ℝ) : ℂ) = (Q.1 w).det := fun w => (real_of_pos (Q.2.1 w).det_pos).1
  have hp : ((∏ w, (Q.1 w).det.re : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_prod]
    simpa only [hre] using Q.2.2
  have hp' : ∏ w, (Q.1 w).det.re = 1 := by exact_mod_cast hp
  show ∑ w, chartT (Q.1 w) = 0
  simp only [chartT]
  rw [← Real.log_prod fun w _ => (real_of_pos (Q.2.1 w).det_pos).2.ne', hp', Real.log_one]

def chartInverse (p : ChartSpace E n) (hp : p ∈ chartImage E n) : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) :=
  ⟨fun w => mkMat (p w).1 (p w).2.1 (p w).2.2, fun w => mkQ_posDef _ _ (hp.1 w),
    (Finset.prod_congr rfl fun w _ => mkQ_det (p w).2.1 (p w).2.2 (hp.1 w)).trans (by
      rw [← Complex.ofReal_prod, ← Real.exp_sum, hp.2, Real.exp_zero, Complex.ofReal_one])⟩

theorem chart_chartInverse (p : ChartSpace E n) (hp : p ∈ chartImage E n) : chartG (chartInverse p hp) = p := by
  funext w
  obtain ⟨h1, h2, h3⟩ := chart_mkQ (p w).2.1 (p w).2.2 (hp.1 w)
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem convex_chartImage : Convex ℝ (chartImage E n) := fun p hp q hq a b ha hb hab => by
  refine ⟨fun w => UnitaryCusps.InverseQuadraticConcavity.posDef_comb (hp.1 w) (hq.1 w) ha hb hab, ?_⟩
  have e : ∀ w, ((a • p + b • q) w).2.2 = a * (p w).2.2 + b * (q w).2.2 := fun w => rfl
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_zero, add_zero]

theorem chartG_cont : Continuous (chartG : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) → ChartSpace E n) :=
  continuous_pi fun w => cont_chart ((continuous_apply w).comp continuous_subtype_val) fun Q => Q.2.1 w

theorem chartG_emb : IsEmbedding (chartG : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) → ChartSpace E n) := by
  let W := {p : ChartSpace E n // ∀ w, (p w).1.det ≠ 0}
  let G : W → (AutomorphicRepresentationsGL.CP E → Msq (n + 1)) := fun p w => mkMat (p.1 w).1 (p.1 w).2.1 (p.1 w).2.2
  let F : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) → W := fun Q => ⟨chartG Q, fun w => det_ne (chartA_posDef (Q.2.1 w))⟩
  have cF : Continuous F := chartG_cont.subtype_mk _
  have cG : Continuous G := continuous_pi fun w => by
    have hp : Continuous fun p : W => p.1 w := (continuous_apply w).comp continuous_subtype_val
    exact cont_mkQ (continuous_fst.comp hp) (continuous_fst.comp (continuous_snd.comp hp))
      (continuous_snd.comp (continuous_snd.comp hp)) fun p => p.2 w
  have hgf : G ∘ F = fun Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) => Q.1 := by
    funext Q w
    exact mkQ_chart (Q.2.1 w)
  have hE : IsEmbedding (G ∘ F) := by
    rw [hgf]
    exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp cF cG hE)

def coordsAtPlace (w : AutomorphicRepresentationsGL.CP E) (x : Fin (n + 1) → E) : Fin n → ℂ := fun i => AutomorphicRepresentationsGL.coE w (x (splitE n (Sum.inl i)))

theorem archimedeanHeight_eq (Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1)) {x : Fin (n + 1) → E} (hx : x (Fin.last n) = 0) :
    UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight Q.1 x = ∏ w, UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue (coordsAtPlace w x) (chartG Q w).1 := by
  unfold UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight
  refine Finset.prod_congr rfl fun w _ => ?_
  have h0 : (fun i => AutomorphicRepresentationsGL.coE w (x i)) (Fin.last n) = 0 := by simp [hx]
  rw [quad_last (Q.1 w) h0]
  show _ = (star (coordsAtPlace w x) ⬝ᵥ ((chartA (Q.1 w))⁻¹ *ᵥ coordsAtPlace w x)).re
  rw [chartA, inv_inv_of_posDef (topLeftBlock_posDef (Q.2.1 w))]
  rfl

theorem image_eq {x : Fin (n + 1) → E} (hx : x (Fin.last n) = 0) (c : ℝ) :
    chartG '' {Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) | UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight Q.1 x < c} =
      {p | p ∈ chartImage E n ∧ ∏ w, UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue (coordsAtPlace w x) (p w).1 < c} := by
  ext p
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨chartG_mem Q, ?_⟩
    rw [← archimedeanHeight_eq Q hx]
    exact hQ
  · rintro ⟨hp, h⟩
    refine ⟨chartInverse p hp, ?_, chart_chartInverse p hp⟩
    show UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight _ x < c
    rw [archimedeanHeight_eq _ hx, chart_chartInverse]
    exact h

theorem conv_img {x : Fin (n + 1) → E} (hx : x (Fin.last n) = 0) {c : ℝ} (c0 : 0 < c) :
    Convex ℝ (chartG '' {Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) | UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight Q.1 x < c}) := by
  rw [image_eq hx]
  by_cases hx0 : (fun i => x (splitE n (Sum.inl i))) = 0
  · have h0 : ∀ (w : AutomorphicRepresentationsGL.CP E) (Y : Msq n), UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue (coordsAtPlace w x) Y = 0 := fun w Y => by
      have : coordsAtPlace w x = 0 := by
        funext i
        have hi : x (splitE n (Sum.inl i)) = 0 := congrFun hx0 i
        show AutomorphicRepresentationsGL.coE w (x (splitE n (Sum.inl i))) = 0
        rw [hi, map_zero]
      simp [UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue, this]
    simp only [h0]
    by_cases h : ∏ _w : AutomorphicRepresentationsGL.CP E, (0 : ℝ) < c
    · convert convex_chartImage (E := E) (n := n) using 1
      ext p
      exact and_iff_left h
    · convert convex_empty (𝕜 := ℝ) (E := ChartSpace E n) using 1
      ext p
      exact ⟨fun q => h q.2, False.elim⟩
  · have hw : ∀ w : AutomorphicRepresentationsGL.CP E, coordsAtPlace w x ≠ 0 := fun w h => hx0 (by
      funext i
      have := congrFun h i
      simpa [coordsAtPlace] using this)
    refine UnitaryCusps.InverseQuadraticConcavity.conv_prod (C := chartImage E n) (fun w p => UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue (coordsAtPlace w x) (p w).1)
      (fun w p hp => UnitaryCusps.InverseQuadraticConcavity.qvalue_pos (hp.1 w) (hw w))
      (fun w => ⟨convex_chartImage, fun p hp q hq a b ha hb hab => ?_⟩) convex_chartImage c0
    exact UnitaryCusps.InverseQuadraticConcavity.concave_inv_invQuadraticValue (hw w) (hp.1 w) (hq.1 w) ha hb hab

theorem qvalue_scalar {t : ℝ} (ht : 0 < t) (x : Fin n → ℂ) :
    UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue x (((t⁻¹ : ℝ) : ℂ) • (1 : Msq n)) = t * (star x ⬝ᵥ x).re := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (((t⁻¹ : ℝ) : ℂ) • (1 : Msq n))⁻¹ = (t : ℂ) • (1 : Msq n) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_one, Complex.ofReal_inv, mul_inv_cancel₀ hc, one_smul]
  rw [UnitaryCusps.InverseQuadraticConcavity.invQuadraticValue, e, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

end UnitaryCusps.PositiveDefiniteChart

namespace UnitaryCusps.UnitarySymmetricSpace₂
open UnitaryCusps.PositiveDefiniteChart

theorem convex_chart_holds : GeneralLinearConvexity := by
  intro E _ _ _ n
  obtain ⟨r, ⟨ψ⟩⟩ := ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo.exists_lin (ChartSpace E n)
  refine ⟨r, ψ ∘ chartG, ψ.toHomeomorph.isEmbedding.comp chartG_emb, fun c hc => ⟨fun x hx => ?_, fun s hs => ?_⟩⟩
  · rw [Set.image_comp]
    exact (conv_img hx hc).linear_image ψ.toLinearEquiv.toLinearMap
  · have := ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo.nonempty_complexPlace₄ E
    obtain ⟨t, ht, h⟩ := ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo.small_t s (fun x w => (star (coordsAtPlace w x) ⬝ᵥ coordsAtPlace w x).re) hc
    have hp : (fun _ : AutomorphicRepresentationsGL.CP E => ((((t⁻¹ : ℝ) : ℂ) • (1 : UnitaryCusps.InverseQuadraticConcavity.Msq n), 0, 0) :
        UnitaryCusps.InverseQuadraticConcavity.Msq n × ColumnBlockMatrix n × ℝ)) ∈ chartImage E n :=
      ⟨fun w => PosDef.one.smul (Complex.zero_lt_real.2 (inv_pos.2 ht)), by simp⟩
    refine ⟨chartInverse _ hp, fun x hx => ?_⟩
    rw [archimedeanHeight_eq _ (hs x hx), chart_chartInverse]
    simpa only [qvalue_scalar ht] using h x hx

end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open Matrix UnitaryLift ArithmeticGroupCohomology.PowerSubgroupHom
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace UnitaryUnipotentElements
variable {n : ℕ}
theorem nH_pow_eq_nH_nsmul (b : Skew n ℂ) (k : ℕ) : nH b ^ k = nH (k • b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← nH_add, succ_nsmul]
theorem nH_mem_powSub {m : ℕ} (hm : 0 < m) (b : Skew n ℂ) : nH b ∈ powSub (EvenUnitaryGroup n ℂ) m := by
  let c : Skew n ℂ := ⟨((m : ℂ)⁻¹) • b.1, by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, skew_star]
    simp⟩
  have : b = m • c := Subtype.ext (by
    show b.1 = m • (((m : ℂ)⁻¹) • b.1)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul])
  rw [this, ← nH_pow_eq_nH_nsmul]
  exact pow_mem_powSub m _
def skewScalar (z : ℂ) (hz : star z = -z) : Skew n ℂ :=
  ⟨z • 1, by rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, hz, neg_smul]⟩
def negIn : GL (Fin n) ℂ := ⟨(-Complex.I) • 1, Complex.I • 1, by simp [smul_smul], by simp [smul_smul]⟩
theorem negIn_val : (negIn (n := n)).val = (-Complex.I) • 1 := rfl
theorem negIn_inv_val : ((negIn (n := n))⁻¹).val = Complex.I • 1 := rfl
theorem wH_eq_nH_mul_factorization : wH n ℂ = nH (skewScalar _ star_complex_I) * (wH n ℂ * nH (skewScalar _ star_complex_I) * wH n ℂ) * nH (skewScalar _ star_complex_I) *
    mH negIn := by
  apply unitaryGroup_ext_mat
  simp only [mat_mul, mat_blockSwap, mat_siegelUnipotent₃, mat_siegelLevi₂, fromBlocks_multiply, skewScalar, negIn_val, negIn_inv_val]
  simp [smul_smul]
end UnitaryUnipotentElements
end UnitaryCusps

namespace UnitaryCusps
namespace UnitaryUnipotentElements
variable {n : ℕ}
theorem wH_mem_powSub {m : ℕ} (hm : 0 < m) : wH n ℂ ∈ powSub (EvenUnitaryGroup n ℂ) m := by
  rw [wH_eq_nH_mul_factorization]
  have hc : wH n ℂ * nH (skewScalar _ star_complex_I) * wH n ℂ ∈ powSub (EvenUnitaryGroup n ℂ) m := by
    have := conj_mem (wH n ℂ) (nH_mem_powSub hm (skewScalar (n := n) _ star_complex_I))
    rwa [blockSwap_inv] at this
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (nH_mem_powSub hm _) hc) (nH_mem_powSub hm _))
    (map_mem_powSub mH (gl_mem hm negIn))
theorem exists_skewScalar_det_ne_zero (C D : Matrix (Fin n) (Fin n) ℂ) (h : (C + D).det ≠ 0) :
    ∃ z : ℂ, ∃ hz : star z = -z, (C + D * (skewScalar z hz).1).det ≠ 0 := by
  set p : Polynomial ℂ := ((Polynomial.X : Polynomial ℂ) • D.map Polynomial.C + C.map Polynomial.C).det with hp
  have ev : ∀ z : ℂ, p.eval z = (C + D * (z • (1 : Matrix (Fin n) (Fin n) ℂ))).det := by
    intro z
    have := RingHom.map_det (Polynomial.evalRingHom z) ((Polynomial.X : Polynomial ℂ) • D.map Polynomial.C + C.map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at this
    rw [hp, this]
    congr 1
    ext i j
    simp
    ring
  have p0 : p ≠ 0 := by
    intro h0
    apply h
    have := ev 1
    rw [h0, one_smul, Matrix.mul_one] at this
    rw [← this]; simp
  have fin : {t : ℝ | p.eval ((t : ℂ) * Complex.I) = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).preimage (f := fun t : ℝ => (t : ℂ) * Complex.I) ?_ |>.subset ?_
    · intro a _ b _ e
      simpa using e
    · intro t ht
      simpa [Polynomial.mem_roots p0] using ht
  obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_notMem_finite fin
  refine ⟨(t : ℂ) * Complex.I, by simp, ?_⟩
  show (C + D * (((t : ℂ) * Complex.I) • 1)).det ≠ 0
  rw [← ev]
  exact ht
end UnitaryUnipotentElements
end UnitaryCusps

namespace UnitaryCusps
namespace UnitaryUnipotentElements
variable {n : ℕ}
theorem det_lowerBlocks_add_ne_zero (g : EvenUnitaryGroup n ℂ) : ((mat g).toBlocks₂₁ + (mat g).toBlocks₂₂).det ≠ 0 := by
  have h1 := mat_form g
  rw [← fromBlocks_toBlocks (mat g)] at h1
  simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj] at h1
  obtain ⟨-, -, h3, h4⟩ := h1
  generalize (mat g).toBlocks₁₁ = A at *
  generalize (mat g).toBlocks₁₂ = B at *
  generalize (mat g).toBlocks₂₁ = C at *
  generalize (mat g).toBlocks₂₂ = D at *
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] at h3 h4
  intro hdet
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  rw [vecMul_add] at e
  have euw : v ᵥ* C = -(v ᵥ* D) := eq_neg_of_add_eq_zero_left e
  have f1 : (v ᵥ* D) ⬝ᵥ star (v ᵥ* C) + (v ᵥ* C) ⬝ᵥ star (v ᵥ* D) = 0 := by
    have f0 : (v ᵥ* (D * Cᴴ + C * Dᴴ)) ⬝ᵥ star v = 0 := by rw [h4]; simp
    rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, add_dotProduct, ← dotProduct_mulVec (v ᵥ* D) Cᴴ,
      ← dotProduct_mulVec (v ᵥ* C) Dᴴ, ← star_vecMul, ← star_vecMul] at f0
    exact f0
  rw [euw] at f1
  simp only [star_neg, dotProduct_neg, neg_dotProduct] at f1
  have f2 : (v ᵥ* D) ⬝ᵥ star (v ᵥ* D) = 0 := by linear_combination (-1 / 2) * f1
  have hw : v ᵥ* D = 0 := dotProduct_self_star_eq_zero.1 f2
  have hu : v ᵥ* C = 0 := by rw [euw, hw, neg_zero]
  have f3 : v ᵥ* (D * Aᴴ + C * Bᴴ) = v := by rw [h3, vecMul_one]
  rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, hw, hu, zero_vecMul, zero_vecMul, add_zero] at f3
  exact hv f3.symm
theorem unitary_mem_closure_pow {m : ℕ} (hm : 0 < m) (g : EvenUnitaryGroup n ℂ) : g ∈ powSub (EvenUnitaryGroup n ℂ) m := by
  obtain ⟨z, hz, hd⟩ := exists_skewScalar_det_ne_zero _ _ (det_lowerBlocks_add_ne_zero g)
  have hnm : wH n ℂ * nH (skewScalar z hz) * wH n ℂ ∈ powSub (EvenUnitaryGroup n ℂ) m := by
    have := conj_mem (wH n ℂ) (nH_mem_powSub hm (skewScalar (n := n) z hz))
    rwa [blockSwap_inv] at this
  have hblk : (mat (g * (wH n ℂ * nH (skewScalar z hz) * wH n ℂ))).toBlocks₂₁ =
      (mat g).toBlocks₂₁ + (mat g).toBlocks₂₂ * (skewScalar z hz).1 := by
    rw [mat_mul, mat_blockSwap_conj_siegelUnipotent]
    conv_lhs => rw [← fromBlocks_toBlocks (mat g)]
    rw [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    simp
  have hu : IsUnit (mat (g * (wH n ℂ * nH (skewScalar z hz) * wH n ℂ))).toBlocks₂₁ := by
    rw [hblk, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 hd
  obtain ⟨a, b, β, -, e⟩ := exists_bigcell hu
  have h1 : g * (wH n ℂ * nH (skewScalar z hz) * wH n ℂ) ∈ powSub (EvenUnitaryGroup n ℂ) m := by
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (map_mem_powSub mH (gl_mem hm a))
      (nH_mem_powSub hm b)) (wH_mem_powSub hm)) (nH_mem_powSub hm β)
  have h2 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ hnm)
  rwa [mul_inv_cancel_right] at h2
end UnitaryUnipotentElements
end UnitaryCusps
end
end
section
open NumberField Matrix UnitaryLift ArithmeticGroupCohomology.PowerSubgroupHom
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq atC)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace UnitaryUnipotentElements
open UnitarySymmetricSpace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem pi_mem_closure_pow {ι G : Type} [Finite ι] [Group G] {m : ℕ} (hG : ∀ g : G, g ∈ powSub G m) (x : ι → G) :
    x ∈ powSub (ι → G) m := by
  classical
  exact Subgroup.pi_mem_of_mulSingle_mem x fun i => map_mem_powSub (MonoidHom.mulSingle (fun _ => G) i) (hG (x i))
theorem powSub_eq (G : Type) [Group G] (m : ℕ) :
    powSub G m = Subgroup.closure (Set.range fun h : G => h ^ m) := by
  rw [powSub]
  congr 1
  ext x
  exact ⟨fun ⟨y, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, e.symm⟩⟩
section glc
variable {N : ℕ}
def prodDetNormSq (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : ℝ := ∏ w, ‖(h w).val.det‖ ^ 2
def detNormalizingFactor (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : ℝ := prodDetNormSq h ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹
theorem prodDetNormSq_pos (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : 0 < prodDetNormSq h :=
  Finset.prod_pos fun _ _ => pow_pos (ArithmeticGroupCohomology.CMEmbeddingDeterminant.norm_det_pos _) 2
theorem prodDetNormSq_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : prodDetNormSq (a * b) = prodDetNormSq a * prodDetNormSq b := by
  simp only [prodDetNormSq, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
theorem detNormalizingFactor_pos (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : 0 < detNormalizingFactor h := Real.rpow_pos_of_pos (prodDetNormSq_pos h) _
theorem detNormalizingFactor_one : detNormalizingFactor (1 : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) = 1 := by simp [detNormalizingFactor, prodDetNormSq]
theorem detNormalizingFactor_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : detNormalizingFactor (a * b) = detNormalizingFactor a * detNormalizingFactor b := by
  rw [detNormalizingFactor, prodDetNormSq_mul, Real.mul_rpow (prodDetNormSq_pos a).le (prodDetNormSq_pos b).le]; rfl
theorem detNormalizingFactor_pow (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : detNormalizingFactor h ^ (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) = prodDetNormSq h := by
  rcases Nat.eq_zero_or_pos (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) with h0 | h0
  · rw [h0, pow_zero]
    rcases Nat.mul_eq_zero.1 h0 with rfl | h'
    · simp [prodDetNormSq]
    · have := Fintype.card_eq_zero_iff.1 h'
      simp [prodDetNormSq]
  · rw [detNormalizingFactor, ← Nat.cast_mul, Real.rpow_inv_natCast_pow (prodDetNormSq_pos h).le h0.ne']
end glc
end UnitaryUnipotentElements
end UnitaryCusps

namespace UnitaryCusps
namespace UnitaryUnipotentElements
open UnitarySymmetricSpace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section glact
variable {N : ℕ}
def complexGLCellAction (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) (Q : PosDefHermitianCell E N) : PosDefHermitianCell E N :=
  ⟨fun w => (detNormalizingFactor h : ℂ) • congruenceByInverse (h w) (Q.1 w), fun w =>
    (ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (Q.2.1 w) _).smul (Complex.zero_lt_real.2 (detNormalizingFactor_pos h)), by
      simp only [det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← pow_mul, ← Complex.ofReal_pow, detNormalizingFactor_pow, prodDetNormSq, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun w _ => normSq_det_mul_det_congruenceByInverse (h w) (Q.1 w)]
      exact Q.2.2⟩
theorem complexGLCellAction_one (Q : PosDefHermitianCell E N) : complexGLCellAction 1 Q = Q := Subtype.ext (funext fun w => by
  show (detNormalizingFactor (1 : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : ℂ) • congruenceByInverse 1 _ = _
  rw [detNormalizingFactor_one, congruenceByInverse_one]; simp)
theorem complexGLCellAction_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) (Q : PosDefHermitianCell E N) : complexGLCellAction (a * b) Q = complexGLCellAction a (complexGLCellAction b Q) :=
  Subtype.ext (funext fun w => by
    show (detNormalizingFactor (a * b) : ℂ) • congruenceByInverse (a w * b w) _ = (detNormalizingFactor a : ℂ) • congruenceByInverse (a w) ((detNormalizingFactor b : ℂ) • congruenceByInverse (b w) _)
    rw [detNormalizingFactor_mul, congruenceByInverse_mul]
    simp only [congruenceByInverse, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul])
theorem continuous_complexGLCellAction (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : Continuous (complexGLCellAction (E := E) (N := N) h) := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  have h0 : Continuous fun Q : PosDefHermitianCell E N => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  have h1 : Continuous fun Q : PosDefHermitianCell E N => ((h w)⁻¹).valᴴ * Q.1 w * ((h w)⁻¹).val :=
    (continuous_const.matrix_mul h0).matrix_mul continuous_const
  exact h1.const_smul ((detNormalizingFactor h : ℝ) : ℂ)
def complexGLCellHomeomorphHom : (AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* (PosDefHermitianCell E N ≃ₜ PosDefHermitianCell E N) := MonoidHom.mk' (fun h =>
  { toFun := complexGLCellAction h
    invFun := complexGLCellAction h⁻¹
    left_inv := fun Q => by rw [← complexGLCellAction_mul, inv_mul_cancel, complexGLCellAction_one]
    right_inv := fun Q => by rw [← complexGLCellAction_mul, mul_inv_cancel, complexGLCellAction_one]
    continuous_toFun := continuous_complexGLCellAction h
    continuous_invFun := continuous_complexGLCellAction h⁻¹ })
  fun a b => Homeomorph.ext fun Q => complexGLCellAction_mul a b Q
theorem complexGLCellHomeomorphHom_rational (γ : GLq E N) (Q : PosDefHermitianCell E N) : complexGLCellHomeomorphHom (fun w => atC w γ) Q = γ • Q := rfl
end glact
end UnitaryUnipotentElements
end UnitaryCusps

namespace UnitaryCusps
namespace UnitaryUnipotentElements
open UnitarySymmetricSpace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section uact
variable [Rank]
def complexUnitaryCellAction (h : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup Rank.r ℂ) (Q : MajorantCell E) : MajorantCell E :=
  ⟨fun w => congruenceByInverse (h w).1 (Q.1 w), fun w => ⟨ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (Q.2 w).1 _, by
    obtain ⟨h1, h2⟩ := ArithmeticGroupCohomology.CMEmbeddingDeterminant.inv_unitary evenFormMatrix_mul_self _ (h w).2
    calc _ = (((h w).1)⁻¹).valᴴ * (Q.1 w * ((((h w).1)⁻¹).val * EvenFormMatrix Rank.r ℂ * (((h w).1)⁻¹).valᴴ) * Q.1 w) *
        (((h w).1)⁻¹).val := by simp only [congruenceByInverse, Matrix.mul_assoc]
      _ = _ := by rw [h1, (Q.2 w).2, h2]⟩⟩
theorem complexUnitaryCellAction_one (Q : MajorantCell E) : complexUnitaryCellAction 1 Q = Q := Subtype.ext (funext fun _ => congruenceByInverse_one _)
theorem complexUnitaryCellAction_mul (a b : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup Rank.r ℂ) (Q : MajorantCell E) : complexUnitaryCellAction (a * b) Q = complexUnitaryCellAction a (complexUnitaryCellAction b Q) :=
  Subtype.ext (funext fun _ => congruenceByInverse_mul _ _ _)
theorem continuous_complexUnitaryCellAction (h : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup Rank.r ℂ) : Continuous (complexUnitaryCellAction (E := E) h) := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  have h0 : Continuous fun Q : MajorantCell E => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  exact (continuous_const.matrix_mul h0).matrix_mul continuous_const
def complexUnitaryCellHomeomorphHom : (AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup Rank.r ℂ) →* (MajorantCell E ≃ₜ MajorantCell E) := MonoidHom.mk' (fun h =>
  { toFun := complexUnitaryCellAction h
    invFun := complexUnitaryCellAction h⁻¹
    left_inv := fun Q => by rw [← complexUnitaryCellAction_mul, inv_mul_cancel, complexUnitaryCellAction_one]
    right_inv := fun Q => by rw [← complexUnitaryCellAction_mul, mul_inv_cancel, complexUnitaryCellAction_one]
    continuous_toFun := continuous_complexUnitaryCellAction h
    continuous_invFun := continuous_complexUnitaryCellAction h⁻¹ })
  fun a b => Homeomorph.ext fun Q => complexUnitaryCellAction_mul a b Q
def unitaryAtComplexPlaces (γ : UUq E) : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup Rank.r ℂ := fun w => ⟨atC w γ.1, complex_component_rational_unitary w γ⟩
theorem complexUnitaryCellHomeomorphHom_rational (γ : UUq E) (Q : MajorantCell E) : complexUnitaryCellHomeomorphHom (unitaryAtComplexPlaces γ) Q = γ • Q := rfl
end uact
end UnitaryUnipotentElements
namespace UnitarySymmetricSpace₂
open UnitaryUnipotentElements
theorem orientation_statement_holds : OrientationGeneralLinear := by
  intro E _ _ _ N
  refine ⟨⟨fun γ => (complexGLCellHomeomorphHom (fun w => atC w γ)).continuous⟩, fun m hm γ => ?_⟩
  refine ⟨complexGLCellHomeomorphHom (fun w => atC w γ), ?_, fun x => rfl⟩
  rw [← powSub_eq]
  exact map_mem_powSub complexGLCellHomeomorphHom (pi_mem_closure_pow (gl_mem hm) _)
theorem unitaryOrientation_holds : OrientationUnitary := by
  intro _ E _ _ _
  refine ⟨⟨fun γ => (complexUnitaryCellHomeomorphHom (unitaryAtComplexPlaces γ)).continuous⟩, fun m hm γ => ?_⟩
  refine ⟨complexUnitaryCellHomeomorphHom (unitaryAtComplexPlaces γ), ?_, fun x => rfl⟩
  rw [← powSub_eq]
  exact map_mem_powSub complexUnitaryCellHomeomorphHom (pi_mem_closure_pow (UnitaryCusps.UnitaryUnipotentElements.unitary_mem_closure_pow hm) _)
end UnitarySymmetricSpace₂
end UnitaryCusps
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsLev atC absF finiteLatticeHeight alg_star)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
open IntegralDuality (IsGeneralLinearLevel IsUnitaryLevel)
noncomputable section
namespace UnitaryCusps
namespace SiegelSetCover
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem sieg_cover (hU : UnitaryLift.Unr E) {K : Subgroup (UUa E)} (hK : IsUnitaryLevel K) :
    ∃ (Ω : Set (AdelicUnitaryGroup₂ E)) (c : ℝ) (s : Finset (UUa E)), (UnitaryWhittaker.unitaryDatumH E Rank.r).IsΩ Ω ∧
      ∀ G : AdelicUnitaryGroup₂ E, ∃ γ0 : UUq E, ∃ ω ∈ Ω, ∃ a : AdelicUnitaryGroup₂ E, ∃ k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)), ∃ t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ,
        (∀ w, atC w γ0.1 * pcU w G = pcU w ω * pcU w a * pcU w k) ∧
        a.1.val = diagonal (fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) ∧
        (∀ i j, (UnitaryWhittaker.unitaryDatumH E Rank.r).wt j < (UnitaryWhittaker.unitaryDatumH E Rank.r).wt i → t j - t i ≤ c) ∧
        ∃ y ∈ s, y⁻¹ * (rationalToAdelicUnitary₂ E γ0 * pfU G) ∈ K := by
  obtain ⟨J, hJ, hJK⟩ := hK.2
  obtain ⟨Ω, c, hΩ, hcov⟩ := UnitaryWhittaker.tSieg E (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)) (UnitaryWhittaker.unitaryDatumH E Rank.r) hU
  have hKc : IsCompact (UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)) : Set (AdelicUnitaryGroup₂ E)) :=
    (UnitaryWhittaker.iwasawaDecompositionAll_holds E (UnitaryLift.EvenUnitaryIndex Rank.r) _ (UnitaryWhittaker.unitaryDatumH E Rank.r) hU).1
  have hC : IsCompact ((fun p : AdelicUnitaryGroup₂ E × AdelicUnitaryGroup₂ E => pfU p.1 * pfU p.2) ''
      (Ω ×ˢ (UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E)) : Set (AdelicUnitaryGroup₂ E)))) :=
    (hΩ.1.prod hKc).image ((continuous_unitary_finite_part.comp continuous_fst).mul (continuous_unitary_finite_part.comp continuous_snd))
  obtain ⟨T, -, hT⟩ := SymplecticTransfer.cover_cosets (AutomorphicCohomology.UnitaryLatticeDatum.prod_open hJ) hC
  refine ⟨Ω, c, T, hΩ, fun G => ?_⟩
  obtain ⟨γ, hγ, t, ω, hω, a, k, hk, e, ha, hc⟩ := hcov G
  obtain ⟨γ0, h1, h2⟩ := gam_rat hγ
  have hf : pfU (γ * G) = pfU ω * pfU k := by rw [e, map_mul, map_mul, unitary_finite_part_diagonal ha, mul_one]
  obtain ⟨y, hy, hyK⟩ := hT _ ⟨(ω, k), ⟨hω, hk⟩, hf.symm⟩
  refine ⟨γ0, ω, hω, a, k, hk, t, fun w => ?_, ha, hc, y, hy, hJK ?_⟩
  · rw [← h2 w, ← map_mul, e, map_mul, map_mul]
  · rwa [map_mul, h1] at hyK
end SiegelSetCover
end UnitaryCusps
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsLev atC absF finiteLatticeHeight alg_star)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
open IntegralDuality (IsGeneralLinearLevel IsUnitaryLevel)
noncomputable section
namespace UnitaryCusps
namespace SiegelSetCover
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev iTop : UnitaryLift.EvenUnitaryIndex Rank.r := Sum.inl ⟨0, Rank.pos⟩
def diagonalMajorant (ω : AdelicUnitaryGroup₂ E) (t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) (w : AutomorphicRepresentationsGL.CP E) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ :=
  UnitarySymmetricSpace₂.congruenceByInverse (pcU w ω) (diagonal fun i => ((Real.exp (-2 * t i) : ℝ) : ℂ))
theorem continuous_diagonalMajorant : Continuous fun p : AdelicUnitaryGroup₂ E × (UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) => fun w => diagonalMajorant p.1 p.2 w := by
  refine continuous_pi fun w => ?_
  have h1 : Continuous fun p : AdelicUnitaryGroup₂ E × (UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) => ((pcU w p.1)⁻¹).val :=
    Units.continuous_coe_inv.comp ((continuous_unitary_complex_component w).comp continuous_fst)
  have h2 : Continuous fun p : AdelicUnitaryGroup₂ E × (UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) =>
      (diagonal fun i => ((Real.exp (-2 * p.2 i) : ℝ) : ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop)
  exact (h1.matrix_conjTranspose.matrix_mul h2).matrix_mul h1
theorem diagonalMajorant_posDef (ω : AdelicUnitaryGroup₂ E) (t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) (w : AutomorphicRepresentationsGL.CP E) : (diagonalMajorant ω t w).PosDef := by
  refine ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj ?_ _
  refine Matrix.posDef_diagonal_iff.2 fun i => ?_
  exact_mod_cast Real.exp_pos _
def coreC (Ω : Set (AdelicUnitaryGroup₂ E)) (T : ℝ) : Set (UnitarySymmetricSpace₂.MajorantCell E) :=
  {y | ∃ ω ∈ Ω, ∃ t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ, (∀ i, |t i| ≤ T) ∧ ∀ w, y.1 w = diagonalMajorant ω t w}
theorem coreC_cpt {Ω : Set (AdelicUnitaryGroup₂ E)} (hΩ : IsCompact Ω) (T : ℝ) : IsCompact (coreC Ω T) := by
  have hB : IsCompact (Set.univ.pi fun _ : UnitaryLift.EvenUnitaryIndex Rank.r => Set.Icc (-T) T) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hX := (hΩ.prod hB).image (continuous_diagonalMajorant (E := E))
  have hZ : IsClosed {Q : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ | ∀ w, Q w * UnitaryLift.EvenFormMatrix Rank.r ℂ * Q w = UnitaryLift.EvenFormMatrix Rank.r ℂ} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun w => isClosed_eq ?_ continuous_const
    exact ((continuous_apply w).matrix_mul continuous_const).matrix_mul (continuous_apply w)
  have hemb : Topology.IsEmbedding (fun y : UnitarySymmetricSpace₂.MajorantCell E => y.1) := Topology.IsEmbedding.subtypeVal
  rw [hemb.isCompact_iff]
  convert hX.inter_right hZ using 1
  ext Q
  constructor
  · rintro ⟨y, ⟨ω, hω, t, ht, e⟩, rfl⟩
    refine ⟨⟨(ω, t), ⟨hω, fun i _ => abs_le.1 (ht i)⟩, funext fun w => (e w).symm⟩, fun w => (y.2 w).2⟩
  · rintro ⟨⟨⟨ω, t⟩, ⟨hω, ht⟩, rfl⟩, hz⟩
    exact ⟨⟨_, fun w => ⟨diagonalMajorant_posDef ω t w, hz w⟩⟩, ⟨ω, hω, t, fun i => abs_le.2 (ht i trivial), fun w => rfl⟩, rfl⟩
theorem wt_top (b : UnitaryLift.EvenUnitaryIndex Rank.r) (hb : b ≠ iTop) : (UnitaryWhittaker.unitaryDatumH E Rank.r).wt b < (UnitaryWhittaker.unitaryDatumH E Rank.r).wt iTop := by
  show SymplecticTransfer.wtB Rank.r b < SymplecticTransfer.wtB Rank.r iTop
  have := Rank.pos
  rcases b with i | i
  · have hi : (i : ℕ) ≠ 0 := fun h => hb (congrArg Sum.inl (Fin.ext h))
    simp only [SymplecticTransfer.wtB, Sum.elim_inl, iTop]
    omega
  · have := i.2
    simp only [SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr, iTop]
    omega
theorem col_omega {ω : AdelicUnitaryGroup₂ E} (hω : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH E Rank.r).wt ω) (w : AutomorphicRepresentationsGL.CP E) :
    ∀ b, b ≠ iTop → ((pcU w ω)⁻¹).val b iTop = 0 := by
  refine (col_inv (pcU w ω) iTop fun b hb => ?_).2
  rw [unitary_complex_component_val, show ω.1.val b iTop = 0 from hω b iTop (wt_top b hb), map_zero]
theorem diagonalMajorant_top_entry {ω : AdelicUnitaryGroup₂ E} (hω : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH E Rank.r).wt ω) (t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ) (w : AutomorphicRepresentationsGL.CP E) :
    diagonalMajorant ω t w iTop iTop = ((‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 * Real.exp (-2 * t iTop) : ℝ) : ℂ) := by
  have hc := col_omega hω w
  rw [diagonalMajorant, UnitarySymmetricSpace₂.congruenceByInverse, mul_apply, Finset.sum_eq_single iTop (fun b _ hb => by rw [hc b hb, mul_zero]) (by simp),
    mul_diagonal, conjTranspose_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [Complex.star_def]
  ring
theorem t_neg {a : AdelicUnitaryGroup₂ E} {t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (i : Fin Rank.r) :
    t (Sum.inr i) = -t (Sum.inl i) := by
  obtain ⟨w⟩ := complex_place_nonempty (E := E)
  have h := congrFun (congrFun (unitary_complex_component_unitary w a) (Sum.inl i)) (Sum.inr i)
  rw [unitary_complex_component_diagonal ha, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_apply₁₂, one_apply_eq, mul_one, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal] at h
  have h' : Real.exp (t (Sum.inl i) + t (Sum.inr i)) = 1 := by
    rw [Real.exp_add]
    exact_mod_cast h
  have := Real.exp_eq_one_iff _ |>.1 h'
  linarith
theorem t_box {t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ} {c T0 : ℝ} (h0 : t iTop ≤ T0)
    (hn : ∀ i : Fin Rank.r, t (Sum.inr i) = -t (Sum.inl i))
    (hc : ∀ i j, (UnitaryWhittaker.unitaryDatumH E Rank.r).wt j < (UnitaryWhittaker.unitaryDatumH E Rank.r).wt i → t j - t i ≤ c) (i : UnitaryLift.EvenUnitaryIndex Rank.r) :
    |t i| ≤ |T0| + 2 * |c| := by
  have key : ∀ j : Fin Rank.r, |t (Sum.inl j)| ≤ |T0| + 2 * |c| := by
    intro j
    have a2 : t (Sum.inr j) - t (Sum.inl j) ≤ c := hc _ _ (by
      show SymplecticTransfer.wtB Rank.r (Sum.inr j) < SymplecticTransfer.wtB Rank.r (Sum.inl j)
      have := j.2
      simp only [SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr]
      omega)
    rw [hn j] at a2
    have a1 : t (Sum.inl j) ≤ T0 + |c| := by
      by_cases hj : (Sum.inl j : UnitaryLift.EvenUnitaryIndex Rank.r) = iTop
      · rw [hj]; linarith [abs_nonneg c]
      · have := hc _ _ (wt_top (E := E) _ hj); linarith [le_abs_self c]
    have b1 := le_abs_self T0
    have b2 := neg_abs_le T0
    have b3 := le_abs_self c
    have b4 := neg_abs_le c
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases i with j | j
  · exact key j
  · rw [hn j, abs_neg]; exact key j
theorem t_bound {ε P F B Hf t : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 0 < n) (hP0 : 0 ≤ P) (hPB : P ≤ B)
    (hF0 : 0 ≤ F) (hFH : F ≤ Hf) (h : ε ≤ P * Real.exp (-2 * t) ^ n * F) : t ≤ |B * Hf / ε| := by
  by_contra hc
  push Not at hc
  have ht : 0 < t := lt_of_le_of_lt (abs_nonneg _) hc
  have e1 : Real.exp (-2 * t) ^ n ≤ Real.exp (-2 * t) :=
    pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) hn.ne'
  have e2 : Real.exp (-2 * t) ≤ 1 / t := by
    have : t ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * t)
      linarith
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ ht this
  have hB0 : 0 ≤ B := hP0.trans hPB
  have hH0 : 0 ≤ Hf := hF0.trans hFH
  have e3 : P * Real.exp (-2 * t) ^ n * F ≤ B * (1 / t) * Hf :=
    mul_le_mul (mul_le_mul hPB (e1.trans e2) (pow_nonneg (Real.exp_pos _).le _) hB0) hFH hF0
      (mul_nonneg hB0 (by positivity))
  have e4 : ε * t ≤ B * Hf := by
    have := h.trans e3
    calc ε * t ≤ B * (1 / t) * Hf * t := mul_le_mul_of_nonneg_right this ht.le
      _ = B * Hf := by field_simp
  have e5 : t ≤ B * Hf / ε := by
    rw [le_div_iff₀ hε]
    linarith
  exact absurd (e5.trans (le_abs_self _)) (not_le.2 hc)
end SiegelSetCover
end UnitaryCusps
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (atC finiteLatticeHeight prodGL)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
noncomputable section
namespace UnitaryCusps
namespace SiegelSetCover
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (E) in
def eTop : UnitaryLift.EvenUnitaryIndex Rank.r → E := Pi.single iTop 1
def colInv (γ0 : UUq E) : UnitaryLift.EvenUnitaryIndex Rank.r → E := ((γ0.1)⁻¹).val *ᵥ eTop E
theorem eTop_ne : eTop E ≠ 0 := by
  intro h
  have := congrFun h iTop
  simp [eTop] at this
theorem mulVec_colInv (γ0 : UUq E) : γ0.1.val *ᵥ colInv γ0 = eTop E := by
  rw [colInv, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
theorem colInv_ne (γ0 : UUq E) : colInv γ0 ≠ 0 := fun h0 =>
  eTop_ne (by rw [← mulVec_colInv γ0, h0, mulVec_zero])
theorem quad_top (N Q : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (i0 : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (Nᴴ * Q * N) i0 i0 = star (fun k => N k i0) ⬝ᵥ (Q *ᵥ fun k => N k i0) := by
  simp only [mul_apply, dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
theorem archimedeanHeight_top (Q : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) :
    UnitarySymmetricSpace₂.archimedeanHeight Q (eTop E) = ∏ w, (Q w iTop iTop).re := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (fun i => AutomorphicRepresentationsGL.coE w (eTop E i)) = fun k => (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) k iTop := by
    funext k
    by_cases h : k = iTop
    · subst h; simp [eTop]
    · simp [eTop, one_apply_ne h, Pi.single_eq_of_ne h]
  rw [e, ← quad_top]
  simp
theorem reix_val_apply {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (IwahoriModel.VH.reindexGL₃ g).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = g.val a b := by
  simp [IwahoriModel.VH.reindexGL₃]
theorem mem_integralGL_of_mem_maximalCompact {x : UUa E} (h : x ∈ unitaryProductLevel₂ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    x.1 ∈ prodGL fun w => SymplecticTransfer.IntegralGLSubgroup w (UnitaryLift.EvenUnitaryIndex Rank.r) := by
  refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
  have h4 : IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w x.1) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) :=
    Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h w)
  rw [SymplecticTransfer.mem_integralGLSubgroup] at h4 ⊢
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := h4.1 (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
    rwa [reix_val_apply] at this
  · have := h4.2 (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
    rwa [← map_inv, reix_val_apply] at this
end SiegelSetCover
end UnitaryCusps
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (atC finiteLatticeHeight prodGL)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
open SiegelSetCover
theorem unitary_core_of_heights (h : HtAll) : UnitaryCoreCompactness := by
  intro _ E _ _ _ K hU hK ε hε
  obtain ⟨-, h2, -, h4, -, -, -, -, h9⟩ := h E (UnitaryLift.EvenUnitaryIndex Rank.r)
  obtain ⟨Ω, c, s, hΩ, H⟩ := sieg_cover hU hK
  have hcont : Continuous fun ω : AdelicUnitaryGroup₂ E => ∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 :=
    continuous_finsetProd _ fun w _ =>
      (((Units.continuous_coe_inv.comp (continuous_unitary_complex_component w)).matrix_elem iTop iTop).norm).pow 2
  obtain ⟨B, hB⟩ := hΩ.1.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨coreC Ω (|(|B * (∑ y ∈ s, finiteLatticeHeight y.1 (eTop E)) / ε|)| + 2 * |c|), coreC_cpt hΩ.1 _, s, fun g x hx => ?_⟩
  have hm := fun w => majorant_transitive (x.2 w).1 (x.2 w).2
  choose hh hu hmj using hm
  obtain ⟨γ0, ω, hω, a, k, hk, t, e, ha, hc, y, hy, hyK⟩ := H (mkG hh hu g)
  rw [unitary_finite_part_of_components] at hyK
  simp only [unitary_complex_component_of_components] at e
  have hact : ∀ w, (γ0 • x).1 w = diagonalMajorant ω t w := fun w => by
    rw [majorantCell_smul_val, ← hmj w, ← congruenceByInverse_mul, e w, congruenceByInverse_mul_maximalCompact hk, congruenceByInverse_mul, congruenceByInverse_complex_component_diagonal ha]
    rfl
  have hk' : finiteLatticeHeight (rationalToAdelicUnitary₂ E γ0 * g).1 (eTop E) = finiteLatticeHeight y.1 (eTop E) := by
    have := (h4 y.1 (y⁻¹ * (rationalToAdelicUnitary₂ E γ0 * g)).1 (eTop E) (mem_integralGL_of_mem_maximalCompact (hK.1 hyK))).1
    rwa [← Subgroup.coe_mul, mul_inv_cancel_left] at this
  obtain ⟨e9a, e9b⟩ := h9 γ0.1 x.1 g.1 (colInv γ0)
  rw [mulVec_colInv] at e9a e9b
  have hht : archimedeanHeight x.1 (colInv γ0) * finiteLatticeHeight g.1 (colInv γ0) = archimedeanHeight (γ0 • x).1 (eTop E) * finiteLatticeHeight y.1 (eTop E) := by
    rw [← e9a, ← e9b, ← hk']
    rfl
  have hA : archimedeanHeight (γ0 • x).1 (eTop E) = (∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2) *
      Real.exp (-2 * t iTop) ^ Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    rw [archimedeanHeight_top]
    calc ∏ w, ((γ0 • x).1 w iTop iTop).re
        = ∏ w, (‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 * Real.exp (-2 * t iTop)) :=
          Finset.prod_congr rfl fun w _ => by rw [hact, diagonalMajorant_top_entry (hΩ.2 ω hω), Complex.ofReal_re]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hF0 : 0 ≤ finiteLatticeHeight y.1 (eTop E) := (h2 y.1 (eTop E) eTop_ne).le
  have hFH : finiteLatticeHeight y.1 (eTop E) ≤ ∑ y ∈ s, finiteLatticeHeight y.1 (eTop E) :=
    Finset.single_le_sum (f := fun y : UUa E => finiteLatticeHeight y.1 (eTop E))
      (fun z _ => (h2 z.1 (eTop E) eTop_ne).le) hy
  have hP0 : 0 ≤ ∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 := Finset.prod_nonneg fun w _ => by positivity
  have hPB : ∏ w, ‖((pcU w ω)⁻¹).val iTop iTop‖ ^ 2 ≤ B := (Real.le_norm_self _).trans (hB ω hω)
  have hT := t_bound hε (Fintype.card_pos_iff.2 complex_place_nonempty) hP0 hPB hF0 hFH (by
    rw [← hA, ← hht]; exact hx _ (colInv_ne γ0))
  exact ⟨γ0, ⟨ω, hω, t, t_box hT (t_neg ha) hc, hact⟩, y, hy, hyK⟩
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
namespace UnitaryCusps.UnitarySymmetricSpace₂
theorem generalLinearGeometricData_holds : IntegralDuality.GeneralLinearGeometricData :=
  geoGL_of_height_and_cell_properties htAll (lfinAll htAll) propAll cntAll generalLinear_cell_holds orientation_statement_holds (smallG htAll) convex_chart_holds (generalLinearCoreCompactness_of_heights htAll)
theorem unitaryGeometricData_holds : IntegralDuality.UnitaryGeometricData :=
  unitaryGeometricData_of_components htAll (lfinAll htAll) propAll cntAll unitary_cell_holds unitaryOrientation_holds (smallU htAll) unitaryConvexity_holds (unitary_core_of_heights htAll)
end UnitaryCusps.UnitarySymmetricSpace₂
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL IsLev IsTorsionFreeLevel)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace GeneralLinearSPart
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem isGeneralLinearLevel_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (hJ : IsLev J) : IntegralDuality.IsGeneralLinearLevel (prodGL J) :=
  ⟨fun g hg => mem_prod.2 fun w => (hJ.1 w).2 (mem_prod.1 hg w), J, hJ, le_rfl⟩

theorem spart (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (S : Finset (Pl E)) (e : GLa E N →* GLa E N)
    (hc : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (hi : ∀ g, e (e g) = e g)
    (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ E N) (prodGL J) (prodGL fun w => if w ∈ S then ⊤ else J w) (IntegralDuality.generalLinearSLevelSubgroup J S) e where
  idem := hi
  comm := hm
  eK k hk := by
    rw [mem_prod] at hk ⊢
    intro w
    rw [hc]
    split_ifs
    · exact hk w
    · exact one_mem _
  memP g := by
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, hc]
    split_ifs
    · simp only [inv_mul_cancel, one_mem, Subgroup.mem_top]
    · rw [inv_one, one_mul]
  memG γ := by
    rw [mem_prod]
    simp only [IntegralDuality.generalLinearSLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro h w
      rw [hc]
      split_ifs with hw
      · exact h w hw
      · exact one_mem _
    · intro h w hw
      have := h w
      rwa [hc, if_pos hw] at this
end GeneralLinearSPart

theorem generalLinearSGeometricData_holds : IntegralDuality.GeneralLinearSGeometricData := by
  intro E _ _ _ N J S hN hJ hn
  obtain ⟨e, hc, hi, hm, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.partGL E N S
  have hgeo := UnitaryCusps.UnitarySymmetricSpace₂.generalLinearGeometricData_holds E N (prodGL J) hN (GeneralLinearSPart.isGeneralLinearLevel_prod hJ) hn
  exact IntegralDuality.pullS (GLq E N) (GLa E N) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)))
    (IntegralDuality.RepresentationLines ((IntegralDuality.stdRep E (Fin N)).comp (IntegralDuality.generalLinearSLevelSubgroup J S).subtype)) (rationalToAdelicGL₅ E N) (prodGL J) _ (IntegralDuality.generalLinearSLevelSubgroup J S) e _ _ _ id
    (GeneralLinearSPart.spart J S e hc hi hm) Function.bijective_id (fun _ _ => rfl) (fun A => by show IntegralDuality.spn A ≠ ⊤ ↔ IntegralDuality.spn (id '' A) ≠ ⊤; rw [IntegralDuality.spn, IntegralDuality.spn, iSup_image]; rfl) hgeo
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (IsLev IsTorsionFreeLevel)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.UnitarySPart
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mem_unitaryProductLevel_iff {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {g : UUa E} :
    g ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w g ∈ J w := by
  simp only [unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]

open Classical in
theorem sPart_unitaryProductLevel (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))) (S : Finset (Pl E)) (e : UUa E →* UUa E)
    (hc : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S then unitaryLocalComponent w g else 1) (hi : ∀ g, e (e g) = e g)
    (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ S then ⊤ else J w) (IntegralDuality.unitarySArithmeticSubgroup J S) e where
  idem := hi
  comm := hm
  eK k hk := by
    rw [mem_unitaryProductLevel_iff] at hk ⊢
    intro w
    rw [hc]
    split_ifs
    · exact hk w
    · exact one_mem _
  memP g := by
    rw [mem_unitaryProductLevel_iff, mem_unitaryProductLevel_iff]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, hc]
    split_ifs with h
    · simp only [Subgroup.mem_top, inv_mul_cancel, one_mem]
    · rw [inv_one, one_mul]
  memG γ := by
    rw [mem_unitaryProductLevel_iff]
    simp only [IntegralDuality.unitarySArithmeticSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro h w
      rw [hc]
      split_ifs with hw
      · exact h w hw
      · exact one_mem _
    · intro h w hw
      have := h w
      rwa [hc, if_pos hw] at this
end UnitaryCusps.UnitarySPart
namespace UnitaryCusps.UnitarySymmetricSpace₂
open UnitarySPart in
theorem unitarySGeometricData_holds : IntegralDuality.UnitarySGeometricData := by
  intro _ E _ _ _ J S hU hJ hS hN
  obtain ⟨e, hc, hi, hm, -⟩ := unitarySPartExists_holds₂ E S hS
  have hL : IntegralDuality.IsUnitaryLevel (unitaryProductLevel₂ J) :=
    ⟨fun g hg => mem_unitaryProductLevel_iff.2 fun w => (hJ.1 w).2 (mem_unitaryProductLevel_iff.1 hg w), J, hJ, le_rfl⟩
  have hG := unitaryGeometricData_holds E (unitaryProductLevel₂ J) hU hL hN
  exact IntegralDuality.pullS (UUq E) (UUa E) (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id (UUq E))))
    (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (IntegralDuality.unitarySArithmeticSubgroup J S).subtype)) (rationalToAdelicUnitary₂ E) _ _ _ e
    (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily (IntegralDuality.unitaryIsotropicSubspaces E (IntegralDuality.unitarySArithmeticSubgroup J S).subtype).spanDownwardFamily _ (fun x => x)
    (sPart_unitaryProductLevel J S e hc hi hm) Function.bijective_id (fun γ y => rfl) (fun A => by
      show _ ↔ (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).mem (⨆ ℓ ∈ (fun x => x) '' A, IntegralDuality.RepresentationLines.sub ℓ)
      rw [iSup_image]
      rfl) hG
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
noncomputable section
namespace IntegralDuality
theorem compactSupportVanishingAboveMiddle_holds : CompactSupportVanishingAboveMiddle := vanC_of_duality_of_universalCoefficientKilling Top.dual uctDual uctKill vanH
theorem generalLinear_geometricData : GeneralLinearGeometricData := UnitaryCusps.UnitarySymmetricSpace₂.generalLinearGeometricData_holds
theorem unitary_geometricData : UnitaryGeometricData := UnitaryCusps.UnitarySymmetricSpace₂.unitaryGeometricData_holds
theorem congruenceTorsionFree_holds₂ : CongruenceTorsionFree := UnitaryCusps.UnitarySymmetricSpace₂.congruenceTorsionFree_holds₃
theorem partGL : PartGL := UnitaryCusps.UnitarySymmetricSpace₂.partGL
theorem unitarySPartExists_holds : UnitarySPartExists := UnitaryCusps.UnitarySymmetricSpace₂.unitarySPartExists_holds₂
theorem generalLinear_sGeometricData : GeneralLinearSGeometricData := UnitaryCusps.UnitarySymmetricSpace₂.generalLinearSGeometricData_holds
theorem unitary_sGeometricData : UnitarySGeometricData := UnitaryCusps.UnitarySymmetricSpace₂.unitarySGeometricData_holds
end IntegralDuality
end
end
