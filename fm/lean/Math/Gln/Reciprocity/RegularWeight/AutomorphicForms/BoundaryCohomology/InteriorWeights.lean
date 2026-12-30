import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.IwahoriLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.InducedPolynomialModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Main
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralWeightRestricted
open IwahoriHyperspecialStatements HyperspecialHeckeStatements
variable [Rank]
def IntegralWeightTrivialNear : Prop := ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ),
  ℓ.Prime → ℓ ≠ p → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → LevelShape p S₀ S J → (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ∀ (M'K : Type) (_ : AddCommGroup M'K) (_ : Module (Ol p) M'K) (W₀K : unitaryProductLevel₂ (lvK J v) →* Matrix (Fin d) (Fin d) (Ol p))
    (κ'K : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) M'K) (κK : Representation (Ol p) (unitaryProductLevel₂ (lvK J v)) (Fin d → M'K))
    (𝓜K : _root_.Rep.{0} (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) (UUq E)) (evK : 𝓜K.V →+ (UUa E → Fin d → M'K)),
    (∀ u : unitaryProductLevel₂ (lvK J v), (W₀K u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
    (∃ m, ∀ u : unitaryProductLevel₂ (lvK J v), (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ'K u = 1) →
    (∀ u y, κK u y = matrixActionEnd (W₀K u) fun i => κ'K u (y i)) →
    IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) κK 𝓜K evK →
    (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Ol p) W 𝓜K evK w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i))) →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, OpV (Λ := Ol p) W 𝓜K evK (plK v x) (heckeOperatorFamily₂ v c a x) (MvPolynomial.X x)) →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, (ℓ : 𝓞 E) ∈ (plK v x).asIdeal → ∃ i ≤ 2 * Rank.r,
      heckeOperatorFamily₂ v c a x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (plK v x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (plK v x) (2 * Rank.r) i)) →
    (∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j, IsLocalUnitaryEmbedding (plK v x) j → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).hecke ∧
      ∀ (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) j', IsLocalUnitaryEmbedding (plK v x') j' → MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) * MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') -
        MonoidAlgebra.mapDomain j' (heckeOperatorFamily₂ v c a x') * MonoidAlgebra.mapDomain j (heckeOperatorFamily₂ v c a x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ (lvK J v))).ideal) →
    (∃ τ : M' →+ M'K, (∀ (o : LocalLiftingRing.OE E') y, τ (o • y) = algebraMap (LocalLiftingRing.OE E') (Ol p) o • τ y) ∧
      (∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, κ'K u (τ y) = τ (κ' u' y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ σ : M'K →+ M',
        (∀ (o : LocalLiftingRing.OE E') y, σ (algebraMap (LocalLiftingRing.OE E') (Ol p) o • y) = o • σ y) ∧
        (∀ (b : Ol p) (o : LocalLiftingRing.OE E') y, Ideal.Quotient.mk (Ideal.span {(p : LocalLiftingRing.OE E') ^ k}) o = ρ b → σ (b • τ y) = o • y) ∧
        ∀ (u : unitaryProductLevel₂ (lvK J v)) (u' : unitaryProductLevel₂ J), (∀ w, w ≠ v → unitaryLocalComponent w u.1 = unitaryLocalComponent w u'.1) → ∀ y, σ (κ'K u y) = κ' u' (σ y)) →
    ∃ (n₀ : ℕ) (Φ : Fin n₀ → 𝓜.V →+ 𝓜K.V), (∀ q γ y, Φ q (𝓜.ρ γ y) = 𝓜K.ρ γ (Φ q y)) ∧
      ∀ ρ : Ol p →ₗ[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {(p : LocalLiftingRing.OE E') ^ k}), ∃ Ψ : Fin n₀ → 𝓜K.V →+ 𝓜.V,
        (∀ q γ y, Ψ q (𝓜K.ρ γ y) = 𝓜.ρ γ (Ψ q y)) ∧
        ∀ (n : ℕ) (β : Fin n → Ol p) (Qo : Fin n → MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (LocalLiftingRing.OE E')) (i : Fin n),
          (∀ j, ρ (β j) = if j = i then 1 else 0) → ∀ y : 𝓜.V,
          (ξ * gT S ℓ s ^ N₁ * MvPolynomial.aeval (Sum.elim s z) (Qo i)) • y =
            ∑ q, Ψ q ((genericElementAtPrime p S ℓ ^ N₁ * ∑ j, MvPolynomial.C (β j) * MvPolynomial.map (algebraMap (LocalLiftingRing.OE E') (Ol p)) (Qo j)) • Φ q y)
theorem mkK_of_hkZ_of_bdK (h1 : HkZ) (h2 : BdK) (h3 : IntegralWeightTrivialNear) : MkK := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨h8, h9⟩ := h1 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  obtain ⟨M'K, i1, i2, W₀K, κ'K, κK, 𝓜K, evK, k1, k2, k3, k4, k5, k6, k7, lk⟩ := h2 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
  exact ⟨M'K, i1, i2, W₀K, κ'K, κK, 𝓜K, evK, k1, k2, k3, k4, k5, k6, k7, h8, h9,
    h3 N₁ E p S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 M'K i1 i2 W₀K κ'K κK 𝓜K evK k1 k2 k3 k5 k6 k7 h8 h9 lk⟩
end IntegralWeightRestricted
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace KernelOperatorStatements
open CosetSumOperators
section abs
variable {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] {G H : Type} [Group G] [Group H]
def twistedConvolutionOperator (j : H →* G) {d : ℕ} (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f : G → Fin d → M) : G → Fin d → M :=
  fun g => opM B (fun h => f (g * j h)) 1
def IsRightEquivariant₂ (j : H →* G) {d : ℕ} (I : Subgroup H) (L : I →* Matrix (Fin d) (Fin d) Λ) (f : G → Fin d → M) : Prop :=
  ∀ (i : I) g, f (g * j i) = mE (L i⁻¹) (f g)
end abs
def IdealKernelKillsInvariants : Prop := ∀ (Q Λ M G H : Type) [CommRing Q] [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] [Group H]
  (toQ : Λ →+* Q) (j : H →* G) (d : ℕ) (I : Subgroup H) (W : H →* Matrix (Fin d) (Fin d) Q)
  (L : I →* Matrix (Fin d) (Fin d) Λ) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (z : MonoidAlgebra Q H) (f : G → Fin d → M),
  Function.Injective toQ → (∀ i, (L i).map toQ = W i) → (∀ h, (B.coeff h).map toQ = z.coeff h • W h) → IsRightEquivariant₂ j I L f →
  z ∈ (ArithmeticGroupCohomology.Level.triv Q I).ideal → twistedConvolutionOperator j B f = 0
def HeckeKernelPreservesInvariants : Prop := ∀ (Q Λ M G H : Type) [CommRing Q] [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] [Group H]
  (toQ : Λ →+* Q) (j : H →* G) (d : ℕ) (I : Subgroup H) (W : H →* Matrix (Fin d) (Fin d) Q)
  (L : I →* Matrix (Fin d) (Fin d) Λ) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (z : MonoidAlgebra Q H) (f : G → Fin d → M),
  Function.Injective toQ → (∀ i, (L i).map toQ = W i) → (∀ h, (B.coeff h).map toQ = z.coeff h • W h) → IsRightEquivariant₂ j I L f →
  z ∈ (ArithmeticGroupCohomology.Level.triv Q I).hecke → IsRightEquivariant₂ j I L (twistedConvolutionOperator j B f)
def CosetSumKernelInvariant : Prop := ∀ (Λ M G H : Type) [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] [Group H]
  (j : H →* G) (d : ℕ) (I K : Subgroup H) (hIK : I ≤ K) (LK : K →* Matrix (Fin d) (Fin d) Λ) (f : G → Fin d → M),
  IsRightEquivariant₂ j I (LK.comp (Subgroup.inclusion hIK)) f →
  IsRightEquivariant₂ j K LK (twistedConvolutionOperator j (∑ᶠ x ∈ {x : H ⧸ I | x.out ∈ K},
    MonoidAlgebra.single x.out (if h : x.out ∈ K then LK ⟨x.out, h⟩ else 0)) f)
end KernelOperatorStatements
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace KernelOperatorHecke
open CosetSumOperators KernelOperatorStatements MonoidAlgebra
variable {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] {G H : Type} [Group G] [Group H] {d : ℕ}

theorem fopIdl : IdealKernelKillsInvariants := by
  intro Q Λ M G H _ _ _ _ _ _ toQ j d I W L B z f hinj hL hB hf hz
  funext g
  have := CosetSumAnnihilation.kill toQ hinj I (1 : H →* H) W L (fun i => hL i) 1 z hz (fun _ _ => rfl) B
    (fun h => by rw [hB h, Matrix.one_mul]) (fun h => f (g * j h)) (fun k h _ => by
      show f (g * j (h * k)) = _
      rw [map_mul, ← mul_assoc]; exact hf k (g * j h))
  have h1 := congrFun this 1
  simpa [twistedConvolutionOperator] using h1

theorem twistedConvolutionOperator_mul (j : H →* G) (B B' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f : G → Fin d → M) :
    twistedConvolutionOperator j (B * B') f = twistedConvolutionOperator j B (twistedConvolutionOperator j B' f) := by
  funext g
  simp only [twistedConvolutionOperator]
  rw [kernelOperator_mul]
  congr 1
  funext h
  simp only [opM, one_mul, map_mul, mul_assoc]

theorem twistedConvolutionOperator_add (j : H →* G) (B B' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f : G → Fin d → M) :
    twistedConvolutionOperator j (B + B') f = twistedConvolutionOperator j B f + twistedConvolutionOperator j B' f := by
  funext g
  simp only [twistedConvolutionOperator, kernelOperator_add₂, Pi.add_apply]

theorem twistedConvolutionOperator_sub (j : H →* G) (B B' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f : G → Fin d → M) :
    twistedConvolutionOperator j (B - B') f = twistedConvolutionOperator j B f - twistedConvolutionOperator j B' f := by
  have := twistedConvolutionOperator_add j (B - B') B' f
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem twistedConvolutionOperator_single (j : H →* G) (h : H) (A : Matrix (Fin d) (Fin d) Λ) (f : G → Fin d → M) (g : G) :
    twistedConvolutionOperator j (single h A) f g = mE A (f (g * j h)) := by
  simp only [twistedConvolutionOperator, kernelOperator_single, one_mul]

theorem twistedConvolutionOperator_add_right (j : H →* G) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f f' : G → Fin d → M) :
    twistedConvolutionOperator j B (f + f') = twistedConvolutionOperator j B f + twistedConvolutionOperator j B f' := by
  funext g
  have := congrFun (kernelOperator_add_right B (fun h => f (g * j h)) (fun h => f' (g * j h))) 1
  exact this

theorem mE_inv_apply_apply {I : Subgroup H} (L : I →* Matrix (Fin d) (Fin d) Λ) (i : I) (y : Fin d → M) : mE (L i⁻¹) (mE (L i) y) = y := by
  rw [← matrixAction_mul, ← map_mul, inv_mul_cancel, map_one, matrixAction_one₂]

theorem lift_single {Q : Type} [CommRing Q] (toQ : Λ →+* Q) (W : H →* Matrix (Fin d) (Fin d) Q) (h₀ : H)
    (A : Matrix (Fin d) (Fin d) Λ) (hA : A.map toQ = W h₀) (h : H) :
    ((single h₀ A : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H).coeff h).map toQ =
      (single h₀ (1 : Q) : MonoidAlgebra Q H).coeff h • W h := by
  by_cases e : h₀ = h
  · subst e; simp [hA]
  · simp [Finsupp.single_apply, e, Matrix.map_zero _ (map_zero toQ)]

theorem fopHk : HeckeKernelPreservesInvariants := by
  intro Q Λ M G H _ _ _ _ _ _ toQ j d I W L B z f hinj hL hB hf hz i g
  have hl := lift_single toQ W (i : H) (L i) (hL i)
  have hm := OperatorModelHypotheses.coeff_mul_map_eq_smul (single (i : H) (L i)) B (single (i : H) 1) z hl hB
  have hd : ∀ h, ((single (i : H) (L i) * B - B).coeff h).map toQ = (single (i : H) (1 : Q) * z - z).coeff h • W h := by
    intro h
    rw [coeff_sub, coeff_sub, Finsupp.sub_apply, Finsupp.sub_apply, Matrix.map_sub _ (map_sub toQ), hm, hB, sub_smul]
  have hid : single (i : H) (1 : Q) * z - z ∈ (ArithmeticGroupCohomology.Level.triv Q I).ideal := by
    have hg : single (i : H) (1 : Q) - 1 ∈ (ArithmeticGroupCohomology.Level.triv Q I).ideal := by
      have h := Ideal.subset_span (α := MonoidAlgebra Q H) (s := Set.range fun k : (ArithmeticGroupCohomology.Level.triv Q I).K =>
        single k.1 (1 : Q) - single 1 ((ArithmeticGroupCohomology.Level.triv Q I).χ k).val) ⟨i, rfl⟩
      rw [MonoidAlgebra.one_def]; exact h
    have := hz _ hg
    rwa [sub_mul, one_mul] at this
  have h0 := congrFun (fopIdl Q Λ M G H toQ j d I W L _ _ f hinj hL hd hf hid) g
  rw [twistedConvolutionOperator_sub, twistedConvolutionOperator_mul, Pi.sub_apply, twistedConvolutionOperator_single] at h0
  have h1 : mE (L i) (twistedConvolutionOperator j B f (g * j i)) = twistedConvolutionOperator j B f g := sub_eq_zero.1 h0
  rw [← h1]; exact (mE_inv_apply_apply L i _).symm
end KernelOperatorHecke
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace KernelOperatorCosetSum
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke MonoidAlgebra
variable {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] {G H : Type} [Group G] [Group H] {d : ℕ}

theorem twistedConvolutionOperator_zero (j : H →* G) (f : G → Fin d → M) : twistedConvolutionOperator j (0 : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) f = 0 := by
  funext g; simp [twistedConvolutionOperator, opM]

theorem twistedConvolutionOperator_sum {ι : Type} (j : H →* G) (T : Finset ι) (B : ι → MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H)
    (f : G → Fin d → M) (g : G) : twistedConvolutionOperator j (∑ x ∈ T, B x) f g = ∑ x ∈ T, twistedConvolutionOperator j (B x) f g := by
  induction T using Finset.induction_on with
  | empty => simp [twistedConvolutionOperator_zero]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, twistedConvolutionOperator_add, Pi.add_apply, ih]

theorem cos {I K : Subgroup H} (hIK : I ≤ K) (k : K) (x : H ⧸ I) (hx : x.out ∈ K) :
    ∃ i : I, (k : H) * x.out = ((k : H) • x).out * i ∧ ((k : H) • x).out ∈ K := by
  have h1 : (QuotientGroup.mk (((k : H) • x).out) : H ⧸ I) = QuotientGroup.mk ((k : H) * x.out) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  have h2 := QuotientGroup.eq.1 h1
  refine ⟨⟨_, h2⟩, by simp, ?_⟩
  have h3 : ((k : H) • x).out = (k : H) * x.out * ((((k : H) • x).out)⁻¹ * ((k : H) * x.out))⁻¹ := by group
  rw [h3]
  exact K.mul_mem (K.mul_mem k.2 hx) (K.inv_mem (hIK h2))

theorem cosetSumKernelInvariant_holds : CosetSumKernelInvariant := by
  intro Λ M G H _ _ _ _ _ j d I K hIK LK f hf k g
  let A : H ⧸ I → Matrix (Fin d) (Fin d) Λ := fun x => if h : x.out ∈ K then LK ⟨x.out, h⟩ else 0
  let F : H ⧸ I → MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H := fun x => single x.out (A x)
  show twistedConvolutionOperator j (∑ᶠ x ∈ {x : H ⧸ I | x.out ∈ K}, F x) f (g * j k) = mE (LK k⁻¹) (twistedConvolutionOperator j (∑ᶠ x ∈ {x : H ⧸ I | x.out ∈ K}, F x) f g)
  by_cases hfin : ({x : H ⧸ I | x.out ∈ K} ∩ Function.support F).Finite
  swap
  · rw [finsum_mem_eq_zero_of_infinite hfin, twistedConvolutionOperator_zero]
    exact (mE_map_zero _).symm
  rw [finsum_mem_eq_sum F hfin, twistedConvolutionOperator_sum, twistedConvolutionOperator_sum]
  simp only [F, twistedConvolutionOperator_single]
  have hmE : ∀ (B : Matrix (Fin d) (Fin d) Λ) (y : Fin d → M), mE B y = matrixActionEnd B y := fun _ _ => rfl
  rw [hmE, map_sum]
  simp only [← hmE]
  have key : ∀ (k : K) (x : H ⧸ I) (hx : x.out ∈ K), ∃ hy : ((k : H) • x).out ∈ K,
      A ((k : H) • x) = LK k * A x * LK ⟨(x.out)⁻¹ * ((k : H)⁻¹ * ((k : H) • x).out), by
        exact K.mul_mem (K.inv_mem hx) (K.mul_mem (K.inv_mem k.2) hy)⟩ ∧
      ∀ g', mE (A x) (f (g' * j k * j x.out)) = mE (LK k⁻¹) (mE (A ((k : H) • x)) (f (g' * j ((k : H) • x).out))) := by
    intro k x hx
    obtain ⟨i, hki, hy⟩ := cos hIK k x hx
    have hxo : x.out = (k : H)⁻¹ * (((k : H) • x).out * i) := by rw [← hki]; group
    refine ⟨hy, ?_, fun g' => ?_⟩
    · simp only [A, dif_pos hy, dif_pos hx]
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · rw [mul_assoc, ← map_mul, hki, map_mul, ← mul_assoc, hf i, ← matrixAction_mul, ← matrixAction_mul]
      congr 1
      simp only [A, dif_pos hy, dif_pos hx, MonoidHom.comp_apply]
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inclusion, Subgroup.coe_inv, hxo]
      group
  have hF : ∀ x, F x ≠ 0 ↔ A x ≠ 0 := by
    intro x
    constructor
    · intro h h0; apply h; simp [F, h0]
    · intro h h0; apply h
      have := congrArg (fun B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H => B.coeff x.out) h0
      simpa [F] using this
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ ∃ _ : x.out ∈ K, A x ≠ 0 := by
    intro x
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support, hF]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have hstab : ∀ (k : K) x, x ∈ hfin.toFinset → (k : H) • x ∈ hfin.toFinset := by
    intro k x hx
    obtain ⟨hxK, hA⟩ := (hmem x).1 hx
    obtain ⟨hy, hAy, -⟩ := key k x hxK
    refine (hmem _).2 ⟨hy, fun h0 => hA ?_⟩
    set c : K := ⟨(x.out)⁻¹ * ((k : H)⁻¹ * ((k : H) • x).out), _⟩
    calc A x = LK (k⁻¹ * k) * A x * LK (c * c⁻¹) := by simp
      _ = LK k⁻¹ * (LK k * A x * LK c) * LK c⁻¹ := by simp only [map_mul, Matrix.mul_assoc]
      _ = 0 := by rw [← hAy, h0]; simp
  refine Finset.sum_nbij' (fun x => (k : H) • x) (fun y => (k : H)⁻¹ • y) (fun x hx => hstab k x hx)
    (fun y hy => by have := hstab k⁻¹ y hy; rwa [Subgroup.coe_inv] at this) (fun x _ => inv_smul_smul _ _) (fun y _ => smul_inv_smul _ _) (fun x hx => ?_)
  obtain ⟨hxK, -⟩ := (hmem x).1 hx
  exact (key k x hxK).2.2 g
end KernelOperatorCosetSum
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace ComponentAwayFromPlace
variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E] {v : Pl E}

theorem cmp_c (a b : UUa E) (h : unitaryLocalComponent v a = unitaryLocalComponent v b) : unitaryLocalComponent (cP v) a = unitaryLocalComponent (cP v) b := by
  rw [WeightedShifting.DualMatrixConjugation.dual_cmp v a, WeightedShifting.DualMatrixConjugation.dual_cmp v b, h]

theorem j_unique {j j' : GLv (Fin (2 * Rank.r)) v →* UUa E} (hj : IsLocalUnitaryEmbedding v j) (hj' : IsLocalUnitaryEmbedding v j') : j = j' := by
  ext1 x
  apply SplitPairComponents.adelicUnitary_ext₂
  intro w
  by_cases h1 : w = v
  · subst h1; rw [hj.self, hj'.self]
  by_cases h2 : w = cP v
  · subst h2; exact cmp_c _ _ (by rw [hj.self, hj'.self])
  rw [hj.other x w h1 h2, hj'.other x w h1 h2]

def partAwayFromPlace (j : GLv (Fin (2 * Rank.r)) v →* UUa E) (u : UUa E) : UUa E := (j (unitaryLocalComponent v u))⁻¹ * u

variable {j : GLv (Fin (2 * Rank.r)) v →* UUa E}

theorem component_partAway_self (hj : IsLocalUnitaryEmbedding v j) (u : UUa E) : unitaryLocalComponent v (partAwayFromPlace j u) = 1 := by
  simp [partAwayFromPlace, hj.self]

theorem component_partAway_conj (hj : IsLocalUnitaryEmbedding v j) (u : UUa E) : unitaryLocalComponent (cP v) (partAwayFromPlace j u) = 1 := by
  have := cmp_c (partAwayFromPlace j u) 1 (by rw [component_partAway_self hj, map_one])
  rwa [map_one] at this

theorem component_partAway_of_ne (hj : IsLocalUnitaryEmbedding v j) (u : UUa E) (w : Pl E) (h1 : w ≠ v) (h2 : w ≠ cP v) : unitaryLocalComponent w (partAwayFromPlace j u) = unitaryLocalComponent w u := by
  simp [partAwayFromPlace, hj.other _ w h1 h2]

theorem eq_component_mul_partAway (u : UUa E) : u = j (unitaryLocalComponent v u) * partAwayFromPlace j u := by
  simp [partAwayFromPlace]

theorem comm_j (hj : IsLocalUnitaryEmbedding v j) (y : UUa E) (hy : unitaryLocalComponent v y = 1) (x : GLv (Fin (2 * Rank.r)) v) : y * j x = j x * y := by
  have hc : unitaryLocalComponent (cP v) y = 1 := by
    have := cmp_c y 1 (by rw [hy, map_one]); rwa [map_one] at this
  apply SplitPairComponents.adelicUnitary_ext₂
  intro w
  simp only [map_mul]
  by_cases h1 : w = v
  · subst h1; rw [hy, one_mul, mul_one]
  by_cases h2 : w = cP v
  · subst h2; rw [hc, one_mul, mul_one]
  rw [hj.other x w h1 h2, one_mul, mul_one]

theorem j_K_c (hj : IsLocalUnitaryEmbedding v j) (x : GLv (Fin (2 * Rank.r)) v) (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) :
    unitaryLocalComponent (cP v) (j x) ∈ SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) := by
  rw [WeightedShifting.DualMatrixConjugation.dual_cmp, hj.self]
  exact WeightedShifting.DualMatrixConjugation.dual_K v hx

theorem j_mem (hj : IsLocalUnitaryEmbedding v j) (hne : cP v ≠ v) (J : ∀ w : Pl E, Subgroup (GLv (Fin (2 * Rank.r)) w))
    (hc : J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r))) (x : GLv (Fin (2 * Rank.r)) v) (hx : x ∈ J v)
    (hxK : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) : j x ∈ unitaryProductLevel₂ J := by
  refine Subgroup.mem_iInf.2 fun w => ?_
  show unitaryLocalComponent w (j x) ∈ J w
  by_cases h1 : w = v
  · subst h1; rw [hj.self]; exact hx
  by_cases h2 : w = cP v
  · subst h2; rw [hc]; exact j_K_c hj x hxK
  rw [hj.other x w h1 h2]; exact (J w).one_mem

theorem partAway_mem_prodUU (hj : IsLocalUnitaryEmbedding v j) (J J' : ∀ w : Pl E, Subgroup (GLv (Fin (2 * Rank.r)) w)) (hJ : ∀ w, w ≠ v → J w = J' w)
    (u : UUa E) (hu : u ∈ unitaryProductLevel₂ J') : partAwayFromPlace j u ∈ unitaryProductLevel₂ J := by
  refine Subgroup.mem_iInf.2 fun w => ?_
  show unitaryLocalComponent w (partAwayFromPlace j u) ∈ J w
  by_cases h1 : w = v
  · subst h1; rw [component_partAway_self hj]; exact (J w).one_mem
  by_cases h2 : w = cP v
  · rw [h2, component_partAway_conj hj]; exact (J _).one_mem
  rw [component_partAway_of_ne hj u w h1 h2, hJ w h1]
  exact (Subgroup.mem_iInf.1 hu w : _)

end ComponentAwayFromPlace
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeKernelLift
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke ComponentAwayFromPlace MonoidAlgebra

section gen
variable {Λ M G H : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] [Group H] {d : ℕ}
theorem opM_comp_linearMap (φ : M →ₗ[Λ] M) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (F : H → Fin d → M) (g : H) :
    opM B (fun h i => φ (F h i)) g = fun i => φ (opM B F g i) := by
  induction B using MonoidAlgebra.induction_linear with
  | zero => funext i; simp [kernelOperator_zero]
  | add a b ha hb => rw [kernelOperator_add₂, kernelOperator_add₂, Pi.add_apply, Pi.add_apply, ha, hb]; funext i; simp
  | single h A => rw [kernelOperator_single, kernelOperator_single]; exact OperatorModelHypotheses.mE_comp_linearMap φ A _
end gen

variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E] {v : Pl E} {j : GLv (Fin (2 * IwahoriModel.Rank.r)) v →* UUa E}
  {Λ T M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup M] [Module Λ M] {d : ℕ}
  {J : ∀ w : Pl E, Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) w)} {W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) Λ}
  {κ' : Representation Λ (unitaryProductLevel₂ J) M} {κ : Representation Λ (unitaryProductLevel₂ J) (Fin d → M)} {𝓜 : Rep.{0} T (UUq E)}
  {ev : 𝓜.V →+ (UUa E → Fin d → M)}

structure Frm (j : GLv (Fin (2 * IwahoriModel.Rank.r)) v →* UUa E) (J : ∀ w : Pl E, Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) w))
    (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) Λ) (κ' : Representation Λ (unitaryProductLevel₂ J) M)
    (κ : Representation Λ (unitaryProductLevel₂ J) (Fin d → M)) (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → Fin d → M)) : Prop where
  hj : IsLocalUnitaryEmbedding v j
  hne : cP v ≠ v
  hc : J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * IwahoriModel.Rank.r))
  hvK : J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * IwahoriModel.Rank.r))
  hκ : ∀ u y, κ u y = matrixActionEnd (W₀ u) fun i => κ' u (y i)
  hκ1 : ∀ u : unitaryProductLevel₂ J, (∀ w, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1
  hW1 : ∀ u : unitaryProductLevel₂ J, unitaryLocalComponent v u.1 = 1 → W₀ u = 1
  ind : IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev

variable (h : Frm j J W₀ κ' κ 𝓜 ev)
include h

def jJ : J v →* unitaryProductLevel₂ J :=
  (j.comp (J v).subtype).codRestrict (unitaryProductLevel₂ J) fun x => j_mem h.hj h.hne J h.hc x.1 x.2 (h.hvK x.2)

def LevelMatrixHom : J v →* Matrix (Fin d) (Fin d) Λ := W₀.comp (jJ h)

theorem kap_j (x : J v) : κ' (jJ h x) = 1 :=
  h.hκ1 _ fun w h1 h2 => h.hj.other x.1 w h1 h2

theorem kap_off (u : unitaryProductLevel₂ J) (hu : unitaryLocalComponent v u.1 = 1) (y : Fin d → M) : κ u y = fun i => κ' u (y i) := by
  rw [h.hκ, h.hW1 u hu]; funext i; simp [matrixActionEnd, Matrix.one_apply]

theorem ev_mul (y : 𝓜.V) (k : unitaryProductLevel₂ J) (g : UUa E) : ev y (g * k) = κ k⁻¹ (ev y g) :=
  (h.ind.rng (ev y)).1 ⟨y, rfl⟩ k g

theorem kappa_jJ_inv (x : J v) (y : Fin d → M) : κ (jJ h x)⁻¹ y = mE (LevelMatrixHom h x⁻¹) y := by
  rw [h.hκ, ← map_inv, kap_j h]
  rfl

theorem inv_ev (y : 𝓜.V) : IsRightEquivariant₂ j (J v) (LevelMatrixHom h) (ev y) := by
  intro i g
  exact (ev_mul h y (jJ h i) g).trans (kappa_jJ_inv h i _)

theorem off_ev (y : 𝓜.V) (u : unitaryProductLevel₂ J) (hu : unitaryLocalComponent v u.1 = 1) (g : UUa E) :
    ev y (g * u) = fun i => κ' u⁻¹ (ev y g i) := by
  rw [ev_mul h, kap_off h u⁻¹ (by rw [Subgroup.coe_inv, map_inv, hu, inv_one])]

theorem range_of (f : UUa E → Fin d → M) (h1 : IsRightEquivariant₂ j (J v) (LevelMatrixHom h) f)
    (h2 : ∀ (u : unitaryProductLevel₂ J) g, unitaryLocalComponent v u.1 = 1 → f (g * u) = fun i => κ' u⁻¹ (f g i)) : f ∈ Set.range ev := by
  refine (h.ind.rng f).2 fun k g => ?_
  have hkv : unitaryLocalComponent v k.1 ∈ J v := (Subgroup.mem_iInf.1 k.2 v : _)
  have hoff : partAwayFromPlace j k.1 ∈ unitaryProductLevel₂ J := partAway_mem_prodUU h.hj J J (fun _ _ => rfl) k.1 k.2
  have hk : k = jJ h ⟨_, hkv⟩ * ⟨_, hoff⟩ := Subtype.ext (eq_component_mul_partAway k.1)
  have hov : unitaryLocalComponent v (partAwayFromPlace j k.1) = 1 := component_partAway_self h.hj k.1
  rw [hk, mul_inv_rev, map_mul, Module.End.mul_apply, kappa_jJ_inv h, kap_off h _ (by simp [hov])]
  show f (g * (j (unitaryLocalComponent v k.1) * partAwayFromPlace j k.1)) = _
  rw [← mul_assoc, h2 ⟨_, hoff⟩ _ hov, h1 ⟨_, hkv⟩ g]

theorem twistedConvolutionOperator_equivariant_away (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) (GLv (Fin (2 * IwahoriModel.Rank.r)) v)) (f : UUa E → Fin d → M)
    (h2 : ∀ (u : unitaryProductLevel₂ J) g, unitaryLocalComponent v u.1 = 1 → f (g * u) = fun i => κ' u⁻¹ (f g i)) :
    ∀ (u : unitaryProductLevel₂ J) g, unitaryLocalComponent v u.1 = 1 → twistedConvolutionOperator j B f (g * u) = fun i => κ' u⁻¹ (twistedConvolutionOperator j B f g i) := by
  intro u g hu
  simp only [twistedConvolutionOperator]
  have e : (fun x => f (g * u * j x)) = fun x i => κ' u⁻¹ (f (g * j x) i) := by
    funext x; rw [mul_assoc, comm_j h.hj u.1 hu x, ← mul_assoc, h2 u _ hu]
  rw [e]; exact opM_comp_linearMap (κ' u⁻¹) B _ 1

theorem off_ev' (y : 𝓜.V) : ∀ (u : unitaryProductLevel₂ J) g, unitaryLocalComponent v u.1 = 1 → ev y (g * u) = fun i => κ' u⁻¹ (ev y g i) :=
  fun u g hu => off_ev h y u hu g

end HeckeKernelLift

namespace HeckeKernelLift
def liftH {V V' F F' : Type} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup F] [AddCommGroup F'] (ev : V →+ F)
    (ev' : V' →+ F') (hinj : Function.Injective ev') (Tm : F →+ F') (hT : ∀ y, Tm (ev y) ∈ Set.range ev') : V →+ V' where
  toFun y := (hT y).choose
  map_zero' := hinj (by rw [(hT 0).choose_spec, map_zero, map_zero, map_zero])
  map_add' a b := hinj (by rw [(hT (a + b)).choose_spec, map_add ev', (hT a).choose_spec, (hT b).choose_spec, map_add ev, map_add Tm])

theorem liftH_spec {V V' F F' : Type} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup F] [AddCommGroup F'] (ev : V →+ F)
    (ev' : V' →+ F') (hinj : Function.Injective ev') (Tm : F →+ F') (hT : ∀ y, Tm (ev y) ∈ Set.range ev') (y : V) :
    ev' (liftH ev ev' hinj Tm hT y) = Tm (ev y) := (hT y).choose_spec

end HeckeKernelLift
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace LocalOperatorKernel
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke ComponentAwayFromPlace MonoidAlgebra

def toQh (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [Algebra Λ (Ol p)] : Λ →+* Ql p :=
  (Ol p).toSubring.subtype.comp (algebraMap Λ (Ol p))

theorem toQh_apply {p : ℕ} [Fact p.Prime] {Λ : Type} [CommRing Λ] [Algebra Λ (Ol p)] (c : Λ) :
    toQh p Λ c = AutomorphicCohomology.toQ (p := p) c := rfl

variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime]
  {Λ T M : Type} [CommRing Λ] [Algebra Λ (Ol p)] [CommRing T] [Algebra Λ T] [AddCommGroup M] [Module Λ M] {d : ℕ}
  {𝓜 : Rep.{0} T (UUq E)} {ev : 𝓜.V →+ (UUa E → Fin d → M)}

theorem eval_smul_eq_operator_apply {w : Pl E} (j : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E) (t : T) (s : Finset (GLv (Fin (2 * IwahoriModel.Rank.r)) w))
    (A : GLv (Fin (2 * IwahoriModel.Rank.r)) w → Matrix (Fin d) (Fin d) Λ)
    (hK : KerOp 𝓜 ev t (∑ x ∈ s, Finsupp.single (j x) (matrixActionEnd (A x)))) (y : 𝓜.V) :
    ev (t • y) = twistedConvolutionOperator j (∑ x ∈ s, single x (A x)) (ev y) := by
  funext g
  rw [hK y g, KernelOperatorCosetSum.twistedConvolutionOperator_sum]
  rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_single_index (by rfl), twistedConvolutionOperator_single]
  rfl

theorem coeff_ker {w : Pl E} (s : Finset (GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (A : GLv (Fin (2 * IwahoriModel.Rank.r)) w → Matrix (Fin d) (Fin d) Λ)
    (h : GLv (Fin (2 * IwahoriModel.Rank.r)) w) : (∑ x ∈ s, single x (A x) : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) _).coeff h =
      if h ∈ s then A h else 0 := by
  rw [coeff_sum, Finsupp.finset_sum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem exists_kernel_lift_at_place {v : Pl E} {j : GLv (Fin (2 * IwahoriModel.Rank.r)) v →* UUa E} (hj : IsLocalUnitaryEmbedding v j)
    (W : GLv (Fin (2 * IwahoriModel.Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (z : MonoidAlgebra (Ql p) (GLv (Fin (2 * IwahoriModel.Rank.r)) v))
    (t : T) (hO : OpV (Λ := Λ) W 𝓜 ev v z t) :
    ∃ B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) (GLv (Fin (2 * IwahoriModel.Rank.r)) v),
      (∀ h, (B.coeff h).map (toQh p Λ) = z.coeff h • W h) ∧ ∀ y, ev (t • y) = twistedConvolutionOperator j B (ev y) := by
  obtain ⟨-, -, j', hj', A, hA, hK⟩ := hO
  obtain rfl := j_unique hj hj'
  refine ⟨_, fun h => ?_, eval_smul_eq_operator_apply j t _ A hK⟩
  rw [coeff_ker]
  split_ifs with hh
  · have := hA h hh; rw [hj.self] at this; exact this
  · rw [Finsupp.notMem_support_iff.1 hh, zero_smul]; exact Matrix.map_zero _ (map_zero _)

theorem exists_scalar_kernel_away {v w : Pl E} (hw1 : w ≠ v) (hw2 : v ≠ cP w)
    (W : GLv (Fin (2 * IwahoriModel.Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (z : MonoidAlgebra (Ql p) (GLv (Fin (2 * IwahoriModel.Rank.r)) w))
    (t : T) (hO : OpV (Λ := Λ) W 𝓜 ev w z t) :
    ∃ (jw : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) (GLv (Fin (2 * IwahoriModel.Rank.r)) w)),
      IsLocalUnitaryEmbedding w jw ∧ (∀ h, (B.coeff h).map (toQh p Λ) = z.coeff h • (1 : Matrix (Fin d) (Fin d) (Ql p))) ∧
      ∀ y, ev (t • y) = twistedConvolutionOperator jw B (ev y) := by
  obtain ⟨-, -, jw, hjw, A, hA, hK⟩ := hO
  refine ⟨jw, _, hjw, fun h => ?_, eval_smul_eq_operator_apply jw t _ A hK⟩
  rw [coeff_ker]
  split_ifs with hh
  · have := hA h hh; rw [hjw.other h v (Ne.symm hw1) hw2, map_one] at this; exact this
  · rw [Finsupp.notMem_support_iff.1 hh, zero_smul]; exact Matrix.map_zero _ (map_zero _)

end LocalOperatorKernel
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace KernelOperatorIdeal
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke MonoidAlgebra

section comm
variable {Λ M G H H' : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] [Group H] [Group H'] {d : ℕ}

theorem twistedConvolutionOperator_eq_sum (j : H →* G) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f : G → Fin d → M) (g : G) :
    twistedConvolutionOperator j B f g = ∑ h ∈ B.coeff.support, mE (B.coeff h) (f (g * j h)) := by
  simp only [twistedConvolutionOperator, opM, Finsupp.sum, one_mul]

theorem mE_finset_sum {ι : Type} (A : Matrix (Fin d) (Fin d) Λ) (s : Finset ι) (y : ι → Fin d → M) :
    mE A (∑ i ∈ s, y i) = ∑ i ∈ s, mE A (y i) := by
  have e : ∀ z : Fin d → M, mE A z = matrixActionEnd A z := fun _ => rfl
  rw [e, map_sum]
  rfl

theorem twistedConvolutionOperator_comm (j : H →* G) (j' : H' →* G) (hjj : ∀ a b, j a * j' b = j' b * j a)
    (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (B' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H')
    (hB' : ∀ h' (A : Matrix (Fin d) (Fin d) Λ), B'.coeff h' * A = A * B'.coeff h') (f : G → Fin d → M) :
    twistedConvolutionOperator j B (twistedConvolutionOperator j' B' f) = twistedConvolutionOperator j' B' (twistedConvolutionOperator j B f) := by
  funext g
  simp only [twistedConvolutionOperator_eq_sum, mE_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  rw [← matrixAction_mul, ← matrixAction_mul, hB', mul_assoc, mul_assoc, hjj]

theorem scal_comm {Q : Type} [CommRing Q] (toQ : Λ →+* Q) (hinj : Function.Injective toQ) (A : Matrix (Fin d) (Fin d) Λ)
    (c : Q) (hA : A.map toQ = c • (1 : Matrix (Fin d) (Fin d) Q)) (X : Matrix (Fin d) (Fin d) Λ) : A * X = X * A := by
  apply Matrix.map_injective hinj
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
end comm

section lift
variable {Λ Q H : Type} [CommRing Λ] [CommRing Q] [Group H] {d : ℕ}
def Lifts (toQ : Λ →+* Q) (W : H →* Matrix (Fin d) (Fin d) Q) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H)
    (z : MonoidAlgebra Q H) : Prop := ∀ h, (B.coeff h).map toQ = z.coeff h • W h

variable {toQ : Λ →+* Q} {W : H →* Matrix (Fin d) (Fin d) Q}
theorem lifts_add {B B' z z'} (h1 : Lifts toQ W B z) (h2 : Lifts toQ W B' z') : Lifts toQ W (B + B') (z + z') := by
  intro h; rw [coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, Matrix.map_add _ (map_add toQ), h1, h2, add_smul]
theorem lifts_sub {B B' z z'} (h1 : Lifts toQ W B z) (h2 : Lifts toQ W B' z') : Lifts toQ W (B - B') (z - z') := by
  intro h; rw [coeff_sub, coeff_sub, Finsupp.sub_apply, Finsupp.sub_apply, Matrix.map_sub _ (map_sub toQ), h1, h2, sub_smul]
theorem lifts_zero : Lifts toQ W 0 0 := by
  intro h; simp [Matrix.map_zero _ (map_zero toQ)]
theorem lifts_mul {B B' z z'} (h1 : Lifts toQ W B z) (h2 : Lifts toQ W B' z') : Lifts toQ W (B * B') (z * z') :=
  OperatorModelHypotheses.coeff_mul_map_eq_smul B B' z z' h1 h2
theorem lifts_sum {ι : Type} (s : Finset ι) {B : ι → _} {z : ι → _} (h : ∀ i ∈ s, Lifts toQ W (B i) (z i)) :
    Lifts toQ W (∑ i ∈ s, B i) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using lifts_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact lifts_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end lift

section idl
variable {Q H : Type} [Field Q] [CharZero Q] [Group H] (I : Subgroup H)
abbrev mapQ : MonoidAlgebra ℚ H →+* MonoidAlgebra Q H := MonoidAlgebra.mapRingHom H (algebraMap ℚ Q)

theorem map_ideal {x : MonoidAlgebra ℚ H} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) :
    mapQ (Q := Q) x ∈ (ArithmeticGroupCohomology.Level.triv Q I).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    apply Ideal.subset_span
    refine ⟨k, ?_⟩
    simp only [map_sub, MonoidAlgebra.mapRingHom_single, map_one]
    change single (k : H) 1 - single 1 ((1 : Qˣ) : Q) = single (k : H) 1 - single 1 (algebraMap ℚ Q ((1 : ℚˣ) : ℚ))
    rw [Units.val_one, Units.val_one, map_one]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem smul_ideal (c : Q) {x : MonoidAlgebra Q H} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv Q I).ideal) :
    c • x ∈ (ArithmeticGroupCohomology.Level.triv Q I).ideal := by
  exact Submodule.smul_of_tower_mem _ c hx
end idl

end KernelOperatorIdeal
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedConvolutionCommute
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke KernelOperatorIdeal MonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H]
theorem scQ_eq_smul_mapQ (c : Ql p) (x : MonoidAlgebra ℚ H) : Classicality.scQ c x = c • mapQ (Q := Ql p) x := by
  ext g
  rw [coeff_smul_apply, MonoidAlgebra.coeff_mapRingHom, Classicality.scQ, coeff_sum, Finsupp.finset_sum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [eq_ratCast, smul_eq_mul]
  · rw [Finsupp.notMem_support_iff.1 h]; simp

variable {Λ M G : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] {d : ℕ}
  {toQ : Λ →+* Ql p} {W : H →* Matrix (Fin d) (Fin d) (Ql p)} {I : Subgroup H} {L : I →* Matrix (Fin d) (Fin d) Λ}
  (j : H →* G) (hinj : Function.Injective toQ) (hL : ∀ i, (L i).map toQ = W i)
include hinj hL

theorem comm_v {Bz BH : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H} {c c' : Ql p} {x y : MonoidAlgebra ℚ H}
    (hz : Lifts toQ W Bz (Classicality.scQ c x)) (hH : Lifts toQ W BH (Classicality.scQ c' y))
    (hxy : x * y - y * x ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) {f : G → Fin d → M} (hf : IsRightEquivariant₂ j I L f) :
    twistedConvolutionOperator j Bz (twistedConvolutionOperator j BH f) = twistedConvolutionOperator j BH (twistedConvolutionOperator j Bz f) := by
  have hd := lifts_sub (lifts_mul hz hH) (lifts_mul hH hz)
  have hmem : Classicality.scQ c x * Classicality.scQ c' y - Classicality.scQ c' y * Classicality.scQ c x ∈ (ArithmeticGroupCohomology.Level.triv (Ql p) I).ideal := by
    rw [scQ_eq_smul_mapQ, scQ_eq_smul_mapQ, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c' c, ← smul_sub, ← map_mul, ← map_mul, ← map_sub]
    exact smul_ideal I _ (map_ideal (Q := Ql p) I hxy)
  have := KernelOperatorHecke.fopIdl (Ql p) Λ M G H toQ j d I W L _ _ f hinj hL hd hf hmem
  rw [twistedConvolutionOperator_sub, twistedConvolutionOperator_mul, twistedConvolutionOperator_mul, sub_eq_zero] at this
  exact this

theorem xi_v {r : ℕ} {Bξ BK : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H} {BH BH' : Fin r → MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H}
    {c' : Ql p} {X eK : MonoidAlgebra ℚ H} {h h' : Fin r → MonoidAlgebra ℚ H}
    (hξ : Lifts toQ W Bξ (Classicality.scQ (c' ^ 2) X)) (hK : Lifts toQ W BK (mapQ eK))
    (hH : ∀ q, Lifts toQ W (BH q) (Classicality.scQ c' (h q))) (hH' : ∀ q, Lifts toQ W (BH' q) (Classicality.scQ c' (h' q)))
    (hX : X - ∑ q, h q * eK * h' q ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) {f : G → Fin d → M} (hf : IsRightEquivariant₂ j I L f) :
    twistedConvolutionOperator j Bξ f = ∑ q, twistedConvolutionOperator j (BH q) (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) f)) := by
  have hs := lifts_sum Finset.univ fun q _ => lifts_mul (lifts_mul (hH q) hK) (hH' q)
  have hd := lifts_sub hξ hs
  have hmem : Classicality.scQ (c' ^ 2) X - ∑ q, Classicality.scQ c' (h q) * mapQ eK * Classicality.scQ c' (h' q) ∈ (ArithmeticGroupCohomology.Level.triv (Ql p) I).ideal := by
    have e : ∀ q, Classicality.scQ c' (h q) * mapQ eK * Classicality.scQ c' (h' q) = (c' ^ 2) • mapQ (h q * eK * h' q) := by
      intro q
      rw [scQ_eq_smul_mapQ, scQ_eq_smul_mapQ, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, map_mul, map_mul, sq]
    rw [Finset.sum_congr rfl fun q _ => e q, ← Finset.smul_sum, scQ_eq_smul_mapQ, ← smul_sub, ← map_sum, ← map_sub]
    exact smul_ideal I _ (map_ideal (Q := Ql p) I hX)
  have := KernelOperatorHecke.fopIdl (Ql p) Λ M G H toQ j d I W L _ _ f hinj hL hd hf hmem
  rw [twistedConvolutionOperator_sub, sub_eq_zero] at this
  rw [this]
  funext g
  rw [KernelOperatorCosetSum.twistedConvolutionOperator_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [twistedConvolutionOperator_mul, twistedConvolutionOperator_mul]

end TwistedConvolutionCommute
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical NumberField
open NumberField
open AdelicSymplecticBasics (Pl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementSubring
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke KernelOperatorIdeal MonoidAlgebra

section cft
variable {H : Type} [Group H] {L : ArithmeticGroupCohomology.Level ℚ H} {N : ℕ} (a : L.Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))

theorem op_zero : a.op 0 ∈ L.ideal := by
  have := a.add 0 0
  rw [add_zero, sub_add_eq_sub_sub, sub_self, zero_sub, neg_mem_iff] at this
  exact this

theorem cfT_commutator_mem_ideal (e : ℕ) (hc : ∀ y ∈ L.hecke, a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ (N - e))) * y -
      y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ (N - e))) ∈ L.ideal)
    (y : MonoidAlgebra ℚ H) (hy : y ∈ L.hecke) : a.op (Classicality.cfT N e) * y - y * a.op (Classicality.cfT N e) ∈ L.ideal := by
  unfold Classicality.cfT
  split_ifs with he
  · set X := MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ (N - e)) with hX
    set r : ℚ := (-1) ^ (N - e)
    set u := a.op X
    set Ar := algebraMap ℚ (MonoidAlgebra ℚ H) r
    have hr : ((-1 : MvPolynomial (Fin N ⊕ Fin N) ℚ) ^ (N - e)) = algebraMap ℚ _ r := by simp [r]
    have m1 := a.mul ((-1) ^ (N - e)) X
    have m2 := a.alg r
    rw [← hr] at m2
    have m3 := a.mem X _ m2
    have hsplit : a.op ((-1) ^ (N - e) * X) - Ar * u =
        (a.op ((-1) ^ (N - e) * X) - a.op ((-1) ^ (N - e)) * u) + (a.op ((-1) ^ (N - e)) - Ar) * u := by
      rw [sub_mul]; abel
    have hD : a.op ((-1) ^ (N - e) * X) - Ar * u ∈ L.ideal := by rw [hsplit]; exact add_mem m1 m3
    obtain ⟨D, hD, hop⟩ : ∃ D, D ∈ L.ideal ∧ a.op ((-1) ^ (N - e) * X) = D + Ar * u :=
      ⟨_, hD, (sub_add_cancel _ _).symm⟩
    have key : y * (Ar * u) = Ar * (y * u) := by rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
    have eq : a.op ((-1) ^ (N - e) * X) * y - y * a.op ((-1) ^ (N - e) * X) = (D * y - y * D) + Ar * (u * y - y * u) := by
      rw [hop, add_mul, mul_add, key, mul_sub, mul_assoc]; abel
    rw [eq]
    exact add_mem (sub_mem (hy D hD) (L.ideal.mul_mem_left y hD)) (L.ideal.mul_mem_left _ (hc y hy))
  · have h0 := op_zero a
    exact sub_mem (hy _ h0) (L.ideal.mul_mem_left _ h0)
end cft

section ek
variable {Λ Q H : Type} [CommRing Λ] [Field Q] [CharZero Q] [Group H] {d : ℕ}

theorem lifts_finsum_single (toQ : Λ →+* Q) (hinj : Function.Injective toQ) (W : H →* Matrix (Fin d) (Fin d) Q) (I K : Subgroup H)
    (LK : K →* Matrix (Fin d) (Fin d) Λ) (hLK : ∀ k, (LK k).map toQ = W k) :
    Lifts toQ W (∑ᶠ x ∈ {x : H ⧸ I | x.out ∈ K}, single x.out (if h : x.out ∈ K then LK ⟨x.out, h⟩ else 0))
      (mapQ (Q := Q) (∑ᶠ x ∈ {x : H ⧸ I | x.out ∈ K}, single x.out (1 : ℚ))) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; intro h; exact Subsingleton.elim _ _
  have hne : ∀ k : K, LK k ≠ 0 := by
    intro k h0
    have h1 : LK k * LK k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h0, zero_mul] at h1
    have h2 := congrArg (fun A : Matrix (Fin d) (Fin d) Λ => toQ (A ⟨0, hd⟩ ⟨0, hd⟩)) h1
    simp at h2
  set S : Set (H ⧸ I) := {x | x.out ∈ K}
  have hsB : S ∩ Function.support (fun x : H ⧸ I => (single x.out (if h : x.out ∈ K then LK ⟨x.out, h⟩ else 0) :
      MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H)) = S := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, and_iff_left_iff_imp]
    intro hx h0
    have := congrArg (fun B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H => B.coeff x.out) h0
    simp only [coeff_single, Finsupp.single_eq_same, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [dif_pos (show x.out ∈ K from hx)] at this
    exact hne _ this
  have hse : S ∩ Function.support (fun x : H ⧸ I => (single x.out (1 : ℚ) : MonoidAlgebra ℚ H)) = S := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, and_iff_left_iff_imp]
    intro hx h0
    have := congrArg (fun B : MonoidAlgebra ℚ H => B.coeff x.out) h0
    simp at this
  by_cases hfin : S.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
    refine lifts_sum _ fun x hx => ?_
    have hxK : x.out ∈ K := (Set.Finite.mem_toFinset hfin).1 hx
    rw [MonoidAlgebra.mapRingHom_single, map_one, dif_pos hxK]
    exact lift_single toQ W x.out _ (hLK ⟨x.out, hxK⟩)
  · rw [finsum_mem_eq_zero_of_infinite (by rw [hsB]; exact hfin), finsum_mem_eq_zero_of_infinite (by rw [hse]; exact hfin),
      map_zero]
    exact lifts_zero
end ek

section sub
variable {P : Type} [CommRing P]
theorem poly_mem {Λ X : Type} [CommRing Λ] (Sr : Subring P) (e : Λ →+* P) (f : X → P) (he : ∀ c, e c ∈ Sr)
    (hf : ∀ x, f x ∈ Sr) (R : MvPolynomial X Λ) : MvPolynomial.eval₂ e f R ∈ Sr := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact he c
  | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact add_mem hp hq
  | mul_X p x hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact mul_mem hp (hf x)

theorem genN_mem_subring (Sr : Subring P) (N ℓ : ℕ) (t : ℕ → P) (ht : ∀ i, t i ∈ Sr) : WeightedShifting.heckeResultantGenericElement N ℓ t ∈ Sr := by
  unfold WeightedShifting.heckeResultantGenericElement
  refine mul_mem (prod_mem fun i _ => sub_mem (pow_mem (natCast_mem Sr ℓ) _) (one_mem Sr)) ?_
  rw [MvPolynomial.aeval_def]
  exact poly_mem Sr _ t (fun c => by rw [eq_intCast]; exact intCast_mem Sr c) ht _

theorem gen_mem {ι : Type} (Sr : Subring P) (s : Set ι) (N ℓ : ℕ) (t : ι → ℕ → P) (ht : ∀ w i, t w i ∈ Sr) :
    ∏ᶠ w ∈ s, WeightedShifting.heckeResultantGenericElement N ℓ (t w) ∈ Sr :=
  finprod_mem_induction (· ∈ Sr) (one_mem Sr) (fun _ _ => mul_mem) fun w _ => genN_mem_subring Sr N ℓ (t w) (ht w)

theorem ringHom_map_genN {P' : Type} [CommRing P'] (f : P →+* P') (N ℓ : ℕ) (t : ℕ → P) :
    f (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ (f ∘ t) := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · simp
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    exact congrArg (fun φ => MvPolynomial.eval₂ φ (⇑f ∘ t) (UnitarySimilitudeShimura.CC.Pres N ℓ)) (RingHom.ext_int _ _)
end sub

end GenericElementSubring
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeMatrixLift
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke KernelOperatorIdeal MonoidAlgebra

theorem liftMat {Λ Q H : Type} [CommRing Λ] [CommRing Q] [Group H] {d : ℕ} (toQ : Λ →+* Q) (hinj : Function.Injective toQ)
    (W : H →* Matrix (Fin d) (Fin d) Q) (K : Subgroup H) (hK : ∀ k ∈ K, ∀ a b, ∃ c, toQ c = W k a b) :
    ∃ L : K →* Matrix (Fin d) (Fin d) Λ, ∀ k, (L k).map toQ = W k := by
  choose f hf using hK
  have hm : ∀ k : K, (Matrix.of fun a b => f k.1 k.2 a b).map toQ = W k := fun k => by
    ext a b; simp [hf]
  refine ⟨{ toFun := fun k => Matrix.of fun a b => f k.1 k.2 a b, map_one' := ?_, map_mul' := ?_ }, hm⟩
  · apply Matrix.map_injective hinj
    beta_reduce
    rw [hm, Matrix.map_one _ (map_zero toQ) (map_one toQ)]; simp
  · intro x y
    apply Matrix.map_injective hinj
    beta_reduce
    rw [Matrix.map_mul, hm, hm, hm]; simp

section tr
variable {Λ Λ' M M' G H : Type} [CommRing Λ] [CommRing Λ'] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M']
  [Group G] [Group H] {d : ℕ}

theorem map_mE_semilinear (φ : Λ →+* Λ') (τ : M →+ M') (hτ : ∀ (o : Λ) m, τ (o • m) = φ o • τ m) (A : Matrix (Fin d) (Fin d) Λ)
    (y : Fin d → M) : (fun i => τ (mE A y i)) = mE (A.map φ) (fun i => τ (y i)) := by
  funext i; simp [mE, map_sum, hτ]

theorem twistedConvolutionOperator_map_coeff (j : H →* G) (φ : Λ →+* Λ') (τ : M →+ M') (hτ : ∀ (o : Λ) m, τ (o • m) = φ o • τ m)
    (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (B' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ') H)
    (hB : ∀ h, B'.coeff h = (B.coeff h).map φ) (f : G → Fin d → M) :
    twistedConvolutionOperator j B' (fun g i => τ (f g i)) = fun g i => τ (twistedConvolutionOperator j B f g i) := by
  funext g
  rw [KernelOperatorIdeal.twistedConvolutionOperator_eq_sum, KernelOperatorIdeal.twistedConvolutionOperator_eq_sum]
  have hsub : B'.coeff.support ⊆ B.coeff.support := fun h hh => by
    rw [Finsupp.mem_support_iff] at hh ⊢
    intro h0; apply hh; rw [hB, h0]; exact Matrix.map_zero _ (map_zero φ)
  rw [Finset.sum_subset hsub (fun h _ hn => by rw [Finsupp.notMem_support_iff.1 hn, mE_zero_matrix])]
  funext i
  simp only [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hB, ← map_mE_semilinear φ τ hτ]

theorem twistedConvolution_semilinear (j : H →* G) (φ : Λ →+* Λ') (σ : M' →+ M) (hσ : ∀ (o : Λ) m, σ (φ o • m) = o • σ m)
    (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (B' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ') H)
    (hB : ∀ h, B'.coeff h = (B.coeff h).map φ) (F : G → Fin d → M') :
    twistedConvolutionOperator j B (fun g i => σ (F g i)) = fun g i => σ (twistedConvolutionOperator j B' F g i) := by
  funext g
  rw [KernelOperatorIdeal.twistedConvolutionOperator_eq_sum, KernelOperatorIdeal.twistedConvolutionOperator_eq_sum]
  have hsub : B'.coeff.support ⊆ B.coeff.support := fun h hh => by
    rw [Finsupp.mem_support_iff] at hh ⊢
    intro h0; apply hh; rw [hB, h0]; exact Matrix.map_zero _ (map_zero φ)
  rw [Finset.sum_subset hsub (fun h _ hn => by rw [Finsupp.notMem_support_iff.1 hn, mE_zero_matrix])]
  funext i
  simp only [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hB]
  simp [mE, map_sum, hσ]

theorem twistedConvolutionOperator_left_translate (j : H →* G) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (f : G → Fin d → M) (a g : G) :
    twistedConvolutionOperator j B (fun x => f (a * x)) g = twistedConvolutionOperator j B f (a * g) := by
  simp only [twistedConvolutionOperator, mul_assoc]

def kernelOpAddHom (j : H →* G) (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) : (G → Fin d → M) →+ (G → Fin d → M) where
  toFun := twistedConvolutionOperator j B
  map_zero' := by funext g; rw [KernelOperatorIdeal.twistedConvolutionOperator_eq_sum]; simp [mE_map_zero]
  map_add' := twistedConvolutionOperator_add_right j B

def ptH (τ : M →+ M') : (G → Fin d → M) →+ (G → Fin d → M') where
  toFun f g i := τ (f g i)
  map_zero' := by funext g i; simp
  map_add' f f' := by funext g i; simp
end tr

section hk
variable {Q H : Type} [Field Q] [CharZero Q] [Group H] (I : Subgroup H)
theorem map_hecke {x : MonoidAlgebra ℚ H} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    mapQ (Q := Q) x ∈ (ArithmeticGroupCohomology.Level.triv Q I).hecke := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have hg : (single (k : H) (1 : ℚ) - single 1 (((ArithmeticGroupCohomology.Level.triv ℚ I).χ k : ℚˣ) : ℚ)) ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal :=
      Ideal.subset_span ⟨k, rfl⟩
    have := map_ideal (Q := Q) I (hx _ hg)
    rw [map_mul, map_sub, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one] at this
    convert this using 3
    congr 1
    change ((1 : Qˣ) : Q) = algebraMap ℚ Q ((1 : ℚˣ) : ℚ)
    rw [Units.val_one, Units.val_one, map_one]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a b _ hb => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hb

theorem scQ_mem_hecke {p : ℕ} [Fact p.Prime] (c : AutomorphyLiftingStatement.Ql p) {x : MonoidAlgebra ℚ H} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    Classicality.scQ c x ∈ (ArithmeticGroupCohomology.Level.triv (AutomorphyLiftingStatement.Ql p) I).hecke := by
  rw [TwistedConvolutionCommute.scQ_eq_smul_mapQ]
  intro y hy
  rw [mul_smul_comm]
  exact smul_ideal I c (map_hecke I hx y hy)
end hk

end HeckeMatrixLift
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace InvariantFunctionKernel
open CosetSumOperators KernelOperatorStatements KernelOperatorHecke KernelOperatorIdeal HeckeMatrixLift MonoidAlgebra

section inv
variable {Λ Λ' M M' G H : Type} [CommRing Λ] [CommRing Λ'] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M']
  [Group G] [Group H] {d : ℕ} (j : H →* G)

theorem isRightEquivariant_of_subgroup_le {I K : Subgroup H} (L : I →* Matrix (Fin d) (Fin d) Λ) (L' : K →* Matrix (Fin d) (Fin d) Λ)
    (hIK : ∀ x ∈ I, x ∈ K) (hL : ∀ x : I, L x = L' ⟨x, hIK x x.2⟩) {f : G → Fin d → M} (hf : IsRightEquivariant₂ j K L' f) :
    IsRightEquivariant₂ j I L f := by
  intro i g
  have := hf ⟨i, hIK i i.2⟩ g
  rw [this, hL i⁻¹]
  rfl

theorem isRightEquivariant_mapMatrix {K : Subgroup H} (φ : Λ →+* Λ') (τ : M →+ M') (hτ : ∀ (o : Λ) m, τ (o • m) = φ o • τ m)
    (L : K →* Matrix (Fin d) (Fin d) Λ) {f : G → Fin d → M} (hf : IsRightEquivariant₂ j K L f) :
    IsRightEquivariant₂ j K (φ.mapMatrix.toMonoidHom.comp L) (fun g i => τ (f g i)) := by
  intro i g
  beta_reduce
  rw [hf i g, map_mE_semilinear φ τ hτ]
  rfl

theorem isRightEquivariant_of_mapMatrix {K : Subgroup H} (φ : Λ →+* Λ') (σ : M' →+ M) (hσ : ∀ (o : Λ) m, σ (φ o • m) = o • σ m)
    (L : K →* Matrix (Fin d) (Fin d) Λ) {F : G → Fin d → M'} (hF : IsRightEquivariant₂ j K (φ.mapMatrix.toMonoidHom.comp L) F) :
    IsRightEquivariant₂ j K L (fun g i => σ (F g i)) := by
  intro i g
  beta_reduce
  rw [hF i g]
  funext a
  simp [mE, map_sum, hσ]
end inv

theorem ker_sc {Λ H : Type} [CommRing Λ] [Group H] {d p : ℕ} [Fact p.Prime] (toQ : Λ →+* Ql p)
    (W : H →* Matrix (Fin d) (Fin d) (Ql p)) (c : Ql p) (x : MonoidAlgebra ℚ H)
    (hx : ∀ u ∈ x.coeff.support, ∀ a b, ∃ o, toQ o = c * (x.coeff u : Ql p) * W u a b) :
    ∃ B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H, Lifts toQ W B (Classicality.scQ c x) := by
  let A : H → Matrix (Fin d) (Fin d) Λ := fun u =>
    if hu : u ∈ x.coeff.support then Matrix.of fun a b => (hx u hu a b).choose else 0
  refine ⟨∑ u ∈ x.coeff.support, single u (A u), fun h => ?_⟩
  rw [TwistedConvolutionCommute.scQ_eq_smul_mapQ, coeff_sum, Finsupp.finset_sum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  rw [coeff_smul_apply, MonoidAlgebra.coeff_mapRingHom, eq_ratCast, smul_eq_mul]
  split_ifs with hh
  · ext a b
    simp only [A, dif_pos hh, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [(hx h hh a b).choose_spec, mul_assoc]
  · rw [Finsupp.notMem_support_iff.1 hh]; simp [Matrix.map_zero _ (map_zero toQ)]

end InvariantFunctionKernel
end AutomorphicCohomology
end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace OperatorRelation
theorem localKernel_toQh_injective {p : ℕ} [Fact p.Prime] : Function.Injective (LocalOperatorKernel.toQh p (Ol p)) := fun a b hab => Subtype.ext hab
open GenericElementSubring HeckeMatrixLift

variable {p : ℕ} [Fact p.Prime] {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {Λ T X M M' : Type} [CommRing Λ] [Algebra Λ (Ol p)]
  [CommRing T] [Algebra Λ T] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module (Ol p) M'] {d r : ℕ}
  {𝓜 : Rep.{0} T Γ} {𝓜K : Rep.{0} (MvPolynomial X (Ol p)) Γ} {ev : 𝓜.V →+ (𝒢 → Fin d → M)}
  {evK : 𝓜K.V →+ (𝒢 → Fin d → M')} {τ : M →+ M'}

def Rel (ev : 𝓜.V →+ (𝒢 → Fin d → M)) (evK : 𝓜K.V →+ (𝒢 → Fin d → M')) (τ : M →+ M') (F : 𝓜K.V) (w : 𝓜.V) : Prop :=
  evK F = ptH τ (ev w)

def good (ev : 𝓜.V →+ (𝒢 → Fin d → M)) (evK : 𝓜K.V →+ (𝒢 → Fin d → M')) (τ : M →+ M') :
    Subring (MvPolynomial X (Ol p) × T) where
  carrier := {pt | ∀ F w, Rel ev evK τ F w → Rel ev evK τ (pt.1 • F) (pt.2 • w)}
  one_mem' F w h := by simpa using h
  mul_mem' {a b} ha hb F w h := by
    show Rel ev evK τ ((a.1 * b.1) • F) ((a.2 * b.2) • w)
    rw [mul_smul, mul_smul]; exact ha _ _ (hb F w h)
  zero_mem' F w h := by
    show evK ((0 : MvPolynomial X (Ol p)) • F) = ptH τ (ev ((0 : T) • w))
    rw [zero_smul, zero_smul, map_zero, map_zero, map_zero]
  add_mem' {a b} ha hb F w h := by
    show evK ((a.1 + b.1) • F) = ptH τ (ev ((a.2 + b.2) • w))
    rw [add_smul, add_smul, map_add, map_add, map_add, ha F w h, hb F w h]
  neg_mem' {a} ha F w h := by
    show evK ((-a.1) • F) = ptH τ (ev ((-a.2) • w))
    rw [neg_smul, neg_smul, map_neg, map_neg, map_neg, ha F w h]

theorem map_good (tx : X → T)
    (hgen : ∀ x F w, Rel ev evK τ F w → Rel ev evK τ ((MvPolynomial.X x : MvPolynomial X (Ol p)) • F) (tx x • w))
    (hconst : ∀ (o : Λ) F w, Rel ev evK τ F w → Rel ev evK τ ((MvPolynomial.C (algebraMap Λ (Ol p) o) : MvPolynomial X (Ol p)) • F) (algebraMap Λ T o • w))
    (R : MvPolynomial X Λ) :
    (MvPolynomial.map (algebraMap Λ (Ol p)) R, MvPolynomial.aeval tx R) ∈ good (X := X) ev evK τ := by
  have := poly_mem (good (X := X) ev evK τ) ((MvPolynomial.C.comp (algebraMap Λ (Ol p))).prod (algebraMap Λ T))
    (fun x => (MvPolynomial.X x, tx x)) (fun o F w h => hconst o F w h) (fun x F w h => hgen x F w h) R
  set e := (MvPolynomial.C.comp (algebraMap Λ (Ol p))).prod (algebraMap Λ T)
  have hA : (RingHom.fst (MvPolynomial X (Ol p)) T).comp (MvPolynomial.eval₂Hom e (fun x => (MvPolynomial.X x, tx x))) =
      MvPolynomial.map (algebraMap Λ (Ol p)) :=
    MvPolynomial.ringHom_ext (fun o => by simp [e]) (fun x => by simp)
  have hB : (RingHom.snd (MvPolynomial X (Ol p)) T).comp (MvPolynomial.eval₂Hom e (fun x => (MvPolynomial.X x, tx x))) =
      (MvPolynomial.aeval tx).toRingHom :=
    MvPolynomial.ringHom_ext (fun o => by simp [e]) (fun x => by simp)
  have h1 : (MvPolynomial.eval₂ e (fun x => (MvPolynomial.X x, tx x)) R) =
      (MvPolynomial.map (algebraMap Λ (Ol p)) R, MvPolynomial.aeval tx R) :=
    Prod.ext (congrArg (fun φ => φ R) hA) (congrArg (fun φ => φ R) hB)
  rw [← h1]; exact this

def commutingScalarSubring (H : 𝓜.V →+ 𝓜.V) : Subring T where
  carrier := {t | ∀ w, H (t • w) = t • H w}
  one_mem' w := by simp
  mul_mem' {a b} ha hb w := by show H ((a * b) • w) = (a * b) • H w; rw [mul_smul, mul_smul, ha, hb]
  zero_mem' w := by show H ((0 : T) • w) = (0 : T) • H w; simp
  add_mem' {a b} ha hb w := by show H ((a + b) • w) = (a + b) • H w; rw [add_smul, add_smul, map_add, ha, hb]
  neg_mem' {a} ha w := by show H ((-a) • w) = (-a) • H w; rw [neg_smul, neg_smul, map_neg, ha]

theorem idt (tx : X → T)
    (hgen : ∀ x F w, Rel ev evK τ F w → Rel ev evK τ ((MvPolynomial.X x : MvPolynomial X (Ol p)) • F) (tx x • w))
    (hconst : ∀ (o : Λ) F w, Rel ev evK τ F w → Rel ev evK τ ((MvPolynomial.C (algebraMap Λ (Ol p) o) : MvPolynomial X (Ol p)) • F)
      (algebraMap Λ T o • w))
    (hsK : ∀ (b : Ol p) F, evK ((MvPolynomial.C b : MvPolynomial X (Ol p)) • F) = b • evK F)
    (gK : MvPolynomial X (Ol p)) (gTT : T) (hg : (gK, gTT) ∈ good (X := X) ev evK τ)
    (Φ : Fin r → 𝓜.V →+ 𝓜K.V) (Wq : Fin r → 𝓜.V → 𝓜.V) (hΦ : ∀ q y, Rel ev evK τ (Φ q y) (Wq q y))
    (Hq : Fin r → 𝓜.V →+ 𝓜.V)
    (hc : ∀ q, (∀ x, tx x ∈ commutingScalarSubring (Hq q)) ∧ (∀ o : Λ, algebraMap Λ T o ∈ commutingScalarSubring (Hq q)) ∧ gTT ∈ commutingScalarSubring (Hq q))
    (ξ : T) (hsum : ∀ y, ∑ q, Hq q (Wq q y) = ξ • y)
    (σ : M' →+ M) (I : Ideal Λ) (ρ : Ol p →ₗ[Λ] (Λ ⧸ I))
    (hσ : ∀ (b : Ol p) (o : Λ) m, Ideal.Quotient.mk I o = ρ b → σ (b • τ m) = o • m)
    (Ψ : Fin r → 𝓜K.V →+ 𝓜.V) (hΨ : ∀ q F w, ptH σ (evK F) = ev w → Ψ q F = Hq q w)
    (n : ℕ) (β : Fin n → Ol p) (Qo : Fin n → MvPolynomial X Λ) (i : Fin n) (hβ : ∀ j, ρ (β j) = if j = i then 1 else 0)
    (y : 𝓜.V) :
    (ξ * gTT * MvPolynomial.aeval tx (Qo i)) • y =
      ∑ q, Ψ q ((gK * ∑ j, MvPolynomial.C (β j) * MvPolynomial.map (algebraMap Λ (Ol p)) (Qo j)) • Φ q y) := by
  have hsg : ∀ (b : Ol p) (o : Λ) (f : 𝒢 → Fin d → M), Ideal.Quotient.mk I o = ρ b → ptH σ (b • ptH τ f) = o • f := by
    intro b o f h
    funext g a
    exact hσ b o (f g a) h
  set t := gTT * MvPolynomial.aeval tx (Qo i) with ht
  have key : ∀ q, Ψ q ((gK * ∑ j, MvPolynomial.C (β j) * MvPolynomial.map (algebraMap Λ (Ol p)) (Qo j)) • Φ q y) =
      Hq q (t • Wq q y) := by
    intro q
    apply hΨ
    have hrel : ∀ j, Rel ev evK τ ((gK * MvPolynomial.map (algebraMap Λ (Ol p)) (Qo j)) • Φ q y)
        ((gTT * MvPolynomial.aeval tx (Qo j)) • Wq q y) := fun j =>
      (mul_mem hg (map_good tx hgen hconst (Qo j))) _ _ (hΦ q y)
    have e1 : (gK * ∑ j, MvPolynomial.C (β j) * MvPolynomial.map (algebraMap Λ (Ol p)) (Qo j)) • Φ q y =
        ∑ j, (MvPolynomial.C (β j) : MvPolynomial X (Ol p)) • ((gK * MvPolynomial.map (algebraMap Λ (Ol p)) (Qo j)) • Φ q y) := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_smul, mul_left_comm]
    rw [e1, map_sum, map_sum, Finset.sum_eq_single i]
    · rw [hsK, hrel i, hsg (β i) 1 _ (by rw [hβ i, if_pos rfl, map_one]), one_smul]
    · intro j _ hj
      rw [hsK, hrel j, hsg (β j) 0 _ (by rw [hβ j, if_neg hj, map_zero]), zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have htc : ∀ q, t ∈ commutingScalarSubring (Hq q) := fun q => by
    refine mul_mem (hc q).2.2 ?_
    rw [MvPolynomial.aeval_def]
    exact poly_mem _ _ tx (hc q).2.1 (hc q).1 _
  simp only [key, fun q => htc q (Wq q y)]
  rw [← Finset.smul_sum, hsum, ← mul_smul, mul_comm t ξ, ht, mul_assoc]

end OperatorRelation
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace RelationGenerators
open IwahoriHyperspecialStatements CosetSumOperators KernelOperatorStatements KernelOperatorHecke LocalOperatorKernel KernelOperatorIdeal GenericElementSubring HeckeMatrixLift OperatorRelation MonoidAlgebra

section rel
variable {p : ℕ} [Fact p.Prime] {Γ 𝒢 H : Type} [Group Γ] [Group 𝒢] [Group H] {Λ T X M M' : Type} [CommRing Λ]
  [Algebra Λ (Ol p)] [CommRing T] [Algebra Λ T] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module (Ol p) M'] {d : ℕ}
  {𝓜 : _root_.Rep.{0} T Γ} {𝓜K : _root_.Rep.{0} (MvPolynomial X (Ol p)) Γ} {ev : 𝓜.V →+ (𝒢 → Fin d → M)}
  {evK : 𝓜K.V →+ (𝒢 → Fin d → M')} {τ : M →+ M'}

theorem rel_op (hτ : ∀ (o : Λ) m, τ (o • m) = algebraMap Λ (Ol p) o • τ m) (j : H →* 𝒢)
    (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (BK : MonoidAlgebra (Matrix (Fin d) (Fin d) (Ol p)) H)
    (zc : MonoidAlgebra (Ql p) H) (Wv : H → Matrix (Fin d) (Fin d) (Ql p))
    (hB : ∀ h, (B.coeff h).map (toQh p Λ) = zc.coeff h • Wv h) (hBK : ∀ h, (BK.coeff h).map (toQh p (Ol p)) = zc.coeff h • Wv h)
    (t : T) (P : MvPolynomial X (Ol p)) (hact : ∀ w, ev (t • w) = twistedConvolutionOperator j B (ev w)) (hactK : ∀ F, evK (P • F) = twistedConvolutionOperator j BK (evK F))
    (F : 𝓜K.V) (w : 𝓜.V) (h : Rel ev evK τ F w) : Rel ev evK τ (P • F) (t • w) := by
  have hc : ∀ h, BK.coeff h = (B.coeff h).map (algebraMap Λ (Ol p)) := fun h => by
    apply Matrix.map_injective (localKernel_toQh_injective (p := p))
    beta_reduce
    rw [hBK, ← hB, Matrix.map_map]; rfl
  show evK (P • F) = ptH τ (ev (t • w))
  rw [hactK, hact, h]
  exact twistedConvolutionOperator_map_coeff j (algebraMap Λ (Ol p)) τ hτ B BK hc (ev w)

theorem rel_const (hτ : ∀ (o : Λ) m, τ (o • m) = algebraMap Λ (Ol p) o • τ m)
    (hsca : ∀ (o : Λ) w, ev (algebraMap Λ T o • w) = o • ev w)
    (hscaK : ∀ (b : Ol p) F, evK (algebraMap (Ol p) (MvPolynomial X (Ol p)) b • F) = b • evK F)
    (o : Λ) (F : 𝓜K.V) (w : 𝓜.V) (h : Rel ev evK τ F w) :
    Rel ev evK τ ((MvPolynomial.C (algebraMap Λ (Ol p) o) : MvPolynomial X (Ol p)) • F) (algebraMap Λ T o • w) := by
  show evK _ = ptH τ _
  rw [← MvPolynomial.algebraMap_eq, hscaK, hsca, h]
  funext g a
  exact (hτ o _).symm
end rel

theorem twistedConvolutionOperator_smul_right {Λ M G H : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [Group G] [Group H] {d : ℕ} (j : H →* G)
    (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) H) (o : Λ) (f : G → Fin d → M) : twistedConvolutionOperator j B (o • f) = o • twistedConvolutionOperator j B f := by
  funext g
  exact congrFun (OperatorModelHypotheses.kernelOperator_smul B o (fun h => f (g * j h))) 1

variable [Rank]
theorem gT_mem_subring {E : Fld} [NumberField E] [IsCMField E] {T : Type} [CommRing T] (Sr : Subring T) (S : Finset (Pl E)) (ℓ : ℕ)
    (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (hs : ∀ y, s y ∈ Sr) : gT S ℓ s ∈ Sr := by
  refine gen_mem Sr _ _ _ _ fun w i => ?_
  unfold tT
  split_ifs
  · exact one_mem Sr
  · exact hs _
  · exact zero_mem Sr

theorem gen_pair {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T]
    (S : Finset (Pl E)) (ℓ : ℕ) (hℓ : ℓ.Prime) (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T)
    (Sr : Subring (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p) × T))
    (hs : ∀ y, ((MvPolynomial.X (Sum.inl y) : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)), s y) ∈ Sr) :
    (genericElementAtPrime p S ℓ, gT S ℓ s) ∈ Sr := by
  have hfin := GenericTorsionPair.finite_places_over_prime E hℓ
  set G := ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ
    (fun i => ((MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i) : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)),
      tT S s w i)) with hGd
  have hG : G ∈ Sr := by
    refine gen_mem Sr _ _ _ _ fun w i => ?_
    unfold tT WeightedShifting.tu
    split_ifs
    · rw [map_one]; exact one_mem Sr
    · rw [MvPolynomial.rename_X]; exact hs _
    · rw [map_zero]; exact zero_mem Sr
  have e1 : G.1 = genericElementAtPrime p S ℓ := by
    rw [hGd, finprod_mem_eq_finite_toFinset_prod _ hfin]
    show (RingHom.fst _ T) (∏ w ∈ hfin.toFinset, _) = _
    rw [map_prod, genericElementAtPrime, finprod_mem_eq_finite_toFinset_prod _ hfin]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [ringHom_map_genN]; rfl
  have e2 : G.2 = gT S ℓ s := by
    rw [hGd, finprod_mem_eq_finite_toFinset_prod _ hfin]
    show (RingHom.snd _ T) (∏ w ∈ hfin.toFinset, _) = _
    rw [map_prod, gT, finprod_mem_eq_finite_toFinset_prod _ hfin]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [ringHom_map_genN]; rfl
  rw [← e1, ← e2]; exact hG

end RelationGenerators
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace AutomorphicCohomology
namespace RationalInjectivity
open IwahoriHyperspecialStatements HyperspecialHeckeStatements IntegralWeightRestricted CosetSumOperators KernelOperatorStatements KernelOperatorHecke KernelOperatorCosetSum ComponentAwayFromPlace HeckeKernelLift LocalOperatorKernel KernelOperatorIdeal TwistedConvolutionCommute GenericElementSubring HeckeMatrixLift InvariantFunctionKernel OperatorRelation RelationGenerators MonoidAlgebra
variable [Rank]

theorem toQ_inj {p : ℕ} [Fact p.Prime] (E' : LocalLiftingRing.Cf p) [Algebra (LocalLiftingRing.OE E') (Ol p)] (h : ∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) :
    Function.Injective (toQh p (LocalLiftingRing.OE E')) := fun a b hab => by
  rw [toQh_apply, toQh_apply, h, h] at hab; exact Subtype.ext hab

theorem toQh_injective {p : ℕ} [Fact p.Prime] : Function.Injective (toQh p (Ol p)) := fun a b hab => Subtype.ext hab

theorem integralWeightTrivialNear_holds : IntegralWeightTrivialNear := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 M'K i1 i2 W₀K κ'K κK 𝓜K evK k1 k2 k3 k5 k6 k7 h8 h9 lk
  obtain ⟨-, hne, j, hj, -⟩ := y23 0
  have hQ := toQ_inj E' y2
  have hQK := toQh_injective (p := p)
  have hIK : AutomorphicRepresentationsGL.Iw v (2 * Rank.r) ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := SimpleTraceFormula.Iw.I_le
  have hcv : cP v ≠ v := hne
  have hW1 : W 1 = 1 := map_one W
  have F1 : HeckeKernelLift.Frm j J W₀ κ' κ 𝓜 ev := {
    hj := hj, hne := hne, hc := y10, hvK := by rw [y9]; exact hIK, hκ := y18
    hκ1 := fun u hu => y16 u fun w _ h1 h2 => hu w h1 h2
    hW1 := fun u hu => Matrix.map_injective hQ ((y15 u).trans (by rw [hu, map_one]; exact (Matrix.map_one _ (map_zero _) (map_one _)).symm))
    ind := y19 }
  have F2 : HeckeKernelLift.Frm j (lvK J v) W₀K κ'K κK 𝓜K evK := {
    hj := hj, hne := hne, hc := by simp [lvK, Function.update_of_ne hcv, y10], hvK := by simp [lvK]
    hκ := k3
    hκ1 := fun u hu => by
      obtain ⟨m, hm⟩ := k2
      exact hm u fun w _ h1 h2 => by rw [hu w h1 h2]; exact (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m).one_mem
    hW1 := fun u hu => Matrix.map_injective hQK ((k1 u).trans (by rw [hu, map_one]; exact (Matrix.map_one _ (map_zero _) (map_one _)).symm))
    ind := k5 }
  obtain ⟨LK, hLK⟩ := liftMat (toQh p (LocalLiftingRing.OE E')) hQ W (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)))
    (fun k hk a b => ⟨⟨W k a b, y14 k hk a b⟩, y2 _⟩)
  let LI : AutomorphicRepresentationsGL.Iw v (2 * Rank.r) →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E') := LK.comp (Subgroup.inclusion hIK)
  have hLI : ∀ i, (LI i).map (toQh p (LocalLiftingRing.OE E')) = W i := fun i => hLK _
  have hLv1 : ∀ x, ((HeckeKernelLift.LevelMatrixHom F1) x).map (toQh p (LocalLiftingRing.OE E')) = W x := fun x => (y15 _).trans (congrArg W (hj.self x.1))
  have hLv2 : ∀ x, ((HeckeKernelLift.LevelMatrixHom F2) x).map (toQh p (Ol p)) = W x := fun x => (k1 _).trans (congrArg W (hj.self x.1))
  have hmJ : ∀ x ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r), x ∈ J v := fun x hx => by rw [y9]; exact hx
  have inv1 : ∀ y, IsRightEquivariant₂ j (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) LI (ev y) := fun y =>
    isRightEquivariant_of_subgroup_le j LI (HeckeKernelLift.LevelMatrixHom F1) hmJ (fun x => Matrix.map_injective hQ (by beta_reduce; exact (hLI x).trans (hLv1 ⟨x, hmJ x x.2⟩).symm)) (HeckeKernelLift.inv_ev F1 y)
  obtain ⟨-, -, heK, hesym, hhk, hX⟩ := y20
  have KZ := fun i => exists_kernel_lift_at_place hj W _ _ (y23 i)
  choose Bz hBz hBz' using KZ
  have KZK := fun i => exists_kernel_lift_at_place hj W _ _ (k7 (Sum.inr i))
  choose BzK hBzK hBzK' using KZK
  obtain ⟨Bξ, hBξ, hBξ'⟩ := exists_kernel_lift_at_place hj W _ _ y24
  have KH := fun q => ker_sc (toQh p (LocalLiftingRing.OE E')) W c' (h q)
    (fun u hu a b => ⟨⟨_, (y21 q u (Finset.mem_union_left _ hu) a b).1⟩, y2 _⟩)
  choose BH hBH using KH
  have KH' := fun q => ker_sc (toQh p (LocalLiftingRing.OE E')) W c' (h' q)
    (fun u hu a b => ⟨⟨_, (y21 q u (Finset.mem_union_right _ hu) a b).2⟩, y2 _⟩)
  choose BH' hBH' using KH'
  have hBK := lifts_finsum_single (toQh p (LocalLiftingRing.OE E')) hQ W (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) LK hLK
  rw [← heK] at hBK
  set BK := ∑ᶠ x ∈ {x : GLv (Fin (2 * Rank.r)) v ⧸ AutomorphicRepresentationsGL.Iw v (2 * Rank.r) | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))},
    single x.out (if h : x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) then LK ⟨x.out, h⟩ else 0) with hBKdef
  obtain ⟨τ, hτ, hτκ, hσall⟩ := lk
  set φ := algebraMap (LocalLiftingRing.OE E') (Ol p) with hφ
  have hφQ : ∀ A : Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'), (A.map φ).map (toQh p (Ol p)) = A.map (toQh p (LocalLiftingRing.OE E')) :=
    fun A => by rw [Matrix.map_map]; rfl
  have hKsub : ∀ x ∈ lvK J v v, x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := fun x hx => by simpa [lvK] using hx
  have offJ : ∀ u : unitaryProductLevel₂ (lvK J v), unitaryLocalComponent v u.1 = 1 → u.1 ∈ unitaryProductLevel₂ J := fun u hu => by
    refine Subgroup.mem_iInf.2 fun w => ?_
    show unitaryLocalComponent w u.1 ∈ J w
    by_cases hw : w = v
    · subst hw; rw [hu]; exact (J w).one_mem
    · have := (Subgroup.mem_iInf.1 u.2 w : _); simpa [lvK, Function.update_of_ne hw] using this
  have psiK : ∀ q y, IsRightEquivariant₂ j (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) LK (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y))) := fun q y =>
    cosetSumKernelInvariant_holds _ _ _ _ j d _ _ hIK LK _ (fopHk (Ql p) _ _ _ _ (toQh p _) j d _ W LI (BH' q) _ (ev y) hQ hLI (hBH' q) (inv1 y)
      (scQ_mem_hecke _ c' (hhk q).2))
  have psiO : ∀ q y (u : unitaryProductLevel₂ J) g, unitaryLocalComponent v u.1 = 1 →
      twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) (g * u) = fun i => κ' u⁻¹ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) g i) := fun q y =>
    HeckeKernelLift.twistedConvolutionOperator_equivariant_away F1 BK _ (HeckeKernelLift.twistedConvolutionOperator_equivariant_away F1 (BH' q) _ (HeckeKernelLift.off_ev' F1 y))
  have rangeΦ : ∀ q y, ptH τ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y))) ∈ Set.range evK := fun q y => by
    apply HeckeKernelLift.range_of F2
    · refine isRightEquivariant_of_subgroup_le j (HeckeKernelLift.LevelMatrixHom F2) (φ.mapMatrix.toMonoidHom.comp LK) hKsub (fun x => ?_)
        (isRightEquivariant_mapMatrix j φ τ hτ LK (psiK q y))
      apply Matrix.map_injective hQK
      beta_reduce
      rw [hLv2]
      show W x = ((LK _).map φ).map _
      rw [hφQ, hLK]
    · intro u g hu
      have hu' := offJ u hu
      have e1 := psiO q y ⟨u.1, hu'⟩ g hu
      show (fun i => τ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) (g * u) i)) = fun i => κ'K u⁻¹ (τ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) g i))
      rw [e1]
      funext i
      exact (hτκ u⁻¹ ⟨u.1, hu'⟩⁻¹ (fun w _ => rfl) _).symm
  let ΦH : Fin r → 𝓜.V →+ 𝓜K.V := fun q =>
    liftH ev evK F2.ind.inj ((ptH τ).comp ((kernelOpAddHom j BK).comp (kernelOpAddHom j (BH' q)))) (rangeΦ q)
  have hΦH : ∀ q y, evK (ΦH q y) = ptH τ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y))) := fun q y =>
    liftH_spec ev evK F2.ind.inj _ (rangeΦ q) y
  have hJIw : ∀ x ∈ J v, x ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r) := fun x hx => by rw [← y9]; exact hx
  have toJ : ∀ f : UUa E → Fin d → M', IsRightEquivariant₂ j (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) LI f → IsRightEquivariant₂ j (J v) (HeckeKernelLift.LevelMatrixHom F1) f := fun f hf =>
    isRightEquivariant_of_subgroup_le j (HeckeKernelLift.LevelMatrixHom F1) LI hJIw (fun x => Matrix.map_injective hQ (by beta_reduce; exact (hLv1 x).trans (hLI ⟨x, hJIw x x.2⟩).symm)) hf
  have ev_tr : ∀ (y : 𝓜.V) γ, ev (𝓜.ρ γ y) = fun g' => ev y ((rationalToAdelicUnitary₂ E γ)⁻¹ * g') := fun y γ => funext (F1.ind.act γ y)
  have evK_tr : ∀ (y : 𝓜K.V) γ, evK (𝓜K.ρ γ y) = fun g' => evK y ((rationalToAdelicUnitary₂ E γ)⁻¹ * g') := fun y γ => funext (F2.ind.act γ y)
  have fop_tr' : ∀ {Λ₁ M₁ : Type} [CommRing Λ₁] [AddCommGroup M₁] [Module Λ₁ M₁] (B : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ₁) _)
      (f : UUa E → Fin d → M₁) (a : UUa E), twistedConvolutionOperator j B (fun g' => f (a * g')) = fun g' => twistedConvolutionOperator j B f (a * g') :=
    fun B f a => funext fun g' => twistedConvolutionOperator_left_translate j B f a g'
  refine ⟨r, ΦH, ?_, fun ρ => ?_⟩
  · intro q γ y
    apply F2.ind.inj
    rw [evK_tr, hΦH, hΦH, ev_tr]
    show (fun g i => τ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (fun g' => ev y ((rationalToAdelicUnitary₂ E γ)⁻¹ * g'))) g i)) =
      fun g => (fun g i => τ (twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) g i)) ((rationalToAdelicUnitary₂ E γ)⁻¹ * g)
    rw [fop_tr', fop_tr']
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := hσall ρ
  have hprod : ∀ u : unitaryProductLevel₂ J, u.1 ∈ unitaryProductLevel₂ (lvK J v) := fun u => by
    refine Subgroup.mem_iInf.2 fun w => ?_
    show unitaryLocalComponent w u.1 ∈ lvK J v w
    by_cases hw : w = v
    · subst hw; simp only [lvK, Function.update_self]; exact hIK (by rw [← y9]; exact (Subgroup.mem_iInf.1 u.2 w : _))
    · simp only [lvK, Function.update_of_ne hw]; exact (Subgroup.mem_iInf.1 u.2 w : _)
  have sigI : ∀ F : 𝓜K.V, IsRightEquivariant₂ j (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) LI (ptH σ (evK F)) := fun F => by
    have h1 := isRightEquivariant_of_subgroup_le j (φ.mapMatrix.toMonoidHom.comp LK) (HeckeKernelLift.LevelMatrixHom F2) (fun x hx => by simpa [lvK] using hx)
      (fun x => Matrix.map_injective hQK (by beta_reduce; rw [hLv2]; show ((LK _).map φ).map _ = _; rw [hφQ, hLK]))
      (HeckeKernelLift.inv_ev F2 F)
    exact isRightEquivariant_of_subgroup_le j LI LK (fun x hx => hIK hx) (fun x => rfl) (isRightEquivariant_of_mapMatrix j φ σ hσ1 LK h1)
  have sigO : ∀ (F : 𝓜K.V) (u : unitaryProductLevel₂ J) g, unitaryLocalComponent v u.1 = 1 →
      ptH σ (evK F) (g * u) = fun i => κ' u⁻¹ (ptH σ (evK F) g i) := fun F u g hu => by
    have e1 := HeckeKernelLift.off_ev' F2 F ⟨u.1, hprod u⟩ g hu
    show (fun i => σ (evK F (g * u) i)) = fun i => κ' u⁻¹ (σ (evK F g i))
    rw [show (g * (u : UUa E)) = g * ((⟨u.1, hprod u⟩ : unitaryProductLevel₂ (lvK J v)) : UUa E) from rfl, e1]
    funext i
    exact hσ3 ⟨u.1, hprod u⟩⁻¹ u⁻¹ (fun w _ => rfl) _
  have rangeΨ : ∀ q F, twistedConvolutionOperator j (BH q) (ptH σ (evK F)) ∈ Set.range ev := fun q F => by
    apply HeckeKernelLift.range_of F1
    · exact toJ _ (fopHk (Ql p) _ _ _ _ (toQh p _) j d _ W LI (BH q) _ _ hQ hLI (hBH q) (sigI F) (scQ_mem_hecke _ c' (hhk q).1))
    · exact HeckeKernelLift.twistedConvolutionOperator_equivariant_away F1 (BH q) _ (sigO F)
  let ΨH : Fin r → 𝓜K.V →+ 𝓜.V := fun q => liftH evK ev F1.ind.inj ((kernelOpAddHom j (BH q)).comp (ptH σ)) (rangeΨ q)
  have hΨH : ∀ q F, ev (ΨH q F) = twistedConvolutionOperator j (BH q) (ptH σ (evK F)) := fun q F => liftH_spec evK ev F1.ind.inj _ (rangeΨ q) F
  refine ⟨ΨH, ?_, ?_⟩
  · intro q γ F
    apply F1.ind.inj
    rw [ev_tr, hΨH, hΨH, evK_tr]
    show twistedConvolutionOperator j (BH q) (fun g i => σ (evK F ((rationalToAdelicUnitary₂ E γ)⁻¹ * g) i)) = fun g => twistedConvolutionOperator j (BH q) (fun g i => σ (evK F g i)) ((rationalToAdelicUnitary₂ E γ)⁻¹ * g)
    exact fop_tr' (BH q) (fun g i => σ (evK F g i)) _
  intro n β Qo i hβ y
  have hsw : ∀ y' : UnitaryTraceFormula.Ix (2 * Rank.r) S, y'.1.1 ≠ v ∧ v ≠ cP y'.1.1 := fun y' => by
    have hv : v ∈ S := x4.sub y5
    refine ⟨fun e => y'.1.2.1 (e ▸ hv), fun e => y'.1.2.1 (x4.sub ((x4.cj y'.1.1).1 (e ▸ y5)))⟩
  have KS := fun y' => exists_scalar_kernel_away (hsw y').1 (hsw y').2 W _ _ (y22 y')
  choose jS BS hjS hBS hBS' using KS
  have KSK := fun y' => exists_scalar_kernel_away (hsw y').1 (hsw y').2 W _ _ (k7 (Sum.inl y'))
  choose jSK BSK hjSK hBSK hBSK' using KSK
  have hgen : ∀ x F w, OperatorRelation.Rel ev evK τ F w →
      OperatorRelation.Rel ev evK τ ((MvPolynomial.X x : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p)) • F) (Sum.elim s z x • w) := by
    rintro (y' | i) F w hr
    · have e := j_unique (hjSK y') (hjS y')
      exact rel_op hτ (jS y') (BS y') (BSK y') _ (fun _ => 1) (hBS y') (hBSK y') _ _ (hBS' y')
        (fun F => (hBSK' y' F).trans (by rw [e])) F w hr
    · exact rel_op hτ j (Bz i) (BzK i) _ W (hBz i) (hBzK i) _ _ (hBz' i) (hBzK' i) F w hr
  have hconst := fun o F w hr => rel_const (X := UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) hτ (fun o w => F1.ind.sca o w)
    (fun b F => F2.ind.sca b F) o F w hr
  have rangeW : ∀ q y, twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) ∈ Set.range ev := fun q y =>
    HeckeKernelLift.range_of F1 _ (toJ _ (isRightEquivariant_of_subgroup_le j LI LK (fun x hx => hIK hx) (fun x => rfl) (psiK q y))) (psiO q y)
  let Wq : Fin r → 𝓜.V → 𝓜.V := fun q => liftH ev ev F1.ind.inj ((kernelOpAddHom j BK).comp (kernelOpAddHom j (BH' q))) (rangeW q)
  have hWq : ∀ q y, ev (Wq q y) = twistedConvolutionOperator j BK (twistedConvolutionOperator j (BH' q) (ev y)) := fun q y => liftH_spec ev ev F1.ind.inj _ (rangeW q) y
  have rangeH : ∀ q y, twistedConvolutionOperator j (BH q) (ev y) ∈ Set.range ev := fun q y =>
    HeckeKernelLift.range_of F1 _ (toJ _ (fopHk (Ql p) _ _ _ _ (toQh p _) j d _ W LI (BH q) _ (ev y) hQ hLI (hBH q) (inv1 y)
      (scQ_mem_hecke _ c' (hhk q).1))) (HeckeKernelLift.twistedConvolutionOperator_equivariant_away F1 (BH q) _ (HeckeKernelLift.off_ev' F1 y))
  let Hq : Fin r → 𝓜.V →+ 𝓜.V := fun q => liftH ev ev F1.ind.inj (kernelOpAddHom j (BH q)) (rangeH q)
  have hHq : ∀ q y, ev (Hq q y) = twistedConvolutionOperator j (BH q) (ev y) := fun q y => liftH_spec ev ev F1.ind.inj _ (rangeH q) y
  have hcs : ∀ q (y' : UnitaryTraceFormula.Ix (2 * Rank.r) S), s y' ∈ OperatorRelation.commutingScalarSubring (Hq q) := fun q y' w => by
    apply F1.ind.inj
    rw [hHq, hBS', hBS', hHq]
    refine twistedConvolutionOperator_comm j (jS y') (fun a b => (comm_j hj (jS y' b) ((hjS y').other b v (hsw y').1.symm (hsw y').2) a).symm)
      (BH q) (BS y') (fun h' A => scal_comm (toQh p _) hQ _ _ (hBS y' h') A) (ev w)
  have hc : ∀ q, (∀ x, Sum.elim s z x ∈ OperatorRelation.commutingScalarSubring (Hq q)) ∧ (∀ o : LocalLiftingRing.OE E', algebraMap (LocalLiftingRing.OE E') T o ∈ OperatorRelation.commutingScalarSubring (Hq q)) ∧
      gT S ℓ s ^ N₁ ∈ OperatorRelation.commutingScalarSubring (Hq q) := fun q => by
    refine ⟨?_, fun o w => ?_, pow_mem (gT_mem_subring _ S ℓ s (hcs q)) _⟩
    · rintro (y' | i)
      · exact hcs q y'
      · intro w
        apply F1.ind.inj
        show ev (Hq q (z i • w)) = ev (z i • Hq q w)
        rw [hHq, hBz', hBz', hHq]
        exact (comm_v j hQ hLI (hBz i) (hBH q)
          (cfT_commutator_mem_ideal a i (hesym (2 * Rank.r - i) (Nat.sub_le _ _)).1 (h q) (hhk q).1) (inv1 w)).symm
    · apply F1.ind.inj
      rw [hHq, F1.ind.sca, F1.ind.sca, hHq, twistedConvolutionOperator_smul_right]
  have hg : (genericElementAtPrime p S ℓ ^ N₁, gT S ℓ s ^ N₁) ∈ OperatorRelation.good (X := UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) ev evK τ := by
    rw [← Prod.pow_mk]
    exact pow_mem (gen_pair S ℓ x1 s (OperatorRelation.good (X := UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) ev evK τ) fun y' => hgen (Sum.inl y')) _
  have hsum : ∀ y, ∑ q, Hq q (Wq q y) = ξ • y := fun y => by
    apply F1.ind.inj
    rw [map_sum, hBξ']
    simp only [hHq, hWq]
    exact (xi_v j hQ hLI hBξ hBK hBH hBH' hX (inv1 y)).symm
  have hΨ : ∀ q F w, ptH σ (evK F) = ev w → ΨH q F = Hq q w := fun q F w hw => by
    apply F1.ind.inj
    rw [hΨH, hHq, hw]
  exact OperatorRelation.idt (Sum.elim s z) hgen hconst (fun b F => by rw [← MvPolynomial.algebraMap_eq]; exact F2.ind.sca b F)
    _ _ hg ΦH Wq (fun q y => by show evK _ = _; rw [hΦH, hWq]) Hq hc ξ hsum σ _ ρ hσ2 ΨH hΨ n β Qo i hβ y
end RationalInjectivity
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
namespace AutomorphicCohomology
variable [Rank]
theorem bdK_holds : HyperspecialHeckeStatements.BdK := HyperspecialModuleStatements.bdK_of HyperspecialHeckeModule.hkZ_holds HyperspecialLevelLink.lnK InducedPolynomialModule.inducedPolynomialModule_holds
end AutomorphicCohomology
end
section
noncomputable section
namespace AutomorphicCohomology
theorem fopIdl_holds : KernelOperatorStatements.IdealKernelKillsInvariants := KernelOperatorHecke.fopIdl
theorem fopHk_holds : KernelOperatorStatements.HeckeKernelPreservesInvariants := KernelOperatorHecke.fopHk
theorem kernel_cosetSumKernelInvariant_holds : KernelOperatorStatements.CosetSumKernelInvariant := KernelOperatorCosetSum.cosetSumKernelInvariant_holds
variable [IwahoriModel.Rank]
theorem integralWeightTrivialNear_holds : IntegralWeightRestricted.IntegralWeightTrivialNear := RationalInjectivity.integralWeightTrivialNear_holds
theorem mkK_holds : IwahoriHyperspecialStatements.MkK := IntegralWeightRestricted.mkK_of_hkZ_of_bdK HyperspecialHeckeModule.hkZ_holds bdK_holds integralWeightTrivialNear_holds
theorem iwahoriGaloisDeterminantOf_holds : Classicality.T.IwahoriGaloisDeterminantOf := IwahoriFromHyperspecial.iwahoriGaloisDeterminantOf_of3 mkK_holds hyperspecialEigenvalues_holds dualBasisPolynomialDecomposition_holds
end AutomorphicCohomology
end
end
