import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace TangentSpaceBlockBound
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem tan_comp {A B : CompleteNoetherianLocalAlgebra E} (f : B.R →ₐ[OE E] A.R) {J : Ideal A.R} {K : Ideal B.R} (hK : K.map f ≤ J)
    (y : Pt A) {D : A.R →ₗ[OE E] Ql l} (hD : D ∈ Tan A J y) : D.comp f.toLinearMap ∈ Tan B K (y.comp f) :=
  ⟨fun a b => by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, AlgHom.comp_apply]; exact hD.1 _ _,
    fun a ha => hD.2 _ (hK (Ideal.mem_map_of_mem f ha))⟩

theorem tan_fin (B : CompleteNoetherianLocalAlgebra E) (K : Ideal B.R) (x : Pt B) (fE : FiniteDimensional ℚ_[l] E) :
    Module.Finite (Ql l) (Tan B K x) := by
  by_cases hx : x ∈ V B K
  · exact (PolarisedDeformation.C.tanDim l E B K x 0 fE hx).1
  · have hx' : ¬ K ≤ RingHom.ker x := hx
    rw [SetLike.le_def] at hx'
    push Not at hx'
    obtain ⟨a, ha, hxa⟩ := hx'
    rw [RingHom.mem_ker] at hxa
    have h : Tan B K x = ⊥ := by
      rw [eq_bot_iff]
      intro D hD
      rw [Submodule.mem_bot]
      ext b
      have e := hD.1 a b
      rw [hD.2 (a * b) (K.mul_mem_right b ha), hD.2 a ha, mul_zero, add_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hxa
    rw [h]; infer_instance

theorem tan_free (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (y : Pt A) : Module.Free (Ql l) (Tan A I y) :=
  @Module.Free.of_divisionRing (Ql l) (Tan A I y) _ (Submodule.addCommGroup _) (Submodule.module _)

theorem finrank_pi_tan {Q : Type} [Fintype Q] (A : Q → CompleteNoetherianLocalAlgebra E) (I : ∀ q, Ideal (A q).R) (y : ∀ q, Pt (A q))
    [∀ q, Module.Finite (Ql l) (Tan (A q) (I q) (y q))] :
    Module.finrank (Ql l) (∀ q, Tan (A q) (I q) (y q)) =
      ∑ q, Module.finrank (Ql l) (Tan (A q) (I q) (y q)) := by
  have := fun q => tan_free (A q) (I q) (y q)
  exact Module.finrank_pi_fintype _

theorem count (pol : Prop) (ι : Type) [Fintype ι] (F : ι × Bool → ℕ) :
    ∑ q : {p : ι × Bool // pol → p.2 = true}, F q.1 = ∑ i, (F (i, true) + if pol then 0 else F (i, false)) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : ι × Bool => pol → p.2 = true) (by simp) F,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : pol <;> simp [hp]

def conditionBlockIndexEquiv (m : ℕ) (pol : Prop) : Omg m pol ≃ {b : Bool // pol → b = true} × (Fin m × Fin m) where
  toFun x := (⟨x.1.1, x.2⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_blk (pol : Prop) : Fintype.card {b : Bool // pol → b = true} = if pol then 1 else 2 := by
  by_cases hp : pol
  · rw [if_pos hp]
    exact Fintype.card_eq_one_iff.2 ⟨⟨true, fun _ => rfl⟩, fun ⟨b, hb⟩ => Subtype.ext (hb hp)⟩
  · rw [if_neg hp, Fintype.card_congr (Equiv.subtypeUnivEquiv fun b h => absurd h hp), Fintype.card_bool]

theorem card_lieAlgebra_index (m : ℕ) (pol : Prop) : Fintype.card (Omg m pol) = (if pol then 1 else 2) * m ^ 2 := by
  rw [Fintype.card_congr (conditionBlockIndexEquiv m pol), Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_blk]; ring

theorem bound (pol : Prop) (ι : Type) [Fintype ι] (m : ℕ) (t t' : ι → ℕ) :
    ∑ q : {p : ι × Bool // pol → p.2 = true}, (m ^ 2 + if q.1.2 then t q.1.1 else t' q.1.1) =
      Fintype.card (Omg m pol) * Fintype.card ι + ∑ i, (t i + if pol then 0 else t' i) := by
  rw [count pol ι (fun p => m ^ 2 + if p.2 then t p.1 else t' p.1), card_lieAlgebra_index]
  by_cases hp : pol
  · simp [hp, Finset.sum_add_distrib, Finset.card_univ]; ring
  · simp [hp, Finset.sum_add_distrib, Finset.card_univ]; ring

end TangentSpaceBlockBound
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

structure GRep (pol : Prop) {Δ A : Type} [Group Δ] [CommRing A] (θ : Δ →* Δ) (a : Δ → A) (t : Δ → BlockMatrix₃ m A)
    (tc : BlockMatrix₃ m A) : Prop where
  hom : ∀ γ γ', t (γ * γ') = t γ * t γ'
  one : t 1 = 1
  ev : ∀ γ, (t γ).toBlocks₁₂ = 0 ∧ (t γ).toBlocks₂₁ = 0
  od : tc.toBlocks₁₁ = 0 ∧ tc.toBlocks₂₂ = 0
  sq : tc * tc = 1
  cj : ∀ γ, tc * t γ = t (θ γ) * tc
  orth : pol → (∀ γ, t γ * SplitSymmetricForm m A * (t γ)ᵀ = a γ • SplitSymmetricForm m A) ∧ tc * SplitSymmetricForm m A * tcᵀ = SplitSymmetricForm m A
def IsMatrixMonoidHom {Δ A : Type} [Group Δ] [CommRing A] (t : Δ → Matrix (Fin m) (Fin m) A) : Prop :=
  (∀ γ γ', t (γ * γ') = t γ * t γ') ∧ t 1 = 1
def Spans {Δ : Type} (s : Δ → Matrix (Fin m) (Fin m) (OE E)) : Prop :=
  Submodule.span (Ql l) (Set.range fun γ => (s γ).map ((↑) : OE E → Ql l)) = ⊤
def HasRegularElement {Δ : Type} (s : Δ → Matrix (Fin m) (Fin m) (OE E)) : Prop := ∃ (h : Δ) (t : Fin m → OE E),
  Function.Injective t ∧ (s h).charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i))
def Cng {A ι κ : Type} [CommRing A] (x : A) (X Y : Matrix ι κ A) : Prop := ∀ i j, x ∣ X i j - Y i j

def PtGlue : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R Ω : CompleteNoetherianLocalAlgebra E) (I : Type) (y : I → R.R) (v : I → Ω.R)
  (g : Ω.R), FiniteDimensional ℚ_[l] E → IsDomain Ω.R → (l : Ω.R) ≠ 0 → g ≠ 0 →
  (∀ (r : R.R) (K : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (Set.range y), r - a ∈ maximalIdeal R.R ^ K) →
  (∀ w : Pt Ω, w g ≠ 0 → ∃ ψ : Pt R, ∀ i, ψ (y i) = w (v i)) →
  ∃ ψ : R.R →ₐ[OE E] Ω.R, (∀ i, ψ (y i) = v i) ∧
    ∀ (w : Pt Ω) (ψ' : Pt R), (∀ i, ψ' (y i) = w (v i)) → w.comp ψ = ψ'
def CopDom : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (ι : Type) [Fintype ι] (D : ℕ),
  FiniteDimensional ℚ_[l] E → IsDomain B.R → (D + 1 : ℕ) ≤ quotientKrullDim B ⊥ →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (j : B.R →ₐ[OE E] Ω.R) (x : ι → Ω.R) (y : OPt Ω), IsDomain Ω.R ∧ Function.Injective j ∧
    (D + Fintype.card ι + 1 : ℕ) ≤ quotientKrullDim Ω ⊥ ∧ (∀ i, x i ∈ maximalIdeal Ω.R) ∧ y.comp j = z ∧ (∀ i, y (x i) = 0) ∧
    RingHom.ker y ≤ (RingHom.ker z).map j ⊔ Ideal.span (Set.range x)
def Chart : Prop := ∀ (m : ℕ) (pol : Prop) (A : Type) [CommRing A] [IsLocalRing A] (v : Omg m pol → A),
  (∀ x, v x ∈ maximalIdeal A) → ∃ g g' : BlockMatrix₃ m A, IsIdentityComponentMultiplierOne pol g ∧ IsIdentityComponentMultiplierOne pol g' ∧ g * g' = 1 ∧ g' * g = 1 ∧
    (∀ x, blockCoordinate₂ pol (g - 1) x = v x) ∧ ∀ I : Ideal A, I ≤ maximalIdeal A → (∀ x, v x ∈ I) →
      ∀ i j, (g - 1) i j ∈ I ∧ (g' - 1) i j ∈ I
def Nr {ι κ : Type} (ε : ℝ) (X : Matrix ι κ (Ql l)) (Y : Matrix ι κ (OE E)) : Prop :=
  ∀ i j, ‖X i j - (Y i j : Ql l)‖ ≤ ε
def BlockGroupRigidity : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (Δ : Type) [Group Δ] (θ : Δ →* Δ)
  (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E)) (sc : BlockMatrix₃ m (OE E)), FiniteDimensional ℚ_[l] E → 0 < m →
  GRep pol θ a s sc → Spans (fun γ => (s γ).toBlocks₁₁) → ∃ ε > (0 : ℝ),
  ∀ (t t' : Δ → BlockMatrix₃ m (Ql l)) (tc tc' : BlockMatrix₃ m (Ql l)), GRep pol θ (fun γ => (a γ : Ql l)) t tc →
    GRep pol θ (fun γ => (a γ : Ql l)) t' tc' → (∀ γ, Nr ε (t γ) (s γ) ∧ Nr ε (t' γ) (s γ)) → Nr ε tc sc →
    Nr ε tc' sc → (∀ γ, (t γ).toBlocks₁₁.trace = (t' γ).toBlocks₁₁.trace) →
    ∃ g : BlockMatrix₃ m (Ql l), IsIdentityComponentMultiplierOne pol g ∧ (∀ i j, ‖(g - 1) i j‖ < 1) ∧ (∀ γ, t' γ * g = g * t γ) ∧ tc' * g = g * tc
def RepOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (Δ : Type) [Group Δ]
  (s : Δ → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ_[l] E → Unif ϖ → 0 < m → IsMatrixMonoidHom s → Spans s →
  HasRegularElement s → ∃ c : ℕ, ∀ (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (X : Δ → B.R) (g : B.R) (M : ℕ), c ≤ M → IsDomain B.R → g ≠ 0 →
    (∀ γ, z (X γ) = (s γ).trace ∧ X γ - algebraMap _ _ (s γ).trace ∈ spanAlgebraMapPow ϖ M B.R) →
    (∀ w : Pt B, w g ≠ 0 → ∃ t : Δ → Matrix (Fin m) (Fin m) (Ql l), IsMatrixMonoidHom t ∧ ∀ γ, (t γ).trace = w (X γ)) →
    ∃ ρ : Δ → Matrix (Fin m) (Fin m) B.R, IsMatrixMonoidHom ρ ∧ ∀ γ, (ρ γ).map z = s γ ∧ (ρ γ).trace = X γ ∧
      Cng (algebraMap _ B.R ϖ ^ (M - c)) (ρ γ) ((s γ).map (algebraMap _ _))
def BlockRepresentationFromTraces : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (pol : Prop) (Δ : Type) [Group Δ]
  (θ : Δ →* Δ) (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E)) (sc : BlockMatrix₃ m (OE E)), FiniteDimensional ℚ_[l] E → Unif ϖ →
  0 < m → (∀ γ, θ (θ γ) = γ) → GRep pol θ a s sc → Spans (fun γ => (s γ).toBlocks₁₁) →
  HasRegularElement (fun γ => (s γ).toBlocks₁₁) → ∃ c : ℕ, ∀ (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (X : Δ → B.R) (g : B.R) (M : ℕ), c ≤ M →
    IsDomain B.R → g ≠ 0 →
    (∀ γ, z (X γ) = (s γ).toBlocks₁₁.trace ∧ X γ - algebraMap _ _ (s γ).toBlocks₁₁.trace ∈ spanAlgebraMapPow ϖ M B.R) →
    (∀ w : Pt B, w g ≠ 0 → ∃ (t : Δ → BlockMatrix₃ m (Ql l)) (tc : BlockMatrix₃ m (Ql l)), GRep pol θ (fun γ => (a γ : Ql l)) t tc ∧ ∀ γ, (t γ).toBlocks₁₁.trace = w (X γ)) →
    ∃ (ρ : Δ → BlockMatrix₃ m B.R) (ρc : BlockMatrix₃ m B.R), GRep pol θ (fun γ => algebraMap _ _ (a γ)) ρ ρc ∧ ρc.map z = sc ∧
      Cng (algebraMap _ B.R ϖ ^ (M - c)) ρc (sc.map (algebraMap _ _)) ∧ ∀ γ, (ρ γ).map z = s γ ∧
      (ρ γ).toBlocks₁₁.trace = X γ ∧ Cng (algebraMap _ B.R ϖ ^ (M - c)) (ρ γ) ((s γ).map (algebraMap _ _))
def CentraliserOverDomain : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (Δ : Type) [Group Δ] (θ : Δ →* Δ)
  (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E)) (sc : BlockMatrix₃ m (OE E)) (A : Type) [CommRing A] [IsDomain A]
  [Algebra (OE E) A] (π : A →ₐ[OE E] OE E) (g : BlockMatrix₃ m A) (i₀ : Fin m), FiniteDimensional ℚ_[l] E →
  GRep pol θ a s sc → Spans (fun γ => (s γ).toBlocks₁₁) → IsIdentityComponentMultiplierOne pol g → g.map π = 1 →
  (∀ γ, (s γ).map (algebraMap _ A) * g = g * (s γ).map (algebraMap _ A)) →
  sc.map (algebraMap _ A) * g = g * sc.map (algebraMap _ A) →
  (¬ pol → g (Sum.inl i₀) (Sum.inl i₀) = 1) → g = 1
end FramedDeformation.GlobalPatchedRing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

structure IsFramedLift (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) (A : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m A.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m A.R) (η : Fin q → Fin k → A.R) : Prop where
  lift : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r
  unr : UnrO D.F D.T Q.P r
  gz : ∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal A.R
  eta : ∀ i b, η i b ∈ maximalIdeal A.R
  tw : TaylorWilesRelation D.pol ex Q r η
def IsUniversalFramedLift (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) (R : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m R.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m R.R) (η : Fin q → Fin k → R.R) : Prop := IsFramedLift D ex Q R r α η ∧
  ∀ (A : CompleteNoetherianLocalAlgebra E) r' α' η', IsFramedLift D ex Q A r' α' η' → ∃! f : R.R →ₐ[OE E] A.R,
    (∀ g ∈ Gal D.F, (r g).map f = r' g) ∧ (∀ v, (α v).map f = α' v) ∧ ∀ i b, f (η i b) = η' i b
def ClassifiesLocalLifts (D : GlobalLiftingData l E m) {A : Type} [CommRing A] [Algebra (OE E) A] (r : G → BlockMatrix₃ m A)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m A) (f : D.R₀.R →ₐ[OE E] A) : Prop :=
  ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map f * α v = α v * r g
def FramedLiftCoords (D : GlobalLiftingData l E m) {A : Type} (r : G → BlockMatrix₃ m A) (α : FramedPlace D.F D.T → BlockMatrix₃ m A) (η : Fin q → Fin k → A) :
    Set A := {x | (∃ g ∈ Gal D.F, ∃ i j, x = r g i j) ∨ (∃ v i j, x = α v i j) ∨ ∃ i b, x = η i b}

def ExistsUniversalFramedLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ), D.Ok →
  ∃ h : ℕ, ∀ (n : ℕ) (Q : TaylorWilesPrimes q), Q.Ok l n D.F D.L D.T →
    ∃ (R : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m R.R) (α : FramedPlace D.F D.T → BlockMatrix₃ m R.R) (η : Fin q → Fin k → R.R)
      (t : Fin h → R.R) (f : D.R₀.R →ₐ[OE E] R.R), IsUniversalFramedLift D ex Q R r α η ∧ ClassifiesLocalLifts D r α f ∧
      maximalIdeal R.R = Ideal.span (Set.range t) ⊔ lam R ∧
      ∀ (x : R.R) (K : ℕ), ∃ y ∈ Algebra.adjoin (OE E) (FramedLiftCoords D r α η), x - y ∈ maximalIdeal R.R ^ K
def DerivationsEqSelmer : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k n : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ)
  (Q : TaylorWilesPrimes q) (R Λ : CompleteNoetherianLocalAlgebra E) r α η (f : D.R₀.R →ₐ[OE E] R.R) (x : R.R →ₐ[OE E] Λ.R) (rt : G → BlockMatrix₃ m Λ.R)
  (β : Λ.R) (G₀ : ℕ), D.Ok → Q.Ok l n D.F D.L D.T → IsUniversalFramedLift D ex Q R r α η → ClassifiesLocalLifts D r α f →
  (∀ (x : R.R) (K : ℕ), ∃ y ∈ Algebra.adjoin (OE E) (FramedLiftCoords D r α η), x - y ∈ maximalIdeal R.R ^ K) →
  Finite Λ.R → (∀ g ∈ Gal D.F, (r g).map x = rt g) → (∀ v, (α v).map x = 1) → (∀ i b, x (η i b) = 0) →
  UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt →
  QuasiProjectiveRepresenting Λ.R (SelmerFunctor D.F (adW D.pol rt) D.T D.c Q fun i => eW D.pol ex rt (Q.φ i)) β G₀ →
  QuasiProjectiveRepresenting Λ.R (DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R)) β G₀

structure PatchedRingCoordinates (D : GlobalLiftingData l E m) (q k : ℕ) : Type 1 where
  R : CompleteNoetherianLocalAlgebra E
  f : D.R₀.R →ₐ[OE E] R.R
  r : (ℕ → G) → BlockMatrix₃ m R.R
  α : FramedPlace D.F D.T → BlockMatrix₃ m R.R
  η : Fin q → Fin k → R.R
def IsUltrafilterLimit (U : Ultrafilter ℕ) (u : ℕ → OE E) (x : OE E) : Prop :=
  Tendsto (fun n => (u n : Ql l)) (U : Filter ℕ) (nhds (x : Ql l))
def IsSequenceInSubgroup (H : Subgroup G) (γ : ℕ → G) : Prop := ∀ n, γ n ∈ H

variable {D : GlobalLiftingData l E m}
structure PatchedRingCoordinates.A (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) : Prop where
  mul : ∀ γ γ', IsSequenceInSubgroup (Gal D.F) γ → IsSequenceInSubgroup (Gal D.F) γ' → Z.r (γ * γ') = Z.r γ * Z.r γ'
  one : Z.r 1 = 1
  ev : ∀ γ, IsSequenceInSubgroup (Gal D.L) γ → (Z.r γ).toBlocks₁₂ = 0 ∧ (Z.r γ).toBlocks₂₁ = 0
  od : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (∀ n, γ n ∉ Gal D.L) → (Z.r γ).toBlocks₁₁ = 0 ∧ (Z.r γ).toBlocks₂₂ = 0
  orth : D.pol → ∀ γ x, IsSequenceInSubgroup (Gal D.F) γ → IsUltrafilterLimit U (fun n => D.a (γ n)) x →
    Z.r γ * SplitSymmetricForm m _ * (Z.r γ)ᵀ = algebraMap _ Z.R.R x • SplitSymmetricForm m _
  gz : ∀ v, IsIdentityComponentMultiplierOne D.pol (Z.α v) ∧ ∀ i j, (Z.α v - 1) i j ∈ maximalIdeal Z.R.R
  eta : ∀ i b, Z.η i b ∈ maximalIdeal Z.R.R
  cls : ClassifiesLocalLifts D (fun g => Z.r fun _ => g) Z.α Z.f
  gen : ∀ (v₀ : InfinitePlace D.F) (x : Z.R.R) (K : ℕ), ∃ y ∈ Algebra.adjoin (OE E)
    {x | (∃ γ, IsSequenceInSubgroup (Gal D.L) γ ∧ ∃ i j, x = Z.r γ i j) ∨ (∃ i j, x = Z.r (fun _ => (D.c v₀ : G)) i j) ∨
      (∃ v i j, x = Z.α v i j) ∨ ∃ i b, x = Z.η i b}, x - y ∈ maximalIdeal Z.R.R ^ K
  denseApproximation : ∀ Dn : ℕ → Set G, (∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) ⊆ closure (Dn n)) → ∀ γ, IsSequenceInSubgroup (Gal D.L) γ →
    ∃ γ', (∀ n, γ' n ∈ Dn n) ∧ Z.r γ' = Z.r γ
structure PatchedRingCoordinates.B (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) : Prop where
  ptO : ∀ R : G → BlockMatrix₃ m (OE E), IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) R →
    UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) R → ∃ ξ : OPt Z.R,
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => R (γ n) i j) (ξ (Z.r γ i j))) ∧
    (∀ v, (Z.α v).map ξ = 1) ∧ ∀ i b, ξ (Z.η i b) = 0
  ptL : ∀ (Λ : CompleteNoetherianLocalAlgebra E) (rt : G → BlockMatrix₃ m Λ.R), Finite Λ.R → IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ rt →
    UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt → ∃ x : Z.R.R →ₐ[OE E] Λ.R,
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ᶠ n in (U : Filter ℕ), (Z.r γ).map x = rt (γ n)) ∧
    (∀ v, (Z.α v).map x = 1) ∧ (∀ i b, x (Z.η i b) = 0) ∧ ∀ᶠ n in (U : Filter ℕ), ∀ β G₀,
      QuasiProjectiveRepresenting Λ.R (SelmerFunctor D.F (adW D.pol rt) D.T D.c (Q n) fun i => eW D.pol ex rt ((Q n).φ i)) β G₀ →
      QuasiProjectiveRepresenting Λ.R (DerivationsAlong (Z.f : D.R₀.R →+* Z.R.R) (x : Z.R.R →+* Λ.R)) β G₀
structure PatchedRingCoordinates.C (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) : Prop where
  ptG : ∀ (Dn : ℕ → Set G) (ε : ℝ) (η : Fin q → Fin k → Ql l) (x : (ℕ → G) → Ql l), ε < 1 →
    (∀ i b, ‖η i b‖ < 1) → GalPt D U ex Q Dn ε η x → ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧
    (∀ i b, ψ (Z.η i b) = η i b) ∧ ψ.comp Z.f ∈ V D.R₀ D.J ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.L) γ → ψ (Z.r γ).toBlocks₁₁.trace = x γ
  frm : ∀ (ψ : Pt Z.R) (g : BlockMatrix₃ m (Ql l)) (α : FramedPlace D.F D.T → BlockMatrix₃ m (Ql l)), IsIdentityComponentMultiplierOne D.pol g →
    (∀ i j, ‖(g - 1) i j‖ < 1) → (∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, ‖(α v - 1) i j‖ < 1) → ∃ ψ' : Pt Z.R,
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (Z.r γ).map ψ' * g = g * (Z.r γ).map ψ) ∧ (∀ v, (Z.α v).map ψ' = α v) ∧
    ∀ i b, ψ' (Z.η i b) = ψ (Z.η i b)

structure Raw (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) : Type 1 where
  P : CompleteNoetherianLocalAlgebra E
  f₀ : D.R₀.R →ₐ[OE E] P.R
  Rn : ℕ → CompleteNoetherianLocalAlgebra E
  π : ∀ n, P.R →ₐ[OE E] (Rn n).R
  r : ∀ n, G → BlockMatrix₃ m (Rn n).R
  α : ∀ n, FramedPlace D.F D.T → BlockMatrix₃ m (Rn n).R
  η : ∀ n, Fin q → Fin k → (Rn n).R
  R : CompleteNoetherianLocalAlgebra E
  L : (∀ n, (Rn n).R) →ₐ[OE E] R.R
  π₀ : P.R →ₐ[OE E] R.R
  hπ : ∀ p, π₀ p = L fun n => π n p
  glb : ∀ n, IsUniversalFramedLift D ex (Q n) (Rn n) (r n) (α n) (η n)
  cls : ∀ n, ClassifiesLocalLifts D (r n) (α n) ((π n).comp f₀)
  gen : ∀ n (x : (Rn n).R) (K : ℕ), ∃ y ∈ Algebra.adjoin (OE E) (FramedLiftCoords D (r n) (α n) (η n)),
    x - y ∈ maximalIdeal (Rn n).R ^ K
  lim : IsULim U P Rn π R L
  mem : ∀ n i, (Q n).φ i ∈ Gal D.F ∧ (Q n).τ i ∈ Gal D.F
def Raw.pat {U : Ultrafilter ℕ} {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} (W : Raw D U ex Q) : PatchedRingCoordinates D q k where
  R := W.R
  f := W.π₀.comp W.f₀
  r γ := Matrix.of fun i j => W.L fun n => W.r n (γ n) i j
  α v := Matrix.of fun i j => W.L fun n => W.α n v i j
  η i b := W.L fun n => W.η n i b

def ExistsPatchedRing : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (N : ℕ → ℕ), D.Ok → (∀ n, (Q n).Ok l (N n) D.F D.L D.T) →
  Nonempty (Raw D U ex Q)
def PatchedRingGeneration : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → (U : Filter ℕ) ≤ atTop → W.pat.A U
def PatchedRingTangent : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (N : ℕ → ℕ) (W : Raw D U ex Q), D.Ok →
  (∀ n, (Q n).Ok l (N n) D.F D.L D.T) → W.pat.B U ex Q
def PatchedRingPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → W.pat.C U ex Q

def Full : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R), D.Ok → Z.A U → Z.C U ex Q → AutIn D U ex Q Dn B η X z₀ D₀ →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξ₀ (Z.r γ i j))) →
  (∀ v, (Z.α v).map ξ₀ = 1) → (∀ i b, ξ₀ (Z.η i b) = 0) →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (ψ : Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R), IsDomain Ω.R ∧
    D.J.map Z.f ≤ RingHom.ker ψ ∧ RingHom.ker ψ ≤ RingHom.ker ξ₀ ∧
    (∀ D₁ : ℕ, D₁ + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) →
      (D₁ + 1 : ℕ) ≤ quotientKrullDim Z.R (RingHom.ker ψ)) ∧
    (∀ i b, ψ (Z.η i b) = ι (η i b)) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = ι (X γ)
end FramedDeformation.GlobalPatchedRing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

section
open MvPowerSeries LocalLiftingRing.A
theorem mvPowerSeries_cnl_universal_property (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ] (A : CompleteNoetherianLocalAlgebra E) :
      (∀ f f' : (mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] A.R, (∀ i, f (X i : MvPowerSeries σ (OE E)) = f' (X i : MvPowerSeries σ (OE E))) → f = f') ∧
      ∀ a : σ → A.R, (∀ i, a i ∈ maximalIdeal A.R) → ∃ f : (mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] A.R,
        ∀ i, f (X i : MvPowerSeries σ (OE E)) = a i := by
  refine ⟨fun f f' h => ?_, fun a ha => ?_⟩
  · refine AlgHom.ext fun (r : MvPowerSeries σ (OE E)) => haus_eq (I := maximalIdeal A.R) fun N => ?_
    have h1 := Ideal.pow_right_mono variableIdeal_le_maximalIdeal N (tail r N)
    let ι := IsScalarTower.toAlgHom (OE E) (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E))
    have h2 : AlgHom.comp f ι = AlgHom.comp f' ι := MvPolynomial.algHom_ext fun i => by
      have : ι (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
      exact (congrArg f this).trans ((h i).trans (congrArg f' this).symm)
    have h3 := Ideal.le_comap_pow f N
      (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f) (fun _ => map_max f) N h1)
    have h4 := Ideal.le_comap_pow f' N
      (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f') (fun _ => map_max f') N h1)
    have h5 := sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)
    have h6 : f (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) =
      f' (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) :=
      AlgHom.congr_fun h2 _
    erw [map_sub f, map_sub f', h6] at h5
    simpa using h5
  · have := A.complete
    have hle : ∀ N, MvPolynomial.idealOfVars σ (OE E) ^ N ≤
        (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
      le_trans (Ideal.pow_right_mono
        (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
        (Ideal.le_comap_pow _ N)
    let F : ∀ N, MvPowerSeries σ (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
      (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ (OE E) N).restrictScalars _)
    have hF : ∀ {m N : ℕ} (h : m ≤ N),
        (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
      fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
        have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
        simpa using this)
    refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
    refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
    have := (truncTotalAlgHom σ (OE E) N).commutes (MvPolynomial.X i)
    rw [alg_eq, MvPolynomial.coe_X] at this
    change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ (OE E) N (X i)) = _
    rw [this]
    exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

end

theorem qPrj_of_dvd {Λ I : Type} [CommRing Λ] {S : ∀ (D : Type) [AddCommGroup D] [Module Λ D], Set (I → D)}
    {β β' : Λ} {G₀ : ℕ} (h : β ∣ β') (H : QuasiProjectiveRepresenting Λ S β G₀) : QuasiProjectiveRepresenting Λ S β' G₀ := by
  obtain ⟨γ, rfl⟩ := h
  obtain ⟨⟨n, s, ω, hs, H1⟩, H2⟩ := H
  refine ⟨⟨n, s, fun i => γ • ω i, hs, fun D _ _ _ σ hσ a => ?_⟩, fun Λ' _ _ _ _ _ hb => H2 Λ' fun e => hb ?_⟩
  · rw [mul_comm, mul_smul, H1 D σ hσ a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_smul_index' (by simp), smul_comm γ, Finsupp.smul_sum]
    simp [mul_smul]
  · rw [map_mul, mul_pow, e, zero_mul]

theorem isContinuousLift_map {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {A B : CompleteNoetherianLocalAlgebra E}
    {r : G → BlockMatrix₃ m A.R} (h : IsContinuousLift pol L a r₀ H A r) (f : A.R →ₐ[OE E] B.R) :
    IsContinuousLift pol L a r₀ H B fun g => (r g).map f := by
  have J : (SplitSymmetricForm m A.R).map f = SplitSymmetricForm m B.R := by
    ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]
  refine ⟨⟨fun x hx y hy => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩, fun K => ?_,
    fun g hg i j => ?_⟩
  · rw [h.gh.hom x hx y hy]; exact Matrix.map_mul
  · rw [h.gh.one]; exact Matrix.map_one _ (map_zero f) (map_one f)
  · obtain ⟨h1, h2⟩ := h.gh.ev g hg hL
    constructor <;> ext i j
    · simpa [Matrix.toBlocks₁₂] using congrArg f (congrFun (congrFun h1 i) j)
    · simpa [Matrix.toBlocks₂₁] using congrArg f (congrFun (congrFun h2 i) j)
  · obtain ⟨h1, h2⟩ := h.gh.od g hg hL
    constructor <;> ext i j
    · simpa [Matrix.toBlocks₁₁] using congrArg f (congrFun (congrFun h1 i) j)
    · simpa [Matrix.toBlocks₂₂] using congrArg f (congrFun (congrFun h2 i) j)
  · have := congrArg (fun X : BlockMatrix₃ m A.R => X.map f) (h.gh.orth hp g hg)
    simp only [Matrix.map_mul, J] at this
    rw [Matrix.transpose_map] at this
    rw [this]; ext i j; rw [← J]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes]
  · obtain ⟨N, hN, H1⟩ := h.cont K
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have := Ideal.le_comap_pow f K (Ideal.pow_right_mono (J := (maximalIdeal B.R).comap f)
      (fun _ => LocalLiftingRing.A.map_max f) K (H1 g hg hgN i j))
    simpa [Matrix.one_apply, apply_ite f] using this
  · simpa using LocalLiftingRing.A.map_max f (h.red g hg i j)

theorem loc_ext {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {ι : Type} {D : ι → Subgroup G}
    {R₀ A : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ m R₀.R} (h : IsLoc pol L a r₀ D R₀ ρ) (f f' : R₀.R →ₐ[OE E] A.R)
    (e : ∀ v, ∀ g ∈ D v, (ρ v g).map f = (ρ v g).map f') : f = f' :=
  (h.2 A (fun v g => (ρ v g).map f) fun v => isContinuousLift_map (h.1 v) f).unique (fun _ _ _ => rfl)
    fun v g hg => (e v g hg).symm

theorem lim_uniq {U : Ultrafilter ℕ} {u : ℕ → OE E} {x y : OE E} (h : IsUltrafilterLimit U u x) (h' : IsUltrafilterLimit U u y) : x = y :=
  Subtype.ext (tendsto_nhds_unique h h')
theorem lim_const {U : Ultrafilter ℕ} {u x : OE E} (h : IsUltrafilterLimit U (fun _ => u) x) : x = u :=
  lim_uniq h tendsto_const_nhds

theorem dense_ext {R A : CompleteNoetherianLocalAlgebra E} {S : Set R.R} (f f' : R.R →ₐ[OE E] A.R)
    (h : ∀ (x : R.R) (K : ℕ), ∃ y ∈ Algebra.adjoin (OE E) S, x - y ∈ maximalIdeal R.R ^ K)
    (e : ∀ s ∈ S, f s = f' s) : f = f' := by
  have := A.complete
  refine AlgHom.ext fun x => haus_eq (I := maximalIdeal A.R) fun K => ?_
  obtain ⟨y, hy, hx⟩ := h x K
  have e1 : f y = f' y := (Algebra.adjoin_le (S := AlgHom.equalizer f f') e hy : _)
  have k : ∀ g : R.R →ₐ[OE E] A.R, g (x - y) ∈ maximalIdeal A.R ^ K := fun g =>
    Ideal.le_comap_pow g K (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap g) (fun _ => LocalLiftingRing.A.map_max g) K hx)
  have := sub_mem (k f) (k f')
  rw [map_sub, map_sub, e1] at this
  simpa using this

omit [Fact l.Prime] in
theorem taylorWiles_mono_baseField {q n n' : ℕ} {Q : TaylorWilesPrimes q} {F L : Fld} {T : Finset (Ideal Zb)} (h : Q.Ok l (n + n') F L T) :
    Q.Ok l n F F T := by
  refine ⟨h.max, h.out, h.inj, fun i g hg => ⟨hg.2, ?_⟩, h.frob, h.tame⟩
  have h1 := (h.split i hg).2
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 x (IntermediateField.adjoin.mono _ _ _ (fun z hz => ?_) hx)
  have hz' : z ^ l ^ (n + 2) = 1 := hz
  change z ^ l ^ (n + n' + 2) = 1
  rw [show n + n' + 2 = n + 2 + n' by omega, pow_add l (n + 2), pow_mul, hz', one_pow]
end FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra
variable {m : ℕ} {A : Type} [CommRing A] {pol : Prop}

def InAdjointLieAlgebra (pol : Prop) (X : BlockMatrix₃ m A) : Prop :=
  X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧ (pol → X * SplitSymmetricForm m A + SplitSymmetricForm m A * Xᵀ = 0)

theorem inAdjointLieAlgebra_fromBlocks (P Q : Matrix (Fin m) (Fin m) A) (h : pol → Q = -Pᵀ) : InAdjointLieAlgebra pol (Matrix.fromBlocks P 0 0 Q) := by
  refine ⟨by simp, by simp, fun hp => ?_⟩
  rw [h hp]
  simp [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
theorem inAdjointLieAlgebra_lie (P : Matrix (Fin m) (Fin m) A) : InAdjointLieAlgebra pol (lie pol P) :=
  inAdjointLieAlgebra_fromBlocks _ _ fun hp => by simp [hp]
theorem inAdjointLieAlgebra_lieBasis (x : Omg m pol) : InAdjointLieAlgebra pol (bas pol A x) := by
  unfold bas
  split_ifs with h
  · exact inAdjointLieAlgebra_lie _
  · exact inAdjointLieAlgebra_fromBlocks _ _ fun hp => absurd (x.2 hp) h
theorem toBlocks22_eq_neg_transpose {X : BlockMatrix₃ m A} (h : InAdjointLieAlgebra pol X) (hp : pol) : X.toBlocks₂₂ = -X.toBlocks₁₁ᵀ := by
  have e := h.2.2 hp
  rw [← Matrix.fromBlocks_toBlocks X, h.1, h.2.1] at e
  simp only [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add] at e
  have := congrArg Matrix.toBlocks₂₁ e
  simp at this
  exact eq_neg_of_add_eq_zero_left (this.trans (by ext; rfl))
theorem lieCoord_inj {X Y : BlockMatrix₃ m A} (hX : InAdjointLieAlgebra pol X) (hY : InAdjointLieAlgebra pol Y) (e : blockCoordinate₂ pol X = blockCoordinate₂ pol Y) : X = Y := by
  have e1 : X.toBlocks₁₁ = Y.toBlocks₁₁ := by
    ext i j
    simpa [blockCoordinate₂, Matrix.toBlocks₁₁] using congrFun e ⟨(true, i, j), fun _ => rfl⟩
  have e2 : X.toBlocks₂₂ = Y.toBlocks₂₂ := by
    by_cases hp : pol
    · rw [toBlocks22_eq_neg_transpose hX hp, toBlocks22_eq_neg_transpose hY hp, e1]
    · ext i j
      simpa [blockCoordinate₂, Matrix.toBlocks₂₂] using congrFun e ⟨(false, i, j), fun h => absurd h hp⟩
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y, hX.1, hX.2.1, hY.1, hY.2.1, e1, e2]
theorem lieCoord_lieBasis (x y : Omg m pol) : blockCoordinate₂ pol (bas pol A y) x = if x = y then 1 else 0 := by
  obtain ⟨⟨b, i, j⟩, hx⟩ := x
  obtain ⟨⟨b', i', j'⟩, hy⟩ := y
  cases b <;> cases b'
  · simp [blockCoordinate₂, bas, Matrix.single_apply, eq_comm]
  · have : ¬ pol := fun h => by simpa using hx h
    simp [blockCoordinate₂, bas, lie, this]
  · simp [blockCoordinate₂, bas]
  · simp [blockCoordinate₂, bas, lie, Matrix.single_apply, eq_comm]
theorem lieCoord_sum_smul {ι : Type} (s : Finset ι) (c : ι → A) (X : ι → BlockMatrix₃ m A) (x : Omg m pol) :
    blockCoordinate₂ pol (∑ i ∈ s, c i • X i) x = ∑ i ∈ s, c i * blockCoordinate₂ pol (X i) x := by
  unfold blockCoordinate₂
  split_ifs <;> simp [Matrix.sum_apply]
theorem inAdjointLieAlgebra_sum_smul {ι : Type} (s : Finset ι) (c : ι → A) (X : ι → BlockMatrix₃ m A) (h : ∀ i, InAdjointLieAlgebra pol (X i)) :
    InAdjointLieAlgebra pol (∑ i ∈ s, c i • X i) := by
  refine ⟨?_, ?_, fun hp => ?_⟩
  · ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show X k (Sum.inl i) (Sum.inr j) = 0 from congrFun (congrFun (h k).1 i) j, smul_zero]
  · ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show X k (Sum.inr i) (Sum.inl j) = 0 from congrFun (congrFun (h k).2.1 i) j, smul_zero]
  · rw [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, (h k).2.2 hp, smul_zero]
theorem expand {X : BlockMatrix₃ m A} (h : InAdjointLieAlgebra pol X) : ∑ y, blockCoordinate₂ pol X y • bas pol A y = X :=
  lieCoord_inj (inAdjointLieAlgebra_sum_smul _ _ _ inAdjointLieAlgebra_lieBasis) h (funext fun x => by simp [lieCoord_sum_smul, lieCoord_lieBasis])

variable {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
theorem mul_inv' (h : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) : r g * r g⁻¹ = 1 := by
  rw [← h.hom g hg _ (inv_mem hg), mul_inv_cancel, h.one]
theorem inAdjointLieAlgebra_conj (h : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) {X : BlockMatrix₃ m A} (hX : InAdjointLieAlgebra pol X) :
    InAdjointLieAlgebra pol (r g * X * r g⁻¹) := by
  have b : (r g * X * r g⁻¹).toBlocks₁₂ = 0 ∧ (r g * X * r g⁻¹).toBlocks₂₁ = 0 := by
    rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks (r g), ← Matrix.fromBlocks_toBlocks (r g⁻¹),
      hX.1, hX.2.1]
    by_cases hL : g ∈ Gal L
    · rw [(h.ev g hg hL).1, (h.ev g hg hL).2, (h.ev _ (inv_mem hg) (inv_mem hL)).1,
        (h.ev _ (inv_mem hg) (inv_mem hL)).2]
      simp [Matrix.fromBlocks_multiply]
    · have hL' : g⁻¹ ∉ Gal L := fun e => hL (by simpa using inv_mem e)
      rw [(h.od g hg hL).1, (h.od g hg hL).2, (h.od _ (inv_mem hg) hL').1, (h.od _ (inv_mem hg) hL').2]
      simp [Matrix.fromBlocks_multiply]
  refine ⟨b.1, b.2, fun hp => ?_⟩
  have o := h.orth hp _ (inv_mem hg)
  have u := mul_inv' h hg
  have ut : (r g⁻¹)ᵀ * (r g)ᵀ = 1 := by rw [← Matrix.transpose_mul, u, Matrix.transpose_one]
  have e1 : r g⁻¹ * SplitSymmetricForm m A = a g⁻¹ • (SplitSymmetricForm m A * (r g)ᵀ) := by
    rw [← Matrix.smul_mul, ← o, Matrix.mul_assoc _ _ (r g)ᵀ, ut, Matrix.mul_one]
  have e2 : SplitSymmetricForm m A * (r g⁻¹)ᵀ = a g⁻¹ • (r g * SplitSymmetricForm m A) := by
    rw [← Matrix.mul_smul, ← o, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have : r g * X * r g⁻¹ * SplitSymmetricForm m A + SplitSymmetricForm m A * (r g * X * r g⁻¹)ᵀ =
      a g⁻¹ • (r g * (X * SplitSymmetricForm m A + SplitSymmetricForm m A * Xᵀ) * (r g)ᵀ) := by
    rw [Matrix.mul_assoc _ (r g⁻¹), e1, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc (SplitSymmetricForm m A), e2]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [this, hX.2.2 hp]; simp
theorem adjointMatrix_mulVec_lieCoord (g : G) {X : BlockMatrix₃ m A} (hX : InAdjointLieAlgebra pol X) :
    adW pol r g *ᵥ blockCoordinate₂ pol X = blockCoordinate₂ pol (r g * X * r g⁻¹) := by
  funext x
  conv_rhs => rw [← expand hX]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [lieCoord_sum_smul]
  simp [Matrix.mulVec, dotProduct, adW, mul_comm]
theorem isHom_adjointMatrix (h : IsBlockInducedHom pol L H a r) : IsHom H (adW pol r) := fun g hg g' hg' => by
  ext x y
  have := congrFun (adjointMatrix_mulVec_lieCoord (r := r) g (inAdjointLieAlgebra_conj h hg' (inAdjointLieAlgebra_lieBasis y))) x
  rw [Matrix.mul_apply]
  change blockCoordinate₂ pol (r (g * g') * bas pol A y * r (g * g')⁻¹) x = _
  rw [mul_inv_rev, h.hom g hg g' hg', h.hom _ (inv_mem hg') _ (inv_mem hg)]
  simp only [Matrix.mul_assoc] at this ⊢
  rw [← this]
  simp [Matrix.mulVec, dotProduct, adW, Matrix.mul_assoc]
theorem adjointMatrix_eq_one {g : G} (h1 : r g = 1) (h2 : r g⁻¹ = 1) : adW pol r g = 1 := by
  ext x y
  simp [adW, h1, h2, lieCoord_lieBasis, Matrix.one_apply]
theorem adjointMatrix_mulVec_lie_pow_of_commute (h : IsBlockInducedHom pol L H a r) {g φ : G} (hg : g ∈ H) (hL : g ∈ Gal L) (hφ : φ ∈ H) (hφL : φ ∈ Gal L)
    (hc : r g * r φ = r φ * r g) (n : ℕ) :
    adW pol r g *ᵥ blockCoordinate₂ pol (lie pol ((r φ).toBlocks₁₁ ^ n)) = blockCoordinate₂ pol (lie pol ((r φ).toBlocks₁₁ ^ n)) := by
  rw [adjointMatrix_mulVec_lieCoord g (inAdjointLieAlgebra_lie _)]
  have u := mul_inv' h hg
  rw [← Matrix.fromBlocks_toBlocks (r φ), ← Matrix.fromBlocks_toBlocks (r g), (h.ev g hg hL).1, (h.ev g hg hL).2,
    (h.ev φ hφ hφL).1, (h.ev φ hφ hφL).2] at hc
  rw [← Matrix.fromBlocks_toBlocks (r g), ← Matrix.fromBlocks_toBlocks (r g⁻¹), (h.ev g hg hL).1, (h.ev g hg hL).2,
    (h.ev _ (inv_mem hg) (inv_mem hL)).1, (h.ev _ (inv_mem hg) (inv_mem hL)).2] at u ⊢
  simp only [Matrix.fromBlocks_multiply] at hc u
  have c1 : Commute (r g).toBlocks₁₁ (r φ).toBlocks₁₁ := by
    have := congrArg Matrix.toBlocks₁₁ hc
    simp at this
    exact this
  have u1 : (r g).toBlocks₁₁ * (r g⁻¹).toBlocks₁₁ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ u
    simp at this
    rw [this, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  have k : (r g).toBlocks₁₁ * (r φ).toBlocks₁₁ ^ n * (r g⁻¹).toBlocks₁₁ = (r φ).toBlocks₁₁ ^ n := by
    rw [(c1.pow_right n).eq, Matrix.mul_assoc, u1, Matrix.mul_one]
  funext x
  obtain ⟨⟨b, i, j⟩, hx⟩ := x
  cases b
  · have : ¬ pol := fun h => by simpa using hx h
    simp [blockCoordinate₂, lie, this, Matrix.fromBlocks_multiply]
  · simp [blockCoordinate₂, lie, Matrix.fromBlocks_multiply, k]
end FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.NilpotentCoefficientSetting
open FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃ FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m}

theorem nil_max (Λ : CompleteNoetherianLocalAlgebra E) [Finite Λ.R] : ∃ K, maximalIdeal Λ.R ^ K = ⊥ := by
  have : IsArtinianRing Λ.R := inferInstance
  obtain ⟨K, hK⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Λ.R)
  exact ⟨K, by rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hK⟩

theorem smooth {Λ : CompleteNoetherianLocalAlgebra E} [Finite Λ.R] {rt : G → BlockMatrix₃ m Λ.R} {H : Subgroup G}
    (h : IsContinuousLift D.pol D.L D.a D.R' H Λ rt) : Sm H rt := by
  obtain ⟨K, hK⟩ := nil_max Λ
  obtain ⟨N, hN, H1⟩ := h.cont K
  refine ⟨N, hN, fun g hg hgN => sub_eq_zero.1 ?_⟩
  ext i j
  simpa [hK] using H1 g hg hgN i j

theorem adjoint_cohomology_setting (hD : D.Ok) {Λ : CompleteNoetherianLocalAlgebra E} [hf : Finite Λ.R] {rt : G → BlockMatrix₃ m Λ.R}
    (h : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ rt) (hu : UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt)
    {N₀ : ℕ} {ε : G → Λ.R} (h0 : (l : Λ.R) ^ N₀ = 0)
    (hε : ∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) :
    IsUnramifiedTorsionGaloisModule l N₀ D.F (adW D.pol rt) ε D.T D.c := by
  obtain ⟨N, hN, hs⟩ := smooth h
  exact ⟨Fact.out, hD.cm.tr, hf, inferInstance, h0, isHom_adjointMatrix h.gh, adjointMatrix_eq_one h.gh.one (by simpa using h.gh.one),
    ⟨N, hN, fun g hg hgN => adjointMatrix_eq_one (hs g hg hgN) (hs _ (inv_mem hg) (inv_mem hgN))⟩, hε, hD.reps, hD.ne, hD.ell,
    fun P hP ho g hg => adjointMatrix_eq_one (hu P hP ho (fun i => i.elim0) g hg) (hu P hP ho (fun i => i.elim0) _ (inv_mem hg)),
    hD.conj⟩

theorem inv_e (hD : D.Ok) {Λ : CompleteNoetherianLocalAlgebra E} [Finite Λ.R] {rt : G → BlockMatrix₃ m Λ.R}
    (h : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ rt) (hu : UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt)
    {q k n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) (ex : Fin k → ℕ) (i : Fin q) (b : Fin k) :
    ∀ g ∈ AutomorphyLiftingStatement.loc D.F (Q.P i), adW D.pol rt g *ᵥ eW D.pol ex rt (Q.φ i) b = eW D.pol ex rt (Q.φ i) b := by
  intro g hg
  obtain ⟨N, hN, hs⟩ := smooth h
  have hφ : Q.φ i ∈ Gal D.F := (hQ.frob i).1
  obtain ⟨a, σ, u, hσ, hu1, hu2, e⟩ := (LocalLiftingRing.unr D.F (Q.P i) (Q.φ i) hD.cm.tr.1 (hQ.max i) (hQ.frob i)).1 N hN g hg
  have pw : ∀ a : ℕ, rt (Q.φ i ^ a) = rt (Q.φ i) ^ a := fun a => by
    induction a with
    | zero => simpa using h.gh.one
    | succ a ih => rw [pow_succ, h.gh.hom _ (pow_mem hφ a) _ hφ, ih, pow_succ]
  have e1 : rt g = rt (Q.φ i) ^ a := by
    rw [e, h.gh.hom _ (mul_mem hσ.2 (pow_mem hφ a)) _ hu1.2, h.gh.hom _ hσ.2 _ (pow_mem hφ a),
      hu _ (hQ.max i) (hQ.out i) (fun i => i.elim0) σ hσ, hs u hu1.2 hu2, pw, one_mul, mul_one]
  have hφl : Q.φ i ∈ AutomorphyLiftingStatement.loc D.F (Q.P i) := LocalLiftingRing.B.frob_loc hD.cm.tr.1 (hQ.max i) (hQ.frob i)
  exact adjointMatrix_mulVec_lie_pow_of_commute h.gh hg.2 (hQ.split i hg).1 hφ (hQ.split i hφl).1
    (by rw [e1]; exact ((Commute.refl _).pow_left a).eq) _

theorem framedPlace_decompositionGroup_le (v : FramedPlace D.F D.T) : dgp D.F D.T D.c v ≤ Gal D.F := by
  rcases v with P | v
  · exact inf_le_right
  · exact (Subgroup.zpowers_le).2 (D.c v).2

theorem res_loc (hD : D.Ok) {q k : ℕ} {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) {Λ : CompleteNoetherianLocalAlgebra E}
    (x : Z.R.R →ₐ[OE E] Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (hα : ∀ v, (Z.α v).map x = 1)
    (e : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = (Z.r fun _ => g).map x) : x.comp Z.f = x₀ := by
  refine loc_ext hD.locR _ _ fun v g hg => ?_
  have := congrArg (fun X : BlockMatrix₃ m Z.R.R => X.map x) (hA.cls v g hg)
  simp only [Matrix.map_mul, hα, mul_one, one_mul] at this
  rw [e v g hg, ← this]; rfl

theorem spanAlgebraMapPow_le_maximalIdeal₃ {ϖ : OE E} (hϖ : Unif ϖ) (fd : FiniteDimensional ℚ_[l] E) {N : ℕ} (hN : 0 < N) :
    spanAlgebraMapPow ϖ N (integersCompleteLocal E fd).R ≤ maximalIdeal (integersCompleteLocal E fd).R := by
  refine (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ ?_ N hN)
  exact (integersCompleteLocal E fd).lam ϖ hϖ.1

theorem near_mem {ϖ : OE E} (hϖ : ϖ ≠ 0) {N : ℕ} {U : Ultrafilter ℕ} {u : ℕ → OE E} {x : OE E} (h : IsUltrafilterLimit U u x) :
    ∀ᶠ n in (U : Filter ℕ), x - u n ∈ spanAlgebraMapPow ϖ N (OE E) := by
  have h0 : (ϖ : Ql l) ≠ 0 := fun e => hϖ (Subtype.ext e)
  have hp : 0 < ‖(ϖ : Ql l) ^ N‖ := norm_pos_iff.2 (pow_ne_zero _ h0)
  filter_upwards [(Metric.tendsto_nhds.1 h) _ hp] with n hn
  rw [dist_comm, dist_eq_norm] at hn
  refine Ideal.mem_span_singleton'.2 ⟨⟨((x : Ql l) - u n) / (ϖ : Ql l) ^ N, mem_coefficientRing_iff.2 ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · exact div_mem (sub_mem x.2.1 (u n).2.1) (pow_mem ϖ.2.1 N)
  · rw [norm_div]; exact div_le_one_of_le₀ hn.le hp.le
  · change _ / _ * ((ϖ ^ N : OE E) : Ql l) = ((x - u n : OE E) : Ql l)
    push_cast
    field_simp

theorem ends (hD : D.Ok) {q k : ℕ} {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) {ϖ : OE E} (hϖ : Unif ϖ)
    {N : ℕ} (hN : 0 < N) {A Λ : CompleteNoetherianLocalAlgebra E} (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ : OPt A) {rt : G → BlockMatrix₃ m Λ.R}
    {R : G → BlockMatrix₃ m (OE E)} (x : Z.R.R →ₐ[OE E] Λ.R) (ξ : OPt Z.R)
    (hx : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ᶠ n in (U : Filter ℕ), (Z.r γ).map x = rt (γ n))
    (hxα : ∀ v, (Z.α v).map x = 1) (hxη : ∀ i b, x (Z.η i b) = 0)
    (hξ : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => R (γ n) i j) (ξ (Z.r γ i j)))
    (hξα : ∀ v, (Z.α v).map ξ = 1) (hξη : ∀ i b, ξ (Z.η i b) = 0)
    (he : ∀ g ∈ Gal D.F, ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') → R g i i' - a₀ s ∈ spanAlgebraMapPow ϖ N (OE E)) :
    ∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ r - a₀ a ∈ spanAlgebraMapPow ϖ N (OE E) := by
  have h0 : ϖ ≠ 0 := fun e => by
    have := hϖ.2 _ norm_natCast_coefficientRing_lt_one
    rw [e, zero_dvd_iff] at this
    exact l_ne (l := l) (by simpa using congrArg ((↑) : OE E → Ql l) this)
  let C := LocalLiftingRing.A.quotientCompleteLocal (integersCompleteLocal E hD.fd) _ (spanAlgebraMapPow_le_maximalIdeal₃ hϖ hD.fd hN)
  let ab : (A.R ⧸ spanAlgebraMapPow ϖ N A.R) →ₐ[OE E] (OE E ⧸ spanAlgebraMapPow ϖ N (OE E)) := Ideal.quotientMapₐ _ a₀ (by
    refine (Ideal.span_singleton_le_iff_mem _).2 ?_
    rw [Ideal.mem_comap, map_pow, AlgHom.commutes]
    exact Ideal.mem_span_singleton_self _)
  have hab : ∀ s, ab (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (a₀ s) := fun _ => rfl
  have : NumberField D.F := { to_finiteDimensional := hD.cm.tr.1 }
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace D.F) := inferInstance
  have rr : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i i', Ideal.Quotient.mk (spanAlgebraMapPow ϖ N (OE E)) (ξ (Z.r γ i i')) =
      ab (j (x (Z.r γ i i'))) := fun γ hγ i i' => by
    obtain ⟨n, h1, h2⟩ := ((hx γ hγ).and (near_mem (N := N) h0 (hξ γ hγ i i'))).exists
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (j (rt (γ n) i i'))
    have h3 : x (Z.r γ i i') = rt (γ n) i i' := congrFun (congrFun h1 i) i'
    rw [h3, ← hs, hab]
    refine Ideal.Quotient.eq.2 ?_
    simpa using add_mem h2 (he _ (hγ n) i i' s hs)
  have key : ((Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ N (OE E))).comp ξ : Z.R.R →ₐ[OE E] C.R) = ab.comp (j.comp x) := by
    refine dense_ext (A := C) _ _ (hA.gen v₀) ?_
    rintro s (⟨γ, hγ, i, i', rfl⟩ | ⟨i, i', rfl⟩ | ⟨v, i, i', rfl⟩ | ⟨i, b, rfl⟩)
    · exact rr γ (fun n => (IntermediateField.fixingSubgroup_le hD.cm.le) (hγ n)) i i'
    · exact rr _ (fun _ => (D.c v₀).2) i i'
    · have h1 : x (Z.α v i i') = (1 : BlockMatrix₃ m Λ.R) i i' := congrFun (congrFun (hxα v) i) i'
      have h2 : ξ (Z.α v i i') = (1 : BlockMatrix₃ m (OE E)) i i' := congrFun (congrFun (hξα v) i) i'
      change Ideal.Quotient.mk (spanAlgebraMapPow ϖ N (OE E)) (ξ _) = ab (j (x _))
      rw [h1, h2, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · change Ideal.Quotient.mk (spanAlgebraMapPow ϖ N (OE E)) (ξ _) = ab (j (x _))
      rw [hxη, hξη]; simp
  intro r a ha
  have := AlgHom.congr_fun key r
  change Ideal.Quotient.mk (spanAlgebraMapPow ϖ N (OE E)) (ξ r) = ab (j (x r)) at this
  rw [← ha, hab] at this
  exact Ideal.Quotient.eq.1 this
end FramedDeformation.GlobalPatchedRing.NilpotentCoefficientSetting
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing
open FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃ FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra FramedDeformation.GlobalPatchedRing.NilpotentCoefficientSetting

theorem globalPatchedRing_of_poitouTate (h1 : ExistsPatchedRing) (h2 : PatchedRingGeneration) (h3 : PatchedRingTangent) (h4 : PatchedRingPoints) (h5 : Full) (hE : T.LiftingAlongPath) (hE' : T.PrimeDimensionBound)
    (hW : T.PoitouTateModPrimePow) : T.GaloisPointLifting := by
  intro l _ E m D ϖ b c N N₀ d q k D₀ R A Λ u j a₀ a₁ rt ε ex Q x₀ y₀ y₁ U Dn B η X z₀ β x σ hD hϖ hA hc hcN hN
    hP h0 hε hQ hβ hloc hT hC hI
  obtain ⟨W⟩ := h1 l E m q k D U ex Q (fun n => N₀ + n) hD fun n => (hQ n).1
  have PA := h2 l E m q k D U ex Q W hD hI.free
  have PB := h3 l E m q k D U ex Q (fun n => N₀ + n) W hD fun n => (hQ n).1
  have PC := h4 l E m q k D U ex Q W hD
  generalize W.pat = Z at PA PB PC
  have := hP.fin
  obtain ⟨ξ₀, r0, α0, η0⟩ := PB.ptO D.R' hD.lift hD.unr
  obtain ⟨ξ₁, r1, α1, η1⟩ := PB.ptO R hP.liftR hP.unrR
  obtain ⟨xx, rx, αx, ηx, hq⟩ := PB.ptL Λ rt hP.fin hP.lift hP.unr
  obtain ⟨n, hn⟩ := hq.exists
  have q1 := hW l N₀ D.F Λ.R (Omg m D.pol) _ ε D.T D.c q k (Q n) _ β (adjoint_cohomology_setting hD hP.lift hP.unr h0 hε)
    (taylorWiles_mono_baseField (hQ n).1) (inv_e hD hP.lift hP.unr (hQ n).1 ex) (hQ n).2
  have q2 := hn _ _ (qPrj_of_dvd hβ q1)
  have e0 := ends hD PA hϖ (N := N) (by omega) j a₀ xx ξ₀ rx αx ηx r0 α0 η0
    fun g hg i i' s hs => (hP.ends g hg i i' s hs).1
  have e1 := ends hD PA hϖ (N := N) (by omega) j a₁ xx ξ₁ rx αx ηx r1 α1 η1
    fun g hg i i' s hs => (hP.ends g hg i i' s hs).2
  have lx : xx.comp Z.f = x₀ := res_loc hD PA xx x₀ αx fun v g hg => by
    obtain ⟨_, h⟩ := (rx (fun _ => g) fun _ => framedPlace_decompositionGroup_le v hg).exists
    rw [h, (hloc v g hg).1]
  have l0 : ξ₀.comp Z.f = y₀ := res_loc (Λ := integersCompleteLocal E hD.fd) hD PA ξ₀ y₀ α0 fun v g hg => by
    refine (hloc v g hg).2.1.trans ?_
    exact Matrix.ext fun i i' => (lim_const (r0 (fun _ => g) (fun _ => framedPlace_decompositionGroup_le v hg) i i')).symm
  have l1 : ξ₁.comp Z.f = y₁ := res_loc (Λ := integersCompleteLocal E hD.fd) hD PA ξ₁ y₁ α1 fun v g hg => by
    refine (hloc v g hg).2.2.trans ?_
    exact Matrix.ext fun i i' => (lim_const (r1 (fun _ => g) (fun _ => framedPlace_decompositionGroup_le v hg) i i')).symm
  obtain ⟨Ω, ψ, ι, hΩ, hJ, hk, hdim, hη, hX⟩ := h5 l E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ hD PA PC hI r0 α0 η0
  have hp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  refine ⟨?_, fun hcount hσ hx p hp0 => ?_⟩
  · have up := (hE' l E ϖ b N d _ D.R₀ Z.R A u D.J Z.f Λ.R xx j ξ₀ a₀ _ hD.fd hϖ hN hA q2 e0 (l0 ▸ hT) hp hJ hk).2
    generalize (if D.pol then 0 else 1 : ℕ) = δ at hdim ⊢
    rw [mul_add, mul_one] at hdim
    generalize Nat.card (Omg m D.pol) * Nat.card (FramedPlace D.F D.T) = s at hdim ⊢
    by_contra hlt
    have := (hdim (D₀ + (s + Nat.card (Omg m D.pol)) - δ) (by omega)).trans up
    have : D₀ + (s + Nat.card (Omg m D.pol)) - δ + 1 ≤ d + (Nat.card (Omg m D.pol) + q * k) + 1 := by
      exact_mod_cast this
    omega
  · have lo := hdim (d + (Nat.card (Omg m D.pol) + q * k)) (by rw [mul_add, mul_one]; omega)
    have fin := hE l E ϖ b c N d _ D.R₀ Z.R A u D.J Z.f Λ.R xx j ξ₀ ξ₁ a₀ a₁ _ hD.fd hϖ hc hcN hN hA q2
      (fun r a h => ⟨e0 r a h, e1 r a h⟩) (l0 ▸ hT) (by rw [lx, l0, l1]; exact hC) hp hJ hk lo
    obtain ⟨s, hs⟩ := (mvPowerSeries_cnl_universal_property hD.fd (Fin (q * k)) Z.R).2
      (fun i => Z.η (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) fun i => PA.eta _ _
    have s1 : ψ.comp s = ι.comp σ := (mvPowerSeries_cnl_universal_property hD.fd (Fin (q * k)) Ω).1 _ _ fun i => by
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      change ψ (s _) = ι (σ _)
      rw [hs, hσ, Equiv.symm_apply_apply, hη]
    let cc : PS E (q * k) →ₐ[OE E] OE E :=
      { (MvPowerSeries.constantCoeff : PS E (q * k) →+* OE E) with
        commutes' := fun o => by simp [MvPowerSeries.algebraMap_apply] }
    have s2 : ξ₁.comp s = cc := (mvPowerSeries_cnl_universal_property hD.fd (Fin (q * k)) (integersCompleteLocal E hD.fd)).1 _ _ fun i => by
      change ξ₁ (s _) = MvPowerSeries.constantCoeff _
      rw [hs, η1, MvPowerSeries.constantCoeff_X]
    let τ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} → Z.R.R := fun γ => (Z.r γ.1).toBlocks₁₁.trace
    let s' : PS E (q * k) →+* Z.R.R := s.toRingHom
    have k1 : ψ (MvPolynomial.eval₂ s' τ p) = 0 := by
      have a1 := MvPolynomial.eval₂_comp_left (ψ : Z.R.R →+* Ω.R) s' τ p
      have a2 := MvPolynomial.eval₂_comp_left (ι : B.R →+* Ω.R) (σ : PS E (q * k) →+* B.R) (fun γ => X γ.1) p
      rw [hp0, map_zero] at a2
      refine a1.trans (Eq.trans ?_ a2.symm)
      congr 1
      · exact RingHom.ext fun t => AlgHom.congr_fun s1 t
      · exact funext fun γ => hX γ.1 γ.2
    have k2 : ξ₁ (MvPolynomial.eval₂ s' τ p) = 0 := fin k1
    have a1 := MvPolynomial.eval₂_comp_left (ξ₁ : Z.R.R →+* OE E) s' τ p
    refine Eq.trans ?_ (a1.symm.trans k2)
    congr 1
    · exact RingHom.ext fun t => (AlgHom.congr_fun s2 t).symm
    · funext γ
      have hγ : IsSequenceInSubgroup (Gal D.F) γ.1 := fun n =>
        (IntermediateField.fixingSubgroup_le hD.cm.le) ((hI.den n).1 (γ.2 n))
      refine lim_uniq (U := U) (u := fun n => (R (γ.1 n)).toBlocks₁₁.trace) (hx γ.1 γ.2) ?_
      change Tendsto _ _ (nhds ((ξ₁ (Z.r γ.1).toBlocks₁₁.trace : OE E) : Ql l))
      simp only [Matrix.trace, Matrix.diag, Matrix.toBlocks₁₁, Matrix.of_apply, map_sum]
      push_cast
      exact tendsto_finsetSum _ fun i _ => r1 γ.1 hγ _ _
end FramedDeformation.GlobalPatchedRing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing

noncomputable section
namespace FramedDeformation.PatchedFullnessStatements
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

def GaloisSequenceSubgroup₂ (D : GlobalLiftingData l E m) : Subgroup (ℕ → G) := Subgroup.pi Set.univ fun _ => Gal D.L
def cst (g : G) : ℕ → G := fun _ => g
def thC (D : GlobalLiftingData l E m) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) : GaloisSequenceSubgroup₂ D →* GaloisSequenceSubgroup₂ D where
  toFun γ := ⟨cst c₀ * γ.1 * (cst c₀)⁻¹, fun n _ => h _ (γ.2 n trivial)⟩
  map_one' := Subtype.ext (by funext n; simp [cst])
  map_mul' a b := Subtype.ext (by funext n; simp only [cst, Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul]; group)
def tP {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) {A : Type} [CommRing A] [Algebra (OE E) A] (φ : Z.R.R →ₐ[OE E] A) (γ : GaloisSequenceSubgroup₂ D) :
    BlockMatrix₃ m A := (Z.r γ.1).map φ
def valueAtConstant {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) {A : Type} [CommRing A] [Algebra (OE E) A] (c₀ : G) (φ : Z.R.R →ₐ[OE E] A) :
    BlockMatrix₃ m A := (Z.r (cst c₀)).map φ
def x0 (m : ℕ) (pol : Prop) (h : 0 < m) : Omg m pol := ⟨(true, ⟨0, h⟩, ⟨0, h⟩), fun _ => rfl⟩
abbrev ConjugationFrameVariables (m : ℕ) (pol : Prop) (h : 0 < m) (P : Type) : Type :=
  {x : Omg m pol // pol ∨ x ≠ x0 m pol h} ⊕ (P × Omg m pol)
def vg {A : Type} [Zero A] (m : ℕ) (pol : Prop) (h : 0 < m) {P : Type} (xs : ConjugationFrameVariables m pol h P → A) (x : Omg m pol) : A :=
  if hx : pol ∨ x ≠ x0 m pol h then xs (Sum.inl ⟨x, hx⟩) else 0

def ComplexConjugationStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → Gal D.L ≤ Gal D.F ∧
  Finite (FramedPlace D.F D.T) ∧ ∃ v₀ : InfinitePlace D.F, (D.c v₀ : G) ∉ Gal D.L ∧ (D.c v₀ : G) * D.c v₀ = 1 ∧
    ∀ g ∈ Gal D.L, (D.c v₀ : G) * g * (D.c v₀ : G)⁻¹ ∈ Gal D.L
def UltralimitExistsUnique : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (u : ℕ → OE E),
  FiniteDimensional ℚ_[l] E → (∃ x, IsUltrafilterLimit U u x) ∧ ∀ x y, IsUltrafilterLimit U u x → IsUltrafilterLimit U u y → x = y
def PatchedRingMapShape : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (Z : PatchedRingCoordinates D q k) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (A : Type)
  [CommRing A] [Algebra (OE E) A] (φ : Z.R.R →ₐ[OE E] A) (a' : GaloisSequenceSubgroup₂ D → A), Z.A U → Gal D.L ≤ Gal D.F →
  c₀ ∈ Gal D.F → c₀ ∉ Gal D.L → c₀ * c₀ = 1 → (D.pol → D.a c₀ = 1) →
  (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) → (∀ γ, a' γ = algebraMap (OE E) A (a γ.1)) →
  GRep D.pol (thC D c₀ h) a' (tP Z φ) (valueAtConstant Z c₀ φ)
def Seed : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (Z : PatchedRingCoordinates D q k) (ξ₀ : OPt Z.R), D.Ok →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξ₀ (Z.r γ i j))) →
  (∀ g ∈ Gal D.F, (Z.r (cst g)).map ξ₀ = D.R' g) ∧ Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) ∧
  HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) ∧
  ∀ (Dn : ℕ → Set G) (x : (ℕ → G) → OE E), TrLim U Dn D.R' x → ∀ γ, (∀ n, γ n ∈ Dn n) →
    IsSequenceInSubgroup (Gal D.F) γ → ξ₀ (Z.r γ).toBlocks₁₁.trace = x γ
def DilatedPointsGivePatchedPoints₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R) (ϖ : OE E) (ε : ℝ), D.Ok → Z.C U ex Q →
  AutIn D U ex Q Dn B η X z₀ D₀ →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξ₀ (Z.r γ i j))) → Unif ϖ → 0 < ε →
  ε < 1 → ∃ g₀ : B.R, g₀ ≠ 0 ∧ ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ (B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R),
    (∀ b, z₀ b = 0 → ι b ∈ spanAlgebraMapPow ϖ M B'.R) → ∀ w : Pt B', w (ι g₀) ≠ 0 → ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧
      (∀ i b, ψ (Z.η i b) = w (ι (η i b))) ∧ ψ.comp Z.f ∈ V D.R₀ D.J ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε ((Z.r γ).map ψ) ((Z.r γ).map ξ₀)) ∧
      ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = w (ι (X γ))
def CongruenceImpliesNear : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (ε : ℝ), FiniteDimensional ℚ_[l] E →
  Unif ϖ → 0 < ε → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∀ (B : CompleteNoetherianLocalAlgebra E) (w : Pt B) (ι κ : Type) (X : Matrix ι κ B.R)
    (Y : Matrix ι κ (OE E)), Cng (algebraMap _ B.R ϖ ^ K) X (Y.map (algebraMap _ _)) → Nr ε (X.map w) Y
def PointsDetectZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Ω : CompleteNoetherianLocalAlgebra E) (r g : Ω.R), FiniteDimensional ℚ_[l] E →
  IsDomain Ω.R → (l : Ω.R) ≠ 0 → g ≠ 0 → (∀ w : Pt Ω, w g ≠ 0 → w r = 0) → r = 0
def RigAt (pol : Prop) {Δ : Type} [Group Δ] (θ : Δ →* Δ) (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E))
    (sc : BlockMatrix₃ m (OE E)) (ε : ℝ) : Prop :=
  ∀ (t t' : Δ → BlockMatrix₃ m (Ql l)) (tc tc' : BlockMatrix₃ m (Ql l)), GRep pol θ (fun γ => (a γ : Ql l)) t tc →
    GRep pol θ (fun γ => (a γ : Ql l)) t' tc' → (∀ γ, Nr ε (t γ) (s γ) ∧ Nr ε (t' γ) (s γ)) → Nr ε tc sc →
    Nr ε tc' sc → (∀ γ, (t γ).toBlocks₁₁.trace = (t' γ).toBlocks₁₁.trace) →
    ∃ g : BlockMatrix₃ m (Ql l), IsIdentityComponentMultiplierOne pol g ∧ (∀ i j, ‖(g - 1) i j‖ < 1) ∧ (∀ γ, t' γ * g = g * t γ) ∧ tc' * g = g * tc
def Glue : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (ξ₀ : OPt Z.R) (ε : ℝ) (B' Ω : CompleteNoetherianLocalAlgebra E) (j : B'.R →ₐ[OE E] Ω.R) (ρ : GaloisSequenceSubgroup₂ D → BlockMatrix₃ m B'.R)
  (ρc : BlockMatrix₃ m B'.R) (g g' : BlockMatrix₃ m Ω.R) (α : FramedPlace D.F D.T → BlockMatrix₃ m Ω.R) (ηv : Fin q → Fin k → B'.R)
  (Xv : GaloisSequenceSubgroup₂ D → B'.R) (g₀ : B'.R), D.Ok → Z.A U → Z.C U ex Q → Gal D.L ≤ Gal D.F → c₀ ∈ Gal D.F → c₀ ∉ Gal D.L →
  c₀ * c₀ = 1 → (D.pol → D.a c₀ = 1) → (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) →
  RigAt D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) ε →
  GRep D.pol (thC D c₀ h) (fun γ => algebraMap _ B'.R (a γ.1)) ρ ρc →
  (∀ w : Pt B', (∀ γ, Nr ε ((ρ γ).map w) (tP Z ξ₀ γ)) ∧ Nr ε (ρc.map w) (valueAtConstant Z c₀ ξ₀)) →
  (∀ γ, (ρ γ).toBlocks₁₁.trace = Xv γ) →
  (∀ w : Pt B', w g₀ ≠ 0 → ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧ (∀ i b, ψ (Z.η i b) = w (ηv i b)) ∧
    ψ.comp Z.f ∈ V D.R₀ D.J ∧ (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε ((Z.r γ).map ψ) ((Z.r γ).map ξ₀)) ∧
    ∀ γ : GaloisSequenceSubgroup₂ D, ψ (Z.r γ.1).toBlocks₁₁.trace = w (Xv γ)) →
  IsIdentityComponentMultiplierOne D.pol g → IsIdentityComponentMultiplierOne D.pol g' → g * g' = 1 → g' * g = 1 →
  (∀ i j, (g - 1) i j ∈ maximalIdeal Ω.R ∧ (g' - 1) i j ∈ maximalIdeal Ω.R) →
  (∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal Ω.R) →
  ∀ w : Pt Ω, w (j g₀) ≠ 0 → ∃ ψ' : Pt Z.R, (∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ' = (g * (ρ γ).map j * g').map w) ∧
    (Z.r (cst c₀)).map ψ' = (g * ρc.map j * g').map w ∧ (∀ v, (Z.α v).map ψ' = (α v).map w) ∧
    (∀ i b, ψ' (Z.η i b) = w (j (ηv i b))) ∧ ψ'.comp Z.f ∈ V D.R₀ D.J
def Fib : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (hm : 0 < m) (B' Ω : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (z' : OPt B')
  (j : B'.R →ₐ[OE E] Ω.R) (y : OPt Ω) (xs : ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T) → Ω.R) (ρ : GaloisSequenceSubgroup₂ D → BlockMatrix₃ m B'.R)
  (ρc : BlockMatrix₃ m B'.R) (g g' : BlockMatrix₃ m Ω.R) (α : FramedPlace D.F D.T → BlockMatrix₃ m Ω.R) (ψ : Z.R.R →ₐ[OE E] Ω.R),
  CentraliserOverDomain → D.Ok → AutIn D U ex Q Dn B η X z₀ D₀ →
  (∀ v, (Z.α v).map ξ₀ = 1) → (∀ i b, ξ₀ (Z.η i b) = 0) →
  (∀ γ, (∀ n, γ n ∈ Dn n) → ξ₀ (Z.r γ).toBlocks₁₁.trace = z₀ (X γ)) →
  GRep D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) →
  Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) →
  z'.comp ι = z₀ → (∀ P : Ideal B'.R, P.IsPrime → P ≤ RingHom.ker z' → (RingHom.ker z₀).map ι ≤ P →
    P = RingHom.ker z') → y.comp j = z' → (∀ i, y (xs i) = 0) →
  RingHom.ker y ≤ (RingHom.ker z').map j ⊔ Ideal.span (Set.range xs) →
  (∀ γ, (ρ γ).map z' = tP Z ξ₀ γ) → ρc.map z' = valueAtConstant Z c₀ ξ₀ →
  IsIdentityComponentMultiplierOne D.pol g → g * g' = 1 → g' * g = 1 → (∀ x, blockCoordinate₂ D.pol (g - 1) x = vg m D.pol hm xs x) →
  (∀ v x, blockCoordinate₂ D.pol (α v - 1) x = xs (Sum.inr (v, x))) →
  (∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ = g * (ρ γ).map j * g') → (Z.r (cst c₀)).map ψ = g * ρc.map j * g' →
  (∀ v, (Z.α v).map ψ = α v) → (∀ i b, ψ (Z.η i b) = j (ι (η i b))) →
  (∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = j (ι (X γ))) →
  (OPt.pt y).comp ψ = OPt.pt ξ₀ →
  ∀ P : Ideal Ω.R, P.IsPrime → P ≤ RingHom.ker (OPt.pt y) →
    (RingHom.ker ((OPt.pt y).comp ψ)).map ψ ≤ P → P = RingHom.ker (OPt.pt y)
def ConjugationFrameVariableCount : Prop := ∀ (m : ℕ) (pol : Prop) (hm : 0 < m) (P : Type) [Fintype P],
  Fintype.card (ConjugationFrameVariables m pol hm P) + (if pol then 0 else 1) = Nat.card (Omg m pol) * (Nat.card P + 1)
def TrC : Prop := ∀ (m : ℕ) (pol : Prop) (A : Type) [CommRing A] (g g' M : BlockMatrix₃ m A), IsIdentityComponentMultiplierOne pol g →
  IsIdentityComponentMultiplierOne pol g' → g' * g = 1 → (g * M * g').toBlocks₁₁.trace = M.toBlocks₁₁.trace
end FramedDeformation.PatchedFullnessStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace FramedDeformation.PatchedFullnessProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

lemma trMap {A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B] (φ : F)
    (M : BlockMatrix₃ m A) : φ M.toBlocks₁₁.trace = (M.map φ).toBlocks₁₁.trace := by
  simp [Matrix.trace, Matrix.toBlocks₁₁, map_sum]

lemma conj_sequence_involutive (D : GlobalLiftingData l E m) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (hc : c₀ * c₀ = 1)
    (γ : GaloisSequenceSubgroup₂ D) : thC D c₀ h (thC D c₀ h γ) = γ := by
  have hi : c₀⁻¹ = c₀ := inv_eq_of_mul_eq_one_right hc
  apply Subtype.ext; funext n
  show c₀ * (c₀ * γ.1 n * c₀⁻¹) * c₀⁻¹ = γ.1 n
  rw [hi, ← mul_assoc, ← mul_assoc, hc, one_mul, mul_assoc, hc, mul_one]

lemma nrMono {ι κ : Type} {ε ε' : ℝ} (h : ε' ≤ ε) {X : Matrix ι κ (Ql l)} {Y : Matrix ι κ (OE E)}
    (hX : Nr ε' X Y) : Nr ε X Y := fun i j => (hX i j).trans h

lemma rigMono (pol : Prop) {Δ : Type} [Group Δ] (θ : Δ →* Δ) (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E))
    (sc : BlockMatrix₃ m (OE E)) {ε ε' : ℝ} (h : ε' ≤ ε) (hR : RigAt pol θ a s sc ε) : RigAt pol θ a s sc ε' :=
  fun t t' tc tc' h1 h2 h3 h4 h5 h6 => hR t t' tc tc' h1 h2
    (fun γ => ⟨nrMono h (h3 γ).1, nrMono h (h3 γ).2⟩) (nrMono h h4) (nrMono h h5) h6

lemma lNe (Ω : CompleteNoetherianLocalAlgebra E) (y : OPt Ω) : (l : Ω.R) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => ((y x : OE E) : Ql l)) h
  simp only [map_natCast, map_zero] at h1
  exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) (by exact_mod_cast h1)

lemma kerLe {A : Type} [CommRing A] [IsLocalRing A] {B F : Type} [CommRing B] [Nontrivial B] [FunLike F A B]
    [RingHomClass F A B] (f : F) :
    RingHom.ker f ≤ maximalIdeal A :=
  IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)

lemma ptKer (Ω : CompleteNoetherianLocalAlgebra E) (y : OPt Ω) : RingHom.ker (OPt.pt y) = RingHom.ker y := by
  ext x; simp only [RingHom.mem_ker, OPt.pt, AlgHom.comp_apply]
  constructor
  · intro h; exact Subtype.ext (by simpa using h)
  · intro h; simp [h]

lemma mapConj {A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B] (f : F)
    (g M g' : BlockMatrix₃ m A) : (g * M * g').map f = g.map f * M.map f * g'.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

lemma yConj (Ω B' : CompleteNoetherianLocalAlgebra E) (j : B'.R →ₐ[OE E] Ω.R) (y : OPt Ω) (g g' : BlockMatrix₃ m Ω.R) (M : BlockMatrix₃ m B'.R)
    (hg : g.map y = 1) (hg' : g'.map y = 1) : (g * M.map j * g').map y = M.map (y.comp j) := by
  rw [mapConj, hg, hg', one_mul, mul_one, Matrix.map_map]; rfl

lemma map_eq_one_of_sub_one_mem_ker (Ω : CompleteNoetherianLocalAlgebra E) (y : OPt Ω) (M : BlockMatrix₃ m Ω.R) (hM : ∀ i j, (M - 1) i j ∈ RingHom.ker y) :
    M.map y = 1 := by
  ext i j
  have := hM i j
  rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [Matrix.map_apply, this]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

set_option maxHeartbeats 1600000 in
theorem full (hCx : ComplexConjugationStatement) (hUL : UltralimitExistsUnique) (hGR : PatchedRingMapShape) (hSd : Seed) (hPB : DilatedPointsGivePatchedPoints₂) (hCN : CongruenceImpliesNear) (hPZ : PointsDetectZero)
    (hGl : Glue) (hFb : Fib) (hCV : ConjugationFrameVariableCount) (hTC : TrC) (hPG : PtGlue) (hCD : CopDom) (hCh : Chart)
    (hRG : BlockGroupRigidity) (hRp : BlockRepresentationFromTraces) (hCe : CentraliserOverDomain) (hInj : DilInj) (hFD : T.FibDim) : Full := by
  intro l _ E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ hOk hA hC hAI hξ hξα hξη
  have fd := hOk.fd
  have hm := hOk.pos
  obtain ⟨hLF, hPf, v₀, hc1, hc2, hc3⟩ := hCx l E m D hOk
  set c₀ : G := (D.c v₀ : G) with hc₀
  have hc0F : c₀ ∈ Gal D.F := (D.c v₀).2
  obtain ⟨ϖ, hϖ⟩ := (LocalLiftingRing.oEx l E fd).2.1
  choose a ha using fun γ : ℕ → G => (hUL l E U (fun n => D.a (γ n)) fd).1
  have hsym : D.pol → D.a c₀ = 1 := fun p => hOk.sym p v₀
  have hGRs := hGR l E m q k D U Z c₀ hc3 a (OE E) ξ₀ (fun γ => a γ.1) hA hLF hc0F hc1 hc2 hsym ha
    (fun γ => rfl)
  obtain ⟨hs1, hSp, hReg, hTr⟩ := hSd l E m q k D U Z ξ₀ hOk hξ
  obtain ⟨ε, hε, hRig⟩ := hRG l E m D.pol (GaloisSequenceSubgroup₂ D) (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀)
    fd hm hGRs hSp
  set ε₁ := min ε (1 / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁1 : ε₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hRig₁ : RigAt D.pol (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) ε₁ :=
    rigMono _ _ _ _ _ (min_le_left _ _) hRig
  obtain ⟨c, hRep⟩ := hRp l E m ϖ D.pol (GaloisSequenceSubgroup₂ D) (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) fd
    hϖ hm (conj_sequence_involutive D c₀ hc3 hc2) hGRs hSp hReg
  obtain ⟨K₀, hK⟩ := hCN l E ϖ ε₁ fd hϖ hε₁0
  obtain ⟨g₀, hg₀, M₀, hM⟩ := hPB l E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ ϖ ε₁ hOk hC hAI hξ hϖ hε₁0 hε₁1
  obtain ⟨B', ι, z', hB'd, hz'ι, hιinj, hB'dim, hιM, hiso'⟩ := hInj l E ϖ B z₀ D₀ (M₀ + c + K₀) fd hϖ
    hAI.dom hAI.dim
  have hPts := hM (M₀ + c + K₀) (by omega) B' ι hιM
  have hap : ∀ γ : GaloisSequenceSubgroup₂ D, ∃ γ' : ℕ → G, (∀ n, γ' n ∈ Dn n) ∧ Z.r γ' = Z.r γ.1 ∧
      ((∀ n, γ.1 n ∈ Dn n) → γ' = γ.1) := by
    intro γ
    by_cases hγ : ∀ n, γ.1 n ∈ Dn n
    · exact ⟨γ.1, hγ, rfl, fun _ => rfl⟩
    · obtain ⟨γ', h1, h2⟩ := hA.denseApproximation Dn hAI.den γ.1 (fun n => γ.2 n trivial)
      exact ⟨γ', h1, h2, fun h => absurd h hγ⟩
  choose γ' hγ'D hγ'r hγ'e using hap
  have hDnF : ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.F) γ :=
    fun γ hγ n => hLF ((hAI.den n).1 (hγ n))
  have htrξ : ∀ γ, (∀ n, γ n ∈ Dn n) → ξ₀ (Z.r γ).toBlocks₁₁.trace = z₀ (X γ) :=
    fun γ hγ => hTr Dn (fun γ => z₀ (X γ)) hAI.seed γ hγ (hDnF γ hγ)
  let Xv : GaloisSequenceSubgroup₂ D → B'.R := fun γ => ι (X (γ' γ))
  have hPts' : ∀ w : Pt B', w (ι g₀) ≠ 0 → ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧
      (∀ i b, ψ (Z.η i b) = w (ι (η i b))) ∧ ψ.comp Z.f ∈ V D.R₀ D.J ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₁ ((Z.r γ).map ψ) ((Z.r γ).map ξ₀)) ∧
      ∀ γ : GaloisSequenceSubgroup₂ D, ψ (Z.r γ.1).toBlocks₁₁.trace = w (Xv γ) := by
    intro w hw
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hPts w hw
    refine ⟨ψ, h1, h2, h3, h4, fun γ => ?_⟩
    rw [← hγ'r γ]; exact h5 _ (hγ'D γ)
  have hXv : ∀ γ : GaloisSequenceSubgroup₂ D, z' (Xv γ) = (tP Z ξ₀ γ).toBlocks₁₁.trace ∧
      Xv γ - algebraMap _ _ (tP Z ξ₀ γ).toBlocks₁₁.trace ∈ spanAlgebraMapPow ϖ (M₀ + c + K₀) B'.R := by
    intro γ
    have e1 : (tP Z ξ₀ γ).toBlocks₁₁.trace = z₀ (X (γ' γ)) := by
      rw [← htrξ _ (hγ'D γ), hγ'r γ, trMap ξ₀]; rfl
    rw [e1]
    refine ⟨by rw [← hz'ι]; rfl, ?_⟩
    have : Xv γ - algebraMap _ _ (z₀ (X (γ' γ))) = ι (X (γ' γ) - algebraMap _ _ (z₀ (X (γ' γ)))) := by
      rw [map_sub, AlgHom.commutes]
    rw [this]; apply hιM; simp
  have hg₀' : ι g₀ ≠ 0 := fun h => hg₀ (hιinj (by rw [h, map_zero]))
  obtain ⟨ρ, ρc, hGRρ, hρcz, hρcC, hρ⟩ := hRep B' z' Xv (ι g₀) (M₀ + c + K₀) (by omega) hB'd hg₀' hXv
    (fun w hw => by
      obtain ⟨ψ, -, -, -, -, h5⟩ := hPts' w hw
      refine ⟨tP Z ψ, valueAtConstant Z c₀ ψ, hGR l E m q k D U Z c₀ hc3 a (Ql l) ψ (fun γ => (a γ.1 : Ql l)) hA hLF
        hc0F hc1 hc2 hsym ha (fun γ => rfl), fun γ => ?_⟩
      rw [← h5 γ, trMap ψ]; rfl)
  have hnear : ∀ w : Pt B', (∀ γ, Nr ε₁ ((ρ γ).map w) (tP Z ξ₀ γ)) ∧ Nr ε₁ (ρc.map w) (valueAtConstant Z c₀ ξ₀) :=
    fun w => ⟨fun γ => hK (M₀ + c + K₀ - c) (by omega) B' w _ _ (ρ γ) (tP Z ξ₀ γ) (hρ γ).2.2,
      hK _ (by omega) B' w _ _ ρc (valueAtConstant Z c₀ ξ₀) hρcC⟩
  haveI : Fintype (FramedPlace D.F D.T) := @Fintype.ofFinite _ hPf
  obtain ⟨Ω, j, xs, y, hΩd, hjinj, hΩdim, hxm, hyj, hyx, hker⟩ :=
    hCD l E B' z' (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T)) D₀ fd hB'd hB'dim
  have hvm : ∀ x, vg m D.pol hm xs x ∈ maximalIdeal Ω.R := by
    intro x; unfold vg; split_ifs
    exacts [hxm _, zero_mem _]
  obtain ⟨g, g', hg, hg', hgg', hg'g, hcrd, hgI⟩ := hCh m D.pol Ω.R (vg m D.pol hm xs) hvm
  choose α α' hα1 hα2 hα3 hα4 hα5 hα6 using
    fun v : FramedPlace D.F D.T => hCh m D.pol Ω.R (fun x => xs (Sum.inr (v, x))) (fun x => hxm _)
  have hgm : ∀ i j, (g - 1) i j ∈ maximalIdeal Ω.R ∧ (g' - 1) i j ∈ maximalIdeal Ω.R := hgI _ le_rfl hvm
  have hαm : ∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal Ω.R :=
    fun v => ⟨hα1 v, fun i j => (hα6 v _ le_rfl (fun x => hxm _) i j).1⟩
  have hLPolynomialBoundOfNewton := hGl l E m q k D U ex Q Z c₀ hc3 a ξ₀ ε₁ B' Ω j ρ ρc g g' α (fun i b => ι (η i b)) Xv (ι g₀)
    hOk hA hC hLF hc0F hc1 hc2 hsym ha hRig₁ hGRρ hnear (fun γ => (hρ γ).2.1) hPts' hg hg' hgg' hg'g hgm hαm
  let I := (GaloisSequenceSubgroup₂ D × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕
    (FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ (Fin q × Fin k)
  let yI : I → Z.R.R := Sum.elim (fun p => Z.r p.1.1 p.2.1 p.2.2) (Sum.elim (fun p => Z.r (cst c₀) p.1 p.2)
    (Sum.elim (fun p => Z.α p.1 p.2.1 p.2.2) (fun p => Z.η p.1 p.2)))
  let vI : I → Ω.R := Sum.elim (fun p => (g * (ρ p.1).map j * g') p.2.1 p.2.2)
    (Sum.elim (fun p => (g * ρc.map j * g') p.1 p.2)
    (Sum.elim (fun p => α p.1 p.2.1 p.2.2) (fun p => j (ι (η p.1 p.2)))))
  have hG0 : j (ι g₀) ≠ 0 := fun h => hg₀' (hjinj (by rw [h, map_zero]))
  have hgen : ∀ (r : Z.R.R) (K : ℕ), ∃ b ∈ Algebra.adjoin (OE E) (Set.range yI),
      r - b ∈ maximalIdeal Z.R.R ^ K := by
    intro r K
    obtain ⟨b, hb, hrb⟩ := hA.gen v₀ r K
    refine ⟨b, Algebra.adjoin_mono ?_ hb, hrb⟩
    rintro x (⟨γ, hγ, i, j', rfl⟩ | ⟨i, j', rfl⟩ | ⟨v, i, j', rfl⟩ | ⟨i, b', rfl⟩)
    · exact ⟨Sum.inl (⟨γ, fun n _ => hγ n⟩, i, j'), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (i, j')), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (v, i, j'))), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (i, b'))), rfl⟩
  have hagr : ∀ w : Pt Ω, w (j (ι g₀)) ≠ 0 → ∃ ψ' : Pt Z.R, (∀ i, ψ' (yI i) = w (vI i)) ∧
      ψ'.comp Z.f ∈ V D.R₀ D.J := by
    intro w hw
    obtain ⟨ψ', h1, h2, h3, h4, h5⟩ := hLPolynomialBoundOfNewton w hw
    refine ⟨ψ', ?_, h5⟩
    rintro (⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩)
    · exact congrFun (congrFun (h1 γ) i) j'
    · exact congrFun (congrFun h2 i) j'
    · exact congrFun (congrFun (h3 v) i) j'
    · exact h4 i b'
  obtain ⟨ψ, hψv, hψl⟩ := hPG l E Z.R Ω I yI vI (j (ι g₀)) fd hΩd (lNe Ω y) hG0 hgen
    (fun w hw => (hagr w hw).imp fun _ h => h.1)
  have hψr : ∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ = g * (ρ γ).map j * g' := fun γ => by
    ext i j'; exact hψv (Sum.inl (γ, i, j'))
  have hψc : (Z.r (cst c₀)).map ψ = g * ρc.map j * g' := by
    ext i j'; exact hψv (Sum.inr (Sum.inl (i, j')))
  have hψα : ∀ v, (Z.α v).map ψ = α v := fun v => by
    ext i j'; exact hψv (Sum.inr (Sum.inr (Sum.inl (v, i, j'))))
  have hψη : ∀ i b, ψ (Z.η i b) = j (ι (η i b)) := fun i b => hψv (Sum.inr (Sum.inr (Sum.inr (i, b))))
  have hψtr : ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = j (ι (X γ)) := by
    intro γ hγ
    have hγL : γ ∈ GaloisSequenceSubgroup₂ D := fun n _ => (hAI.den n).1 (hγ n)
    rw [trMap ψ, show (Z.r γ).map ψ = _ from hψr ⟨γ, hγL⟩, hTC m D.pol Ω.R g g' _ hg hg' hg'g, ← trMap j,
      (hρ _).2.1]
    show j (ι (X (γ' ⟨γ, hγL⟩))) = _
    rw [hγ'e _ hγ]
  have hyker : RingHom.ker y ≤ maximalIdeal Ω.R := kerLe y
  have hgI' := hgI (RingHom.ker y) hyker (fun x => by
    unfold vg; split_ifs
    exacts [hyx _, zero_mem _])
  have hg1 : g.map y = 1 := map_eq_one_of_sub_one_mem_ker Ω y g fun i j' => (hgI' i j').1
  have hg'1 : g'.map y = 1 := map_eq_one_of_sub_one_mem_ker Ω y g' fun i j' => (hgI' i j').2
  have hα1' : ∀ v, (α v).map y = 1 := fun v =>
    map_eq_one_of_sub_one_mem_ker Ω y (α v) fun i j' => (hα6 v (RingHom.ker y) hyker (fun x => hyx _) i j').1
  have hyψ : (OPt.pt y).comp ψ = OPt.pt ξ₀ := by
    apply hψl
    rintro (⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩)
    · have e := yConj Ω B' j y g g' (ρ γ) hg1 hg'1
      rw [hyj, (hρ γ).1] at e
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun e i) j').symm
    · have e := yConj Ω B' j y g g' ρc hg1 hg'1
      rw [hyj, hρcz] at e
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun e i) j').symm
    · have e1 := congrFun (congrFun (hα1' v) i) j'
      have e2 := congrFun (congrFun (hξα v) i) j'
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (e2.trans e1.symm)
    · have e : y (j (ι (η i b'))) = z₀ (η i b') := by rw [← hz'ι, ← hyj]; rfl
      have e2 : ξ₀ (Z.η i b') = y (j (ι (η i b'))) := by rw [e, hAI.eta, hξη]
      exact congrArg (Algebra.ofId (OE E) (Ql l)) e2
  have hJ : D.J.map Z.f ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]; intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    apply hPZ l E Ω (ψ (Z.f r)) (j (ι g₀)) fd hΩd (lNe Ω y) hG0
    intro w hw
    obtain ⟨ψ', h1, h2⟩ := hagr w hw
    have e := hψl w ψ' h1
    have : w (ψ (Z.f r)) = ψ' (Z.f r) := by rw [← e]; rfl
    rw [this]; exact RingHom.mem_ker.1 (h2 hr)
  have hkξ : RingHom.ker ψ ≤ RingHom.ker ξ₀ := by
    intro x hx
    rw [← ptKer Z.R ξ₀, RingHom.mem_ker, ← hyψ, AlgHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  have hFib := hFb l E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ c₀ hc3 a hm B' Ω ι z' j y xs ρ ρc g g' α ψ hCe hOk
    hAI hξα hξη htrξ hGRs hSp hz'ι hiso' hyj hyx hker (fun γ => (hρ γ).1) hρcz hg hgg' hg'g hcrd
    (fun v x => hα5 v x) hψr hψc hψα hψη hψtr hyψ
  have hdim := hFD l E Z.R Ω ψ (OPt.pt y) (D₀ + Fintype.card (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T))) fd hΩd hΩdim
    hFib
  refine ⟨Ω, ψ, j.comp ι, hΩd, hJ, hkξ, fun D₁ hD₁ => le_trans ?_ hdim, hψη, fun γ hγ => hψtr γ hγ⟩
  have hcard := hCV m D.pol hm (FramedPlace D.F D.T)
  have : D₁ + 1 ≤ D₀ + Fintype.card (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T)) + 1 := by
    generalize Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) = N at hD₁ hcard
    split_ifs at hD₁ hcard <;> omega
  exact_mod_cast this
end FramedDeformation.PatchedFullnessProof
end
end
section

open scoped Matrix
open FramedDeformation.PatchedFullnessStatements

namespace FramedDeformation.PatchedFullnessTrace

theorem trC : TrC := by
  intro m pol A _ g g' M hg hg' h
  obtain ⟨a, b, rfl⟩ : ∃ a b, g = Matrix.fromBlocks a 0 0 b :=
    ⟨g.toBlocks₁₁, g.toBlocks₂₂, (Matrix.fromBlocks_toBlocks g).symm.trans (by rw [hg.1, hg.2.1])⟩
  obtain ⟨a', b', rfl⟩ : ∃ a b, g' = Matrix.fromBlocks a 0 0 b :=
    ⟨g'.toBlocks₁₁, g'.toBlocks₂₂, (Matrix.fromBlocks_toBlocks g').symm.trans (by rw [hg'.1, hg'.2.1])⟩
  have h1 : a' * a = 1 := by
    have := congrArg Matrix.toBlocks₁₁ h
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₁₁] at this
    simpa using this
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]

end FramedDeformation.PatchedFullnessTrace
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing

noncomputable section
namespace FramedDeformation.PatchedFullnessStatements
open FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃

theorem tangentCount_holds : ComplexConjugationStatement := fun l _ E m D hD => by
  have : NumberField D.F := { to_finiteDimensional := hD.cm.tr.1 }
  have hle : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_le hD.cm.le
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace D.F) := inferInstance
  obtain ⟨φ, -, hφ⟩ := hD.conj v₀
  have hn : (D.c v₀ : G) ∉ Gal D.L := hD.cm.cx _ ⟨φ, hφ⟩
  have hF := (D.c v₀).2
  refine ⟨hle, inferInstance, v₀, hn, ?_, fun g hg => ?_⟩
  · ext x
    refine φ.injective ?_
    change φ ((D.c v₀ : G) ((D.c v₀ : G) x)) = φ x
    rw [hφ, hφ]; simp
  · refine hD.cm.two _ (mul_mem hF (hle hg)) _ (inv_mem hF) (fun h => hn ?_) fun h => hn ?_
    · simpa using mul_mem h (inv_mem hg)
    · simpa using inv_mem h

theorem patchedRingMapShape_holds : PatchedRingMapShape := by
  intro l _ E m q k D U Z c₀ h a A _ _ φ a' hA hle hF hn hsq ha1 ha ha'
  have J : (SplitSymmetricForm m Z.R.R).map φ = SplitSymmetricForm m A := by
    ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite φ]
  have iL : ∀ γ : GaloisSequenceSubgroup₂ D, IsSequenceInSubgroup (Gal D.L) γ.1 := fun γ n => γ.2 n trivial
  have iF : ∀ γ : GaloisSequenceSubgroup₂ D, IsSequenceInSubgroup (Gal D.F) γ.1 := fun γ n => hle (iL γ n)
  have cF : IsSequenceInSubgroup (Gal D.F) (cst c₀) := fun _ => hF
  have one : (1 : BlockMatrix₃ m Z.R.R).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  have orth : D.pol → ∀ γ x, IsSequenceInSubgroup (Gal D.F) γ → IsUltrafilterLimit U (fun n => D.a (γ n)) x →
      (Z.r γ).map φ * SplitSymmetricForm m A * ((Z.r γ).map φ)ᵀ = algebraMap (OE E) A x • SplitSymmetricForm m A := fun hp γ x hγ hx => by
    have := congrArg (fun X : BlockMatrix₃ m Z.R.R => X.map φ) (hA.orth hp γ x hγ hx)
    simp only [Matrix.map_mul, J] at this
    rw [Matrix.transpose_map] at this
    rw [this]; ext i j; rw [← J]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes]
  refine ⟨fun γ γ' => ?_, ?_, fun γ => ?_, ?_, ?_, fun γ => ?_, fun hp => ⟨fun γ => ?_, ?_⟩⟩
  · unfold tP
    rw [Subgroup.coe_mul, hA.mul _ _ (iF γ) (iF γ')]; exact Matrix.map_mul
  · unfold tP
    rw [Subgroup.coe_one, hA.one, one]
  · obtain ⟨h1, h2⟩ := hA.ev _ (iL γ)
    constructor <;> ext i j
    · simpa [Matrix.toBlocks₁₂, tP] using congrArg φ (congrFun (congrFun h1 i) j)
    · simpa [Matrix.toBlocks₂₁, tP] using congrArg φ (congrFun (congrFun h2 i) j)
  · obtain ⟨h1, h2⟩ := hA.od _ cF fun _ => hn
    constructor <;> ext i j
    · simpa [Matrix.toBlocks₁₁, valueAtConstant] using congrArg φ (congrFun (congrFun h1 i) j)
    · simpa [Matrix.toBlocks₂₂, valueAtConstant] using congrArg φ (congrFun (congrFun h2 i) j)
  · unfold valueAtConstant
    rw [← Matrix.map_mul, ← hA.mul _ _ cF cF, show cst c₀ * cst c₀ = 1 from funext fun _ => hsq, hA.one, one]
  · unfold valueAtConstant tP
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← hA.mul _ _ cF (iF γ), ← hA.mul _ _ (iF _) cF]
    congr 2
    change _ = cst c₀ * γ.1 * (cst c₀)⁻¹ * cst c₀
    group
  · rw [ha']; exact orth hp _ _ (iF γ) (ha _)
  · have := orth hp (cst c₀) 1 cF (by
      change IsUltrafilterLimit U (fun _ => D.a c₀) 1
      rw [ha1 hp]; exact tendsto_const_nhds)
    rwa [map_one, one_smul] at this

theorem seed_holds : Seed := by
  intro l _ E m q k D U Z ξ₀ hD hr
  have hle : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_le hD.cm.le
  have c : ∀ g ∈ Gal D.F, (Z.r (cst g)).map ξ₀ = D.R' g := fun g hg =>
    Matrix.ext fun i j => lim_const (u := D.R' g i j) (hr (cst g) (fun _ => hg) i j)
  refine ⟨c, ?_, ?_, fun Dn x hx γ hγ hF => ?_⟩
  · refine top_le_iff.1 (hD.irr ▸ Submodule.span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨cst g, fun _ _ => hg⟩, by simp only [tP]; rw [c g (hle hg)]⟩
  · obtain ⟨g, hg, t, h1, h2⟩ := hD.reg
    exact ⟨⟨cst g, fun _ _ => hg⟩, t, h1, by simp only [tP]; rw [c g (hle hg)]; exact h2⟩
  · refine (lim_uniq (U := U) (u := fun n => (D.R' (γ n)).toBlocks₁₁.trace) (hx γ hγ) ?_).symm
    change Tendsto _ _ (nhds ((ξ₀ (Z.r γ).toBlocks₁₁.trace : OE E) : Ql l))
    simp only [Matrix.trace, Matrix.diag, Matrix.toBlocks₁₁, Matrix.of_apply, map_sum]
    push_cast
    exact tendsto_finsetSum _ fun i _ => hr γ hF _ _
end FramedDeformation.PatchedFullnessStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing

noncomputable section
namespace FramedDeformation.PatchedFullnessStatements
open FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃

theorem pointsDetectZero_holds : PointsDetectZero := fun l _ E Ω r g fd hΩ hl hg h => by
  by_contra hr
  obtain ⟨x, -, hx⟩ := (LocalLiftingRing.dens l E Ω fd).1 ⊥ Ideal.isPrime_bot (fun e => hl (Ideal.mem_bot.1 e)) (r * g)
    fun e => mul_ne_zero hr hg (Ideal.mem_bot.1 e)
  rw [map_mul] at hx
  exact left_ne_zero_of_mul hx (h x (right_ne_zero_of_mul hx))

theorem nrm {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) : ∃ c : ℝ, c < 1 ∧ ∀ (N : ℕ) (o : OE E),
    o ∈ maximalIdeal (OE E) ^ N → ‖(o : Ql l)‖ ≤ c ^ N := by
  obtain ⟨ϖ, -, h1, h2⟩ := unif fd
  refine ⟨‖(ϖ : Ql l)‖, h1, fun N o ho => ?_⟩
  have : maximalIdeal (OE E) ≤ Ideal.span {ϖ} := fun x hx => Ideal.mem_span_singleton.2 (h2 x (mem_lam.1 hx))
  have h3 := Ideal.pow_right_mono this N ho
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  obtain ⟨c, rfl⟩ := h3
  rw [Subring.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (nle c)

theorem uLm_holds : UltralimitExistsUnique := fun l _ E U u fd => by
  refine ⟨?_, fun x y => lim_uniq⟩
  have H : ∃ L : OE E, ∀ n, ∀ᶠ i in (U : Filter ℕ), L - u i ∈ maximalIdeal (OE E) ^ n :=
    FramedDeformation.UltrafilterLimit.exists_ultrafilter_adic_limit fd (integersCompleteLocal E fd) U u
  obtain ⟨L, hL⟩ := H
  obtain ⟨c, hc, hb⟩ := nrm fd
  refine ⟨L, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc
  filter_upwards [hL N] with i hi
  rw [dist_comm, dist_eq_norm]
  have h1 := hb N _ hi
  rw [AddSubgroupClass.coe_sub] at h1
  exact lt_of_le_of_lt h1 hN

theorem small {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (h : Unif ϖ) {ε : ℝ}
    (hε : 0 < ε) : ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∀ (B : CompleteNoetherianLocalAlgebra E) (w : Pt B) (b : B.R), algebraMap _ B.R ϖ ^ K ∣ b →
      ‖w b‖ ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h.1
  refine ⟨N, fun K hK B w b ⟨c, hc⟩ => ?_⟩
  rw [hc, map_mul, map_pow, AlgHom.commutes, norm_mul, norm_pow]
  have h1 := (LocalLiftingRing.ptInt l E B w fd).1 c
  have h2 : ‖(ϖ : Ql l)‖ ^ K ≤ ‖(ϖ : Ql l)‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) h.1.le hK
  exact (mul_le_of_le_one_right (by positivity) h1).trans (h2.trans hN.le)

theorem congruenceImpliesNear_holds : CongruenceImpliesNear := fun l _ E ϖ ε fd h hε => by
  obtain ⟨K₀, H⟩ := small fd h hε
  refine ⟨K₀, fun K hK B w ι κ X Y hc i j => ?_⟩
  have := H K hK B w _ (hc i j)
  rwa [map_sub, Matrix.map_apply, AlgHom.commutes] at this

theorem dilatedPointsGivePatchedPoints_holds : DilatedPointsGivePatchedPoints₂ := by
  intro l _ E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ ϖ ε hD hC hI hr hϖ h0 h1
  obtain ⟨g, hg, H⟩ := hI.gal
  obtain ⟨ε', hε', H⟩ := H ε h0
  obtain ⟨M₀, hM⟩ := small hD.fd hϖ (lt_min hε' (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨g, hg, M₀, fun M hMM B' ι hι w hw => ?_⟩
  have sm : ∀ s, z₀ s = 0 → ‖w (ι s)‖ ≤ min ε' (1 / 2) := fun s hs =>
    hM M hMM B' w _ (Ideal.mem_span_singleton.1 (hι s hs))
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hC.ptG Dn ε _ _ h1
    (fun i b => lt_of_le_of_lt ((sm _ (hI.eta i b)).trans (min_le_right _ _)) (by norm_num))
    (H (w.comp ι) (fun s hs => (sm s hs).trans (min_le_left _ _)) hw)
  exact ⟨ψ, a1, a2, a3, fun γ hγ i j => a4 γ hγ i j _ (hr γ hγ i j),
    fun γ hγ => a5 γ hγ fun n => (hI.den n).1 (hγ n)⟩

theorem conjugationFrameVariableCount_holds : ConjugationFrameVariableCount := fun m pol hm P _ => by
  rw [Fintype.card_sum, Fintype.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_add, mul_one,
    mul_comm (Fintype.card P)]
  have : Fintype.card {x : Omg m pol // pol ∨ x ≠ x0 m pol hm} + (if pol then 0 else 1) =
      Fintype.card (Omg m pol) := by
    by_cases hp : pol
    · simp [hp]
    · have : Nonempty (Omg m pol) := ⟨x0 m pol hm⟩
      have := Fintype.card_pos (α := Omg m pol)
      rw [if_neg hp, Fintype.card_congr (Equiv.subtypeEquivRight (q := fun x => ¬ x = x0 m pol hm) fun x => by
        simp [hp]), Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
  omega
end FramedDeformation.PatchedFullnessStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PatchedRingSurjection
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem surj_of {P Rn : CompleteNoetherianLocalAlgebra E} {h : ℕ} (x : Fin h → P.R) (t : Fin h → Rn.R) (π : P.R →ₐ[OE E] Rn.R)
    (hx : ∀ i, x i ∈ maximalIdeal P.R) (ht : ∀ i, π (x i) = t i)
    (hm : maximalIdeal Rn.R = Ideal.span (Set.range t) ⊔ PolarisedDeformation.lam Rn) : Function.Surjective π := by
  refine PolarisedDeformation.ca1.surj_hom π ?_
  rw [hm]
  refine sup_le ((Ideal.span_le).2 ?_) ((Ideal.span_le).2 ?_)
  · rintro _ ⟨i, rfl⟩
    rw [← ht i]
    exact Ideal.mem_map_of_mem _ (hx i)
  · rintro _ ⟨o, ho, rfl⟩
    rw [← π.commutes o]
    exact Ideal.mem_map_of_mem _ (P.lam o ho)

end FramedDeformation.GlobalPatchedRing.PatchedRingSurjection

namespace FramedDeformation.GlobalPatchedRing
theorem existsPatchedRing_holds (hG : ExistsUniversalFramedLift) : ExistsPatchedRing := by
  intro l _ E m q k D U ex Q N hD hQ
  have fd := hD.fd
  obtain ⟨h, hh⟩ := hG l E m q k D ex hD
  choose R r α η t f hglb hcls hmax hgen using fun n => hh (N n) (Q n) (hQ n)
  obtain ⟨⟨P, fP, x, hP⟩, -⟩ := PolarisedDeformation.C.cop l E Unit (fun _ => D.R₀) h fd
  have ht : ∀ n i, t n i ∈ maximalIdeal (R n).R := fun n i =>
    (hmax n).ge (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  choose π hπ using fun n => (hP.up (R n) (fun _ => f n) (t n) (ht n)).exists
  have hs : ∀ n, Function.Surjective (π n) := fun n =>
    PatchedRingSurjection.surj_of x (t n) (π n) hP.mem (hπ n).2 (hmax n)
  obtain ⟨⟨Rl, L, hL⟩, -⟩ := FramedDeformation.uLimEx_holds l E U P R π fd hs
  let W : Raw D U ex Q :=
    { P := P
      f₀ := fP ()
      Rn := R
      π := π
      r := r
      α := α
      η := η
      R := Rl
      L := L
      π₀ := L.comp (Pi.algHom (OE E) (fun n => (R n).R) π)
      hπ := fun _ => rfl
      glb := hglb
      cls := fun n => by rw [(hπ n).1 ()]; exact hcls n
      gen := hgen
      lim := hL
      mem := fun n i => ⟨((hQ n).frob i).1, ((hQ n).tame i).1.2⟩ }
  exact ⟨W⟩
end FramedDeformation.GlobalPatchedRing
end
end
