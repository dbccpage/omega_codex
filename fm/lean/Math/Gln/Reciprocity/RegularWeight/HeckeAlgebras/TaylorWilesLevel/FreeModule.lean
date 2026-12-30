import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.AdjugateRankOne
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.PseudoDivision
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.ComplexConjugations
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
section

open Polynomial Finset

namespace FramedDeformation.TracePowEqPowerSum

theorem roots_split {L : Type} [Field L] {m : ℕ} (c : Fin m → L) :
    (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map c), Multiset.map_map]; rfl

theorem sums_eq {L : Type} [Field L] {m : ℕ} (a b : Fin m → L)
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (b i))) (n : ℕ) : ∑ i, a i ^ n = ∑ i, b i ^ n := by
  have hm : Finset.univ.val.map a = Finset.univ.val.map b := by rw [← roots_split a, ← roots_split b, h]
  have e : ∀ c : Fin m → L, ∑ i, c i ^ n = ((Finset.univ.val.map c).map (· ^ n)).sum := fun c => by
    rw [Multiset.map_map]; rfl
  rw [e a, e b, hm]

theorem tr_pow_closed {L : Type} [Field L] [IsAlgClosed L] {m : ℕ} (M : Matrix (Fin m) (Fin m) L)
    (s : Fin m → L) (h : M.charpoly = ∏ i, (X - C (s i))) (n : ℕ) : (M ^ n).trace = ∑ i, s i ^ n := by
  obtain ⟨P, hT⟩ := TameTaylorWilesSystems.PowerSumTriangular.tri m M
  rw [TameTaylorWilesSystems.PowerSumTriangular.trace_pow_eq_sum_of_conj_upperTriangular P M hT n]
  apply sums_eq
  rw [← Matrix.charpoly_of_isUpperTriangular _ hT, ← h, TameTaylorWilesSystems.PowerSumTriangular.conjugation₂, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, TameTaylorWilesSystems.PowerSumTriangular.coe_inv_mul_coe_GL, Matrix.one_mul]

theorem tr_pow (K : Type) [Field K] {m : ℕ} (B : Matrix (Fin m) (Fin m) K) (t : Fin m → K)
    (h : B.charpoly = ∏ i, (X - C (t i))) (n : ℕ) : (B ^ n).trace = ∑ i, t i ^ n := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have h1 : algebraMap K (AlgebraicClosure K) (B ^ n).trace =
      ((B.map (algebraMap K (AlgebraicClosure K))) ^ n).trace := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    simp [Matrix.trace, map_sum]
  rw [h1, map_sum]
  simp only [map_pow]
  apply tr_pow_closed
  rw [Matrix.charpoly_map, h, Polynomial.map_prod]
  simp

end FramedDeformation.TracePowEqPowerSum
end
section

open Polynomial

namespace FramedDeformation.HankelDiscriminant

theorem hankel_trace_pow_eq_vandermonde_transpose_mul (K : Type) [Field K] (m : ℕ) (B : Matrix (Fin m) (Fin m) K) (t : Fin m → K)
    (h : B.charpoly = ∏ i, (X - C (t i))) :
    FramedDeformation.PseudoRepStatements.hankelMatrix m (fun n => (B ^ n).trace) =
      (Matrix.vandermonde t).transpose * Matrix.vandermonde t := by
  ext a b
  simp only [FramedDeformation.PseudoRepStatements.hankelMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vandermonde_apply]
  rw [FramedDeformation.TracePowEqPowerSum.tr_pow K B t h]
  simp only [pow_add]

end FramedDeformation.HankelDiscriminant

theorem FramedDeformation.PseudoRepStatements.hankelVandermonde_holds : FramedDeformation.PseudoRepStatements.T.HankelVandermonde := by
  intro K _ m B t h
  rw [FramedDeformation.PseudoRepStatements.dsc, FramedDeformation.HankelDiscriminant.hankel_trace_pow_eq_vandermonde_transpose_mul K m B t h, Matrix.det_mul, Matrix.det_transpose, sq]

theorem FramedDeformation.PseudoRepStatements.discV_holds : FramedDeformation.PseudoRepStatements.T.DiscrSqEqVandermondeDetPow := by
  intro K _ m t
  exact FramedDeformation.DiscriminantRootProduct.disc_v m t

theorem FramedDeformation.PseudoRepStatements.derRoot_holds : FramedDeformation.PseudoRepStatements.T.DerRoot := by
  intro K _ m t i
  exact FramedDeformation.DiscriminantRootProduct.der_root m t i

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteUnitaryForms
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

structure DefiniteAutomorphicSystem {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : TameTaylorWilesSystems.Fac F L T m Γ U) (Δ : Subgroup Γ) (E : Cf l) {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Γ → Matrix ι ι (OE E)) (ι₁ : Ql l ≃+* ℂ) : Type 1 where
  X : Type
  V : X → Submodule (Ql l) (Γ → ι → Ql l)
  r : X → Rep m (Ol l)
  rep : TameTaylorWilesSystems.RepOn U τ
  inv : ∀ w, TameTaylorWilesSystems.Gd F T w → ∀ g h, τ (g * D.i w h) = τ g
  small : TameTaylorWilesSystems.Small (OE E) Δ U
  stab : ∀ x w, TameTaylorWilesSystems.Gd F T w → ∀ h, ∀ f ∈ V x, D.tr w _ _ h f ∈ V x
  span : ∀ Q b χ, TameTaylorWilesSystems.Adm F T Q b χ → D.S Δ (fun g => (τ g).map (↑)) Q b χ ≤
    ⨆ x, V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ
  spanJ : ∀ Q J η, TameTaylorWilesSystems.IsAdmissibleOpenLevel F T Q J η → D.CharacterIsotypicForms Δ (fun g => (τ g).map (↑)) Q J η ≤
    ⨆ x, V x ⊓ D.CharacterIsotypicForms Δ (fun g => (τ g).map (↑)) Q J η
  cont : ∀ x, IsRep (Gal L) (r x)
  pol : ∀ x, PolarisedDeformation.Pol F L (eps l) (gen (r x))
  inert : ∀ x P, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → ¬ loc F P ≤ Gal L → Unram L P (r x)
  sph : ∀ x w P, TameTaylorWilesSystems.Gd F T w → TameTaylorWilesSystems.Ov w P → V x ⊓ TameTaylorWilesSystems.Iso (D.tr w _ _) (TameTaylorWilesSystems.Kx w m) 1 ≠ ⊥ → Unram L P (r x) ∧
    ∀ ϖ φ, TameTaylorWilesSystems.Unif ϖ → IsFrob L P φ → ∀ f ∈ V x ⊓ TameTaylorWilesSystems.Iso (D.tr w _ _) (TameTaylorWilesSystems.Kx w m) 1,
      TameTaylorWilesSystems.hkR (D.tr w _ _) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1)) f = (gen (r x) φ⁻¹).val.trace • f
  sphK : ∀ x w P, Irr (Gal L) (gen (r x)) → TameTaylorWilesSystems.Gd F T w → TameTaylorWilesSystems.Ov w P → V x ⊓ TameTaylorWilesSystems.Iso (D.tr w _ _) (TameTaylorWilesSystems.Kx w m) 1 ≠ ⊥ →
    ∀ ϖ φ, TameTaylorWilesSystems.Unif ϖ → IsFrob L P φ → ∀ k ≤ m, ∀ f ∈ V x ⊓ TameTaylorWilesSystems.Iso (D.tr w _ _) (TameTaylorWilesSystems.Kx w m) 1,
      (Ideal.absNorm w.asIdeal : Ql l) ^ (k * (k - 1) / 2) •
        TameTaylorWilesSystems.hkR (D.tr w _ _) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k)) f =
      ((-1 : Ql l) ^ k * (gen (r x) φ⁻¹).val.charpoly.coeff (m - k)) • f
  ps : ∀ x w P ϖ (χ : Fin m → TameTaylorWilesSystems.Fv w → Ql l) (u : ℕ → Ql l), Irr (Gal L) (gen (r x)) → TameTaylorWilesSystems.Gd F T w → TameTaylorWilesSystems.Ov w P →
    TameTaylorWilesSystems.Unif ϖ → (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) →
    ∀ f ∈ V x ⊓ TameTaylorWilesSystems.Iso (D.tr w _ _) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ), f ≠ 0 →
    (∀ j ≤ m, u j ≠ 0 ∧ TameTaylorWilesSystems.hkR (D.tr w _ _) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ)
      (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) f = u j • f) →
    (∀ i j : Fin m, i ≠ j → (∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z) ∨
      (Ideal.absNorm w.asIdeal : Ql l) * ((Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i) ≠
        (Ideal.absNorm w.asIdeal : Ql l) ^ j.val * u (j + 1) / u j) →
    TameTaylorWilesSystems.PSg w P (r x) ϖ χ fun i => (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i
  π : X → Cusp L (Fin m)
  irreducible_attached : ∀ x, Irr (Gal L) (gen (r x)) → IsUnitaryConjSelfDual (π x) ∧ (π x).IsRegularAlgebraic ∧ IsAttachedHalfExponent (π x) ι₁ (hf m) (r x)
  loc : ∀ x w, Irr (Gal L) (gen (r x)) → TameTaylorWilesSystems.Gd F T w → V x ≤ Submodule.span (Ql l)
    {f | ∃ φ : ((π x).loc w).Y →ₛₗ[ι₁.symm.toRingHom] (Γ → ι → Ql l), (∀ y, φ y ∈ V x) ∧
      (∀ h y, φ (((π x).loc w).π h y) = D.tr w _ _ h (φ y)) ∧ ∃ y, f = φ y}

structure DefiniteAutomorphicForms (E : Cf l) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m) (iw : Prop) (ι : Ql l ≃+* ℂ)
    (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) : Type 1 where
  Γ : Type
  [grp : Group Γ]
  Δ : Subgroup Γ
  U : Subgroup Γ
  Fc : TameTaylorWilesSystems.Fac D.F D.L D.T m Γ U
  ι₀ : Type
  [fι₀ : Fintype ι₀]
  [dι₀ : DecidableEq ι₀]
  τ : Γ → Matrix ι₀ ι₀ (OE E)
  A : DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι
  seed : ∃ x, A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) ≠ ⊥ ∧
    Iso (Gal D.L) (gen R') (gen (A.r x))
  aut : ∀ x, Irr (Gal D.L) (gen (A.r x)) → A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) ≠ ⊥ →
    ∃ π : Cusp D.L (Fin m), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf m) (A.r x) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π P
  cnd : ∀ x (Q' : Finset (TameTaylorWilesSystems.Pl D.L)) (J' : ∀ w : TameTaylorWilesSystems.Pl D.L, Subgroup (TameTaylorWilesSystems.Gv w m)), (∀ w ∈ Q', TameTaylorWilesSystems.Gd D.F D.T w) →
    Irr (Gal D.L) (gen (A.r x)) →
    A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ Δ (U ⊓ ⨅ w ∈ Q', (J' w).comap (Fc.p w)) (fun g => (τ g).map ((↑) : OE E → Ql l)) ≠ ⊥ →
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → C D.L P (A.r x)
  ss : ∀ x, AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal D.L) (gen (A.r x))
  neat : ∀ x : Γ, U ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥
  uni : ∀ w : TameTaylorWilesSystems.Pl D.L, ∃ ϖ : (TameTaylorWilesSystems.Fv w)ˣ, TameTaylorWilesSystems.Unif ϖ
attribute [instance] DefiniteAutomorphicForms.grp DefiniteAutomorphicForms.fι₀ DefiniteAutomorphicForms.dι₀

namespace T
def AutEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ)
  (wt : (L →+* ℂ) → Fin m → ℤ), ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (D : GlobalLiftingData l E m) (h : D.L = L),
  E₀ ≤ E → ∀ [NumberField D.L] (C : LocalRepCondition l m) (iw : Prop) (π' : Cusp D.L (Fin m)) (R' : Rep m (Ol l)),
  let wt' : (D.L →+* ℂ) → Fin m → ℤ := fun φ => wt (φ.comp (IntermediateField.equivOfEq h).symm.toRingHom)
  D.Ok → D.pol → AutomorphyLifting.IsDefiniteUnitaryBaseField l m D.L → IsUnitaryConjSelfDual π' → π'.Wt wt' → IsAttachedHalfExponent π' ι (hf m) R' →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π' P) →
  (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → Sph π' P) → C.Aut iw D.L ι wt' →
  1 < m → (∃ P ∈ D.T, (l : Zb) ∉ P) → Nonempty (DefiniteAutomorphicForms E D C iw ι wt' R')
def DefSysOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → D.pol → 1 < m →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) → C.Inv →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) →
  ∃ (I : ℕ → Type) (I₀ : Type) (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (H₀ : ℕ → Type)
    (K₀ : ∀ n, ℕ → ℕ → NormFunctor.PPa E q m (I n) → Prop) (K₁ : ∀ n, ℕ → NormFunctor.TTa E q m (I n) → Prop) (G' : ℕ)
    (H : ∀ n, DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n)),
    (∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (0 < j → Subsingleton (H₀ j))) ∧
    (∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀, NormFunctor.LevOut E m q 0 G' k (I n) H₀ (K₀ n) (K₁ n b)) ∧
    (∀ n b (f : NormFunctor.TTa E q m (I n)), K₁ n b f ↔ ∀ v : (H n).M, ∃ v', (H n).act f v = (l : OE E) ^ b • v') ∧
    (∀ i, φ₀ i ∈ Gal D.L) ∧ (∀ n, Function.Injective (φ₀ ∘ inj n)) ∧ (∀ i₀ : I₀, ∀ᶠ n in atTop, ∃ i : I n, inj n i = i₀) ∧
    (∀ n, ∀ g ∈ Gal D.L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ i, (φ₀ (inj n i))⁻¹ * g⁻¹ ∈ Gal N) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ y : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l,
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m I) y ∧ NormFunctor.OccursAlongUltrafilter U K₀ y 0 ∧
      (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (i n))))) ∧
      ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
        (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s)))) ∧
    ∀ (U : Ultrafilter ℕ) (y : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l) (R : Rep m (Ol l)), (U : Filter ℕ) ≤ atTop →
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m I) y → NormFunctor.OccursAlongUltrafilter U K₀ y 0 → IsRep (Gal D.L) R → Irr (Gal D.L) (gen R) →
      (∀ (i : ∀ n, I n) (i₀ : I₀), (∀ᶠ n in (U : Filter ℕ), inj n (i n) = i₀) →
        y (fun n => X (Sum.inl (i n))) = (gen R (φ₀ i₀)⁻¹).val.trace) →
      ∃ x, Iso (Gal D.L) (gen R) (gen (𝒜.A.r x)) ∧
        𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) ≠ ⊥
end T
end FramedDeformation.DefiniteUnitaryForms
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

theorem FramedDeformation.DefiniteSystemTruncation.defSys_of (hA : FramedDeformation.DefiniteUnitaryForms.T.AutEx) (hD : FramedDeformation.DefiniteUnitaryForms.T.DefSysOf) (hAt : AutomorphyLifting.E.At) :
    FramedDeformation.DefiniteSystemTruncation.T.DefSys := by
  intro l _ m L _ ι wt₀
  obtain ⟨E₀, hE₀, hE⟩ := hA l m L ι wt₀
  refine ⟨E₀, hE₀, ?_⟩
  intro E D _ h hle C iw wt hwt π' R' q Q _ h1 hT hOk polarization_condition hBf hcsd hwt' hatt hR' hlvl hsph hC hInv hQ
  have hw : wt = fun φ => wt₀ (φ.comp (IntermediateField.equivOfEq h).symm.toRingHom) := funext hwt
  subst hw
  obtain ⟨𝒜⟩ := hE E D h hle C iw π' R' hOk polarization_condition hBf hcsd hwt' hatt hR' hlvl hsph hC h1 hT
  obtain ⟨I, I₀, inj, φ₀, H₀, K₀, K₁, G', H, a1, a2, a3, a4, a5, a6, a7, a8, aEnd⟩ :=
    hD l E m D C iw ι _ R' q Q 𝒜 hOk polarization_condition h1 hR' hInv hQ
  refine ⟨I, I₀, inj, φ₀, H₀, K₀, K₁, G', H, a1, a2, a3, a4, a5, a6, a7, a8, ?_⟩
  intro U y R hU hy hocc hrep hirr htr
  obtain ⟨x, hiso, hne⟩ := aEnd U y R hU hy hocc hrep hirr htr
  obtain ⟨π, hc, hπw, hat, hl⟩ := 𝒜.aut x (hirr.iso hiso) hne
  exact ⟨π, hc, hπw, ((hAt l m D.L ι π (hf m) (𝒜.A.r x)).2 (by omega) hc.1 hat).2.2.2.2.1 R hrep hiso.symm, hl⟩
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.AtNSt

def SysFOf : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (T : Finset (Ideal Zb))
  (Q₀ : Finset (TameTaylorWilesSystems.Pl K)) (J₀ : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a))
  (D' : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q₀ J₀)) (E : Cf l)
  (τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)) (𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ)
  (e : 𝒜.X ≃ 𝒟.X), D'.i = 𝒢.D.i → D'.p = 𝒢.D.p →
  (∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j) →
  (∀ x, 𝒜.V x = 𝒟.V (e x) ∧ 𝒜.r x = 𝒟.r (e x)) →
  1 < a → AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → PolarisedDeformation.Fd K → PolarisedDeformation.CM (PolarisedDeformation.kp K) K → (∀ P ∈ T, P.IsMaximal) →
  TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q₀ J₀ (fun _ _ => (1 : Ql l)) → TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q₀ →
  (∀ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w → TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w) →
  (∀ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w → ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) →
  ∃ (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) D' 𝒢.Δ E τ ι) (e' : S.X ≃ 𝒟.X), ∀ x, S.V x = 𝒟.V (e' x) ∧ S.r x = 𝒟.r (e' x)

end FramedDeformation.AtNSt
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteUnitaryForms
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def Good (D : GlobalLiftingData l E m) (w : TameTaylorWilesSystems.Pl D.L) : Prop := TameTaylorWilesSystems.Gd D.F D.T w ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P
abbrev I₀ (D : GlobalLiftingData l E m) : Type := {φ : G // ∃ (w : TameTaylorWilesSystems.Pl D.L) (P : Ideal Zb), Good D w ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob D.L P φ}
def frb (p : I₀ D) : G := p.1
def frobeniusPlace (p : I₀ D) : TameTaylorWilesSystems.Pl D.L := Classical.choose p.2
abbrev PlacesAwayFromTaylorWiles (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) : Type :=
  {w : I₀ D // ∀ i P, TameTaylorWilesSystems.Ov (frobeniusPlace w) P → ¬ Same D.F P (Q.P i)}
def taylorWilesPlace {q : ℕ} (Q : TaylorWilesPrimes q) (i : Fin q) : TameTaylorWilesSystems.Pl D.L :=
  Classical.epsilon fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i)
def uf (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (w : TameTaylorWilesSystems.Pl D.L) : (TameTaylorWilesSystems.Fv w)ˣ := Classical.choose (𝒜.uni w)
def M0 (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') : Submodule (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) := TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ
def opT (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (k : ℕ) : Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.hk 𝒜.U 𝒜.U 𝒜.τ (𝒜.Fc.i w (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m k)))
structure BaseAct (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (I : Type) (inj : I → I₀ D) : Type 1 where
  𝕋 : Type
  [cr : CommRing 𝕋]
  [al : Algebra (OE E) 𝕋]
  act : 𝕋 →ₐ[OE E] Module.End (OE E) (M0 𝒜)
  e : NormFunctor.PPa E q m I →+* 𝕋
  eC : ∀ a, e (MvPolynomial.C a) = algebraMap (OE E) 𝕋 (MvPowerSeries.constantCoeff a)
  eX : ∀ i (v : M0 𝒜), (act (e (X (Sum.inl i))) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = opT 𝒜 (frobeniusPlace (inj i)) 1 v
  eE : ∀ (z : Fin q × Fin m) (v : M0 𝒜),
    (act (e (X (Sum.inr z))) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = opT 𝒜 (taylorWilesPlace (D := D) Q z.1) (z.2.val + 1) v
attribute [instance] BaseAct.cr BaseAct.al
def K0 {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {I : Type} {inj : I → I₀ D} (b : BaseAct 𝒜 Q I inj) (r j : ℕ)
    (f : NormFunctor.PPa E q m I) : Prop :=
  j ≠ 0 ∨ ∀ v : M0 𝒜, b.act (b.e f) v ∈ (maximalIdeal (OE E) ^ r • ⊤ : Submodule (OE E) (M0 𝒜))

namespace T
def SphericalHeckeAction : Prop := ∀ (x : WeilDeligneTheory.Pt) (a k : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) x.v)) (ϖ : (TameTaylorWilesSystems.Fv x.v)ˣ), ρ.Good → TameTaylorWilesSystems.Unif ϖ →
  0 < a → k ≤ a → TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.Kx x.v a) 1 ≠ ⊥ → ∃ z : Fin a → ℂ,
    LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (z i))) ∧
    ∀ y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.Kx x.v a) 1, TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.Kx x.v a) (TameTaylorWilesSystems.Kx x.v a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k)) y =
      ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((k : ℂ) * ((a : ℂ) - k)) / 2) *
        ∑ S ∈ Finset.univ.powersetCard k, ∏ i ∈ S, (BaseChangeAndInduction.nu x (z i) ϖ : ℂ)) • y
def BaseEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (n : ℕ), D.Ok → Q.Ok l n D.F D.L D.T → Nonempty (BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val)
def Idx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q), D.Ok → (∀ n, (Q n).Ok l n D.F D.L D.T) →
  (∀ w : I₀ D, ∀ᶠ n in atTop, ∀ i P, TameTaylorWilesSystems.Ov (frobeniusPlace w) P → ¬ Same D.F P ((Q n).P i)) ∧ (∀ w : I₀ D, frb w ∈ Gal D.L) ∧
  ∀ n, ∀ g ∈ Gal D.L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ w : PlacesAwayFromTaylorWiles D (Q n), (frb w.1)⁻¹ * g⁻¹ ∈ Gal N
def SeedEnd : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (b : ∀ n, BaseAct 𝒜 (Q n) (PlacesAwayFromTaylorWiles D (Q n)) Subtype.val), D.Ok →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ n, (Q n).Ok l n D.F D.L D.T) →
  (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ y : (∀ n, NormFunctor.PPa E q m (PlacesAwayFromTaylorWiles D (Q n))) →+* Ql l,
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => PlacesAwayFromTaylorWiles D (Q n)) y ∧
      NormFunctor.OccursAlongUltrafilter U (fun n => K0 (b n)) y 0 ∧
      (∀ i : ∀ n, PlacesAwayFromTaylorWiles D (Q n), Tendsto (fun n => (((D.R' (frb (i n).1)⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (i n))))) ∧
      ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
        (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s)))) ∧
  ∀ (U : Ultrafilter ℕ) (y : (∀ n, NormFunctor.PPa E q m (PlacesAwayFromTaylorWiles D (Q n))) →+* Ql l) (R : Rep m (Ol l)),
    (U : Filter ℕ) ≤ atTop → NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => PlacesAwayFromTaylorWiles D (Q n)) y →
    NormFunctor.OccursAlongUltrafilter U (fun n => K0 (b n)) y 0 → IsRep (Gal D.L) R → Irr (Gal D.L) (gen R) →
    (∀ (i : ∀ n, PlacesAwayFromTaylorWiles D (Q n)) (i₀ : I₀ D), (∀ᶠ n in (U : Filter ℕ), (i n).1 = i₀) →
      y (fun n => X (Sum.inl (i n))) = (gen R (frb i₀)⁻¹).val.trace) →
    ∃ x, Iso (Gal D.L) (gen R) (gen (𝒜.A.r x)) ∧
      𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) ≠ ⊥
end T
end FramedDeformation.DefiniteUnitaryForms
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.AuxiliaryLevelStatements
open FramedDeformation.DefiniteUnitaryForms
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def KlQ (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M : ℕ) : Subgroup 𝒜.Γ :=
  𝒜.U ⊓ ⨅ i, (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m M).comap (𝒜.Fc.p (taylorWilesPlace Q i))
def M1 (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M : ℕ) : Submodule (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) 𝒜.τ
def pQ {q : ℕ} (Q : TaylorWilesPrimes q) (i : Fin q) : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ :=
  if h : TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.φ i)⁻¹ = 0 then 1 else Units.mk0 _ h
def uQ {q : ℕ} (Q : TaylorWilesPrimes q) (i : Fin q) : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ :=
  if h : TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.τ i) = 0 then 1 else Units.mk0 _ h
def IsTaylorWilesLevelModule (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)) : Prop :=
  ∃ e : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n),
    (∀ i v, (e (H.act (MvPolynomial.X (Sum.inl i)) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (e v)) ∧
    (∀ z v, (e (H.act (DefiniteSystemTruncation.dI z) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      𝒜.Fc.tr (taylorWilesPlace Q z.1) (OE E) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2) (e v)) ∧
    (∀ z v, (e (H.act (DefiniteSystemTruncation.uI z) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
        (𝒜.Fc.i (taylorWilesPlace Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))) (e v))
def K1 {q : ℕ} {Q : TaylorWilesPrimes q} {I : Type} {φ : I → G} (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) (f : NormFunctor.TTa E q m I) : Prop :=
  ∀ v : H.M, ∃ v', H.act f v = (l : OE E) ^ b • v'

namespace T
def ExistsTaylorWilesHeckeModule : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → D.pol → 1 < m →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) → C.Inv →
  Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∃ H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val), IsTaylorWilesLevelModule 𝒜 Q n H
def LevEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R')
  (bA : ∀ n, BaseAct 𝒜 (Q n) (PlacesAwayFromTaylorWiles D (Q n)) Subtype.val)
  (H : ∀ n, DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (PlacesAwayFromTaylorWiles D (Q n)) (frb ∘ Subtype.val)), D.Ok → D.pol → 1 < m → C.Inv →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) → (∀ n, IsTaylorWilesLevelModule 𝒜 (Q n) n (H n)) →
  ∃ (H₀ : ℕ → Type) (G' : ℕ), (∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (0 < j → Subsingleton (H₀ j))) ∧
    ∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀,
      NormFunctor.LevOut E m q 0 G' k (PlacesAwayFromTaylorWiles D (Q n)) H₀ (K0 (bA n)) (K1 (H n) b)
end T
end FramedDeformation.AuxiliaryLevelStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteSystemConstruction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements

theorem defSysOf (hI : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hB : FramedDeformation.DefiniteUnitaryForms.T.BaseEx) (hS : FramedDeformation.DefiniteUnitaryForms.T.SeedEnd) (hH : FramedDeformation.AuxiliaryLevelStatements.T.ExistsTaylorWilesHeckeModule)
    (hL : FramedDeformation.AuxiliaryLevelStatements.T.LevEx) : FramedDeformation.DefiniteUnitaryForms.T.DefSysOf := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 hD polarization_condition hm hR hC hQ
  have bA : ∀ n, BaseAct 𝒜 (Q n) (PlacesAwayFromTaylorWiles D (Q n)) Subtype.val := fun n =>
    Classical.choice (hB l E m D C iw ι wt R' q (Q n) 𝒜 n hD (hQ n).1)
  have HH : ∀ n, ∃ H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (PlacesAwayFromTaylorWiles D (Q n)) (frb ∘ Subtype.val), IsTaylorWilesLevelModule 𝒜 (Q n) n H := fun n =>
    hH l E m D C iw ι wt R' q (Q n) n 𝒜 hD polarization_condition hm hR hC (hQ n).1 (hQ n).2
  choose H hHL using HH
  obtain ⟨H₀, G', hH₀, hLev⟩ := hL l E m D C iw ι wt R' q Q 𝒜 bA H hD polarization_condition hm hC hQ hHL
  obtain ⟨hev, hgal, hden⟩ := hI l E m D q Q hD fun n => (hQ n).1
  obtain ⟨hSeed, hEnd⟩ := hS l E m D C iw ι wt R' q Q 𝒜 bA hD hR fun n => (hQ n).1
  refine ⟨fun n => PlacesAwayFromTaylorWiles D (Q n), I₀ D, fun n => Subtype.val, frb, H₀, fun n => K0 (bA n), fun n b => K1 (H n) b, G', H,
    hH₀, hLev, fun n b f => Iff.rfl, hgal, fun n => ?_, fun i₀ => ?_, hden, hSeed, hEnd⟩
  · intro a b hab
    exact Subtype.val_injective (Subtype.val_injective hab)
  · filter_upwards [hev i₀] with n hn
    exact ⟨⟨i₀, hn⟩, rfl⟩

end FramedDeformation.DefiniteSystemConstruction
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.DefiniteLevelStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements

def phiA {l : ℕ} [Fact l.Prime] (E : Cf l) (q m : ℕ) (I : Type) {A : Type} [CommRing A] (σ : PS E (q * 1) →+* A) :
    NormFunctor.PPa E q m I →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A) :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp
    ((MvPolynomial.C : A →+* MvPolynomial I A).comp σ)) (Sum.elim (fun i => MvPolynomial.C (MvPolynomial.X i)) MvPolynomial.X)

def psiA {l : ℕ} [Fact l.Prime] (E : Cf l) (q m : ℕ) (I : Type) {A R : Type} [CommRing A] [CommRing R]
    (σ : PS E (q * 1) →+* A) (α : MvPolynomial (Fin q × Fin m) (MvPolynomial I A) →+* R) (δ t : Fin q × Fin m → Rˣ) :
    NormFunctor.TTa E q m I →+* R :=
  MvPolynomial.eval₂Hom (α.comp ((MvPolynomial.C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp
    ((MvPolynomial.C : A →+* MvPolynomial I A).comp (σ.comp MvPowerSeries.C))))
    (Sum.elim (fun i => α (MvPolynomial.C (MvPolynomial.X i))) (Sum.elim (fun s => (δ s : R))
      fun s => ∏ i ∈ TameTaylorWilesSystems.firstS m (s.2.val + 1), (t (s.1, i) : R)))

end FramedDeformation.DefiniteLevelStatements

namespace FramedDeformation.DefiniteUnitaryForms.T
open FramedDeformation.DefiniteLevelStatements
def AbstractLevelComparison : Prop := NormFunctor.C.LevelDiamondHeckeModule → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q D : ℕ) [IsLocalRing (PS E (q * 1))]
    (fd : FiniteDimensional ℚ_[l] E) (hm : 0 < m) (ϖ : OE E)
    (hϖ : ‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o)
    (e : ℕ) (he : 0 < e) (hle : Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e}),
    ∃ G : ℕ, ∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀,
    ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
      RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k →
    ∀ (F : Type) [Field F] [NumberField F] (w : Fin q → HeightOneSpectrum (𝓞 F)) (ϖw uw : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ)
      (I N : Type) [AddCommGroup N] [Module (MvPolynomial I A) N]
      (ρ : Representation (MvPolynomial I A) (NormFunctor.GQ w m) N) (Γ : Type) [Group Γ]
      (ρΓ : Representation (MvPolynomial I A) Γ N) (H₀ : ℕ → Type)
      (K₀ : ℕ → ℕ → NormFunctor.PPa E q m I → Prop) (K₁ : NormFunctor.TTa E q m I → Prop),
      (∀ i, NormFunctor.TaylorWilesLocalData₂ (l ^ n) (ϖw i) (uw i)) → NormFunctor.Coind ρ (MvPolynomial.C : A →+* MvPolynomial I A) (NormFunctor.MaximalCompactAtQ w m) →
      (∀ γ g x, ρΓ γ (ρ g x) = ρ g (ρΓ γ x)) →
      (∀ (M₀ : Type) [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) M₀]
        (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) Γ M₀)
        (e₀ : M₀ ≃+ NormFunctor.fixedVectors₂ ρ (NormFunctor.MaximalCompactAtQ w m)),
        (∀ (c : MvPolynomial I A) y,
          e₀ ((MvPolynomial.C c : MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) • y) = c • e₀ y) →
        (∀ z y, (e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) • y) : N) =
          NormFunctor.hkG ρ (NormFunctor.MaximalCompactAtQ w m) (NormFunctor.MaximalCompactAtQ w m) (NormFunctor.piQ ϖw z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₀ y : N)) →
        (∀ g y, (e₀ (ρ₀ g y) : N) = ρΓ g (e₀ y : N)) →
        (∀ j, Nonempty ((NormFunctor.inhomogeneousCochainComplex ρ₀).H (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map (σA)).map
          ((MvPolynomial.C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp MvPolynomial.C)) j ≃ H₀ j)) ∧
        ∀ r ≤ k, ∀ j f, phiA E q m I (σA) f ∈
          (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map (σA)).map
            ((MvPolynomial.C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp MvPolynomial.C)) j ↔
          K₀ r j f) →
      (∀ (R : Type) [CommRing R] (M₁ : Type) [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R Γ M₁)
        (e₁ : M₁ ≃+ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroupPi w m (l ^ n))) (α : MvPolynomial (Fin q × Fin m) (MvPolynomial I A) →+* R)
        (δ t : Fin q × Fin m → Rˣ),
        (∀ c x, e₁ (α (MvPolynomial.C c) • x) = c • e₁ x) → (∀ z x, (e₁ ((δ z : R) • x) : N) = ρ (NormFunctor.diamondElementPi uw z) (e₁ x : N)) →
        (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : N) =
          NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroupPi w m (l ^ n)) (NormFunctor.IwahoriPowerSubgroupPi w m (l ^ n)) (NormFunctor.piQ ϖw z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₁ x : N)) →
        (∀ g x, (e₁ (ρ₁ g x) : N) = ρΓ g (e₁ x : N)) →
        (∃ c, NormFunctor.Card (NormFunctor.inhomogeneousCochainComplex ρ₁) (NormFunctor.diamondAugmentationIdeal δ ⊔ ((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map (σA)).map
          (α.comp ((MvPolynomial.C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp MvPolynomial.C))) c D) ∧
        ∀ f, K₁ f → ∀ j, psiA E q m I (σA) α δ t f ∈ (NormFunctor.inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j) →
      NormFunctor.LevOut E m q D G k I H₀ K₀ K₁
end FramedDeformation.DefiniteUnitaryForms.T

namespace FramedDeformation.DefiniteLevelStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
def H0d (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') : ℕ → Type
  | 0 => M0 𝒜 ⧸ (maximalIdeal (OE E) • ⊤ : Submodule (OE E) (M0 𝒜))
  | _ + 1 => PUnit
namespace T
def LevIn : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q)
  [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (bA : BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)) (ϖ : OE E) (e b k : ℕ),
  D.Ok → 1 < m → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) → IsTaylorWilesLevelModule 𝒜 Q n H →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k →
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) N)
    (ρ : Representation (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) N),
  (∀ i, NormFunctor.TaylorWilesLocalData₂ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i)) ∧
  NormFunctor.Coind ρ (MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) ∧
  (∀ (M₀ : Type) [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) M₀]
      (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) PUnit M₀)
      (e₀ : M₀ ≃+ NormFunctor.fixedVectors₂ ρ (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)),
      (∀ (c : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) y,
        e₀ ((MvPolynomial.C c : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) • y) = c • e₀ y) →
      (∀ z y, (e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) • y) : N) =
        NormFunctor.hkG ρ (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₀ y : N)) →
      (∀ g y, (e₀ (ρ₀ g y) : N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) PUnit N g (e₀ y : N)) →
      (∀ j, Nonempty ((NormFunctor.inhomogeneousCochainComplex ρ₀).H (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A) →+* MvPolynomial (Fin q × Fin m) _).comp
          MvPolynomial.C)) j ≃ H0d 𝒜 j)) ∧
      ∀ r ≤ k, ∀ j f, phiA E q m (PlacesAwayFromTaylorWiles D Q) σA f ∈
        (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA).map
          ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A) →+* MvPolynomial (Fin q × Fin m) _).comp
            MvPolynomial.C)) j ↔ K0 bA r j f) ∧
  (∀ (R : Type) [CommRing R] (M₁ : Type) [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R PUnit M₁)
      (e₁ : M₁ ≃+ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)))
      (α : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) →+* R) (δ t : Fin q × Fin m → Rˣ),
      (∀ c x, e₁ (α (MvPolynomial.C c) • x) = c • e₁ x) →
      (∀ z x, (e₁ ((δ z : R) • x) : N) = ρ (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (e₁ x : N)) →
      (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : N) =
        NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)) (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₁ x : N)) →
      (∀ g x, (e₁ (ρ₁ g x) : N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) PUnit N g (e₁ x : N)) →
      (∃ c, NormFunctor.Card (NormFunctor.inhomogeneousCochainComplex ρ₁) (NormFunctor.diamondAugmentationIdeal δ ⊔ ((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        (α.comp ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A) →+* MvPolynomial (Fin q × Fin m) _).comp
          MvPolynomial.C))) c 0) ∧
      ∀ f, K1 H b f → ∀ j, psiA E q m (PlacesAwayFromTaylorWiles D Q) σA α δ t f ∈
        (NormFunctor.inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j)
def BaseLevelModMaximalFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'),
  D.Ok → Finite (M0 𝒜 ⧸ (maximalIdeal (OE E) • ⊤ : Submodule (OE E) (M0 𝒜)))
def Unif : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → ∃ ϖ : OE E,
    (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) ∧
    ∃ e : ℕ, 0 < e ∧ Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e}
end T
end FramedDeformation.DefiniteLevelStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteLevelExistence
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements

theorem levEx (hLA : FramedDeformation.DefiniteUnitaryForms.T.AbstractLevelComparison) (hHA : NormFunctor.C.LevelDiamondHeckeModule) (hU : FramedDeformation.DefiniteLevelStatements.T.Unif) (hF : FramedDeformation.DefiniteLevelStatements.T.BaseLevelModMaximalFinite)
    (hIn : FramedDeformation.DefiniteLevelStatements.T.LevIn) : FramedDeformation.AuxiliaryLevelStatements.T.LevEx := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 bA H hD polarization_condition hm hC hQ hLD
  have hu := hU l E hD.fd
  obtain ⟨ϖ, hϖ, e, he, hle⟩ := hu
  obtain ⟨G, hG⟩ := hLA hHA l E m q 0 hD.fd (by omega) ϖ hϖ e he hle
  refine ⟨H0d 𝒜, G, fun j => ?_, fun k hk => ?_⟩
  · rcases j with _ | j
    · have := hF l E m D C iw ι wt R' 𝒜 hD
      exact ⟨by unfold H0d; infer_instance, ⟨by unfold H0d; exact 0⟩, fun h => absurd h (lt_irrefl 0)⟩
    · exact ⟨by unfold H0d; infer_instance, ⟨by unfold H0d; exact PUnit.unit⟩,
        fun _ => by unfold H0d; infer_instance⟩
  · obtain ⟨b₀, hb₀⟩ := hG k hk
    refine ⟨max b₀ k, fun b hb => ?_⟩
    obtain ⟨n₀, hn₀⟩ := hb₀ b (le_of_max_le_left hb)
    refine ⟨max n₀ b, fun n hn => ?_⟩
    obtain ⟨N, _, _, ρ, htw, hco, hM0, hM1⟩ := hIn l E m D C iw ι wt R' q (Q n) 𝒜 (bA n) n (H n) ϖ e b k hD (by omega)
      (hQ n).1 (hQ n).2 (hLD n) hϖ he hle hk (le_of_max_le_right hb) (le_of_max_le_right hn)
      (PS E (q * 1) ⧸ NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective (Ideal.mk_ker)
    exact hn₀ n (le_of_max_le_left hn) (PS E (q * 1) ⧸ NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k) (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker) D.L (taylorWilesPlace (Q n)) (pQ (D := D) (Q n)) (uQ (D := D) (Q n))
      (PlacesAwayFromTaylorWiles D (Q n)) N ρ PUnit (Representation.trivial _ PUnit N) (H0d 𝒜) (K0 (bA n)) (K1 (H n) b) htw hco
      (fun _ _ _ => rfl) hM0 hM1

end FramedDeformation.DefiniteLevelExistence
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.LevelCoinductionStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def Ulv (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) : Subgroup 𝒜.Γ :=
  𝒜.U ⊓ ⨅ i, (𝒜.Fc.p (taylorWilesPlace (D := D) Q i)).ker
def FormsOfLevelOverRing (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) {A : Type} [CommRing A] (σ : OE E →+* A) :
    Submodule A (𝒜.Γ → 𝒜.ι₀ → A) :=
  TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (Ulv 𝒜 Q) fun g => (𝒜.τ g).map σ
def prI (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) : 𝒜.Γ :=
  (List.ofFn fun i => 𝒜.Fc.i (taylorWilesPlace Q i) (g i)).prod
structure HeckeTranslationModule (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (A : Type) [CommRing A] (σ : OE E →+* A) : Type where
  act : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A →ₐ[A] Module.End A (FormsOfLevelOverRing 𝒜 Q σ)
  eX : ∀ i (v : FormsOfLevelOverRing 𝒜 Q σ), (act (MvPolynomial.X i) v : 𝒜.Γ → 𝒜.ι₀ → A) =
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ)
      (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) v
  ρ : Representation A (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (FormsOfLevelOverRing 𝒜 Q σ)
  eρ : ∀ g (v : FormsOfLevelOverRing 𝒜 Q σ) x, (ρ g v : 𝒜.Γ → 𝒜.ι₀ → A) x = (v : 𝒜.Γ → 𝒜.ι₀ → A) (x * prI 𝒜 Q g)
  lin : ∀ g p v, ρ g (act p v) = act p (ρ g v)

def HeckeTranslationModule.N {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A}
    (nd : HeckeTranslationModule 𝒜 Q A σ) : Type := FormsOfLevelOverRing 𝒜 Q σ
instance HeckeTranslationModule.addCommGroup₂ {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A}
    (nd : HeckeTranslationModule 𝒜 Q A σ) : AddCommGroup nd.N := inferInstanceAs (AddCommGroup (FormsOfLevelOverRing 𝒜 Q σ))
instance HeckeTranslationModule.mod {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A}
    (nd : HeckeTranslationModule 𝒜 Q A σ) : Module (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) nd.N :=
  Module.compHom (FormsOfLevelOverRing 𝒜 Q σ) nd.act.toRingHom
def HeckeTranslationModule.rho {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A}
    (nd : HeckeTranslationModule 𝒜 Q A σ) : Representation (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) nd.N where
  toFun g := { toFun := nd.ρ g, map_add' := map_add (nd.ρ g), map_smul' := fun p v => nd.lin g p v }
  map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one nd.ρ) v
  map_mul' g h := LinearMap.ext fun v => LinearMap.congr_fun (map_mul nd.ρ g h) v

namespace T
def NDatEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (A : Type) [CommRing A] (σ : OE E →+* A), Nonempty (HeckeTranslationModule 𝒜 Q A σ)
def TwEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ i, NormFunctor.TaylorWilesLocalData₂ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i)
def CoindN : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (A : Type) [CommRing A] (σ : OE E →+* A) (nd : HeckeTranslationModule 𝒜 Q A σ),
  NormFunctor.Coind nd.rho (MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m)
def TrivCoh : Prop := ∀ (T M : Type) [CommRing T] [AddCommGroup M] [Module T M] (ρ₀ : Representation T PUnit M)
  (𝔟 : Ideal T), Nonempty ((NormFunctor.inhomogeneousCochainComplex ρ₀).H 𝔟 0 ≃ₗ[T] M ⧸ (𝔟 • ⊤ : Submodule T M)) ∧
  (∀ j, 0 < j → Subsingleton ((NormFunctor.inhomogeneousCochainComplex ρ₀).H 𝔟 j)) ∧
  (∀ f, f ∈ (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator 𝔟 0 ↔ ∀ v : M, f • v ∈ (𝔟 • ⊤ : Submodule T M)) ∧
  ∀ j, 0 < j → (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator 𝔟 j = Set.univ
end T
end FramedDeformation.LevelCoinductionStatements
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.FormComparisonStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements
namespace T
def BaseLevelFormsComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q)
  [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (bA : BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)) (ϖ : OE E) (e b k : ℕ),
  D.Ok → 1 < m → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) → IsTaylorWilesLevelModule 𝒜 Q n H →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k → ∀ nd : HeckeTranslationModule 𝒜 Q A (σA.comp MvPowerSeries.C),
  (∀ (M₀ : Type) [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) M₀]
      (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) PUnit M₀)
      (e₀ : M₀ ≃+ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)),
      (∀ (c : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) y,
        e₀ ((MvPolynomial.C c : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) • y) = c • e₀ y) →
      (∀ z y, (e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A))) • y) : nd.N) =
        NormFunctor.hkG nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₀ y : nd.N)) →
      (∀ g y, (e₀ (ρ₀ g y) : nd.N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) PUnit (nd.N) g (e₀ y : nd.N)) →
      (∀ j, Nonempty ((NormFunctor.inhomogeneousCochainComplex ρ₀).H (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A) →+* MvPolynomial (Fin q × Fin m) _).comp
          MvPolynomial.C)) j ≃ H0d 𝒜 j)) ∧
      ∀ r ≤ k, ∀ j f, phiA E q m (PlacesAwayFromTaylorWiles D Q) σA f ∈
        (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA).map
          ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A) →+* MvPolynomial (Fin q × Fin m) _).comp
            MvPolynomial.C)) j ↔ K0 bA r j f)
def TaylorWilesLevelFormsComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q)
  [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (bA : BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)) (ϖ : OE E) (e b k : ℕ),
  D.Ok → 1 < m → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) → IsTaylorWilesLevelModule 𝒜 Q n H →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k → ∀ nd : HeckeTranslationModule 𝒜 Q A (σA.comp MvPowerSeries.C),
  (∀ (R : Type) [CommRing R] (M₁ : Type) [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R PUnit M₁)
      (e₁ : M₁ ≃+ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)))
      (α : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) →+* R) (δ t : Fin q × Fin m → Rˣ),
      (∀ c x, e₁ (α (MvPolynomial.C c) • x) = c • e₁ x) →
      (∀ z x, (e₁ ((δ z : R) • x) : nd.N) = nd.rho (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (e₁ x : nd.N)) →
      (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : nd.N) =
        NormFunctor.hkG nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)) (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₁ x : nd.N)) →
      (∀ g x, (e₁ (ρ₁ g x) : nd.N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A)) PUnit (nd.N) g (e₁ x : nd.N)) →
      (∃ c, NormFunctor.Card (NormFunctor.inhomogeneousCochainComplex ρ₁) (NormFunctor.diamondAugmentationIdeal δ ⊔ ((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        (α.comp ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) (A) →+* MvPolynomial (Fin q × Fin m) _).comp
          MvPolynomial.C))) c 0) ∧
      ∀ f, K1 H b f → ∀ j, psiA E q m (PlacesAwayFromTaylorWiles D Q) σA α δ t f ∈
        (NormFunctor.inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j)
end T
end FramedDeformation.FormComparisonStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteLevelInput
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.FormComparisonStatements

theorem levIn (hN : FramedDeformation.LevelCoinductionStatements.T.NDatEx) (hT : FramedDeformation.LevelCoinductionStatements.T.TwEx) (hCo : FramedDeformation.LevelCoinductionStatements.T.CoindN)
    (h0 : FramedDeformation.FormComparisonStatements.T.BaseLevelFormsComparison) (h1 : FramedDeformation.FormComparisonStatements.T.TaylorWilesLevelFormsComparison) : FramedDeformation.DefiniteLevelStatements.T.LevIn := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 bA n H ϖ e b k hD hm hQ hDec hLD hϖ he hle hk hkb hbn A _ σA hs hker
  have hnd := hN l E m D C iw ι wt R' q Q n 𝒜 hD hQ hDec A (σA.comp MvPowerSeries.C)
  obtain ⟨nd⟩ := hnd
  exact ⟨nd.N, inferInstance, inferInstance, nd.rho, hT l E m D C iw ι wt R' q Q n 𝒜 hD hQ hDec,
    hCo l E m D C iw ι wt R' q Q n 𝒜 hD hQ hDec A _ nd,
    h0 l E m D C iw ι wt R' q Q 𝒜 bA n H ϖ e b k hD hm hQ hDec hLD hϖ he hle hk hkb hbn A σA hs hker nd,
    h1 l E m D C iw ι wt R' q Q 𝒜 bA n H ϖ e b k hD hm hQ hDec hLD hϖ he hle hk hkb hbn A σA hs hker nd⟩

end FramedDeformation.DefiniteLevelInput
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.UniformizerExistence

theorem exists_uniformizer_span_prime_eq_span_pow₂ {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E,
    (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) ∧
    ∃ e : ℕ, 0 < e ∧ Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  obtain ⟨-, -, hn, -⟩ := oEx l E fd
  have nf : ¬ IsField (OE E) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    have a : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 h1
    rw [e, Ideal.mem_bot] at a
    exact h0 (by simp [a])
  have mp : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  have mp' : (maximalIdeal (OE E)).IsPrincipal := ⟨ϖ, mp⟩
  have d : IsDiscreteValuationRing (OE E) := ((IsDiscreteValuationRing.TFAE (OE E) nf).out 1 5).2 mp'
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 mp
  have hl0 : (l : OE E) ≠ 0 := fun h => l_ne (l := l) (by simpa using congrArg Subtype.val h)
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hirr
  refine ⟨ϖ, ⟨h1, h2⟩, e, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with rfl | h
    · exfalso
      have : IsUnit (l : OE E) := by rw [hu, pow_zero, mul_one]; exact u.isUnit
      exact unit_iff.1 this norm_natCast_coefficientRing_lt_one
    · exact h
  · rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]

end FramedDeformation.UniformizerExistence

theorem FramedDeformation.DefiniteLevelStatements.unif_holds : FramedDeformation.DefiniteLevelStatements.T.Unif :=
  fun _ _ _ fd => FramedDeformation.UniformizerExistence.exists_uniformizer_span_prime_eq_span_pow₂ fd

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.DefiniteLevelStatements.LevelRestrictionMap
open FramedDeformation.DefiniteUnitaryForms

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

def restrictToRepresentatives (Δ U : Subgroup Γ) (τ : Γ → Matrix ι ι (OE E)) (X : Finset Γ) :
    TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ →ₗ[OE E] (X → ι → OE E) where
  toFun f x := (f : Γ → ι → OE E) x
  map_add' f g := rfl
  map_smul' c f := rfl

theorem restrictToRepresentatives_injective (Δ U : Subgroup Γ) (τ : Γ → Matrix ι ι (OE E)) (X : Finset Γ)
    (hX : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ U, x = δ * y * u) : Function.Injective (restrictToRepresentatives Δ U τ X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  ext x : 2
  obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hX x
  have h0 : (f : Γ → ι → OE E) y = 0 := congrFun hf ⟨y, hy⟩
  have h1 := f.2.1 δ hδ (y * u)
  have h2 := f.2.2 u⁻¹ (inv_mem hu) (y * u)
  rw [mul_inv_cancel_right, h0] at h2
  simp only [Submodule.coe_zero, Pi.zero_apply]
  rw [mul_assoc, h1, ← h2, Matrix.mulVec_zero]

theorem fin_quot {A M : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Finite (M ⧸ (maximalIdeal A • ⊤ : Submodule A M)) := by
  have : Finite (A ⧸ maximalIdeal A) := (inferInstance : Finite (ResidueField A))
  have : Module.Finite (A ⧸ maximalIdeal A) (M ⧸ (maximalIdeal A • ⊤ : Submodule A M)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact Module.finite_of_finite (A ⧸ maximalIdeal A)

end FramedDeformation.DefiniteLevelStatements.LevelRestrictionMap
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.DefiniteLevelStatements
open FramedDeformation.DefiniteUnitaryForms

theorem baseLevelModMaximalFinite_holds : FramedDeformation.DefiniteLevelStatements.T.BaseLevelModMaximalFinite := by
  intro l _ E m D _ C iw ι wt R' 𝒜 hD
  have fd : FiniteDimensional ℚ_[l] E := hD.fd
  have : IsNoetherianRing (OE E) := LocalLiftingRing.noethO fd
  have : Finite (ResidueField (OE E)) := TameTaylorWilesSystems.Fr.fin_res E
  obtain ⟨X, hX⟩ := 𝒜.A.small.1
  have : IsNoetherian (OE E) (M0 𝒜) :=
    isNoetherian_of_injective (LevelRestrictionMap.restrictToRepresentatives 𝒜.Δ 𝒜.U 𝒜.τ X) (LevelRestrictionMap.restrictToRepresentatives_injective 𝒜.Δ 𝒜.U 𝒜.τ X hX)
  exact LevelRestrictionMap.fin_quot

end FramedDeformation.DefiniteLevelStatements

end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TameSemisimpleStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def HeckeModuleLevelHypotheses (_𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) : Prop :=
  D.Ok ∧ D.pol ∧ 1 < m ∧ (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) ∧
  C.Inv ∧ Q.Ok l n D.F D.L D.T ∧ ∀ i, Dec (Q.P i) ≤ Gal D.L
abbrev TaylorWilesIntegralForms (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) : Type := M1 𝒜 Q (l ^ n)
def opX (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (i : PlacesAwayFromTaylorWiles D Q) :
    Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)))
def opD (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (z : Fin q × Fin m) :
    Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  𝒜.Fc.tr (taylorWilesPlace Q z.1) (OE E) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2)
def opU (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (z : Fin q × Fin m) :
    Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
    (𝒜.Fc.i (taylorWilesPlace Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1))))
def opG (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) :
    PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  Sum.elim (opX 𝒜 Q n) (Sum.elim (opD 𝒜 Q n) (opU 𝒜 Q n))
def Real (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)
    (act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) : Prop :=
  ∀ s v, (act (MvPolynomial.X s) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = opG 𝒜 Q n s v
def cf (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) : TaylorWilesIntegralForms 𝒜 Q n →ₗ[OE E] (𝒜.Γ → 𝒜.ι₀ → Ql l) where
  toFun f := fun x j => algebraMap (OE E) (Ql l) ((f : 𝒜.Γ → 𝒜.ι₀ → OE E) x j)
  map_add' f g := by ext x j; simp
  map_smul' c f := by ext x j; simp [Algebra.smul_def]
def kap (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) :
    Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n →ₗ[Ql l] (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  (cf 𝒜 Q n).liftBaseChange (Ql l)
def ConstituentAtLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (x : 𝒜.A.X) : Submodule (Ql l) (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :=
  (𝒜.A.V x).comap (kap 𝒜 Q n)
def TaylorWilesRationalForms (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)

namespace T
def TaylorWilesFormsFiniteFree : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  Module.Free (OE E) (TaylorWilesIntegralForms 𝒜 Q n) ∧ Module.Finite (OE E) (TaylorWilesIntegralForms 𝒜 Q n)
def Kap : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  Function.Injective (kap 𝒜 Q n) ∧ LinearMap.range (kap 𝒜 Q n) = TaylorWilesRationalForms 𝒜 Q n
def OpsEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  ∃ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act
def Stab : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act →
  ∀ p x, ∀ w ∈ ConstituentAtLevel 𝒜 Q n x, (act p).baseChange (Ql l) w ∈ ConstituentAtLevel 𝒜 Q n x
def Top : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  ⨆ x, ConstituentAtLevel 𝒜 Q n x = ⊤
def TrX : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act →
  ∀ (i : PlacesAwayFromTaylorWiles D Q) x, ∀ w ∈ ConstituentAtLevel 𝒜 Q n x, (act (MvPolynomial.X (Sum.inl i))).baseChange (Ql l) w =
    (gen (𝒜.A.r x) (frb i.1)⁻¹).val.trace • w
def Unr : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  ∀ x, ConstituentAtLevel 𝒜 Q n x ≠ ⊥ → ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F (Q.P i) P) →
    Unram D.L P (𝒜.A.r x)
def LocalConditionAtEll : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) → ConstituentAtLevel 𝒜 Q n x ≠ ⊥ → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    C D.L P (𝒜.A.r x)
def Tame : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act →
  ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) → ∀ (lam : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Ql l) (i : Fin q),
    (∃ w ∈ ConstituentAtLevel 𝒜 Q n x, w ≠ 0 ∧ ∀ p, (act p).baseChange (Ql l) w = lam p • w) →
    lam (DefiniteSystemTruncation.xiI (DefiniteSystemTruncation.residueCardinality D.F (Q.P i)) i) ≠ 0 → (∀ k : Fin m, lam (DefiniteSystemTruncation.uI (i, k)) ≠ 0) →
    ∃ c : Fin m → Ql l, (gen (𝒜.A.r x) (Q.φ i)⁻¹).val.charpoly = ∏ s, (Polynomial.X - Polynomial.C (c s)) ∧
      (∀ j : ℕ, ((gen (𝒜.A.r x) (Q.τ i)).val * (gen (𝒜.A.r x) (Q.φ i)⁻¹).val ^ j).trace =
        ∑ s, lam (DefiniteSystemTruncation.dI (i, s)) * c s ^ j) ∧
      ∀ k : Fin m, (DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : Ql l) ^ (k.val * (k.val + 1) / 2) * lam (DefiniteSystemTruncation.uI (i, k)) =
        ∏ s ∈ Finset.univ.filter (· ≤ k), c s
def Semi : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act →
  ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) → ∀ v ∈ ConstituentAtLevel 𝒜 Q n x,
    (act ((∏ i : Fin q, DefiniteSystemTruncation.xiI (DefiniteSystemTruncation.residueCardinality D.F (Q.P i)) i * DefiniteSystemTruncation.clearedEigenvalueDiscriminant (DefiniteSystemTruncation.residueCardinality D.F (Q.P i)) i *
      ∏ k : Fin m, DefiniteSystemTruncation.uI (i, k)) ^
      (q * m.factorial))).baseChange (Ql l) v ∈ Submodule.span (Ql l)
      {w | ∃ lam : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Ql l, w ∈ ConstituentAtLevel 𝒜 Q n x ∧ ∀ p, (act p).baseChange (Ql l) w = lam p • w}
def DenseQ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n →
  ∀ g ∈ Gal D.L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ w : PlacesAwayFromTaylorWiles D Q, (frb w.1)⁻¹ * g⁻¹ ∈ Gal N
def DenseCl : Prop := ∀ (L : Fld) (Dn : Set G),
  (∀ g ∈ Gal L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ h ∈ Dn, h * g⁻¹ ∈ Gal N) → (Gal L : Set G) ⊆ closure Dn
def UniformOpenSubgroupOfContinuous : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) (M : Type) [AddCommGroup M] [Module (OE E) M]
  [Module.Finite (OE E) M] [Module.Free (OE E) M] (t : G → Module.End (OE E) M),
  (∀ g ∈ Gal L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal L → ∀ v, ∃ v', t g' v - t g v = ((l : OE E) ^ n) • v') →
  ∀ b : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal N, ∀ v : M,
    ∃ v' : M, t (g * h) v - t g v = (l : OE E) ^ b • v'
def ScalarOnPiecesCommutes : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (M : Type) [AddCommGroup M] [Module (OE E) M]
  [Module.Finite (OE E) M] [Module.Free (OE E) M] (X : Type) (W : X → Submodule (Ql l) (Ql l ⊗[OE E] M))
  (a b : Module.End (OE E) M) (c : X → Ql l), ⨆ x, W x = ⊤ → (∀ x, ∀ w ∈ W x, a.baseChange (Ql l) w = c x • w) →
  (∀ x, ∀ w ∈ W x, b.baseChange (Ql l) w ∈ W x) → a * b = b * a
end T
end FramedDeformation.TameSemisimpleStatements
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.HeckeModuleAssembly
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L]

omit [NumberField D.L] in
theorem spec (x : I₀ D) : ∃ P, FramedDeformation.DefiniteUnitaryForms.Good D (frobeniusPlace x) ∧ TameTaylorWilesSystems.Ov (frobeniusPlace x) P ∧ IsFrob D.L P (frb x) :=
  Classical.choose_spec x.2

omit [NumberField D.L] in
theorem frobenius_mem_gal (w : I₀ D) : frb w ∈ Gal D.L := by
  obtain ⟨P, -, -, hP⟩ := spec w
  exact hP.1

omit [NumberField D.L] in
theorem eq_of_frobenius_inv_eq {q : ℕ} {Q : TaylorWilesPrimes q} {i j : PlacesAwayFromTaylorWiles D Q} (h : (frb j.1)⁻¹ = (frb i.1)⁻¹) : j = i :=
  Subtype.ext (Subtype.ext (inv_inj.1 h))

theorem fin_sub {K V X : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (W : X → Submodule K V) (htop : ⨆ x, W x = ⊤) :
    ∃ s : Finset X, ⨆ x : {x // x ∈ s ∧ W x ≠ ⊥}, W x.1 = ⊤ := by
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := K) (M := V)
  have hm : ∀ b : V, ∃ s : Finset X, b ∈ ⨆ x ∈ s, W x := fun b =>
    Submodule.mem_iSup_iff_exists_finset.1 (htop ▸ Submodule.mem_top)
  choose f hf using hm
  refine ⟨B.biUnion f, eq_top_iff.2 ?_⟩
  rw [← hB, Submodule.span_le]
  intro b hb
  have h1 : (⨆ x ∈ f b, W x) ≤ ⨆ x : {x // x ∈ B.biUnion f ∧ W x ≠ ⊥}, W x.1 := by
    refine iSup₂_le fun x hx => ?_
    by_cases h0 : W x = ⊥
    · rw [h0]; exact bot_le
    · exact le_iSup_of_le ⟨x, Finset.mem_biUnion.2 ⟨b, hb, hx⟩, h0⟩ le_rfl
  exact h1 (hf b)

theorem existsTaylorWilesHeckeModule_of (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (h1 : TameSemisimpleStatements.T.TaylorWilesFormsFiniteFree) (h3 : TameSemisimpleStatements.T.OpsEx) (h4 : TameSemisimpleStatements.T.Stab) (h5 : TameSemisimpleStatements.T.Top) (h6 : TameSemisimpleStatements.T.TrX)
    (h7 : TameSemisimpleStatements.T.Unr) (h8 : TameSemisimpleStatements.T.LocalConditionAtEll) (h9 : TameSemisimpleStatements.T.Tame) (h10 : TameSemisimpleStatements.T.Semi) (h11 : TameSemisimpleStatements.T.DenseCl) (h12 : TameSemisimpleStatements.T.UniformOpenSubgroupOfContinuous) (h13 : TameSemisimpleStatements.T.ScalarOnPiecesCommutes) (h14 : TameSemisimpleStatements.T.DenseQ) :
    FramedDeformation.AuxiliaryLevelStatements.T.ExistsTaylorWilesHeckeModule := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hOk polarization_condition hm hR hC hQ hDec
  have hy : HeckeModuleLevelHypotheses 𝒜 Q n := ⟨hOk, polarization_condition, hm, hR, hC, hQ, hDec⟩
  obtain ⟨hfree, hfin⟩ := h1 l E m D C iw ι wt R' q Q n 𝒜 hy
  obtain ⟨act, hact⟩ := h3 l E m D C iw ι wt R' q Q n 𝒜 hy
  have := hOk.fd
  obtain ⟨s, hs⟩ := fin_sub (K := Ql l) (ConstituentAtLevel 𝒜 Q n) (h5 l E m D C iw ι wt R' q Q n 𝒜 hy)
  let Xc := {x // x ∈ s ∧ ConstituentAtLevel 𝒜 Q n x ≠ ⊥}
  have hXc : Finite Xc := Finite.of_injective (fun x : Xc => (⟨x.1, x.2.1⟩ : {x // x ∈ s}))
    (by
      intro a b h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      simpa using h')
  let Dn : Set G := Set.range fun i : PlacesAwayFromTaylorWiles D Q => (frb i.1)⁻¹
  let t₀ : G → Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) := fun g =>
    if h : ∃ i : PlacesAwayFromTaylorWiles D Q, (frb i.1)⁻¹ = g then act (MvPolynomial.X (Sum.inl (Classical.choose h))) else 0
  have ht₀ : ∀ i : PlacesAwayFromTaylorWiles D Q, t₀ (frb i.1)⁻¹ = act (MvPolynomial.X (Sum.inl i)) := by
    intro i
    have h : ∃ j : PlacesAwayFromTaylorWiles D Q, (frb j.1)⁻¹ = (frb i.1)⁻¹ := ⟨i, rfl⟩
    simp only [t₀, dif_pos h, eq_of_frobenius_inv_eq (Classical.choose_spec h)]
  have hDn : Dn ⊆ Gal D.L := by
    rintro _ ⟨i, rfl⟩
    exact (Gal D.L).inv_mem (frobenius_mem_gal i.1)
  have hcl : (Gal D.L : Set G) ⊆ closure Dn := h11 D.L Dn fun g hg N hN => by
    obtain ⟨w, hw⟩ := h14 l E m D C iw ι wt R' q Q n 𝒜 hy g hg N hN
    exact ⟨_, ⟨w, rfl⟩, hw⟩
  have htr₀ : ∀ g ∈ Dn, ∀ x : Xc, ∀ w ∈ ConstituentAtLevel 𝒜 Q n x.1,
      (t₀ g).baseChange (Ql l) w = (gen (𝒜.A.r x.1) g).val.trace • w := by
    rintro _ ⟨i, rfl⟩ x w hw
    rw [ht₀ i]
    exact h6 l E m D C iw ι wt R' q Q n 𝒜 hy act hact i x.1 w hw
  obtain ⟨t', ht'D, ht'tr, ht'c⟩ := hHM l m E D.L (TaylorWilesIntegralForms 𝒜 Q n) Xc (fun x => 𝒜.A.r x.1) (fun x => ConstituentAtLevel 𝒜 Q n x.1)
    t₀ Dn hOk.fd hDn hcl (fun x => 𝒜.A.cont x.1) hs htr₀
  let t : G → Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) := fun g => if g ∈ Gal D.L then t' g else 0
  let rfam : Xc → Rep m (Ol l) := fun x => 𝒜.A.r x.1
  let Wfam : Xc → Submodule (Ql l) (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) := fun x => ConstituentAtLevel 𝒜 Q n x.1
  refine ⟨{ M := TaylorWilesIntegralForms 𝒜 Q n, act := act, Xc := Xc, r := rfam, W := Wfam,
            top := hs, t := t, comm := ?_, tr := ?_, stab := ?_, tcont := ?_, frob := ?_, dense := ?_,
            cont := (fun x => 𝒜.A.cont x.1), pol := (fun x => 𝒜.A.pol x.1),
            unr := (fun x => h7 l E m D C iw ι wt R' q Q n 𝒜 hy x.1 x.2.2),
            loc := (fun x hx => h8 l E m D C iw ι wt R' q Q n 𝒜 hy x.1 hx x.2.2),
            tame := (fun x hx => h9 l E m D C iw ι wt R' q Q n 𝒜 hy act hact x.1 hx),
            semi := (fun x hx => h10 l E m D C iw ι wt R' q Q n 𝒜 hy act hact x.1 hx) }, ?_⟩
  · intro g p
    by_cases hg : g ∈ Gal D.L
    · simp only [t, if_pos hg]
      exact h13 l E (TaylorWilesIntegralForms 𝒜 Q n) Xc (fun x => ConstituentAtLevel 𝒜 Q n x.1) (t' g) (act p)
        (fun x => (gen (𝒜.A.r x.1) g).val.trace) hs (ht'tr g hg)
        (fun x w hw => h4 l E m D C iw ι wt R' q Q n 𝒜 hy act hact p x.1 w hw)
    · simp only [t, if_neg hg, zero_mul, mul_zero]
  · intro g hg x w hw
    simp only [t, if_pos hg]
    exact ht'tr g hg x w hw
  · intro p x w hw
    exact h4 l E m D C iw ι wt R' q Q n 𝒜 hy act hact p x.1 w hw
  · refine h12 l E D.L (TaylorWilesIntegralForms 𝒜 Q n) t fun g hg k => ?_
    obtain ⟨U, hU, hU'⟩ := ht'c g hg k
    refine ⟨U, hU, fun g' hg'U hg'L v => ?_⟩
    simp only [t, if_pos hg, if_pos hg'L]
    exact hU' g' hg'U hg'L v
  · intro i
    refine ⟨frobenius_mem_gal i.1, ?_⟩
    have hi : (frb i.1)⁻¹ ∈ Gal D.L := (Gal D.L).inv_mem (frobenius_mem_gal i.1)
    show act (MvPolynomial.X (Sum.inl i)) = t (frb i.1)⁻¹
    simp only [t, if_pos hi, ht'D _ ⟨i, rfl⟩, ht₀ i]
  · intro g hg N hN
    obtain ⟨w, hw⟩ := h14 l E m D C iw ι wt R' q Q n 𝒜 hy g hg N hN
    exact ⟨w, hw⟩
  · exact ⟨LinearEquiv.refl _ _, fun i v => hact (Sum.inl i) v, fun z v => hact (Sum.inr (Sum.inl z)) v,
      fun z v => hact (Sum.inr (Sum.inr z)) v⟩

end FramedDeformation.HeckeModuleAssembly
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TWPlaceConjugacy

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) :
    AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem exists_gal_conj_of_liesOver {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := exists_gal_conj_of_liesOver hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

end
end FramedDeformation.TWPlaceConjugacy
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TWLevelSubgroup
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.IwahoriPowerSubgroupOpenFinite
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem taylorWilesLevel_le_level (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M : ℕ) : KlQ 𝒜 Q M ≤ 𝒜.U :=
  inf_le_left

theorem finite_quotient_taylorWilesLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M n : ℕ) (hD : D.Ok)
    (hQ : Q.Ok l n D.F D.L D.T) : Finite (𝒜.U ⧸ (KlQ 𝒜 Q M).subgroupOf 𝒜.U) := by
  have hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i) := fun i =>
    FramedDeformation.TWPlaceConjugacy.goodPlace_wQ hD hQ i
  have : ∀ i : Fin q, Finite (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m ⧸
      (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m M).subgroupOf (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m)) := fun i => finite_quotient_iwahoriPowerSubgroup M
  refine TameTaylorWilesSystems.ParahoricHeckeTheory.finite_quot _ (fun u (i : Fin q) => (QuotientGroup.mk ⟨𝒜.Fc.p (taylorWilesPlace Q i) u,
    𝒜.Fc.pU _ (hg i) u u.2⟩ : TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m ⧸
      (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m M).subgroupOf (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m))) fun u u' e => ?_
  rw [Subgroup.mem_subgroupOf]
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ u.2) u'.2, Subgroup.mem_iInf.2 fun i => ?_⟩
  have h2 := QuotientGroup.eq.1 (congrFun e i)
  rw [Subgroup.mem_subgroupOf] at h2
  simpa [Subgroup.mem_comap, map_mul, map_inv] using h2

theorem small_taylorWilesLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M n : ℕ) (hD : D.Ok)
    (hQ : Q.Ok l n D.F D.L D.T) : TameTaylorWilesSystems.Small (OE E) 𝒜.Δ (KlQ 𝒜 Q M) :=
  TameTaylorWilesSystems.IntegralTwistedLevel.small_sub (RingHom.id (OE E)) (taylorWilesLevel_le_level 𝒜 Q M) (finite_quotient_taylorWilesLevel 𝒜 Q M n hD hQ) 𝒜.A.small

theorem repOn_taylorWilesLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M : ℕ) : TameTaylorWilesSystems.RepOn (KlQ 𝒜 Q M) 𝒜.τ :=
  ⟨𝒜.A.rep.1, fun a ha b hb => 𝒜.A.rep.2 a (taylorWilesLevel_le_level 𝒜 Q M ha) b (taylorWilesLevel_le_level 𝒜 Q M hb)⟩

end FramedDeformation.TWLevelSubgroup
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TWLevelBasis
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.TWLevelSubgroup
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem forms_baseChange_taylorWilesLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (h : HeckeModuleLevelHypotheses 𝒜 Q n) :
    ∃ (d : ℕ) (b : Fin d → 𝒜.Γ → 𝒜.ι₀ → OE E), ∀ (A' : Type) [CommRing A'] (φ : OE E →+* A'),
      LinearIndependent A' (fun i => TameTaylorWilesSystems.pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => TameTaylorWilesSystems.pf φ (b i)) =
        TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) fun g => (𝒜.τ g).map φ :=
  TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜.Γ (OE E) 𝒜.ι₀ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (repOn_taylorWilesLevel 𝒜 Q _)
    (small_taylorWilesLevel 𝒜 Q _ n h.1 h.2.2.2.2.2.1)

theorem pushforward_ringHom_id {Γ ι A : Type} [CommRing A] (f : Γ → ι → A) : TameTaylorWilesSystems.pf (RingHom.id A) f = f := rfl

theorem exists_basis_forms_taylorWilesLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (h : HeckeModuleLevelHypotheses 𝒜 Q n) :
    ∃ (d : ℕ) (bM : Module.Basis (Fin d) (OE E) (TaylorWilesIntegralForms 𝒜 Q n)),
      LinearIndependent (Ql l) (fun i => cf 𝒜 Q n (bM i)) ∧
      Submodule.span (Ql l) (Set.range fun i => cf 𝒜 Q n (bM i)) = TaylorWilesRationalForms 𝒜 Q n := by
  obtain ⟨d, b, hb⟩ := forms_baseChange_taylorWilesLevel 𝒜 Q n h
  obtain ⟨h1, h2⟩ := hb (OE E) (RingHom.id _)
  simp only [pushforward_ringHom_id] at h1 h2
  have hs : Submodule.span (OE E) (Set.range b) = M1 𝒜 Q (l ^ n) := by
    rw [h2]; rfl
  refine ⟨d, (Module.Basis.span h1).map (LinearEquiv.ofEq _ _ hs), ?_⟩
  have e : (fun i => cf 𝒜 Q n ((Module.Basis.span h1).map (LinearEquiv.ofEq _ _ hs) i)) =
      fun i => TameTaylorWilesSystems.pf (algebraMap (OE E) (Ql l)) (b i) := by
    funext i; ext x j
    simp [cf, TameTaylorWilesSystems.pf, Module.Basis.span_apply]
  rw [e]
  exact hb (Ql l) (algebraMap (OE E) (Ql l))

end FramedDeformation.TWLevelBasis
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TWLevelBaseChange
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.TWLevelBasis
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem free_and_finite_taylorWilesForms (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (h : HeckeModuleLevelHypotheses 𝒜 Q n) :
    Module.Free (OE E) (TaylorWilesIntegralForms 𝒜 Q n) ∧ Module.Finite (OE E) (TaylorWilesIntegralForms 𝒜 Q n) := by
  obtain ⟨d, bM, -, -⟩ := exists_basis_forms_taylorWilesLevel 𝒜 Q n h
  exact ⟨Module.Free.of_basis bM, Module.Finite.of_basis bM⟩

theorem kap_basis (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) {d : ℕ}
    (bM : Module.Basis (Fin d) (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) :
    (kap 𝒜 Q n).comp (Finsupp.linearCombination (Ql l) (bM.baseChange (Ql l))) =
      Finsupp.linearCombination (Ql l) fun i => cf 𝒜 Q n (bM i) := by
  ext i : 2
  simp [kap, Module.Basis.baseChange_apply]

theorem kap_at (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (h : HeckeModuleLevelHypotheses 𝒜 Q n) :
    Function.Injective (kap 𝒜 Q n) ∧ LinearMap.range (kap 𝒜 Q n) = TaylorWilesRationalForms 𝒜 Q n := by
  obtain ⟨d, bM, hli, hsp⟩ := exists_basis_forms_taylorWilesLevel 𝒜 Q n h
  set bB := bM.baseChange (Ql l)
  have hk : kap 𝒜 Q n = (Finsupp.linearCombination (Ql l) fun i => cf 𝒜 Q n (bM i)).comp
      bB.repr.toLinearMap := by
    rw [← kap_basis 𝒜 Q n bM]
    ext x
    simp [bB]
  refine ⟨?_, ?_⟩
  · rw [hk]
    rw [LinearMap.coe_comp]
    exact Function.Injective.comp hli bB.repr.injective
  · rw [hk, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Finsupp.range_linearCombination, hsp]

end FramedDeformation.TWLevelBaseChange
end
end
section

theorem FramedDeformation.TameSemisimpleStatements.taylorWilesFormsFiniteFree_holds : FramedDeformation.TameSemisimpleStatements.T.TaylorWilesFormsFiniteFree := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 h
  exact FramedDeformation.TWLevelBaseChange.free_and_finite_taylorWilesForms 𝒜 Q n h

theorem FramedDeformation.TameSemisimpleStatements.kap_holds : FramedDeformation.TameSemisimpleStatements.T.Kap := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 h
  exact FramedDeformation.TWLevelBaseChange.kap_at 𝒜 Q n h

end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriEigenformStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

def TameWithNonzeroUEigenvalues : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act →
  ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) → ∀ (lam : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Ql l) (i : Fin q),
    (∀ k : Fin m, lam (DefiniteSystemTruncation.uI (i, k)) ≠ 0) →
    (∃ w ∈ ConstituentAtLevel 𝒜 Q n x, w ≠ 0 ∧ ∀ p, (act p).baseChange (Ql l) w = lam p • w) →
    lam (DefiniteSystemTruncation.xiI (DefiniteSystemTruncation.residueCardinality D.F (Q.P i)) i) ≠ 0 →
    ∃ c : Fin m → Ql l, (gen (𝒜.A.r x) (Q.φ i)⁻¹).val.charpoly = ∏ s, (Polynomial.X - Polynomial.C (c s)) ∧
      (∀ j : ℕ, ((gen (𝒜.A.r x) (Q.τ i)).val * (gen (𝒜.A.r x) (Q.φ i)⁻¹).val ^ j).trace =
        ∑ s, lam (DefiniteSystemTruncation.dI (i, s)) * c s ^ j) ∧
      ∀ k : Fin m, (DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : Ql l) ^ (k.val * (k.val + 1) / 2) * lam (DefiniteSystemTruncation.uI (i, k)) =
        ∏ s ∈ Finset.univ.filter (· ≤ k), c s

def uS {l : ℕ} [Fact l.Prime] {E : Cf l} {I : Type} {q m : ℕ} (lam : DefiniteSystemTruncation.THk E I q m →ₐ[OE E] Ql l) (i : Fin q)
    (j : ℕ) : Ql l :=
  if h : 0 < j ∧ j ≤ m then lam (DefiniteSystemTruncation.uI (i, ⟨j - 1, by omega⟩)) else 1

namespace T
def Place : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ i : Fin q,
  TameTaylorWilesSystems.Ov (taylorWilesPlace (D := D) Q i) (Q.P i) ∧ TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i) ∧
    (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : Ql l) = (DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : Ql l) ∧
    (Q.φ i)⁻¹ ∈ loc D.L (Q.P i) ∧ Q.τ i ∈ Ine (Q.P i) ⊓ Gal D.L ∧
    TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.τ i) = (uQ (D := D) Q i : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) ∧
    TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.φ i)⁻¹ = (pQ (D := D) Q i : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) ∧
    TameTaylorWilesSystems.Unif (pQ (D := D) Q i)
def IwahoriEigenformExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n), Real 𝒜 Q n act →
  ∀ x (lam : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Ql l) (i : Fin q), ∀ w ∈ ConstituentAtLevel 𝒜 Q n x, w ≠ 0 →
    (∀ p, (act p).baseChange (Ql l) w = lam p • w) →
    ∃ χ : Fin m → TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i) → Ql l, (∀ s, TameTaylorWilesSystems.IsTameChar (taylorWilesPlace (D := D) Q i) (χ s)) ∧
      (∀ s, χ s (uQ (D := D) Q i : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) = lam (DefiniteSystemTruncation.dI (i, s))) ∧
      kap 𝒜 Q n w ≠ 0 ∧
      kap 𝒜 Q n w ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ (taylorWilesPlace (D := D) Q i) m)
        (TameTaylorWilesSystems.chB (taylorWilesPlace (D := D) Q i) (fun i => i.val) χ) ∧
      ∀ j ≤ m, TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ (taylorWilesPlace (D := D) Q i) m)
        (TameTaylorWilesSystems.IwahoriSubgroup₃ (taylorWilesPlace (D := D) Q i) m) (TameTaylorWilesSystems.chB (taylorWilesPlace (D := D) Q i) (fun i => i.val) χ)
        (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q i) (TameTaylorWilesSystems.firstS m j)) (kap 𝒜 Q n w) = uS lam i j • kap 𝒜 Q n w
end T
end FramedDeformation.IwahoriEigenformStatements
end
end
