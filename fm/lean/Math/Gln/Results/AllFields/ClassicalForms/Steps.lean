import Gln.Results.AllFields.ClassicalForms.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex
open NumberField.mixedEmbedding (mixedSpaceOfRealSpace)
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk q finitePlaceEmbedding Sat KO Unif InfAt)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂ (GaloisRep HasPolynomial HasLevel FiniteLevel monic)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.MainStatements₂.Classical2 (two)

section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def Invariant (φ : G F n → ℂ) : Prop := ∀ (γ : GL (Fin n) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
def OpenLevel (φ : G F n → ℂ) : Prop := IsOpen {y | rt (finiteAdelicInclusion y) φ = φ}
def KFinite (φ : G F n → ℂ) : Prop := FiniteDimensional ℂ (Submodule.span ℂ {ψ | ∃ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), ψ = rt (jArch κ) φ})
def LaplaceFinite (φ : G F n → ℂ) : Prop := FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun m => total^[m] φ))
abbrev HasCharacter (η : (Ad F)ˣ →* ℂ) (φ : G F n → ℂ) : Prop := GeneralLinearForms.MainStatements₂.Spectrum.Central η φ
structure Aut (φ : G F n → ℂ) : Prop where
  finite : SmFin φ
  inv : Invariant φ
  laplace : LaplaceFinite φ
  growth (g) : ∃ (C : ℝ) (m : ℕ), ∀ h, ‖φ (g * jArch h)‖ ≤ C * height h ^ m
  cusp : AutomorphicRepresentation.HasVanishingConstantTerms φ
def slice (φ : G F n → ℂ) (y : GL (Fin n) (FiniteAdeleRingOf F)) (g : GL (Fin n) (InfiniteAdeleSpace F)) : ℂ := φ (jArch g * finiteAdelicInclusion y)
structure Slice (χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) : Prop where
  smooth : IsSmooth (up χ)
  growth : ∃ (C : ℝ) (m : ℕ), ∀ g, ‖χ g‖ ≤ C * height g ^ m
  cusp (i) : 0 < i → i < n → ∀ g, MeanZero fun x : Blk n i → InfiniteAdeleSpace F => χ (uni x * g)
structure Shares (φ ψ : G F n → ℂ) : Prop where
  compact : ∀ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), ∀ c : ℂ, rt (jArch κ) φ = c • φ → rt (jArch κ) ψ = c • ψ
  centre (z) (c : ℂ) : rt (jArch (blockScalarDiagonal n z)) φ = c • φ → rt (jArch (blockScalarDiagonal n z)) ψ = c • ψ
  place : AtInf fun _ _ j => (∀ c : ℂ, laplacian j φ = c • φ → laplacian j ψ = c • ψ) ∧ ∀ l, InfAt j φ l → InfAt j ψ l
  all (c : ℂ) : total φ = c • φ → total ψ = c • ψ
def AuxiliaryRepCondition (π : Rep F n) : Prop := π.Cuspidal ∧ π.Unitary
def Flat (π : Rep F n) : Prop := ∀ τ a, π.RecAt τ a → ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → a x = 1

def rot (θ : ℝ) : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] (by
  rw [det_fin_two_of, mul_neg, sub_neg_eq_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  exact one_ne_zero)
def HasWeight (φ : G F 2 → ℂ) (w : RealPlace F) (m : ℤ) : Prop := ∀ θ : ℝ, rt (realPlaceEmbedding₂ w (rot θ)) φ = exp (m * θ * I) • φ
def Weighted (k : RealPlace F → ℤ) (φ : G F 2 → ℂ) : Prop := (∀ w, HasWeight φ w (k w)) ∧ (∀ w, FixedCo φ w) ∧
  ∀ z : (InfiniteAdeleSpace F)ˣ, (∀ w, 0 < z.val.1 w) → rt (jArch (blockScalarDiagonal 2 z)) φ = φ
def Eigen (μ : InfinitePlace F → ℂ) (φ : G F n → ℂ) : Prop := (∀ w, laplacian (realPlaceEmbedding₂ w) φ = μ w.1 • φ) ∧ ∀ w, laplacian (complexPlaceAdelicEmbedding w) φ = μ w.1 • φ
def lower (w : RealPlace F) (φ : G F 2 → ℂ) : G F 2 → ℂ := lie (realPlaceEmbedding₂ w) !![1, 0; 0, -1] φ - I • lie (realPlaceEmbedding₂ w) !![0, 1; 1, 0] φ
def IsSection (p : Pt F) (s : GL (Fin 2) (InfiniteAdeleSpace F)) : Prop := s.val = !![mixedSpaceOfRealSpace p.2, p.1; 0, 1]
def Character (𝔫 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) →* ℂ) (η : (Ad F)ˣ →* ℂ) : Prop := IsUnitary η ∧ 𝔫 ≠ ⊥ ∧ ∀ v : Pl F, (v.asIdeal ∣ 𝔫 → χ v.asIdeal = 0) ∧
  (¬v.asIdeal ∣ 𝔫 → ∀ ϖ, Unif v ϖ → η (GeneralLinearGroup.det (finitePlaceEmbedding (n := 1) v (blockScalarDiagonal 1 ϖ))) = χ v.asIdeal)
end

def AllF (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F], P F
def AllN (P : ∀ (F : Type) [Field F] [NumberField F] (_ : ℕ), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → P F n

def St_mean : Prop := AllF fun F _ _ => ∀ (ι : Type) [Fintype ι], MeanZero (0 : (ι → InfiniteAdeleSpace F) → ℂ) ∧ ∀ u : (ι → InfiniteAdeleSpace F) → ℂ, Continuous u → MeanZero u →
  (∀ u', Continuous u' → MeanZero u' → MeanZero (u + u')) ∧ (∀ c : ℂ, MeanZero (c • u)) ∧ (∀ a, MeanZero fun x : ι → InfiniteAdeleSpace F => u (x + a)) ∧
  (∀ t : Fˣ, MeanZero fun x : ι → InfiniteAdeleSpace F => u (mixedEmbedding F t • x)) ∧ (∀ (ι' : Type) [Fintype ι'] (e : ι ≃ ι'), MeanZero fun x : ι' → InfiniteAdeleSpace F => u (x ∘ e)) ∧
  ∀ M : ℕ, M ≠ 0 → (∀ (b : ι → 𝓞 F) x, u (x + fun i => mixedEmbedding F (M * b i)) = u x) →
    ∫ x in Set.univ.pi fun _ : ι => ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F), u (M • x) = 0
structure Basic (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop where
  parts : (∀ g : G F n, ∃ y, g = jArch (infPart g) * finiteAdelicInclusion y) ∧ (∀ (h : GL (Fin n) (InfiniteAdeleSpace F)) y, infPart (jArch h * finiteAdelicInclusion y) = h ∧ Commute (jArch h) (finiteAdelicInclusion y)) ∧
    (∀ γ : GL (Fin n) F, GeneralLinearGroup.map (algebraMap F (Ad F)) γ = jArch (arch γ) * finiteAdelicInclusion (GeneralLinearGroup.map (algebraMap F (FiniteAdeleRingOf F)) γ)) ∧
    (∀ (v : Pl F) (x : GL (Fin n) _), infPart (finitePlaceEmbedding v x) = 1) ∧ Continuous (jArch : _ → G F n) ∧ Continuous (finiteAdelicInclusion : _ → G F n) ∧ Continuous (infPart : G F n → _)
  place : AtInf (F := F) (n := n) fun 𝕜 _ j => (∀ h, j h = jArch (infPart (j h))) ∧ (∀ κ ∈ UnitaryMatrices n 𝕜, infPart (j κ) ∈ UnitaryMatrices n (InfiniteAdeleSpace F)) ∧
    (∀ φ y X, lie j X (up (slice φ y)) = up (slice (lie j X φ) y)) ∧ (∀ φ y, laplacian j (up (slice φ y)) = up (slice (laplacian j φ) y)) ∧
    ∀ φ, IsSmooth φ → RamanujanSelberg.SmoothAt j φ ∧ ∀ X, IsSmooth (lie j X φ)
  named (P : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop) : AtInf P → (∀ w, P ℝ (realPlaceEmbedding₂ w)) ∧ ∀ w, P ℂ (complexPlaceAdelicEmbedding w)
  smooth (φ : G F n → ℂ) : (SmFin φ ↔ IsSmooth φ ∧ OpenLevel φ ∧ KFinite φ) ∧ (OpenLevel φ ↔ FiniteLevel φ) ∧ (IsSmooth φ → OpenLevel φ → Continuous φ) ∧
    (IsSmooth φ ↔ ∀ y, IsSmooth (up (slice φ y)))
  linear : ∃ S : Submodule ℂ (G F n → ℂ), (∀ φ, φ ∈ S ↔ IsSmooth φ) ∧ (∀ φ ∈ S, ∀ y, rt y φ ∈ S ∧ (fun g => φ (y * g)) ∈ S) ∧ (∃ T : Module.End ℂ S, ∀ φ, (T φ).1 = total φ.1) ∧
    AtInf fun _ _ j => (∀ X, ∃ T : Module.End ℂ S, ∀ φ, (T φ).1 = lie j X φ.1) ∧ (∃ T : Module.End ℂ S, ∀ φ, (T φ).1 = laplacian j φ.1) ∧
      (∀ u, ∃ T : Module.End ℂ S, ∀ φ, (T φ).1 = RamanujanSelberg.capelli j u φ.1) ∧ ∀ φ ∈ S, ∀ y, laplacian j (rt y φ) = rt y (laplacian j φ)
def St_basic : Prop := AllN Basic
structure Slices (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop where
  space : ∃ S : Submodule ℂ (GL (Fin n) (InfiniteAdeleSpace F) → ℂ), ∀ χ, χ ∈ S ↔ Slice χ
  left (χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) (σ) : IsCuspForm χ → Slice fun g => χ (arch σ * g)
  glue (φ : G F n → ℂ) : Invariant φ → OpenLevel φ → (∀ y, Slice (slice φ y)) → KFinite φ → LaplaceFinite φ → Aut φ
  restrict (φ : G F n → ℂ) (y) : Aut φ → Central (slice φ y) → IsCuspForm (slice φ y)
  central (φ : G F n → ℂ) (η y) : OpenLevel φ → IsUnitary η → HasCharacter η φ → Central (slice φ y)
  aut : ∃ S : Submodule ℂ (G F n → ℂ), ∀ φ, φ ∈ S ↔ Aut φ
def St_slices : Prop := AllN Slices
def St_extend : Prop := AllN fun F _ _ n => ∀ χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ, IsCuspForm χ → ∃ (r : ℕ) (φ : Fin r → G F n → ℂ) (η : Fin r → _),
  χ = ∑ i, slice (φ i) 1 ∧ ∀ i, Aut (φ i) ∧ IsUnitary (η i) ∧ HasCharacter (η i) (φ i) ∧ Shares (up χ) (φ i)

structure Spectral (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop where
  member (π : Rep F n) : AuxiliaryRepCondition π → ∃ η, IsUnitary η ∧ ∀ ψ ∈ π.V, Aut ψ ∧ HasCharacter η ψ ∧ (ψ ≠ 0 → RamanujanSelberg.IsCuspForm ψ ∧ IsVector ψ π)
  pieces (φ : G F n → ℂ) (η) : Aut φ → IsUnitary η → HasCharacter η φ → ∃ (r : ℕ) (π : Fin r → Rep F n) (ψ : Fin r → G F n → ℂ), φ = ∑ i, ψ i ∧
    ∀ i, AuxiliaryRepCondition (π i) ∧ ψ i ∈ (π i).V ∧ ψ i ≠ 0 ∧ HasCharacter η (ψ i) ∧ Shares φ (ψ i) ∧ ∀ y, rt (finiteAdelicInclusion y) φ = φ → rt (finiteAdelicInclusion y) (ψ i) = ψ i
  bounded (φ : G F n → ℂ) (η) : Aut φ → IsUnitary η → HasCharacter η φ → φ ≠ 0 → RamanujanSelberg.IsCuspForm φ
  nine (pos : 0 < n) : (∀ π : Rep F n, AuxiliaryRepCondition π → ∃ A h h', ∀ ψ, ψ ∈ π.V ↔ ψ = 0 ∨ ψ ∈ (GeneralLinearForms.MainStatements₂.CuspidalRep.mk n pos A h h').forms ∧ KFinite ψ) ∧
    ∀ A h h', ∃ π : Rep F n, AuxiliaryRepCondition π ∧ ∀ ψ, ψ ∈ π.V ↔ ψ = 0 ∨ ψ ∈ (GeneralLinearForms.MainStatements₂.CuspidalRep.mk n pos A h h').forms ∧ KFinite ψ
def St_spectral : Prop := AllN Spectral
def St_dimension : Prop := AllF fun F _ _ => ∀ (𝔫 : Ideal (𝓞 F)) η k μ, 𝔫 ≠ ⊥ → IsUnitary η → FiniteDimensional ℂ (Submodule.span ℂ
  {φ : G F 2 → ℂ | Aut φ ∧ HasCharacter η φ ∧ (∀ v, HasLevel v (multiplicity v.asIdeal 𝔫) φ) ∧ Weighted k φ ∧ Eigen μ φ})
structure Vectors (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop where
  vector (φ : G F n → ℂ) (a) : RamanujanSelberg.IsCuspForm φ → (∀ᶠ v in cofinite, Sat v φ (a v)) → ∃ π : Rep F n, (∀ π', IsVector φ π' ↔ π' = π) ∧ (∀ π' : Rep F n, π'.IsUnitaryCuspidalWithSatake a ↔ π' = π) ∧
    (∀ v b, Sat v φ b → π.HasSatakeParameters v b) ∧ (SmFin φ ↔ φ ∈ π.V) ∧ ∀ τ l, FiniteLevel φ → RamanujanSelberg.HasInfinitesimalCharacter τ φ l → ∀ ψ ∈ π.V, RamanujanSelberg.HasInfinitesimalCharacter τ ψ l
  satake (π : Rep F n) : AuxiliaryRepCondition π → (∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a) ∧ ∀ v, (∀ a a', π.HasSatakeParameters v a → π.HasSatakeParameters v a' → a = a') ∧
    ∀ ψ ∈ π.V, ψ ≠ 0 → (∀ x ∈ KO v n, rt (finitePlaceEmbedding v x) ψ = ψ) → ∃ a, Sat v ψ a ∧ π.HasSatakeParameters v a
  new (π : Rep F n) : AuxiliaryRepCondition π → ∀ U ≤ π.V, U ≠ ⊥ → (∀ ψ ∈ U, ∀ y, rt (finiteAdelicInclusion y) ψ ∈ U) → ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∃ ψ ∈ U, ψ ≠ 0 ∧
    ∀ v : Pl F, HasLevel v (multiplicity v.asIdeal 𝔫) ψ ∧ (¬v.asIdeal ∣ 𝔫 ↔ ∃ a, π.HasSatakeParameters v a)
def St_vectors : Prop := AllN Vectors

def St_bounds : Prop := AllN fun F _ _ n => ∀ π : Rep F n, AuxiliaryRepCondition π → (∃ μ, ∀ ψ ∈ π.V, Eigen μ ψ) ∧ (Flat π ↔ ∀ τ, ∀ ψ ∈ π.V, RamanujanSelberg.HasInfinitesimalCharacter τ ψ (Multiset.replicate n 0)) ∧ ∀ ψ ∈ π.V, ψ ≠ 0 →
  (∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ ψ l → ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m) ∧ (∀ τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ ψ l → RamanujanSelberg.HasInfinitesimalCharacter τ ψ l' → l = l') ∧
  (∀ w, FixedRe ψ w → (∀ l, InfAt (realPlaceEmbedding₂ w) ψ l → ∀ z ∈ l, z.re = 0) ∧ ∀ c, laplacian (realPlaceEmbedding₂ w) ψ = c • ψ → AtLeast ((n ^ 3 - n) / 24) c) ∧
  ∀ w, FixedCo ψ w → (∀ l, InfAt (complexPlaceAdelicEmbedding w) ψ l → ∀ z ∈ l, z.re = 0) ∧ ∀ c, laplacian (complexPlaceAdelicEmbedding w) ψ = c • ψ → AtLeast ((n ^ 3 - n) / 6) c
def St_weights : Prop := AllF fun F _ _ => ∀ π : Rep F 2, AuxiliaryRepCondition π → ∀ ψ ∈ π.V, ψ ≠ 0 → ∀ k μ, Weighted k ψ → Eigen μ ψ → (Flat π ↔ μ = quarter) ∧ ∀ w,
  (AtLeast (1 / 4) (μ w.1) ∨ ∃ l : ℤ, 2 ≤ l ∧ l ≤ |k w| ∧ Even (k w - l) ∧ μ w.1 = l / 2 * (1 - l / 2)) ∧ (μ w.1 = k w / 2 * (1 - k w / 2) → lower w ψ = 0)
def St_types : Prop := AllF fun F _ _ => ∀ π : Rep F 2, AuxiliaryRepCondition π → Flat π → ∀ k : RealPlace F → ℤ, (∀ w, ∀ ψ ∈ π.V, rt (realPlaceEmbedding₂ w (-1)) ψ = (-1 : ℂ) ^ k w • ψ) →
  ∃ ψ ∈ π.V, ψ ≠ 0 ∧ Weighted k ψ

structure Galois (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop where
  almost (π : Rep F n) (r) : AuxiliaryRepCondition π → (Belongs π r ↔ ∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a ∧ HasPolynomial r v (monic a))
  every (π : Rep F n) (r) : AuxiliaryRepCondition π → Belongs π r → (Set.range r).Finite ∧ FiniteCoverTheory.Statement.IsIrreducible r ∧ Flat π ∧ (∀ r', Belongs π r' ↔ ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹) ∧
    (∀ v, ((∃ a, π.HasSatakeParameters v a) ↔ ∃ P, HasPolynomial r v P) ∧ ∀ a, π.HasSatakeParameters v a → HasPolynomial r v (monic a)) ∧ ∃ M > 0, ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, z ^ M = 1
  forth (π : Rep F n) : AuxiliaryRepCondition π → Flat π → ∃ r, Belongs π r
  back (r : GaloisRep F ℂ n) : FiniteCoverTheory.Statement.IsIrreducible r → ∃ π, AuxiliaryRepCondition π ∧ Belongs π r
def St_galois : Prop := AllN Galois
def St_signs : Prop := AllF fun F _ _ => ∀ (π : Rep F 2) r w c, AuxiliaryRepCondition π → Belongs π r → IsConjugation w c → ∀ ψ ∈ π.V, rt (realPlaceEmbedding₂ w (-1)) ψ = (r c).val.det • ψ ∧
  (ψ ≠ 0 → HasWeight ψ w 0 → ∃ e : ℂ, (r c).val = e • 1 ∧ rt (realPlaceEmbedding₂ w (blockScalarDiagonal 1 (-1))) ψ = e • ψ)
def St_dihedral : Prop := AllF fun F _ _ => (∀ k : RealPlace F → ℤ, ∃ r : GaloisRep F ℂ 2, FiniteCoverTheory.Statement.IsIrreducible r ∧ ∀ w c, IsConjugation w c → (r c).val.det = (-1) ^ k w) ∧
  (∀ w : RealPlace F, ∃ c, IsConjugation w c) ∧ ∀ (S : Set (RealPlace F)) (𝔫 : Ideal (𝓞 F)), 𝔫 ≠ ⊥ → ∃ t : 𝓞 F, t ≠ 0 ∧ t - 1 ∈ 𝔫 ∧ ∀ w, 0 < (mixedEmbedding F t).1 w ↔ w ∈ S

structure Geometry (F : Type) [Field F] [NumberField F] (k : RealPlace F → ℤ) : Prop where
  action (f : Pt F → ℂ) : (∀ p, slash k f 1 p = f p) ∧ ∀ g h, Positive h → ∀ p ∈ upper, act h p ∈ upper ∧ slash k (slash k f g) h p = slash k f (g * h) p
  off (g) (p : Pt F) : act g p ∈ upper ↔ p ∈ upper
  sections : ∀ p ∈ upper (F := F), (∃ s, IsSection p s) ∧ ∀ s, IsSection p s → Positive s ∧ ∀ f g, Positive g → lift k f (g * s) = slash k f g p
  left (f : Pt F → ℂ) (g h) : Positive g → lift k (slash k f g) h = lift k f (g * h)
  weighted (f : Pt F → ℂ) : Weighted k (up (lift k f)) ∧ Central (lift k f) ∧ ∀ (z : (InfiniteAdeleSpace F)ˣ) g, lift k f (blockScalarDiagonal 2 z * g) = (∏ w, (SignType.sign (z.val.1 w) : ℂ) ^ k w) * lift k f g
  descend (χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) : Weighted k (up χ) → ∃ f, (∀ p ∉ upper, f p = 0) ∧ ∀ g, Positive g → lift k f g = χ g
  finite (φ : G F 2 → ℂ) : Weighted k φ → KFinite φ
  cut (χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) (μ) : IsCuspForm χ → Eigen μ (up χ) → let χ' := fun g => if Positive g then χ g else 0
    IsCuspForm χ' ∧ Eigen μ (up χ')
def St_geometry : Prop := AllF fun F _ _ => ∀ k, Geometry F k
def St_casimir : Prop := AllF fun F _ _ => ∀ k (f : Pt F → ℂ), (ContDiffOn ℝ (⊤ : ℕ∞) f upper ↔ IsSmooth (up (lift k f))) ∧ (ContDiffOn ℝ (⊤ : ℕ∞) f upper →
  (∀ (w : RealPlace F) (c : ℂ), let X := along (Pi.single w 1, 0) 0; let Y := along 0 (Pi.single w.1 1)
    (∀ p ∈ upper, -(p.2 w.1 : ℂ) ^ 2 * (X (X f) p + Y (Y f) p) + I * k w * p.2 w.1 * X f p = c * f p) ↔ laplacian (realPlaceEmbedding₂ w) (up (lift k f)) = c • up (lift k f)) ∧
  (∀ (w : ComplexPlace F) (c : ℂ), let X := along (0, Pi.single w 1) 0; let X' := along (0, Pi.single w I) 0; let Y := along 0 (Pi.single w.1 1)
    (∀ p ∈ upper, -(p.2 w.1 : ℂ) ^ 2 * (X (X f) p + X' (X' f) p + Y (Y f) p) + p.2 w.1 * Y f p = c * f p) ↔ laplacian (complexPlaceAdelicEmbedding w) (up (lift k f)) = c • up (lift k f)) ∧
  ∀ w, (∀ p ∉ upper, f p = 0) → lower w (up (lift k f)) = 0 → Holomorphic k f w)
def St_group : Prop := AllF fun F _ _ => ∀ k μ (f : Pt F → ℂ), IsMaass k μ f ↔ (∀ p ∉ upper, f p = 0) ∧ IsCuspForm (lift k f) ∧ Eigen μ (up (lift k f))

structure Cosets (F : Type) [Field F] [NumberField F] : Prop where
  ideles (𝔞 : Ideals F) : ∃ t : (FiniteAdeleRingOf F)ˣ, ∀ v : Pl F, Valued.v (t.val v) = WithZero.exp (-FractionalIdeal.count F v 𝔞.val)
  zero (𝔫 : Ideal (𝓞 F)) (k η) (φ : G F 2 → ℂ) : 𝔫 ≠ ⊥ → Invariant φ → OpenLevel φ → HasCharacter η φ → Adelises 𝔫 k 0 φ → φ = 0
  weighted (𝔫 : Ideal (𝓞 F)) (k η f) (φ : G F 2 → ℂ) : 𝔫 ≠ ⊥ → Invariant φ → OpenLevel φ → HasCharacter η φ → Adelises 𝔫 k f φ → Weighted k φ
  character (𝔫 : Ideal (𝓞 F)) (η) (φ : G F 2 → ℂ) : 𝔫 ≠ ⊥ → IsUnitary η → HasCharacter η φ → φ ≠ 0 → (∀ v, HasLevel v (multiplicity v.asIdeal 𝔫) φ) → ∃ χ, Character 𝔫 χ η
  descend (𝔫 : Ideal (𝓞 F)) (χ k μ η) (φ : G F 2 → ℂ) : Character 𝔫 χ η → Aut φ → HasCharacter η φ → (∀ v, HasLevel v (multiplicity v.asIdeal 𝔫) φ) → Weighted k φ → Eigen μ φ →
    ∃ f, IsForm 𝔫 χ k μ f ∧ Adelises 𝔫 k f φ
def St_cosets : Prop := AllF Cosets
def AdelisationStatement : Prop := AllF fun F _ _ => ∀ (𝔫 : Ideal (𝓞 F)) χ k μ f₀, IsForm 𝔫 χ k μ f₀ → f₀ ≠ 0 → ∃ η, Character 𝔫 χ η ∧
  ∀ f, IsForm 𝔫 χ k μ f → ∃ φ, Aut φ ∧ HasCharacter η φ ∧ Adelises 𝔫 k f φ ∧ Eigen μ φ
def St_operators : Prop := AllF fun F _ _ => (∀ (χ : Ideal (𝓞 F) →* ℂ) v, IsLinearMap ℂ fun f => hecke χ f v) ∧
  ∀ (𝔫 : Ideal (𝓞 F)) χ k η f (φ : G F 2 → ℂ), Character 𝔫 χ η → Invariant φ → OpenLevel φ → HasCharacter η φ → Adelises 𝔫 k f φ → (∀ 𝔞, ∀ p ∉ upper, f 𝔞 p = 0) →
    (∀ (v : Pl F) (b : ℂ), ¬v.asIdeal ∣ 𝔫 → (hecke χ f v = b • f ↔ Sat v φ (two b (χ v.asIdeal))) ∧ ∀ a, φ ≠ 0 → Sat v φ a → a = two a.sum (χ v.asIdeal)) ∧
    ∀ w (e : ℂ) (t : Fˣ), k w = 0 → rt (realPlaceEmbedding₂ w (blockScalarDiagonal 1 (-1))) φ = e • φ → (∀ w', 0 < (mixedEmbedding F t).1 w' ↔ w' ≠ w) →
      ∀ 𝔞, slash k (f (toPrincipalIdeal (𝓞 F) F t * 𝔞)) (arch (blockScalarDiagonal 1 t)) = e • f 𝔞

def St_selberg : Prop := AllN Selberg
def St_hyperbolic : Prop := AllF Hyperbolic
def St_hecke : Prop := AllF Hecke
def St_quarter : Prop := AllF Quarter
def ClassicalFormsAuxiliaryStep : Prop := AllF Tie
def St_rational : Prop := ∀ N > 0, Rational N

end MainClauses.ArithmeticGeometry.Congruence
