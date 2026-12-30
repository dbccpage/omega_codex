import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GramDeterminantReducible
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation.EndomorphismDenseSet

noncomputable section
namespace FramedDeformation.HeckeGeneratorFamilies
variable {l : ℕ} [Fact l.Prime]

def JdU {E : Cf l} {q m : ℕ} {J : Type} {M : Type} [AddCommGroup M] [Module (OE E) M]
    (act : NormFunctor.TTa E q m J →ₐ[OE E] Module.End (OE E) M) (b : ℕ) : Ideal (NormFunctor.TTa E q m J) where
  carrier := {f | ∀ v : M, ∃ v', act f v = (l : OE E) ^ b • v'}
  add_mem' := by
    intro f f' hf hf' v
    obtain ⟨v₁, h₁⟩ := hf v
    obtain ⟨v₂, h₂⟩ := hf' v
    exact ⟨v₁ + v₂, by rw [map_add, LinearMap.add_apply, h₁, h₂, smul_add]⟩
  zero_mem' := by
    intro v
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c f hf v
    obtain ⟨v₁, h₁⟩ := hf v
    exact ⟨act c v₁, by rw [smul_eq_mul, map_mul, Module.End.mul_apply, h₁, map_smul]⟩

def heckeGeneratorFamily (E : Cf l) (q m : ℕ) (I : ℕ → Type) :
    ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → ∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)) :=
  Sum.elim (Sum.elim (fun i n => X (Sum.inl (Sum.inl (i n)))) fun s _ => X (Sum.inr s))
    fun j _ => X (Sum.inl (Sum.inr j))

def generatorOrOne {m : ℕ} {R : Type} [One R] (g : Fin (m + 1) → R) (j : ℕ) : R :=
  if h : j < m + 1 then g ⟨j, h⟩ else 1

def GaloisRepExtendedIndex : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (δ : ℝ) (I : ℕ → Type) (I₀ : Type) (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G)
  (H : ∀ n, FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n))
  (act : ∀ n, NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (H n).M) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
  (𝔓 : Ideal (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)))) (B : CompleteNoetherianLocalAlgebra E) (σB : PS E (q * 1) →ₐ[OE E] B.R)
  (g : (∀ n, I n) ⊕ (Fin q × Fin m) → B.R) (z₀ : OPt B), FiniteDimensional ℚ_[l] E → D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) → C.Inv → C.Lim →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C.up D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) → 0 < δ →
  (∀ n i, δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖) →
  NormFunctor.C.GalOf → FramedDeformation.DefiniteSystemTruncation.T.LG0 → FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed →
  (∀ i, φ₀ i ∈ Gal D.L) → (∀ n, Function.Injective (φ₀ ∘ inj n)) →
  (∀ n p, act n (rename (Sum.map Sum.inl id) p) = (H n).act p) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop → (∀ n, b n ≤ n) →
  RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) ⧸ 𝔓)
    ((Ideal.Quotient.mk 𝔓).comp (NormFunctor.constantPolyPiHom E q m fun n => I n ⊕ Fin (m + 1))) →
  (∀ z : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l,
    (∀ o : OE E, z (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) (MvPowerSeries.C o)) = o) →
    𝔓 ≤ RingHom.ker z → NormFunctor.TorPtA U (fun n => JdU (act n) (b n)) z) →
  (∀ a, z₀ (σB a) = DerivedPatching.cc E (q * 1) a) →
  (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl i)) : OE E) : Ql l))) →
  (∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
    (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inr s)) : OE E) : Ql l))) →
  (∀ z : B.R →+* Ql l, ∃ w : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l, 𝔓 ≤ RingHom.ker w ∧
    (∀ a, w (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) a) = z (σB a)) ∧
    ∀ c, w (heckeGeneratorFamily E q m I (Sum.inl c)) = z (g c)) →
  ∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ z : Pt B, (∀ s, z₀ s = 0 → ‖z s‖ ≤ ε') →
    GalPt D U (fun _ : Fin 1 => 1) Q (InverseElementsAtLevel inj φ₀) ε (fun i b => z (σB (MvPowerSeries.X (finProdFinEquiv (i, b)))))
      fun γ => z (SequenceValue inj φ₀ g γ)

def IwahoriGeneratorRelations : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin m → ℤ) (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb))
  (q₀ e : ℕ) (φ : G) (E : Cf l) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) (I : ℕ → Type) (I₀ : Type)
  (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (H : ∀ n, FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n))
  (act : ∀ n, NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (H n).M) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
  (𝔓 : Ideal (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)))) (B : CompleteNoetherianLocalAlgebra E) (σB : PS E (q * 1) →ₐ[OE E] B.R)
  (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → B.R) (z₀ : OPt B),
  FiniteDimensional ℚ_[l] E → FramedDeformation.IwahoriSelfPatching.EichlerShimuraAllForms l m K ι → FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r B₀ U₀ → D.Ok → D.pol → D.L = K →
  (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  (∀ n, FramedDeformation.IwahoriSelfPatching.IwahoriExtendedAction (H n) U₀ q₀ e φ (act n)) →
  (∀ i, φ₀ i ∈ Gal D.L) → (∀ n, Function.Injective (φ₀ ∘ inj n)) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop → (∀ n, b n ≤ n) →
  (∀ z : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l,
    (∀ o : OE E, z (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) (MvPowerSeries.C o)) = o) →
    𝔓 ≤ RingHom.ker z → NormFunctor.TorPtA U (fun n => JdU (act n) (b n)) z) →
  IsDomain B.R → (∀ a, z₀ (σB a) = DerivedPatching.cc E (q * 1) a) → (∀ j, ((z₀ (g (Sum.inr j)) : OE E) : Ql l) ≠ 0) →
  (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl (Sum.inl i))) : OE E) : Ql l))) →
  (∀ z : B.R →+* Ql l, ∃ w : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l, 𝔓 ≤ RingHom.ker w ∧
    (∀ a, w (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) a) = z (σB a)) ∧ ∀ c, w (heckeGeneratorFamily E q m I c) = z (g c)) →
  ∃ N : ℕ → Fld, (∀ n, FiniteDimensional ℚ (N n)) ∧
    (∀ P ∈ U₀, ∀ s ∈ Ine P ⊓ Gal K, ∀ γ : ℕ → G, (∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n ∧ (γ n)⁻¹ * s ∈ Gal (N n)) →
      SequenceValue inj φ₀ (g ∘ Sum.inl) γ = m) ∧
    ∀ γ : ℕ → ℕ → G, (∀ k n, γ k n ∈ InverseElementsAtLevel inj φ₀ n ∧ (γ k n)⁻¹ * φ⁻¹ ^ k ∈ Gal (N n)) → ∀ j, 0 < j →
      ((FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (generatorOrOne (g ∘ Sum.inr)) ^ j).sum fun k c => c * SequenceValue inj φ₀ (g ∘ Sum.inl) (γ k)) = 0

end FramedDeformation.HeckeGeneratorFamilies
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies

noncomputable section
namespace FramedDeformation.GramOperatorAnnihilation
variable {l : ℕ} [Fact l.Prime]

def OperatorCongruent {E : Cf l} {M : Type} [AddCommGroup M] [Module (OE E) M] (b : ℕ) (A A' : Module.End (OE E) M) : Prop :=
  ∀ v : M, ∃ v', (A - A') v = (l : OE E) ^ b • v'

def levelVariables {E : Cf l} {q m : ℕ} {I : ℕ → Type} (n : ℕ) :
    (∀ n, I n) ⊕ Fin (m + 1) → NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) :=
  Sum.elim (fun i => X (Sum.inl (Sum.inl (i n)))) fun j => X (Sum.inl (Sum.inr j))

def vB {R : Type} {I : ℕ → Type} {q m : ℕ} (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → R) :
    (∀ n, I n) ⊕ Fin (m + 1) → R :=
  Sum.elim (fun i => g (Sum.inl (Sum.inl i))) fun j => g (Sum.inr j)

def pX {E : Cf l} {m : ℕ} {I : ℕ → Type} {I₀ : Type} (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (γ : ℕ → G) :
    MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E) :=
  if h : ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n then X (Sum.inl (ich h)) else 0

def rES {E : Cf l} {m : ℕ} {I : ℕ → Type} {I₀ : Type} (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (q₀ : ℕ)
    (γ : ℕ → ℕ → G) (j : ℕ) : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E) :=
  (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (generatorOrOne fun i : Fin (m + 1) => (X (Sum.inr i) : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E))) ^ j).sum
    fun k c => c * pX (E := E) inj φ₀ (γ k)

def prU {E : Cf l} {m : ℕ} {I : ℕ → Type} : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E) :=
  ∏ j : Fin (m + 1), X (Sum.inr j)

namespace T
def PtZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (q m : ℕ) (I : ℕ → Type) (M : ℕ → Type)
  [∀ n, AddCommGroup (M n)] [∀ n, Module (OE E) (M n)]
  (act : ∀ n, NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (M n)) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
  (𝔓 : Ideal (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)))) (B : CompleteNoetherianLocalAlgebra E) (σB : PS E (q * 1) →ₐ[OE E] B.R)
  (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → B.R) (z₀ : OPt B),
  FiniteDimensional ℚ_[l] E →
  (∀ z : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l,
    (∀ o : OE E, z (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) (MvPowerSeries.C o)) = o) →
    𝔓 ≤ RingHom.ker z → NormFunctor.TorPtA U (fun n => JdU (act n) (b n)) z) →
  IsDomain B.R →
  (∀ z : B.R →+* Ql l, ∃ w : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l, 𝔓 ≤ RingHom.ker w ∧
    (∀ a, w (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) a) = z (σB a)) ∧ ∀ c, w (heckeGeneratorFamily E q m I c) = z (g c)) →
  ∀ P : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E),
    (∀ᶠ n in (U : Filter ℕ), aeval (levelVariables n) P ∈ JdU (act n) (b n)) → aeval (vB g) P = 0

def GramOp : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (q : ℕ) (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m)
  (I : Type) (φ : I → G) (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) (ι : Type) [Fintype ι] (gs : ι → G), (∀ a, gs a ∈ Gal D.L) →
  ∃ dT : Module.End (OE E) H.M,
    (∀ x, ∀ w ∈ H.W x, dT.baseChange (Ql l) w =
      (Matrix.of fun a c => (gen (H.r x) (gs a * gs c)).val.trace).det • w) ∧
    ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (α : A →ₐ[OE E] Module.End (OE E) H.M) (b : ℕ)
      (p : ι → ι → A), (∀ a c, OperatorCongruent b (α (p a c)) (H.t (gs a * gs c))) → OperatorCongruent b (α (Matrix.of p).det) dT

def EndEqZeroOfVanishOnConstituents : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (q : ℕ) (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m)
  (I : Type) (φ : I → G) (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) (Ω : Module.End (OE E) H.M),
  (∀ x, ∀ w ∈ H.W x, Ω.baseChange (Ql l) w = 0) → Ω = 0

def OpRel : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (U₀ : Set (Ideal Zb))
  (q₀ e : ℕ) (φ : G) (E : Cf l) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) (I : ℕ → Type) (I₀ : Type)
  (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (H : ∀ n, FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n))
  (act : ∀ n, NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (H n).M) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
  (B : CompleteNoetherianLocalAlgebra E) (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → B.R) (z₀ : OPt B),
  FiniteDimensional ℚ_[l] E → D.Ok → D.pol → D.L = K →
  (∀ n, FramedDeformation.IwahoriSelfPatching.IwahoriExtendedAction (H n) U₀ q₀ e φ (act n)) → (∀ i, φ₀ i ∈ Gal D.L) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop →
  (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl (Sum.inl i))) : OE E) : Ql l))) →
  ∃ N : ℕ → Fld, (∀ n, FiniteDimensional ℚ (N n)) ∧
    ∃ Pd : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E), z₀ (aeval (vB g) Pd) ≠ 0 ∧
    (∀ P ∈ U₀, ∀ s ∈ Ine P ⊓ Gal K, ∀ γ : ℕ → G, (∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n ∧ (γ n)⁻¹ * s ∈ Gal (N n)) →
      ∀ n, aeval (levelVariables n) ((Pd * prU * (pX inj φ₀ γ - (m : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E)))) ^ (e + 1)) ∈ JdU (act n) (b n)) ∧
    ∀ γ : ℕ → ℕ → G, (∀ k n, γ k n ∈ InverseElementsAtLevel inj φ₀ n ∧ (γ k n)⁻¹ * φ⁻¹ ^ k ∈ Gal (N n)) → ∀ j, 0 < j →
      ∀ n, aeval (levelVariables n) ((Pd * prU * rES inj φ₀ q₀ γ j) ^ (e + 1)) ∈ JdU (act n) (b n)
end T
end FramedDeformation.GramOperatorAnnihilation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation

noncomputable section
namespace FramedDeformation.PolynomialSumRingMap
variable {l : ℕ} [Fact l.Prime]

theorem map_polynomial_sum_mul {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (P : Polynomial A) (y : ℕ → A) :
    φ (P.sum fun k c => c * y k) = (P.map φ).sum fun k c => c * φ (y k) := by
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  simp only [map_mul, Polynomial.coeff_map]
  symm
  apply Finset.sum_subset (Polynomial.support_map_subset φ P)
  intro k _ hk
  rw [Polynomial.notMem_support_iff, Polynomial.coeff_map] at hk
  rw [hk, zero_mul]

theorem iwahoriLinearFactorProduct_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (m q₀ : ℕ) (u : ℕ → A) :
    (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ u).map φ = FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (fun i => φ (u i)) := by
  unfold FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

theorem map_generatorOrOne {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ} (u : Fin (m + 1) → A) (j : ℕ) :
    φ (generatorOrOne u j) = generatorOrOne (fun i => φ (u i)) j := by
  unfold generatorOrOne
  split_ifs <;> simp

theorem aeval_auxPolynomial {E : Cf l} {q m : ℕ} {I : ℕ → Type} {I₀ : Type} (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) {R : Type}
    [CommRing R] [Algebra (OE E) R] (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → R) (γ : ℕ → G) :
    aeval (vB g) (pX (E := E) (m := m) inj φ₀ γ) = SequenceValue inj φ₀ (g ∘ Sum.inl) γ := by
  unfold pX SequenceValue
  split_ifs <;> simp [vB]

theorem aeval_eichlerShimuraRelation {E : Cf l} {q m : ℕ} {I : ℕ → Type} {I₀ : Type} (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) {R : Type}
    [CommRing R] [Algebra (OE E) R] (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → R) (q₀ : ℕ)
    (γ : ℕ → ℕ → G) (j : ℕ) :
    aeval (vB g) (rES (E := E) inj φ₀ q₀ γ j) =
      (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (generatorOrOne (g ∘ Sum.inr)) ^ j).sum fun k c => c * SequenceValue inj φ₀ (g ∘ Sum.inl) (γ k) := by
  unfold rES
  have h := map_polynomial_sum_mul (aeval (R := OE E) (vB g)).toRingHom
    (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (generatorOrOne fun i : Fin (m + 1) => (X (Sum.inr i) : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E))) ^ j)
    fun k => pX (E := E) inj φ₀ (γ k)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, Polynomial.map_pow, iwahoriLinearFactorProduct_map]
  simp only [aeval_auxPolynomial]
  congr 3
  funext i
  rw [map_generatorOrOne]
  congr 1
  funext k
  simp [vB]

theorem aeval_prod_iwahoriVariables_ne_zero {E : Cf l} {q m : ℕ} {I : ℕ → Type} (B : CompleteNoetherianLocalAlgebra E) [IsDomain B.R]
    (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → B.R) (z₀ : OPt B)
    (h : ∀ j, ((z₀ (g (Sum.inr j)) : OE E) : Ql l) ≠ 0) : aeval (vB g) (prU (E := E) (I := I) (m := m)) ≠ 0 := by
  rw [prU, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ hj => h j ?_
  simp only [aeval_X, vB, Sum.elim_inr] at hj
  simp only [hj, map_zero, ZeroMemClass.coe_zero]

end FramedDeformation.PolynomialSumRingMap
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation

noncomputable section
namespace FramedDeformation.PointVanishingCriterion
variable {l : ℕ} [Fact l.Prime]

theorem norm_prime_lt_one₁₃ : ‖(l : Ql l)‖ < 1 := by
  have h : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := map_natCast _ l
  rw [← h, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem eq_zero_of_forall_mk_span_pow_eq_zero {E' : Cf l} (ζ : OE E')
    (h : ∀ k, Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ k}) ζ = 0) : ζ = 0 := by
  have hb : ∀ k : ℕ, ‖(ζ : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
    intro k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp (h k))
    rw [← hc]
    push_cast
    rw [norm_mul, norm_pow]
    calc ‖(c : Ql l)‖ * ‖(l : Ql l)‖ ^ k ≤ 1 * ‖(l : Ql l)‖ ^ k := by
          gcongr
          exact NormFunctor.ConjugationIntegrality.norm_coe_integers_le_one₅ c
      _ = _ := one_mul _
  have ht : Tendsto (fun k : ℕ => ‖(l : Ql l)‖ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_prime_lt_one₁₃
  have h0 : ‖(ζ : Ql l)‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
  have h1 : (ζ : Ql l) = 0 := norm_le_zero_iff.mp h0
  exact Subtype.ext h1

theorem ptZero : FramedDeformation.GramOperatorAnnihilation.T.PtZero := by
  intro l _ E q m I M _ _ act U b 𝔓 B σB g z₀ hE hTor hdom hext P hP
  by_contra hne
  have hl : (l : B.R) ∉ (⊥ : Ideal B.R) := by
    intro h
    rw [Ideal.mem_bot] at h
    have h1 := congrArg (fun y => ((z₀ y : OE E) : Ql l)) h
    simp only [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) (by exact_mod_cast h1)
  obtain ⟨x, -, hx⟩ := (LocalLiftingRing.dens l E B hE).1 ⊥ Ideal.isPrime_bot hl _ (by simpa using hne)
  obtain ⟨w, hwP, hwσ, hwg⟩ := hext x.toRingHom
  have hwC : ∀ o : OE E, w (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) (MvPowerSeries.C o)) = o := by
    intro o
    rw [hwσ]
    have h2 : (MvPowerSeries.C o : PS E (q * 1)) = algebraMap (OE E) (PS E (q * 1)) o := rfl
    rw [h2, AlgHom.commutes]
    simp
    rfl
  obtain ⟨E', hE', z', t, hfin, hz', -, hk⟩ := hTor w hwC hwP
  let Gv : ((∀ n, I n) ⊕ Fin (m + 1)) → ∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)) :=
    Sum.elim (fun i n => X (Sum.inl (Sum.inl (i n)))) fun j _ => X (Sum.inl (Sum.inr j))
  let ζ : OE E' := eval₂ (NormFunctor.incO hE') (fun v => z' (Gv v)) P
  have hvar : ∀ v, ((z' (Gv v) : OE E') : Ql l) = x (vB g v) := by
    intro v
    rw [hz']
    cases v with
    | inl i => exact hwg (Sum.inl (Sum.inl i))
    | inr j => exact hwg (Sum.inr j)
  have hζ : ((ζ : OE E') : Ql l) = x (aeval (vB g) P) := by
    have e1 := eval₂_comp_left (OE E').subtype (NormFunctor.incO hE') (fun v => z' (Gv v)) P
    have e2 := eval₂_comp_left x.toRingHom (algebraMap (OE E) B.R) (vB g) P
    simp only [Subring.coe_subtype] at e1
    rw [aeval_def]
    change _ = x.toRingHom _
    rw [e1, e2]
    congr 1
    · ext o
      show ((NormFunctor.incO hE' o : OE E') : Ql l) = x (algebraMap (OE E) B.R o)
      rw [AlgHom.commutes]
      rfl
    · funext v
      exact hvar v
  have hζ0 : ζ = 0 := by
    refine eq_zero_of_forall_mk_span_pow_eq_zero ζ fun k => ?_
    obtain ⟨S, hS, xn, hxn, hxi⟩ := hk k
    have hev : ∀ᶠ n in (U : Filter ℕ), ∀ v ∈ P.vars, ∀ hn : n ∈ S,
        xn n hn (levelVariables n v) = Ideal.Quotient.mk _ (z' (Gv v)) := by
      rw [Filter.eventually_all_finset]
      intro v _
      cases v with
      | inl i => exact hxi (fun n => Sum.inl (i n))
      | inr j => exact hxi (fun _ => Sum.inr j)
    obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hP.and (show ∀ᶠ n in (U : Filter ℕ), n ∈ S from hS)).and hev).exists
    have hker := (hxn n hn2).1 hn1
    rw [RingHom.mem_ker] at hker
    rw [← hker]
    symm
    refine hom_congr_vars (f₁ := (xn n hn2).comp (aeval (levelVariables n)).toRingHom)
      (f₂ := (Ideal.Quotient.mk _).comp (eval₂Hom (NormFunctor.incO hE') fun v => z' (Gv v))) ?_ ?_ rfl
    · ext o
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, coe_eval₂Hom, eval₂_C]
      rw [MvPolynomial.algebraMap_eq]
      exact (hxn n hn2).2.1 o
    · intro v hv _
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom, eval₂_X]
      exact hn3 v hv hn2
  exact hx (by rw [← hζ, hζ0]; rfl)

end FramedDeformation.PointVanishingCriterion
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation FramedDeformation.PolynomialSumRingMap

noncomputable section

theorem FramedDeformation.HeckeGeneratorFamilies.iwahoriGeneratorRelations_of_ptZero_of_opRel (hPt : FramedDeformation.GramOperatorAnnihilation.T.PtZero) (hOp : FramedDeformation.GramOperatorAnnihilation.T.OpRel) : FramedDeformation.HeckeGeneratorFamilies.IwahoriGeneratorRelations := by
  intro l _ m K _ ι wt π r B₀ U₀ q₀ e φ E D C q Q I I₀ inj φ₀ H act U b 𝔓 B σB g z₀ hE hES hRd hOk polarization_condition hL hR hExt
    hφ hinj hU hb hbn hTor hdom hz₀ hzU hlim hext
  obtain ⟨N, hN, Pd, hPd, h1, h2⟩ :=
    hOp l m K U₀ q₀ e φ E D C q Q I I₀ inj φ₀ H act U b B g z₀ hE hOk polarization_condition hL hExt hφ hU hb hlim
  have hz := hPt l E q m I (fun n => (H n).M) act U b 𝔓 B σB g z₀ hE hTor hdom hext
  have hPd0 : aeval (vB g) Pd ≠ 0 := fun h => hPd (by rw [h, map_zero])
  have hU0 := aeval_prod_iwahoriVariables_ne_zero (E := E) (I := I) B g z₀ hzU
  refine ⟨N, hN, ?_, ?_⟩
  · intro P hP s hs γ hγ
    have h3 := hz _ (Filter.Eventually.of_forall (h1 P hP s hs γ hγ))
    rw [map_pow] at h3
    have h4 := pow_eq_zero_iff (n := e + 1) (by omega) |>.mp h3
    rw [map_mul, map_mul, map_sub, map_natCast, aeval_auxPolynomial] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 hPd0
      · exact absurd h6 hU0
    · exact sub_eq_zero.mp h5
  · intro γ hγ j hj
    have h3 := hz _ (Filter.Eventually.of_forall (h2 γ hγ j hj))
    rw [map_pow] at h3
    have h4 := pow_eq_zero_iff (n := e + 1) (by omega) |>.mp h3
    rw [map_mul, map_mul, aeval_eichlerShimuraRelation] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 hPd0
      · exact absurd h6 hU0
    · exact h5

theorem FramedDeformation.HeckeGeneratorFamilies.iwahoriGeneratorRelations_of_opRel (hOp : FramedDeformation.GramOperatorAnnihilation.T.OpRel) : FramedDeformation.HeckeGeneratorFamilies.IwahoriGeneratorRelations := FramedDeformation.HeckeGeneratorFamilies.iwahoriGeneratorRelations_of_ptZero_of_opRel FramedDeformation.PointVanishingCriterion.ptZero hOp

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies

noncomputable section
namespace FramedDeformation.ZRwSt
namespace T
def Fam : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (I : ℕ → Type) (I₀ : Type) (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G)
  (H : ∀ n, FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n)) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
  (B : CompleteNoetherianLocalAlgebra E) (g : ((∀ n, I n) ⊕ (Fin q × Fin m)) ⊕ Fin (m + 1) → B.R) (z₀ : OPt B),
  FiniteDimensional ℚ_[l] E → D.Ok → (∀ i, φ₀ i ∈ Gal D.L) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop →
  (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl (Sum.inl i))) : OE E) : Ql l))) →
  ∃ (gs : Fin (m * m) → G) (fam : Fin (m * m) → Fin (m * m) → ∀ n, I n) (N : ℕ → Fld),
    (∀ a, gs a ∈ Gal D.L) ∧ (∀ n, FiniteDimensional ℚ (N n)) ∧ (∀ n, Gal (N n) ≤ Gal D.L) ∧
    (∀ n, ∀ g ∈ Gal D.L, ∀ h ∈ Gal D.L ⊓ Gal (N n), ∀ v : (H n).M,
      ∃ v' : (H n).M, (H n).t (g * h) v - (H n).t g v = (l : OE E) ^ b n • v') ∧
    (∀ n a c, (φ₀ (inj n (fam a c n)))⁻¹ * (gs a * gs c)⁻¹ ∈ Gal (N n)) ∧
    (Matrix.of fun a c => z₀ (g (Sum.inl (Sum.inl (fam a c))))).det ≠ 0
end T
end FramedDeformation.ZRwSt
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation

noncomputable section
namespace FramedDeformation.ZRwA
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {M : Type} [AddCommGroup M] [Module (OE E) M] {b : ℕ}

theorem cg_refl (A : Module.End (OE E) M) : OperatorCongruent b A A := fun _ => ⟨0, by simp⟩

theorem cg_mul {A A' B B' : Module.End (OE E) M} (h1 : OperatorCongruent b A A') (h2 : OperatorCongruent b B B') :
    OperatorCongruent b (A * B) (A' * B') := by
  intro v
  obtain ⟨v1, e1⟩ := h1 (B v)
  obtain ⟨v2, e2⟩ := h2 v
  refine ⟨v1 + A' v2, ?_⟩
  have : (A * B - A' * B') v = (A - A') (B v) + A' ((B - B') v) := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]; abel
  rw [this, e1, e2, map_smul, smul_add]

theorem cg_pow {A A' : Module.End (OE E) M} (h : OperatorCongruent b A A') (k : ℕ) : OperatorCongruent b (A ^ k) (A' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact cg_refl 1
  | succ k ih => rw [pow_succ, pow_succ]; exact cg_mul ih h

theorem cg_sub {A A' : Module.End (OE E) M} (h : OperatorCongruent b A A') (C : Module.End (OE E) M) :
    OperatorCongruent b (A - C) (A' - C) := fun v => by
  obtain ⟨v', e⟩ := h v
  exact ⟨v', by rw [← e, sub_sub_sub_cancel_right]⟩

theorem cg_add {A A' B B' : Module.End (OE E) M} (h1 : OperatorCongruent b A A') (h2 : OperatorCongruent b B B') :
    OperatorCongruent b (A + B) (A' + B') := fun v => by
  obtain ⟨v1, e1⟩ := h1 v
  obtain ⟨v2, e2⟩ := h2 v
  refine ⟨v1 + v2, ?_⟩
  have : (A + B - (A' + B')) v = (A - A') v + (B - B') v := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply]; abel
  rw [this, e1, e2, smul_add]

theorem cg_sum {ι : Type} (s : Finset ι) (A A' : ι → Module.End (OE E) M) (h : ∀ i ∈ s, OperatorCongruent b (A i) (A' i)) :
    OperatorCongruent b (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cg_refl (b := b) (0 : Module.End (OE E) M)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact cg_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cg_zero {A : Module.End (OE E) M} (h : OperatorCongruent b A 0) (v : M) : ∃ v', A v = (l : OE E) ^ b • v' := by
  obtain ⟨v', e⟩ := h v
  exact ⟨v', by rw [← e, sub_zero]⟩

theorem mul_compatibility (f g : Module.End (OE E) M) (w : Ql l ⊗[OE E] M) :
    (f * g).baseChange (Ql l) w = f.baseChange (Ql l) (g.baseChange (Ql l) w) := by
  rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp]; rfl

end FramedDeformation.ZRwA
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation

noncomputable section
namespace FramedDeformation.ZRwB
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m}
  {I : Type} {φ : I → G}

theorem t_conj (hK : T.EndEqZeroOfVanishOnConstituents) (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) {g h : G} (hg : g ∈ Gal D.L) (hh : h ∈ Gal D.L) :
    H.t (g * h) = H.t (h * g) := by
  have := hK l E m D q Q C I φ H (H.t (g * h) - H.t (h * g)) ?_
  · exact sub_eq_zero.mp this
  intro x w hw
  have hr := (AutomorphicRepresentationsGL.isRep_genericFibre (H.cont x)).1
  rw [LinearMap.baseChange_sub, LinearMap.sub_apply, H.tr _ (mul_mem hg hh) x w hw,
    H.tr _ (mul_mem hh hg) x w hw]
  have e1 : (gen (H.r x) (g * h)).val.trace = (gen (H.r x) (h * g)).val.trace := by
    simp only [hr _ hg _ hh, hr _ hh _ hg, Units.val_mul]
    exact Matrix.trace_mul_comm _ _
  rw [e1, sub_self]

theorem baseChange_pow_eq_pow_smul (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) (f : Module.End (OE E) H.M) (x : H.Xc) (c : Ql l)
    (hf : ∀ w ∈ H.W x, f.baseChange (Ql l) w = c • w) (k : ℕ) :
    ∀ w ∈ H.W x, (f ^ k).baseChange (Ql l) w = c ^ k • w := by
  induction k with
  | zero =>
    intro w _
    rw [pow_zero, pow_zero, one_smul, Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.id_apply]
  | succ k ih =>
    intro w hw
    rw [pow_succ, FramedDeformation.ZRwA.mul_compatibility, hf w hw, LinearMap.map_smul, ih w hw, smul_smul, pow_succ']

theorem kill (hK : T.EndEqZeroOfVanishOnConstituents) (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) (gs : Fin (m * m) → G) (hgs : ∀ a, gs a ∈ Gal D.L)
    (dT : Module.End (OE E) H.M)
    (hdT : ∀ x, ∀ w ∈ H.W x, dT.baseChange (Ql l) w =
      (Matrix.of fun a c => (gen (H.r x) (gs a * gs c)).val.trace).det • w)
    (Y : Module.End (OE E) H.M) (e : ℕ)
    (hY : ∀ x, Irr (Gal D.L) (gen (H.r x)) → ∀ w ∈ H.W x, (Y ^ e).baseChange (Ql l) w = 0) :
    Y ^ (e + 1) * dT ^ (e + 1) = 0 := by
  apply hK l E m D q Q C I φ H
  intro x w hw
  rw [FramedDeformation.ZRwA.mul_compatibility, baseChange_pow_eq_pow_smul H dT x _ (hdT x) (e + 1) w hw, LinearMap.map_smul]
  by_cases hi : Irr (Gal D.L) (gen (H.r x))
  · rw [pow_succ' Y e, FramedDeformation.ZRwA.mul_compatibility, hY x hi w hw, map_zero, smul_zero]
  · have h0 : (Matrix.of fun a c => (gen (H.r x) (gs a * gs c)).val.trace).det = 0 :=
      FramedDeformation.ReducibleTraceGramZero.det_zero (gen (H.r x)) (AutomorphicRepresentationsGL.isRep_genericFibre (H.cont x)).1 hi (by simp) (fun a => ⟨gs a, hgs a⟩)
    rw [h0, zero_pow (Nat.succ_ne_zero e), zero_smul]

end FramedDeformation.ZRwB
end
end
