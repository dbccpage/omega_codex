import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Defs

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable (p : ℕ) [Fact p.Prime]

def Envelope : Prop :=
  ∃ γ : DividedPowers (RingHom.ker (thetaEnv p)),
    ∀ (R : Type) [CommRing R] (I : Ideal R) (δ : DividedPowers I) (f : Ainf p →+* R), (∀ x, θ p x = 0 → f x ∈ I) →
      ∃! F : Acris0 p →+* R, γ.IsDPMorphism δ F ∧ ∀ a, F (algebraMap _ _ a) = f a

def Universal : Prop :=
  IsAdicComplete (Ideal.span {(p : Acris p)}) (Acris p) ∧ (∀ c : ℂ_[p], (∃ z, thetaCris p z = c) ↔ ‖c‖ ≤ 1) ∧
  ∃ γ : DividedPowers (RingHom.ker (thetaCris p)),
    ∀ (R : Type) [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] (π : R →+* PadicComplexIntegers₃ p), Function.Surjective π →
      ∀ δ : DividedPowers (RingHom.ker π), ∃! F : Acris p →+* R, γ.IsDPMorphism δ F ∧ ∀ z, (π (F z) : ℂ_[p]) = thetaCris p z

structure Laws : Prop where
  pflat : (pb p).untilt = p ∧ ∀ (g : Γ p) e, σF g (pb p) = e * pb p ↔ e = kummerCocycle₃ g
  log : ∀ e : Fl p, e.untilt = 1 → ∀ y, IsLog e y ↔ y = logT e
  epsilon : IsPrimitiveRoot (ep p).untilt p ∧ tC p = logT (ep p ^ p)
  phi_t : extA good_φ (tC p) = p * tC p
  act_t : ∀ g : Γ p, extA (good_σ g) (tC p) =
    algebraMap (Ainf p) _ (algebraMap ℤ_[p] _ (cyclotomicCharacter (Qp p) p g.toRingEquiv).val) * tC p
  ext : ∀ F G : Acris p →+* Acris p, (∀ a : Ainf p, F (algebraMap _ _ a) = G (algebraMap _ _ a)) → F = G
  away : IsLocalization.Away (tC p) (Bcris p) ∧ IsUnit (p : Bcris p)
  act_one : ∀ x : Bst p, σS 1 x = x
  act_mul : ∀ (g h : Γ p) x, σS (g * h) x = σS g (σS h x)
  act_phi : ∀ (g : Γ p) x, σS g (φS x) = φS (σS g x)
  act_mono : ∀ (g : Γ p) x, σS g (BstMonodromy x) = BstMonodromy (σS g x)
  mono_phi : ∀ x : Bst p, BstMonodromy (φS x) = p * φS (BstMonodromy x)
  mono_exact : Function.Injective (crisToSt p) ∧ (∀ x, BstMonodromy x = 0 ↔ x ∈ (crisToSt p).range) ∧ Function.Surjective (BstMonodromy (p := p))
  deRham : IsDiscreteValuationRing (BdRPlus p) ∧ IsAdicComplete (RingHom.ker (thD p)) (BdRPlus p) ∧ IsFractionRing (BdRPlus p) (BdR p) ∧
    Function.Surjective (thD p) ∧ RingHom.ker (thD p) = .span {crisPlus p (tC p)} ∧ (∀ a, thD p (aD p a) = θ p a) ∧
    (W.tU p).val = algebraMap _ _ (crisPlus p (tC p))
  section_ : ∀ f : Qp p →ₐ[ℤ_[p]] BdR p, (∀ a, ∃ y, f a = algebraMap _ _ y ∧ thD p y = a) ↔ f = W.fZ p
  action_deRham : (∀ x : BdR p, σD 1 x = x) ∧ (∀ (g h : Γ p) x, σD (g * h) x = σD g (σD h x)) ∧ ∀ (g : Γ p) a, σD g (W.fZ p a) = W.fZ p (g a)
  toDeRham_act : ∀ (g : Γ p) x, semistableRingToDeRhamRing p (σS g x) = σD g (semistableRingToDeRhamRing p x)
  toDeRham_cris : (∀ z, crisToDeRham p (algebraMap _ _ z) = algebraMap _ _ (crisPlus p z)) ∧ ∀ x, semistableRingToDeRhamRing p (crisToSt p x) = crisToDeRham p x

structure Crystalline : Prop where
  unique : ∀ j, IsEmbedding j ↔ j = (semistableRingToDeRhamRing p).toRingHom
  injective : Function.Injective (crisPlus p) ∧ Function.Injective (crisToDeRham p)
  phi_injective : Function.Injective (φS (p := p))
  base : Function.Bijective (iR p ℤ_[p])
  max : Function.Injective (cM p ℤ_[p]) ∧ ∃ ψ : AmaxWithCoefficients p ℤ_[p] →+* Acris p,
    (∀ z, ψ (cM p _ z) = extA good_φ z) ∧ ∀ z, cM p _ (ψ z) = (mφ p _).M z
  fundamental : (∀ y, (∃ x, φB x = x ∧ crisToDeRham p x = y) ∧ y ∈ deRhamFiltration p 0 ↔ ∃ a : ℚ_[p], y = W.fZ p (algebraMap _ _ a)) ∧
    ∀ y, ∃ x, φB x = x ∧ y - crisToDeRham p x ∈ deRhamFiltration p 0

structure Constants : Prop where
  deRham : ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K → ∀ y, (∀ g ∈ K.fixingSubgroup, σD g y = y) ↔ ∃ a ∈ K, y = W.fZ p a
  semistable : ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K →
    (∀ x, (∀ g ∈ K.fixingSubgroup, σS g x = x) ↔ ∃ a ∈ unramifiedPart K, semistableRingToDeRhamRing p x = W.fZ p a) ∧
    ∀ a ∈ unramifiedPart K, ∃ x, crisToDeRham p x = W.fZ p a
  frobenius : (∃ g : Γ p, HasDegree g 1 0) ∧ ∀ g : Γ p, HasDegree g 1 0 → ∀ x a, semistableRingToDeRhamRing p x = W.fZ p a → semistableRingToDeRhamRing p (φS x) = W.fZ p (g a)
  disjoint : ∀ (K : PadicCoeffField p) (m : ℕ) (a : Fin m → Qp p) (x : Fin m → Bst p), (∀ i, a i ∈ K) → LinearIndependent (unramifiedPart K) a →
    ∑ i, W.fZ p (a i) * semistableRingToDeRhamRing p (x i) = 0 → x = 0

def Regular : Prop :=
  Function.Injective (semistableRingToDeRhamRing p) ∧ ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K →
    (∀ x y : Bst p, y ≠ 0 → (∀ g ∈ K.fixingSubgroup, σS g x * y = x * σS g y) → ∃ c, (∀ g ∈ K.fixingSubgroup, σS g c = c) ∧ x = c * y) ∧
    ∀ x : Bst p, x ≠ 0 → (∀ g ∈ K.fixingSubgroup, ∃ a : ℚ_[p], semistableRingToDeRhamRing p (σS g x) = W.fZ p (algebraMap _ _ a) * semistableRingToDeRhamRing p x) → IsUnit x

variable {p} {n : ℕ} (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p))

structure Admissibility : Prop where
  finite : FiniteDimensional (Qp p) (Dcris K ρ) ∧ FiniteDimensional (Qp p) (FontaineDst K ρ) ∧ FiniteDimensional (Qp p) (FontaineDdR K ρ)
  le : Module.finrank (Qp p) (FontaineDst K ρ) ≤ n * Module.finrank ℚ_[p] (unramifiedPart K) ∧ Module.finrank (Qp p) (FontaineDdR K ρ) ≤ n * Module.finrank ℚ_[p] K
  cris_eq : Function.Injective (onPeriods (Qp p) n (crisToSt p).toLinearMap) ∧
    (Dcris K ρ).map (onPeriods _ n (crisToSt p).toLinearMap) = FontaineDst K ρ ⊓ LinearMap.ker (mono p _ n)
  overK_le : Function.Injective (semistableToDeRham p (Qp p) n) ∧ scalarExtensionInDeRham K (FontaineDst K ρ) ≤ FontaineDdR K ρ ∧ ∀ M, IsSubobject K ρ M →
    Module.finrank (Qp p) (scalarExtensionInDeRham K M) * Module.finrank ℚ_[p] (unramifiedPart K) = Module.finrank (Qp p) M * Module.finrank ℚ_[p] K
  isocrystal : IsSubobject K ρ (FontaineDst K ρ) ∧ (FontaineDst K ρ).map (semistableFrobenius p _ n) = FontaineDst K ρ ∧ Function.Injective (semistableFrobenius p (Qp p) n) ∧
    mono p (Qp p) n * semistableFrobenius p _ n = (p : Qp p) • (semistableFrobenius p _ n * mono p _ n) ∧ ∃ m, FontaineDst K ρ ≤ LinearMap.ker (mono p _ n ^ m)
  crystalline : (IsCrystalline K ρ ↔ Submodule.span (Qp p ⊗[ℤ_[p]] Bcris p) (Dcris K ρ).carrier = ⊤) ∧
    (IsCrystalline K ρ ↔ Crys K.fixingSubgroup ρ) ∧ (IsCrystalline K ρ ↔ IsSemistable K ρ ∧ FontaineDst K ρ ≤ LinearMap.ker (mono p _ n))
  semistable : (IsSemistable K ρ ↔ Submodule.span (Qp p ⊗[ℤ_[p]] Bst p) (FontaineDst K ρ).carrier = ⊤) ∧
    (IsSemistable K ρ ↔ SSt K.fixingSubgroup ρ) ∧ (IsSemistable K ρ ↔ IsDeRham K ρ ∧ scalarExtensionInDeRham K (FontaineDst K ρ) = FontaineDdR K ρ)
  deRham : (IsDeRham K ρ ↔ Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) (FontaineDdR K ρ).carrier = ⊤) ∧
    (IsDeRham K ρ ↔ DeR K.fixingSubgroup ρ)
  monodromy : (IsDeRham K ρ ↔ ∃ L, IsSplitting K ρ L) ∧
    (IsDeRham K ρ ↔ Submodule.span (Qp p ⊗[ℤ_[p]] Bst p) (FontaineDpst K ρ).carrier = ⊤)

def Coefficients : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℤ_[p] E] (i : E →ₐ[ℤ_[p]] Qp p) (ρ₀ : Γ p → GL (Fin n) E),
    (∀ g ∈ K.fixingSubgroup, (ρ g).val = (ρ₀ g).val.map i) →
    (IsCrystalline K ρ₀ ↔ IsCrystalline K ρ) ∧ (IsSemistable K ρ₀ ↔ IsSemistable K ρ) ∧ (IsDeRham K ρ₀ ↔ IsDeRham K ρ)

structure WeilDeligne : Prop where
  exists_iff : IsDeRham K ρ ↔ ∃ r N, IsFontaineWeilDeligne K ρ r N
  choices : ∀ r N, IsFontaineWeilDeligne K ρ r N → ∀ L τ, IsSplitting K ρ L → ∃ b, IsFontaineWeilDeligneWith K ρ r N L τ b
  agrees : ∀ r N, IsFontaineWeilDeligne K ρ r N ↔ PadicHodge.IsWeilDeligneRepOf K.fixingSubgroup ρ r N
  unique : ∀ r N r' N', IsFontaineWeilDeligne K ρ r N → IsFontaineWeilDeligne K ρ r' N' → ∃ X : GL (Fin n) (Qp p), X.val * N = N' * X.val ∧
    ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → X.val * r g = r' g * X.val
  laws : ∀ r N, IsFontaineWeilDeligne K ρ r N → IsNilpotent N ∧ (∀ᶠ g in nhds 1, HasDegree g 0 0 → r g = 1) ∧
    ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → (p : Qp p) ^ i • (N * r g) = (p : Qp p) ^ j • (r g * N) ∧
      ∀ h ∈ K.fixingSubgroup, ∀ k l, HasDegree h k l → r (g * h) = r g * r h
  semistable : ∀ r N, IsFontaineWeilDeligne K ρ r N → (IsSemistable K ρ ↔ ∀ g ∈ K.fixingSubgroup, HasDegree g 0 0 → r g = 1) ∧
    (IsCrystalline K ρ ↔ IsSemistable K ρ ∧ N = 0)

structure Filtration : Prop where
  weights : ∀ τ : Γ p, ∃ h : Multiset ℤ, h.card = n ∧ Module.finrank (Qp p) (deRhamEmbeddingPart K ρ τ) = n ∧
    (∀ i, gradedPieceDim (deRhamEmbeddingPart K ρ τ) i = h.count i) ∧ ∀ h', HasHT K.fixingSubgroup ρ τ h' ↔ h' = h
  strict : ∀ i, DeRhamFiltrationTensor p (Qp p) n i =
    .span _ {x | ∃ j, ∃ c ∈ deRhamFiltration p (i - j), ∃ d ∈ FontaineDdR K ρ ⊓ DeRhamFiltrationTensor p _ n j, x = ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • d}

def WeaklyAdmissible : Prop :=
  ∀ (M) (h : IsSubobject K ρ M),
    let tN := ‖LinearMap.det ((semistableFrobenius p _ n).restrict h.phi)‖ ^ Module.finrank ℚ_[p] K
    let tH := (p : ℝ) ^ (-hodgeNumber (scalarExtensionInDeRham K M) * Module.finrank ℚ_[p] (unramifiedPart K))
    tN ≤ tH ∧ (M = FontaineDst K ρ → tN = tH)

def FullyFaithful : Prop :=
  ∀ (n' : ℕ) (ρ' : Γ p → GL (Fin n') (Qp p)), IsRep K ρ' → IsSemistable K ρ' →
    ∀ (f : FontaineDst K ρ →ₗ[Qp p] FontaineDst K ρ') (F : FontaineDdR K ρ →ₗ[Qp p] FontaineDdR K ρ'),
      (∀ d e : FontaineDst K ρ, e.val = semistableFrobenius p _ n d → (f e).val = semistableFrobenius p _ n' (f d)) →
      (∀ d e : FontaineDst K ρ, e.val = mono p _ n d → (f e).val = mono p _ n' (f d)) →
      (∀ a ∈ K, ∀ (d : FontaineDst K ρ) (e : FontaineDdR K ρ), e.val = ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p a) • semistableToDeRham p _ n d →
        (F e).val = ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p a) • semistableToDeRham p _ n' (f d)) →
      (∀ i (e : FontaineDdR K ρ), e.val ∈ DeRhamFiltrationTensor p _ n i → (F e).val ∈ DeRhamFiltrationTensor p _ n' i) →
      ∃! X : Matrix (Fin n') (Fin n) (Qp p), (∀ g ∈ K.fixingSubgroup, X * (ρ g).val = (ρ' g).val * X) ∧
        ∀ d : FontaineDst K ρ, (f d).val = X.map (algebraMap _ _) *ᵥ d.val

def Rings : Prop := ∀ (p : ℕ) [Fact p.Prime], Envelope p ∧ Universal p ∧ Laws p ∧ Crystalline p ∧ Constants p ∧ Regular p

def Functors : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ →
  Admissibility K ρ ∧ Coefficients K ρ ∧ WeilDeligne K ρ ∧ (IsDeRham K ρ → Filtration K ρ) ∧
    (IsSemistable K ρ → WeaklyAdmissible K ρ ∧ FullyFaithful K ρ)

end MainClauses.ArithmeticGeometry.Ring
