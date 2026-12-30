import Mathlib

open WittVector

noncomputable section
namespace PeriodRingTheory

section Rings
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]

abbrev Ainf : Type := WittVector p (PreTilt R p)

def kerTheta : Ideal (Ainf p R) := ⨅ n, RingHom.ker (fontaineThetaModPPow R p n)

abbrev AinfP : Type := Localization.Away (p : Ainf p R)

def kerThetaP : Ideal (AinfP p R) := (kerTheta p R).map (algebraMap _ _)

abbrev DeRhamPeriodRingPlus₂ : Type := AdicCompletion (kerThetaP p R) (AinfP p R)

abbrev BdR : Type := FractionRing (DeRhamPeriodRingPlus₂ p R)

def fil (m : ℕ) : Ideal (DeRhamPeriodRingPlus₂ p R) := RingHom.ker (AdicCompletion.evalₐ (kerThetaP p R) m)

def iota : Ainf p R →+* DeRhamPeriodRingPlus₂ p R :=
  (algebraMap (AinfP p R) (DeRhamPeriodRingPlus₂ p R)).comp (algebraMap (Ainf p R) (AinfP p R))

abbrev toB : DeRhamPeriodRingPlus₂ p R →+* BdR p R := algebraMap _ _

def zp : ℤ_[p] →+* DeRhamPeriodRingPlus₂ p R :=
  (iota p R).comp ((WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt R p))).comp
    (WittVector.equiv p).symm.toRingHom)

def qp : ℚ_[p] →+* DeRhamPeriodRingPlus₂ p R :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := zp p R) fun y => by
    have h : IsUnit (p : DeRhamPeriodRingPlus₂ p R) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := AinfP p R) (p : Ainf p R)).map
        (algebraMap (AinfP p R) (DeRhamPeriodRingPlus₂ p R))
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero y), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (h.pow _)

def pdEnv : Subring (DeRhamPeriodRingPlus₂ p R) :=
  Subring.closure (Set.range (iota p R) ∪
    {y | ∃ x ∈ kerTheta p R, ∃ n : ℕ, (n.factorial : DeRhamPeriodRingPlus₂ p R) * y = iota p R x ^ n})

def Acris : Set (DeRhamPeriodRingPlus₂ p R) :=
  {x | ∃ d : ℕ → DeRhamPeriodRingPlus₂ p R, (∀ k, d k ∈ pdEnv p R) ∧
    (∀ k, ∃ e ∈ pdEnv p R, d (k + 1) - d k = (p : DeRhamPeriodRingPlus₂ p R) ^ k * e) ∧
    ∀ m N : ℕ, ∀ᶠ k in Filter.atTop, ∃ a : Ainf p R,
      x - d k - (p : DeRhamPeriodRingPlus₂ p R) ^ N * iota p R a ∈ fil p R m}

def IsLog (y l : DeRhamPeriodRingPlus₂ p R) : Prop :=
  ∀ m : ℕ, l - ∑ n ∈ Finset.range m,
    qp p R ((-1) ^ n / (n + 1 : ℚ_[p])) * (y - 1) ^ (n + 1) ∈ fil p R (m + 1)

def IsCyclotomicPeriod₃ (t : DeRhamPeriodRingPlus₂ p R) : Prop :=
  ∃ ε : PreTilt R p, ε ≠ 1 ∧ IsLog p R (iota p R (teichmuller p ε)) t

def IsLogTeichmullerDivP (u : DeRhamPeriodRingPlus₂ p R) : Prop :=
  ∃ ϖ : PreTilt R p, IsLog p R (qp p R (p : ℚ_[p])⁻¹ * iota p R (teichmuller p ϖ)) u

def Bcris : Subring (BdR p R) :=
  Subring.closure (toB p R '' Acris p R ∪ {s | ∃ t, IsCyclotomicPeriod₃ p R t ∧ s * toB p R t = 1})

def Bst : Subring (BdR p R) :=
  Subring.closure ((Bcris p R : Set (BdR p R)) ∪ toB p R '' {u | IsLogTeichmullerDivP p R u})

def ainfMap (σ : R →+* R) : Ainf p R →+* Ainf p R :=
  WittVector.map (Perfection.map p (Ideal.quotientMap (Ideal.span {(p : R)}) σ (by
    rw [Ideal.span_le]; rintro _ rfl
    simp [Ideal.mem_comap, Ideal.mem_span_singleton_self])) : PreTilt R p →+* PreTilt R p)

def IsLift (σ : R →+* R) (φ : BdR p R →+* BdR p R) : Prop :=
  (∀ a, φ (toB p R (iota p R a)) = toB p R (iota p R (ainfMap p R σ a))) ∧
    ∀ x ∈ fil p R 1, ∃ y ∈ fil p R 1, φ (toB p R x) = toB p R y

variable {G : Type} [Group G] [MulSemiringAction G R] {d : ℕ}

def deRhamRepMatrix (ρ : G →* GL (Fin d) ℚ_[p]) (g : G) : Matrix (Fin d) (Fin d) (BdR p R) :=
  (ρ g : Matrix (Fin d) (Fin d) ℚ_[p]).map ((toB p R).comp (qp p R))

def Admissible (B : Subring (BdR p R)) (H : Subgroup G) (ρ : G →* GL (Fin d) ℚ_[p]) : Prop :=
  ∃ M N : Matrix (Fin d) (Fin d) (BdR p R), (∀ i j, M i j ∈ B) ∧ (∀ i j, N i j ∈ B) ∧
    M * N = 1 ∧ ∀ g ∈ H, ∀ φ, IsLift p R (MulSemiringAction.toRingHom G R g) φ →
      deRhamRepMatrix p R ρ g * M.map φ = M

def CAdmissible (ρ : G →* GL (Fin d) ℚ_[p]) : Prop :=
  ∃ M : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p R), M.det ∉ fil p R 1 ∧
    ∀ g φ, IsLift p R (MulSemiringAction.toRingHom G R g) φ → ∀ i j, ∃ y ∈ fil p R 1,
      (deRhamRepMatrix p R ρ g * (M.map (toB p R)).map φ - M.map (toB p R)) i j = toB p R y

end Rings

abbrev AlgClosureIntegers (O K : Type) [CommRing O] [Field K] [Algebra O K] : Type :=
  integralClosure O (AlgebraicClosure K)

abbrev GalK (K : Type) [Field K] : Type := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

instance (p : ℕ) (O K : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CharP (IsLocalRing.ResidueField O) p] :
    Fact (¬ IsUnit (p : AlgClosureIntegers O K)) := ⟨fun h => by
  have : FaithfulSMul O (AlgClosureIntegers O K) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b hab
    apply IsFractionRing.injective O K
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val hab
  have h2 : IsUnit (p : O) :=
    isUnit_of_map_unit (algebraMap O (AlgClosureIntegers O K)) _ (by simpa using h)
  simpa using h2.map (IsLocalRing.residue O)⟩

end PeriodRingTheory
