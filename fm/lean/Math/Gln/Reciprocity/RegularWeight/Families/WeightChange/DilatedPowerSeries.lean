import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Conjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsUniversalDilation {E : PadicCoeffField p} (A Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) (κ : Type) (ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R) (X : κ → Rs.R)
    (ϖ : LocalLiftingRing.OE E) (c : ℕ) : Prop :=
  ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A.R →ₐ[LocalLiftingRing.OE E] B.R) (x : κ → B.R), (∀ b : B.R, (p : B.R) * b = 0 → b = 0) →
    (∀ s ∈ 𝒮, φ s ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R * maximalIdeal B.R) → (∀ k, x k ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R * maximalIdeal B.R) →
    ∃! v : Rs.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ι = φ ∧ ∀ k, v (X k) = x k

def DilationExists : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) (κ : Type) [Finite κ]
  (ϖ : LocalLiftingRing.OE E) (c : ℕ), FramedDeformation.Unif ϖ → (∀ s ∈ 𝒮, s ∈ maximalIdeal A.R) →
  ∃ (n : ℕ) (a : Fin n → A.R) (Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R) (X : κ → Rs.R) (ξ : Fin n → Rs.R),
    Ideal.span (Set.range a) = Ideal.span 𝒮 ∧ (∀ i, a i ∈ 𝒮) ∧
    (∀ i, algebraMap (LocalLiftingRing.OE E) Rs.R (ϖ ^ c) * ξ i = ι (a i)) ∧ (∀ i, ξ i ∈ maximalIdeal Rs.R) ∧
    (∀ k, X k ∈ maximalIdeal Rs.R) ∧
    (∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : Rs.R →ₐ[LocalLiftingRing.OE E] C.R), v.comp ι = v'.comp ι → (∀ k, v (X k) = v' (X k)) →
      (∀ i, v (ξ i) = v' (ξ i)) → v = v') ∧
    ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A.R →ₐ[LocalLiftingRing.OE E] C.R) (x : κ → C.R) (w : Fin n → C.R), (∀ k, x k ∈ maximalIdeal C.R) →
      (∀ i, w i ∈ maximalIdeal C.R) → (∀ i, φ (a i) = algebraMap (LocalLiftingRing.OE E) C.R (ϖ ^ c) * w i) →
      ∃ v : Rs.R →ₐ[LocalLiftingRing.OE E] C.R, v.comp ι = φ ∧ (∀ k, v (X k) = x k) ∧ ∀ i, v (ξ i) = w i

def LocDer : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (pol : Prop) (L : Fld) (a : G → LocalLiftingRing.OE E)
  (r₀ : G → FramedDeformation.BlockMatrix₃ m (LocalLiftingRing.OE E)) (ι : Type) (Dv : ι → Subgroup G) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : ι → G → FramedDeformation.BlockMatrix₃ m R.R)
  (d : FramedDeformation.OPt R) (D : R.R →ₗ[LocalLiftingRing.OE E] Qp p), FramedDeformation.IsLoc pol L a r₀ Dv R ρ → DerAt d D →
  (∀ v, ∀ g ∈ Dv v, ∀ s t, D (ρ v g s t) = 0) → D = 0

def DilCong : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) (κ : Type)
  (ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R) (X : κ → Rs.R) (ϖ : LocalLiftingRing.OE E) (c e : ℕ) (d d' : FramedDeformation.OPt Rs), FramedDeformation.Unif ϖ →
  IsUniversalDilation p A Rs 𝒮 κ ι X ϖ c →
  (∀ s ∈ 𝒮, d (ι s) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) ∧ d' (ι s) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) ∧
    d (ι s) - d' (ι s) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + e) (LocalLiftingRing.OE E)) →
  (∀ k, d (X k) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) ∧ d' (X k) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) ∧
    d (X k) - d' (X k) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + e) (LocalLiftingRing.OE E)) →
  (∀ a, d (ι a) - d' (ι a) ∈ FramedDeformation.spanAlgebraMapPow ϖ e (LocalLiftingRing.OE E)) → ∀ x, d x - d' x ∈ FramedDeformation.spanAlgebraMapPow ϖ e (LocalLiftingRing.OE E)

def DiscRes : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (t : B.R) (ϖ : LocalLiftingRing.OE E) (c : ℕ),
  FramedDeformation.IsDisc B t → FramedDeformation.Unif ϖ → ∃ ψ : B.R →ₐ[LocalLiftingRing.OE E] B.R, ψ t = algebraMap (LocalLiftingRing.OE E) B.R (ϖ ^ c) * t ∧
    ∀ b₀ : FramedDeformation.OPt B, b₀ t = 0 → ∀ x, ψ x - algebraMap (LocalLiftingRing.OE E) B.R (b₀ x) ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R

def StepLocG : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m c : ℕ) (ι₀ : Type) [Fintype ι₀] (g : ι₀ → ℕ) (Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
  (k : Fld) (P : ι₀ → Ideal Zb) (j : ι₀ → Qb →+* Qp p) (ρ : ι₀ → G → Matrix (Fin m) (Fin m) Rs.R)
  (η : ι₀ → ℕ → G → Rs.Rˣ) (r : ℕ) (σ : Fin r → Rs.R) (ϖ : LocalLiftingRing.OE E) (IsB : ι₀ → Sg E → Prop) (kB : ι₀ → ℕ → Sg E → ℕ) (IsA : ι₀ → Γ p → Prop)
  (lo hi : ι₀ → Γ p → ℤ)
  (d : Fin 2 → (Rs.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)) (ρ₀ : Fin 2 → ι₀ → Γ p → GL (Fin m) (PadicHodge.OE E))
  (η₀ : Fin 2 → ι₀ → ℕ → Γ p → (PadicHodge.OE E)ˣ) (wt : Fin 2 → ι₀ → Γ p → Fin m → ℤ) (ew : Fin 2 → ι₀ → ℕ → Γ p → ℤ),
  FiniteDimensional ℚ k → (∀ i, PadicHodge.Ind (j i) (P i)) → (∀ i, Big (localGaloisComap (j i) k (P i)) E) → 1 ≤ c →
  (‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) →
  (∀ i, ∀ a ∈ loc k (P i), ∀ b ∈ loc k (P i), ρ i (a * b) = ρ i a * ρ i b) → (∀ i, ρ i 1 = 1) →
  (∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k (P i), h ∈ Gal N → ∀ a b,
    (ρ i h - 1) a b ∈ IsLocalRing.maximalIdeal Rs.R ^ K) →
  (∀ i, ∀ h ∈ loc k (P i), ∀ a b, (ρ i h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) Rs.R ϖ ^ c}) →
  (∀ i l, ∀ a ∈ loc k (P i), ∀ b ∈ loc k (P i), η i l (a * b) = η i l a * η i l b) →
  (∀ i l, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k (P i), h ∈ Gal N →
    ((η i l h : Rs.Rˣ) : Rs.R) - 1 ∈ IsLocalRing.maximalIdeal Rs.R ^ K) →
  (∀ i l h, h ∈ loc k (P i) → ((η i l h : Rs.Rˣ) : Rs.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) Rs.R ϖ ^ c}) →
  (∀ s (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), (∀ a b, D (a * b) = (d s a : Qp p) * D b + (d s b : Qp p) * D a) → (∀ l, D (σ l) = 0) →
    ∀ i l, ∀ h ∈ loc k (P i) ⊓ Ine (P i), D ((η i l h : Rs.Rˣ) : Rs.R) = 0) →
  (∀ s (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), (∀ a b, D (a * b) = (d s a : Qp p) * D b + (d s b : Qp p) * D a) →
    (∀ i, ∀ h ∈ loc k (P i), ∀ a b, D (ρ i h a b) = 0) → (∀ l, D (σ l) = 0) →
    (∀ i l, 1 ≤ l → l ≤ m → ∀ h ∈ loc k (P i), D ((η i l h : Rs.Rˣ) : Rs.R) = 0) → D = 0) →
  (∀ s i, ∀ γ ∈ localGaloisComap (j i) k (P i), ∀ a b, (((ρ₀ s i γ).val a b : PadicHodge.OE E) : Qp p) = d s (ρ i (res (j i) γ) a b)) →
  (∀ s i l, ∀ γ ∈ localGaloisComap (j i) k (P i), (((η₀ s i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    d s ((η i l (res (j i) γ) : Rs.Rˣ) : Rs.R)) →
  (∀ s i, BasePointHypotheses (localGaloisComap (j i) k (P i)) m (g i) (IsB i) (kB i) (IsA i) (lo i) (hi i) (ρ₀ s i) (η₀ s i) (wt s i) (ew s i)) →
  ∃ J₁ : Ideal Rs.R,
    (∀ s, FramedDeformation.TanLe J₁ (Fintype.card ι₀ * m ^ 2 + (∑ i, (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2)) + r) (d s)) ∧
    (∀ s, FramedDeformation.TanLe (J₁ ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (LocalLiftingRing.OE E) Rs.R (d s (σ l))))
      (Fintype.card ι₀ * m ^ 2 + ∑ i, (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2)) (d s)) ∧
    ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rs.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ ∀ i, IsPeriodDeRhamPoint Rs k (P i) (j i) (ρ i) (η i) (g i) (kB i) (IsA i) (lo i) (hi i) (y.comp f)) →
      J₁ ≤ RingHom.ker f

def PeriodPointLimitWithDegree : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (R₀ Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p m R₀.R Em Tp) (g : Pd.V → ℕ) (ιR : R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (η : Pd.V → ℕ → G → Rt.Rˣ) (kB : Pd.V → ℕ → Sg E → ℕ)
  (IsA : Pd.V → Γ p → Prop) (lo hi : Pd.V → Γ p → ℤ) (ew : Pd.V → ℕ → Γ p → ℤ) (Φ : (Em → Fin m → ℤ) → Prop)
  (lam : Em → Fin m → ℤ) (y : PolarisedDeformation.Pt R₀) (x : PolarisedDeformation.Pt Rt) (u : Tp → Qp p) (E₁ : PadicCoeffField p) (x₁ : Rt.R →+* PadicHodge.OE E₁),
  Pd.Ok E → Pd.IsLimitOfRefinedPoints Φ lam (y : R₀.R →+* Qp p) u → E ≤ E₁ → FinPt Rt x E₁ x₁ →
  (∀ v, ∃ β : GL (Fin m) (Qp p), ∀ h ∈ loc Pd.k (Pd.P v),
    (Pd.ρ v h).map (x.comp ιR) * β.val = β.val * (Pd.ρ v h).map y) →
  (∀ v i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v)
    (fun γ => Units.map x₁.toMonoidHom (η v i (res (Pd.j v) γ))) (Pd.aU lam u v i) (ew v i)) →
  (∀ w, Φ w → ∀ v, (∀ i δ, 1 ≤ i → i ≤ m → ew v i δ ≤ g v + partialWeightSum (Pd.hw w v δ) i) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB v i σ : ℤ) ≤ g v + partialWeightSum (Pd.hw w v δ) i - ew v i δ) ∧
    ∀ δ, IsA v δ → ∀ l, lo v δ ≤ Pd.hw w v δ l ∧ Pd.hw w v δ l ≤ hi v δ) →
  ∀ v, IsPeriodDeRhamPoint Rt Pd.k (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) x

def TanAdd : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (R₀ Rp Rs Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rp.R →ₐ[LocalLiftingRing.OE E] R₀.R)
  (ιs : Rp.R →ₐ[LocalLiftingRing.OE E] Rs.R) (ιR : R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (ft : Rs.R →ₐ[LocalLiftingRing.OE E] Rt.R) (κ : Type) (Xs : κ → Rs.R)
  (J : Ideal Rs.R) (d : FramedDeformation.OPt Rt), ft.comp ιs = ιR.comp f →
  (∀ D : Rt.R →ₗ[LocalLiftingRing.OE E] Qp p, DerAt d D → (∀ a, D (ιR a) = 0) → (∀ k, D (ft (Xs k)) = 0) → D = 0) →
  Module.finrank (Qp p) (PolarisedDeformation.Tan Rt (J.map ft) (FramedDeformation.OPt.pt d)) ≤
    Module.finrank (Qp p) (PolarisedDeformation.Tan Rs J (FramedDeformation.OPt.pt (d.comp ft))) +
    Module.finrank (Qp p) (PolarisedDeformation.Tan R₀ ((RingHom.ker ((d.comp ιR).comp f)).map f) (FramedDeformation.OPt.pt (d.comp ιR)))


def DilatedRingExistence : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (a c : ℕ)
  (g : Pd.V → ℕ) (IsB : Pd.V → Sg E → Prop) (kB : Pd.V → ℕ → Sg E → ℕ) (IsA : Pd.V → Γ p → Prop)
  (lo hi : Pd.V → Γ p → ℤ) (nB : ℕ) (blk : Pd.V → Fin m → Fin nB) (θ : Pd.V → Fin nB → Γ p → (PadicHodge.OE E)ˣ)
  (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (ηe : Fin 2 → Pd.V → ℕ → Γ p → (PadicHodge.OE E)ˣ)
  (ew₀ : Pd.V → ℕ → Γ p → ℤ) (u₀ : Tp → LocalLiftingRing.OE E)
  (Θ : Pd.V → ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (eΘ : Pd.V → ℕ → Fin r → Γ p → ℤ) (wΘ : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E)
  (ν₀ : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n₁ : Fin r → ℕ)
  (wt : Fin 2 → Pd.V → Γ p → Fin m → ℤ) (ew : Fin 2 → Pd.V → ℕ → Γ p → ℤ)
  (Φ : (Fin r → ℕ) → (Em → Fin m → ℤ) → Prop) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → ¬ D.pol → FramedDeformation.Unif ϖ → Pd.Ok E → Pd.k = D.L →
  (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R)) →
  (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  Pd.IsMultiplicativelyDetermined (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) → (∀ v (i : Fin (m + 1)), u₀ (Pd.tU v i) ≠ 0) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c →
  (∀ v b, ChR (Pd.H v) (θ v b) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((θ v b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v, Rp (Pd.H v) (fun h => (ρe 0 v h).val) ∧ (∀ h ∈ Pd.H v, ∀ s t, (ρe 0 v h).val s t ≠ 0 → blk v s = blk v t) ∧
    ∀ h ∈ Pd.H v, ∀ s t, ‖((((ρe 0 v h).val - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2)) →
  (∀ v, ∀ h ∈ Pd.H v, ∀ s t, (((ρe 1 v h).val s t : PadicHodge.OE E) : Qp p) =
    (((θ v (blk v s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
  (∀ v i, ChR (Pd.H v) (ηe 0 v i) ∧ ∀ h ∈ Pd.H v, ‖(((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖) →
  (∀ v i, ∀ h ∈ Pd.H v, (((ηe 1 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n₁ l) →
  (∀ v i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (ηe 0 v i) (Pd.aU ν₀ (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) v i) (ew₀ v i)) →
  (∀ v i l, ChR (Pd.H v) (Θ v i l) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v i l, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (Θ v i l)
      (((wΘ v i l : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ Pd.T v, Pd.π v δ ^ partialWeightSum (fun b : Fin m => dir l (Pd.em v δ) b.rev) i) (eΘ v i l) ∧
    (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ wΘ v i l - 1) →
  (∀ s v, BasePointHypotheses (Pd.H v) m (g v) (IsB v) (kB v) (IsA v) (lo v) (hi v) (ρe s v) (ηe s v) (wt s v) (ew s v)) →
  (∃ K : Set ℤ, K.Infinite ∧ ∀ k ∈ K, ∀ v (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ),
    (∀ h ∈ Pd.H v, ∀ s t, (((ρ h).val s t : PadicHodge.OE E) : Qp p) =
      ((((θ v (blk v s) h ^ k : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
    (∀ i, ∀ h ∈ Pd.H v, (((η i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
      (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
        ∏ l, ((((Θ v i l h ^ (k * (n₁ l : ℤ)) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p)) →
    (∀ i, 1 ≤ i → i ≤ m → HasPer (Pd.H v) (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (g v) (kB v i)) ∧
      ∀ δ, IsA v δ → PhiModuleTheory.T.IsTauDeRham (Pd.H v) (toL ρ) δ (lo v δ) (hi v δ)) →
  (∀ n w, Φ n w → ∀ v, (∀ i δ, 1 ≤ i → i ≤ m →
      ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ ≤ g v + partialWeightSum (Pd.hw w v δ) i) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB v i σ : ℤ) ≤ g v + partialWeightSum (Pd.hw w v δ) i - (ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ)) ∧
    ∀ δ, IsA v δ → ∀ b, lo v δ ≤ Pd.hw w v δ b ∧ Pd.hw w v δ b ≤ hi v δ) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
    (ρe e v γ).val.map (fun o : PadicHodge.OE E => (o : Qp p))) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  ∃ (Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (σR : Fin r → Rt.R) (Y : Pd.V → ℕ → Rt.R)
    (η : Pd.V → ℕ → G → Rt.Rˣ) (bR : Tp → Rt.R) (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt) (J₁ : Ideal Rt.R) (nY : ℕ) (tY : Fin nY → Tp) (cY : ℕ),
    (∀ i, σR i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 Rt.R * IsLocalRing.maximalIdeal Rt.R) ∧
    (∀ v i, Y v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 Rt.R * IsLocalRing.maximalIdeal Rt.R) ∧ (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → Y v i = 0) ∧
    (∀ i, dg 0 (σR i) = 0 ∧ dg 1 (σR i) = sc * (n₁ i : LocalLiftingRing.OE E) ∧ d₀ (σR i) = 0) ∧
    (∀ v i, 1 ≤ i → i ≤ m → dg 0 (Y v i) = 0 ∧ dg 1 (Y v i) = ∏ l, wΘ v i l ^ n₁ l - 1 ∧ d₀ (Y v i) = 0) ∧
    (dg 0).comp ιR = y₀ ∧ (dg 1).comp ιR = y₁ ∧ d₀.comp ιR = yS ∧ (∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) ∧
    (∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (Pd.tU v i) ^ Pd.ex t v i) ∧ (∀ v, bR (Pd.tU v 0) = 1) ∧
    (∀ v i, 1 ≤ i → i ≤ m → bR (Pd.tU v i) = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ (Pd.tU v i)) * (1 + Y v i)) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (yv : Pd.V → ℕ → B.R),
      (∀ b : B.R, (p : B.R) * b = 0 → b = 0) →
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, φ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ i, σv i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) → (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0) →
      ∃! w : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, w.comp ιR = φ ∧ (∀ i, w (σR i) = σv i) ∧ ∀ v i, w (Y v i) = yv v i) ∧
    (∀ v i, (∀ a ∈ loc D.L (Pd.P v), ∀ b ∈ loc D.L (Pd.P v), η v i (a * b) = η v i a * η v i b) ∧
      (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc D.L (Pd.P v), h ∈ Gal N →
        ((η v i h : Rt.Rˣ) : Rt.R) - 1 ∈ IsLocalRing.maximalIdeal Rt.R ^ K)) ∧
    (∀ v i (E' : PadicCoeffField p) (x : Rt.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σR l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (Pd.H v) (Pd.f v) u
        (if 1 ≤ i ∧ i ≤ m then ((x (1 + Y v i) : PadicHodge.OE E') : Qp p) / ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ n l else 1) ∧ ∀ γ ∈ Pd.H v,
        ((x ((η v i (res (Pd.j v) γ) : Rt.Rˣ) : Rt.R) : PadicHodge.OE E') : Qp p) = (((ηe 0 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ v i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p)) ∧
    (∀ (s : Fin 2) (k : ℕ), k ≤ r → FramedDeformation.TanLe (J₁ ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
      x = σR i - algebraMap (LocalLiftingRing.OE E) Rt.R (dg s (σR i))}) (stepDim p D Pd + (r - k)) (dg s)) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ (∀ v, IsPeriodDeRhamPoint Rt D.L (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) (y.comp f))) → J₁ ≤ RingHom.ker f) ∧
    (∀ (s : Fin 2) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (uv : Fin nY → B.R),
      (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
      (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (dg s (ιR x)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      (∀ i, σv i - algebraMap (LocalLiftingRing.OE E) B.R (dg s (σR i)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      (∀ j, uv j - algebraMap (LocalLiftingRing.OE E) B.R (dg s (bR (tY j))) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ιR = φ ∧ (∀ i, v (σR i) = σv i) ∧ ∀ j, v (bR (tY j)) = uv j) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
      v.comp ιR = v'.comp ιR → (∀ i, v (σR i) = v' (σR i)) → (∀ j, v (bR (tY j)) = v' (bR (tY j))) → v = v') ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R),
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, x ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
      ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ιR = x ∧ ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (s : B.R →ₐ[LocalLiftingRing.OE E] C.R),
        s.comp x = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp yS → s.comp v = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp d₀) ∧
    (∃ eY : Fin nY ≃ Pd.V × Fin m, ∀ j, tY j = Pd.tU (eY j).1 (eY j).2.succ)

def PeriodPointLaw : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (a c : ℕ)
  (g : Pd.V → ℕ) (IsB : Pd.V → Sg E → Prop) (kB : Pd.V → ℕ → Sg E → ℕ) (IsA : Pd.V → Γ p → Prop)
  (lo hi : Pd.V → Γ p → ℤ) (nB : ℕ) (blk : Pd.V → Fin m → Fin nB) (θ : Pd.V → Fin nB → Γ p → (PadicHodge.OE E)ˣ)
  (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (ηe : Fin 2 → Pd.V → ℕ → Γ p → (PadicHodge.OE E)ˣ)
  (ew₀ : Pd.V → ℕ → Γ p → ℤ) (u₀ : Tp → LocalLiftingRing.OE E)
  (Θ : Pd.V → ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (eΘ : Pd.V → ℕ → Fin r → Γ p → ℤ) (wΘ : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E)
  (ν₀ : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n₁ : Fin r → ℕ)
  (wt : Fin 2 → Pd.V → Γ p → Fin m → ℤ) (ew : Fin 2 → Pd.V → ℕ → Γ p → ℤ)
  (Φ : (Fin r → ℕ) → (Em → Fin m → ℤ) → Prop) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → ¬ D.pol → FramedDeformation.Unif ϖ → Pd.Ok E → Pd.k = D.L →
  (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R)) →
  (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  Pd.IsMultiplicativelyDetermined (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) → (∀ v (i : Fin (m + 1)), u₀ (Pd.tU v i) ≠ 0) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c →
  (∀ v b, ChR (Pd.H v) (θ v b) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((θ v b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v, Rp (Pd.H v) (fun h => (ρe 0 v h).val) ∧ (∀ h ∈ Pd.H v, ∀ s t, (ρe 0 v h).val s t ≠ 0 → blk v s = blk v t) ∧
    ∀ h ∈ Pd.H v, ∀ s t, ‖((((ρe 0 v h).val - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2)) →
  (∀ v, ∀ h ∈ Pd.H v, ∀ s t, (((ρe 1 v h).val s t : PadicHodge.OE E) : Qp p) =
    (((θ v (blk v s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
  (∀ v i, ChR (Pd.H v) (ηe 0 v i) ∧ ∀ h ∈ Pd.H v, ‖(((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖) →
  (∀ v i, ∀ h ∈ Pd.H v, (((ηe 1 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n₁ l) →
  (∀ v i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (ηe 0 v i) (Pd.aU ν₀ (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) v i) (ew₀ v i)) →
  (∀ v i l, ChR (Pd.H v) (Θ v i l) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v i l, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (Θ v i l)
      (((wΘ v i l : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ Pd.T v, Pd.π v δ ^ partialWeightSum (fun b : Fin m => dir l (Pd.em v δ) b.rev) i) (eΘ v i l) ∧
    (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ wΘ v i l - 1) →
  (∀ s v, BasePointHypotheses (Pd.H v) m (g v) (IsB v) (kB v) (IsA v) (lo v) (hi v) (ρe s v) (ηe s v) (wt s v) (ew s v)) →
  (∃ K : Set ℤ, K.Infinite ∧ ∀ k ∈ K, ∀ v (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ),
    (∀ h ∈ Pd.H v, ∀ s t, (((ρ h).val s t : PadicHodge.OE E) : Qp p) =
      ((((θ v (blk v s) h ^ k : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
    (∀ i, ∀ h ∈ Pd.H v, (((η i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
      (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
        ∏ l, ((((Θ v i l h ^ (k * (n₁ l : ℤ)) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p)) →
    (∀ i, 1 ≤ i → i ≤ m → HasPer (Pd.H v) (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (g v) (kB v i)) ∧
      ∀ δ, IsA v δ → PhiModuleTheory.T.IsTauDeRham (Pd.H v) (toL ρ) δ (lo v δ) (hi v δ)) →
  (∀ n w, Φ n w → ∀ v, (∀ i δ, 1 ≤ i → i ≤ m →
      ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ ≤ g v + partialWeightSum (Pd.hw w v δ) i) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB v i σ : ℤ) ≤ g v + partialWeightSum (Pd.hw w v δ) i - (ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ)) ∧
    ∀ δ, IsA v δ → ∀ b, lo v δ ≤ Pd.hw w v δ b ∧ Pd.hw w v δ b ≤ hi v δ) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
    (ρe e v γ).val.map (fun o : PadicHodge.OE E => (o : Qp p))) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  ∀ (Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (σR : Fin r → Rt.R) (Y : Pd.V → ℕ → Rt.R)
    (η : Pd.V → ℕ → G → Rt.Rˣ) (bR : Tp → Rt.R) (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt),
    (∀ i, σR i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 Rt.R * IsLocalRing.maximalIdeal Rt.R) ∧
    (∀ v i, Y v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 Rt.R * IsLocalRing.maximalIdeal Rt.R) ∧ (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → Y v i = 0) ∧
    (∀ i, dg 0 (σR i) = 0 ∧ dg 1 (σR i) = sc * (n₁ i : LocalLiftingRing.OE E) ∧ d₀ (σR i) = 0) ∧
    (∀ v i, 1 ≤ i → i ≤ m → dg 0 (Y v i) = 0 ∧ dg 1 (Y v i) = ∏ l, wΘ v i l ^ n₁ l - 1 ∧ d₀ (Y v i) = 0) ∧
    (dg 0).comp ιR = y₀ ∧ (dg 1).comp ιR = y₁ ∧ d₀.comp ιR = yS ∧ (∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) ∧
    (∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (Pd.tU v i) ^ Pd.ex t v i) ∧ (∀ v, bR (Pd.tU v 0) = 1) ∧
    (∀ v i, 1 ≤ i → i ≤ m → bR (Pd.tU v i) = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ (Pd.tU v i)) * (1 + Y v i)) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (yv : Pd.V → ℕ → B.R),
      (∀ b : B.R, (p : B.R) * b = 0 → b = 0) →
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, φ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ i, σv i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) → (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0) →
      ∃! w : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, w.comp ιR = φ ∧ (∀ i, w (σR i) = σv i) ∧ ∀ v i, w (Y v i) = yv v i) ∧
    (∀ v i, (∀ a ∈ loc D.L (Pd.P v), ∀ b ∈ loc D.L (Pd.P v), η v i (a * b) = η v i a * η v i b) ∧
      (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc D.L (Pd.P v), h ∈ Gal N →
        ((η v i h : Rt.Rˣ) : Rt.R) - 1 ∈ IsLocalRing.maximalIdeal Rt.R ^ K)) ∧
    (∀ v i (E' : PadicCoeffField p) (x : Rt.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σR l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (Pd.H v) (Pd.f v) u
        (if 1 ≤ i ∧ i ≤ m then ((x (1 + Y v i) : PadicHodge.OE E') : Qp p) / ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ n l else 1) ∧ ∀ γ ∈ Pd.H v,
        ((x ((η v i (res (Pd.j v) γ) : Rt.Rˣ) : Rt.R) : PadicHodge.OE E') : Qp p) = (((ηe 0 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ v i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p)) →
    (∀ (n : Fin r → ℕ) (y : PolarisedDeformation.Pt D.R₀) (x : PolarisedDeformation.Pt Rt) (β : FramedDeformation.FramedPlace D.F D.T → FramedDeformation.BlockMatrix₃ m (Qp p)),
      Pd.IsLimitOfRefinedPoints (Φ n) (ChangeOfWeight.wtN ν₀ dir n) (y : D.R₀.R →+* Qp p) (fun t => x (bR t)) →
      (∀ w, FramedDeformation.IsIdentityComponentMultiplierOne D.pol (β w) ∧ IsUnit (β w)) →
      (∀ w, ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w h).map (x.comp ιR) * β w = β w * (D.ρ w h).map y) →
      (∀ i, x (σR i) = ((sc * (n i : LocalLiftingRing.OE E) : LocalLiftingRing.OE E) : Qp p)) → (∀ v, IsPeriodDeRhamPoint Rt D.L (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) x))

def CurveThroughDiagonalPoints : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (a c : ℕ)
  (g : Pd.V → ℕ) (IsB : Pd.V → Sg E → Prop) (kB : Pd.V → ℕ → Sg E → ℕ) (IsA : Pd.V → Γ p → Prop)
  (lo hi : Pd.V → Γ p → ℤ) (nB : ℕ) (blk : Pd.V → Fin m → Fin nB) (θ : Pd.V → Fin nB → Γ p → (PadicHodge.OE E)ˣ)
  (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (ηe : Fin 2 → Pd.V → ℕ → Γ p → (PadicHodge.OE E)ˣ)
  (ew₀ : Pd.V → ℕ → Γ p → ℤ) (u₀ : Tp → LocalLiftingRing.OE E)
  (Θ : Pd.V → ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (eΘ : Pd.V → ℕ → Fin r → Γ p → ℤ) (wΘ : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E)
  (ν₀ : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n₁ : Fin r → ℕ)
  (wt : Fin 2 → Pd.V → Γ p → Fin m → ℤ) (ew : Fin 2 → Pd.V → ℕ → Γ p → ℤ)
  (Φ : (Fin r → ℕ) → (Em → Fin m → ℤ) → Prop) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → ¬ D.pol → FramedDeformation.Unif ϖ → Pd.Ok E → Pd.k = D.L →
  (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R)) →
  (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  Pd.IsMultiplicativelyDetermined (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) → (∀ v (i : Fin (m + 1)), u₀ (Pd.tU v i) ≠ 0) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c →
  (∀ v b, ChR (Pd.H v) (θ v b) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((θ v b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v, Rp (Pd.H v) (fun h => (ρe 0 v h).val) ∧ (∀ h ∈ Pd.H v, ∀ s t, (ρe 0 v h).val s t ≠ 0 → blk v s = blk v t) ∧
    ∀ h ∈ Pd.H v, ∀ s t, ‖((((ρe 0 v h).val - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2)) →
  (∀ v, ∀ h ∈ Pd.H v, ∀ s t, (((ρe 1 v h).val s t : PadicHodge.OE E) : Qp p) =
    (((θ v (blk v s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
  (∀ v i, ChR (Pd.H v) (ηe 0 v i) ∧ ∀ h ∈ Pd.H v, ‖(((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖) →
  (∀ v i, ∀ h ∈ Pd.H v, (((ηe 1 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n₁ l) →
  (∀ v i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (ηe 0 v i) (Pd.aU ν₀ (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) v i) (ew₀ v i)) →
  (∀ v i l, ChR (Pd.H v) (Θ v i l) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v i l, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (Θ v i l)
      (((wΘ v i l : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ Pd.T v, Pd.π v δ ^ partialWeightSum (fun b : Fin m => dir l (Pd.em v δ) b.rev) i) (eΘ v i l) ∧
    (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ wΘ v i l - 1) →
  (∀ s v, BasePointHypotheses (Pd.H v) m (g v) (IsB v) (kB v) (IsA v) (lo v) (hi v) (ρe s v) (ηe s v) (wt s v) (ew s v)) →
  (∃ K : Set ℤ, K.Infinite ∧ ∀ k ∈ K, ∀ v (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ),
    (∀ h ∈ Pd.H v, ∀ s t, (((ρ h).val s t : PadicHodge.OE E) : Qp p) =
      ((((θ v (blk v s) h ^ k : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
    (∀ i, ∀ h ∈ Pd.H v, (((η i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
      (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
        ∏ l, ((((Θ v i l h ^ (k * (n₁ l : ℤ)) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p)) →
    (∀ i, 1 ≤ i → i ≤ m → HasPer (Pd.H v) (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (g v) (kB v i)) ∧
      ∀ δ, IsA v δ → PhiModuleTheory.T.IsTauDeRham (Pd.H v) (toL ρ) δ (lo v δ) (hi v δ)) →
  (∀ n w, Φ n w → ∀ v, (∀ i δ, 1 ≤ i → i ≤ m →
      ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ ≤ g v + partialWeightSum (Pd.hw w v δ) i) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB v i σ : ℤ) ≤ g v + partialWeightSum (Pd.hw w v δ) i - (ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ)) ∧
    ∀ δ, IsA v δ → ∀ b, lo v δ ≤ Pd.hw w v δ b ∧ Pd.hw w v δ b ≤ hi v δ) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
    (ρe e v γ).val.map (fun o : PadicHodge.OE E => (o : Qp p))) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  ∀ (Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (σR : Fin r → Rt.R) (Y : Pd.V → ℕ → Rt.R)
    (η : Pd.V → ℕ → G → Rt.Rˣ) (bR : Tp → Rt.R) (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt) (J₁ : Ideal Rt.R),
    (∀ i, σR i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 Rt.R * IsLocalRing.maximalIdeal Rt.R) ∧
    (∀ v i, Y v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 Rt.R * IsLocalRing.maximalIdeal Rt.R) ∧ (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → Y v i = 0) ∧
    (∀ i, dg 0 (σR i) = 0 ∧ dg 1 (σR i) = sc * (n₁ i : LocalLiftingRing.OE E) ∧ d₀ (σR i) = 0) ∧
    (∀ v i, 1 ≤ i → i ≤ m → dg 0 (Y v i) = 0 ∧ dg 1 (Y v i) = ∏ l, wΘ v i l ^ n₁ l - 1 ∧ d₀ (Y v i) = 0) ∧
    (dg 0).comp ιR = y₀ ∧ (dg 1).comp ιR = y₁ ∧ d₀.comp ιR = yS ∧ (∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) ∧
    (∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (Pd.tU v i) ^ Pd.ex t v i) ∧ (∀ v, bR (Pd.tU v 0) = 1) ∧
    (∀ v i, 1 ≤ i → i ≤ m → bR (Pd.tU v i) = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ (Pd.tU v i)) * (1 + Y v i)) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (yv : Pd.V → ℕ → B.R),
      (∀ b : B.R, (p : B.R) * b = 0 → b = 0) →
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, φ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ i, σv i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) → (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0) →
      ∃! w : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, w.comp ιR = φ ∧ (∀ i, w (σR i) = σv i) ∧ ∀ v i, w (Y v i) = yv v i) ∧
    (∀ v i, (∀ a ∈ loc D.L (Pd.P v), ∀ b ∈ loc D.L (Pd.P v), η v i (a * b) = η v i a * η v i b) ∧
      (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc D.L (Pd.P v), h ∈ Gal N →
        ((η v i h : Rt.Rˣ) : Rt.R) - 1 ∈ IsLocalRing.maximalIdeal Rt.R ^ K)) ∧
    (∀ v i (E' : PadicCoeffField p) (x : Rt.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σR l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (Pd.H v) (Pd.f v) u
        (if 1 ≤ i ∧ i ≤ m then ((x (1 + Y v i) : PadicHodge.OE E') : Qp p) / ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ n l else 1) ∧ ∀ γ ∈ Pd.H v,
        ((x ((η v i (res (Pd.j v) γ) : Rt.Rˣ) : Rt.R) : PadicHodge.OE E') : Qp p) = (((ηe 0 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ v i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p)) →
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ (∀ v, IsPeriodDeRhamPoint Rt D.L (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) (y.comp f))) → J₁ ≤ RingHom.ker f) →
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : Rt.R →ₐ[LocalLiftingRing.OE E] B.R) (b b' : FramedDeformation.OPt B), IsDomain B.R ∧ (p : B.R) ≠ 0 ∧
      J₁ ≤ RingHom.ker φ ∧ (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (d₀ x) ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R) ∧
      b.comp φ = dg 0 ∧ b'.comp φ = dg 1

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
namespace DilatedUnitProduct

theorem prod_one_add {R ι : Type} [CommRing R] [IsLocalRing R] (s : Finset ι) (y : ι → R) (e : ι → ℕ)
    (hy : ∀ i, y i ∈ IsLocalRing.maximalIdeal R) :
    ∏ i ∈ s, (1 + y i) ^ e i - 1 ∈ IsLocalRing.maximalIdeal R := by
  have h : ∀ i, (1 + y i) ^ e i - 1 ∈ IsLocalRing.maximalIdeal R := fun i => by
    obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (1 + y i) 1 (e i)
    rw [one_pow] at hk
    rw [hk]
    exact Ideal.mul_mem_right _ _ (by simpa using hy i)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have e1 : (1 + y a) ^ e a * ∏ i ∈ s, (1 + y i) ^ e i - 1 =
      ((1 + y a) ^ e a - 1) * ∏ i ∈ s, (1 + y i) ^ e i + (∏ i ∈ s, (1 + y i) ^ e i - 1) := by ring
    rw [e1]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (h a)) ih

variable {p : ℕ} [Fact p.Prime]

theorem bR_eq_mul_one_add {E : PadicCoeffField p} {Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Tp V : Type} [Fintype V] {m : ℕ} (tU : V → ℕ → Tp)
    (ex : Tp → V → Fin (m + 1) → ℕ) (u₀ : Tp → LocalLiftingRing.OE E) (bR : Tp → Rt.R) (Y : V → ℕ → Rt.R) (d : FramedDeformation.OPt Rt)
    (hmul : ∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (tU v i) ^ ex t v i) (h0 : ∀ v, bR (tU v 0) = 1)
    (hi : ∀ v i, 1 ≤ i → i ≤ m → bR (tU v i) = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ (tU v i)) * (1 + Y v i))
    (hY : ∀ v i, Y v i ∈ IsLocalRing.maximalIdeal Rt.R) (hdY : ∀ v i, 1 ≤ i → i ≤ m → d (Y v i) = 0)
    (hu0 : ∀ v, u₀ (tU v 0) = 1) (hu : ∀ t, u₀ t = ∏ v, ∏ i : Fin (m + 1), u₀ (tU v i) ^ ex t v i) (t : Tp) :
    d (bR t) = u₀ t ∧ ∃ y ∈ IsLocalRing.maximalIdeal Rt.R, bR t = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ t) * (1 + y) := by
  set Y' : V → Fin (m + 1) → Rt.R := fun v i => if (i : ℕ) = 0 then 0 else Y v i with hY'
  have key : ∀ v (i : Fin (m + 1)), bR (tU v i) = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ (tU v i)) * (1 + Y' v i) ∧
      d (Y' v i) = 0 ∧ Y' v i ∈ IsLocalRing.maximalIdeal Rt.R := by
    intro v i
    by_cases h : (i : ℕ) = 0
    · have hi0 : i = 0 := Fin.ext h
      subst hi0
      simp [hY', h0, hu0]
    · have h1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 h
      have h2 : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.2
      simp only [hY', h, if_false]
      exact ⟨hi v i h1 h2, hdY v i h1 h2, hY v i⟩
  have hb : bR t = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ t) * ∏ v, ∏ i : Fin (m + 1), (1 + Y' v i) ^ ex t v i := by
    rw [hmul t, hu t, map_prod]
    simp_rw [map_prod, map_pow, (key _ _).1, mul_pow, Finset.prod_mul_distrib]
  refine ⟨?_, ∏ v, ∏ i : Fin (m + 1), (1 + Y' v i) ^ ex t v i - 1, ?_, by rw [hb]; ring⟩
  · rw [hb, map_mul, AlgHom.commutes, map_prod]
    simp_rw [map_prod, map_pow, map_add, map_one, (key _ _).2.1, add_zero, one_pow, Finset.prod_const_one, mul_one]
    rfl
  · have := prod_one_add (Finset.univ : Finset (V × Fin (m + 1))) (fun x => Y' x.1 x.2) (fun x => ex t x.1 x.2)
      (fun x => (key x.1 x.2).2.2)
    rwa [← Finset.univ_product_univ, Finset.prod_product] at this

end DilatedUnitProduct

variable (p : ℕ) [Fact p.Prime]

theorem stepRingP_of (hRt : DilatedRingExistence p) (hRef : PeriodPointLaw p) (hCrv : CurveThroughDiagonalPoints p) : StepRingP p := by
  intro E _ m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ y₀ y₁ yS
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  obtain ⟨Rt, ιR, σR, Y, η, bR, dg, d₀, J₁, nY, tY, cY, h⟩ := hRt E m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ y₀ y₁ yS H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hR := hRef E m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ y₀ y₁ yS H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 Rt ιR σR Y η bR dg d₀ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hC := hCrv E m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ y₀ y₁ yS H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 Rt ιR σR Y η bR dg d₀ J₁ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmu : (∀ v, u₀ (Pd.tU v 0) = 1) ∧ ∀ t, u₀ t = ∏ v, ∏ i : Fin (m + 1), u₀ (Pd.tU v i) ^ Pd.ex t v i := by
    obtain ⟨m1, m2⟩ := H11
    refine ⟨fun v => Subtype.ext (by simpa using m1 v), fun t => Subtype.ext ?_⟩
    simpa [map_prod] using m2 t
  refine ⟨Rt, ιR, σR, bR, J₁, dg, d₀, (fun x => ∀ v, IsPeriodDeRhamPoint Rt D.L (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) x), nY, tY, cY,
    fun i => Ideal.mul_le.2 (fun x _ y hy => Ideal.mul_mem_left _ x hy) (h.1 i), fun i => ⟨(h.2.2.2.1 i).1, (h.2.2.2.1 i).2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, fun t => DilatedUnitProduct.bR_eq_mul_one_add Pd.tU Pd.ex u₀ bR Y (dg 0) h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
      (fun v i => Ideal.mul_le.2 (fun x _ y hy => Ideal.mul_mem_left _ x hy) (h.2.1 v i))
      (fun v i h1 h2 => (h.2.2.2.2.1 v i h1 h2).1) hmu.1 hmu.2 t, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hR, hC⟩
  intro v i
  have h1 : 1 ≤ ((i.succ : Fin (m + 1)) : ℕ) := by simp
  have h2 : ((i.succ : Fin (m + 1)) : ℕ) ≤ m := by simp [Fin.val_succ]
  rw [h.2.2.2.2.2.2.2.2.2.2.2.1 v _ h1 h2, map_mul, AlgHom.commutes, map_add, map_one, (h.2.2.2.2.1 v _ h1 h2).2.1, Fin.val_succ]
  simp

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev pwM {E : PadicCoeffField p} (ϖ : LocalLiftingRing.OE E) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Ideal B.R := FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R

structure IsDepthOneDilation {E : PadicCoeffField p} (A Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) (κ : Type) (ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R) (X : κ → Rs.R)
    (ϖ : LocalLiftingRing.OE E) : Prop where
  memS : ∀ s ∈ 𝒮, ι s ∈ pwM ϖ Rs
  memX : ∀ k, X k ∈ pwM ϖ Rs
  ex : ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A.R →ₐ[LocalLiftingRing.OE E] C.R) (x : κ → C.R), (∀ s ∈ 𝒮, φ s ∈ pwM ϖ C) → (∀ k, x k ∈ pwM ϖ C) →
    ∃ v : Rs.R →ₐ[LocalLiftingRing.OE E] C.R, v.comp ι = φ ∧ ∀ k, v (X k) = x k
  un : ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : Rs.R →ₐ[LocalLiftingRing.OE E] C.R), (∀ b : C.R, (p : C.R) * b = 0 → b = 0) →
    v.comp ι = v'.comp ι → (∀ k, v (X k) = v' (X k)) → v = v'
  der : ∀ (d : FramedDeformation.OPt Rs) (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D → (∀ a, D (ι a) = 0) → (∀ k, D (X k) = 0) → D = 0
  triv : ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x : A.R →ₐ[LocalLiftingRing.OE E] B.R), (∀ s ∈ 𝒮, x s = 0) →
    ∃ v : Rs.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ι = x ∧ ∀ d : FramedDeformation.OPt Rs, (∀ k, d (X k) = 0) → (∀ s ∈ 𝒮, d (ι s) = 0) →
      ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (s : B.R →ₐ[LocalLiftingRing.OE E] C.R), s.comp x = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp (d.comp ι) →
        s.comp v = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp d

def frB {E : PadicCoeffField p} {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (Y : GL (Fin m) (LocalLiftingRing.OE E)) (b : Bool) (M : FramedDeformation.BlockMatrix₃ m A.R) :
    Matrix (Fin m) (Fin m) A.R :=
  (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A.R) * (if b then M.toBlocks₁₁ else M.toBlocks₂₂) *
    Y.val.map (algebraMap (LocalLiftingRing.OE E) A.R)

variable (p)
def DepthOneDilationExists : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) (κ : Type) [Finite κ]
  (ϖ : LocalLiftingRing.OE E), FramedDeformation.Unif ϖ → (∀ s ∈ 𝒮, s ∈ maximalIdeal A.R) →
  ∃ (Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R) (X : κ → Rs.R), IsDepthOneDilation A Rs 𝒮 κ ι X ϖ

def JCg : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (ϖ sc : LocalLiftingRing.OE E) (a c : ℕ)
  (nB : ℕ) (blk : Pd.V → Fin m → Fin nB) (θ : Pd.V → Fin nB → Γ p → (PadicHodge.OE E)ˣ)
  (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → FramedDeformation.Unif ϖ → Pd.Ok E → Pd.k = D.L → (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = frB D.R₀ (Yc v) (eV v).2 (D.ρ (Sum.inl (eV v).1.1) h)) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c →
  (∀ v b, ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((θ v b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v, ∀ h ∈ Pd.H v, ∀ s t, ‖((((ρe 0 v h).val - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2)) →
  (∀ v, ∀ h ∈ Pd.H v, ∀ s t, (((ρe 1 v h).val s t : PadicHodge.OE E) : Qp p) =
    (((θ v (blk v s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
    (ρe e v γ).val.map (fun o : PadicHodge.OE E => (o : Qp p))) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, y₁ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) ∧
    ∀ x, y₁ x - yS x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)

def CharacterFamilyUnramifiedPart : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (f a r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (η₀ : Γ p → (PadicHodge.OE E)ˣ) (Θ : Fin r → Γ p → (PadicHodge.OE E)ˣ) (w : Fin r → LocalLiftingRing.OE E)
  (σ : Fin r → A.R) (y : A.R),
  PadicHodge.Ind j P → FiniteDimensional ℚ k → RDx (localGaloisComap j k P) f → FramedDeformation.Unif ϖ → sc ∣ (p : LocalLiftingRing.OE E) ^ a →
  ChR (localGaloisComap j k P) η₀ → (∀ l, ChR (localGaloisComap j k P) (Θ l)) →
  (∀ h ∈ localGaloisComap j k P, ‖(((η₀ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖) →
  (∀ l, ∀ h ∈ localGaloisComap j k P, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ l, (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ w l - 1) → (∀ l, σ l ∈ pwM ϖ A) → y ∈ pwM ϖ A →
  ∃ η : G → A.Rˣ, (∀ g ∈ loc k P, ∀ g' ∈ loc k P, η (g * g') = η g * η g') ∧
    (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
      ((η h : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K) ∧
    (∀ h ∈ loc k P, ((η h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ 1}) ∧
    (∀ (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D → (∀ l, D (σ l) = 0) →
      (∀ h ∈ loc k P ⊓ Ine P, D ((η h : A.Rˣ) : A.R) = 0) ∧
      ((∀ h ∈ loc k P, D ((η h : A.Rˣ) : A.R) = 0) → D y = 0)) ∧
    (∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σ l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (localGaloisComap j k P) f u
        (((x (1 + y) : PadicHodge.OE E') : Qp p) / ∏ l, ((w l : LocalLiftingRing.OE E) : Qp p) ^ n l) ∧ ∀ γ ∈ localGaloisComap j k P,
        ((x ((η (res j γ) : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p)) ∧
    ∀ (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (n : Fin r → ℕ), (∀ l, d (σ l) = sc * (n l : LocalLiftingRing.OE E)) →
      d y = ∏ l, w l ^ n l - 1 → ∀ γ ∈ localGaloisComap j k P, ((d ((η (res j γ) : A.Rˣ) : A.R) : LocalLiftingRing.OE E) : Qp p) =
        (((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l

def FramedBlocksOfUniversalLocalFamily : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (pol : Prop) (L : Fld) (a : G → LocalLiftingRing.OE E)
  (r₀ : G → FramedDeformation.BlockMatrix₃ m (LocalLiftingRing.OE E)) (ι V : Type) (Pl : ι → Ideal Zb) (eV : V ≃ ι × Bool) (Yc : V → GL (Fin m) (LocalLiftingRing.OE E))
  (Rp Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : ι → G → FramedDeformation.BlockMatrix₃ m Rp.R) (ιs : Rp.R →ₐ[LocalLiftingRing.OE E] Rs.R) (𝔞 : Ideal Rs.R)
  (ρ : V → G → Matrix (Fin m) (Fin m) Rs.R),
  FramedDeformation.IsLoc pol L a r₀ (fun i => loc L (Pl i)) Rp ρp →
  (∀ v h, ρ v h = frB Rs (Yc v) (eV v).2 ((ρp (eV v).1 h).map ιs)) →
  (∀ i, ∀ h ∈ loc L (Pl i), ∀ s t, ιs ((ρp i h - 1) s t) ∈ 𝔞) →
  (∀ v, ∀ g ∈ loc L (Pl (eV v).1), ∀ g' ∈ loc L (Pl (eV v).1), ρ v (g * g') = ρ v g * ρ v g') ∧ (∀ v, ρ v 1 = 1) ∧
  (∀ v, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc L (Pl (eV v).1), h ∈ Gal N → ∀ s t,
    (ρ v h - 1) s t ∈ maximalIdeal Rs.R ^ K) ∧
  (∀ v, ∀ h ∈ loc L (Pl (eV v).1), ∀ s t, (ρ v h - 1) s t ∈ 𝔞) ∧
  ∀ (d : FramedDeformation.OPt Rs) (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D →
    (∀ v, ∀ h ∈ loc L (Pl (eV v).1), ∀ s t, D (ρ v h s t) = 0) → ∀ x, D (ιs x) = 0

def DilatedRingTangentBound : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Rp Rs Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
  (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R) (ιs : Rp.R →ₐ[LocalLiftingRing.OE E] Rs.R)
  (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (ft : Rs.R →ₐ[LocalLiftingRing.OE E] Rt.R) (κ : Type) (Xs : κ → Rs.R) (r n : ℕ) (σs : Fin r → Rs.R)
  (σR : Fin r → Rt.R) (J : Ideal Rs.R) (d : FramedDeformation.OPt Rt) (y₀ : FramedDeformation.OPt D.R₀),
  D.Ok → D.AtL Rp ρp f → ft.comp ιs = ιR.comp f → (∀ l, ft (σs l) = σR l) →
  (∀ Dr : Rt.R →ₗ[LocalLiftingRing.OE E] Qp p, DerAt d Dr → (∀ a, Dr (ιR a) = 0) → (∀ k, Dr (ft (Xs k)) = 0) → Dr = 0) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → ∀ h ∈ loc D.F P.1,
    (D.ρ (Sum.inl P) h).map y₀ = (D.ρ (Sum.inl P) h).map (d.comp ιR)) →
  FramedDeformation.TanLe (J ⊔ Ideal.span (Set.range fun l => σs l - algebraMap (LocalLiftingRing.OE E) Rs.R ((d.comp ft) (σs l)))) n (d.comp ft) →
  ∀ k, k ≤ r → FramedDeformation.TanLe (J.map ft ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
    x = σR i - algebraMap (LocalLiftingRing.OE E) Rt.R (d (σR i))}) (D.dim n + (r - k)) d

def UniversalityNearIntegralPoint : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) (κ₁ κ₂ : Type) [Finite κ₂]
  (ι : A.R →ₐ[LocalLiftingRing.OE E] Rt.R) (X : κ₁ ⊕ κ₂ → Rt.R) (ϖ : LocalLiftingRing.OE E) (u : κ₂ → LocalLiftingRing.OE E) (b : κ₂ → Rt.R),
  FramedDeformation.Unif ϖ → IsDepthOneDilation A Rt 𝒮 (κ₁ ⊕ κ₂) ι X ϖ → (∀ j, u j ≠ 0) →
  (∀ j, b j = algebraMap (LocalLiftingRing.OE E) Rt.R (u j) * (1 + X (Sum.inr j))) →
  (∃ cY : ℕ, ∀ (d : FramedDeformation.OPt Rt) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : κ₁ → B.R) (uv : κ₂ → B.R),
    (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (d (ι x)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
    (∀ i, σv i - algebraMap (LocalLiftingRing.OE E) B.R (d (X (Sum.inl i))) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
    (∀ j, uv j - algebraMap (LocalLiftingRing.OE E) B.R (d (b j)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
    ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ι = φ ∧ (∀ i, v (X (Sum.inl i)) = σv i) ∧ ∀ j, v (b j) = uv j) ∧
  ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
    v.comp ι = v'.comp ι → (∀ i, v (X (Sum.inl i)) = v' (X (Sum.inl i))) → (∀ j, v (b j) = v' (b j)) → v = v'

end
end PeriodModule
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace PeriodModule
namespace CongruentPairRing
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

def cgSub (ϖ : OE E) (e : ℕ) : Subalgebra (OE E) (OE E × OE E) where
  carrier := {z | z.1 - z.2 ∈ FramedDeformation.spanAlgebraMapPow ϖ e (OE E)}
  mul_mem' {a b} ha hb := by
    have h : (a * b).1 - (a * b).2 = a.1 * (b.1 - b.2) + (a.1 - a.2) * b.2 := by
      simp only [Prod.fst_mul, Prod.snd_mul]; ring
    simp only [Set.mem_ofPred_eq] at *
    rw [h]; exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ ha)
  add_mem' {a b} ha hb := by
    have h : (a + b).1 - (a + b).2 = (a.1 - a.2) + (b.1 - b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    simp only [Set.mem_ofPred_eq] at *
    rw [h]; exact add_mem ha hb
  algebraMap_mem' o := by
    show (algebraMap (OE E) (OE E × OE E) o).1 - (algebraMap (OE E) (OE E × OE E) o).2 ∈ FramedDeformation.spanAlgebraMapPow ϖ e (OE E)
    simp

theorem mem_cgSub {ϖ : OE E} {e : ℕ} {z : OE E × OE E} : z ∈ cgSub ϖ e ↔ z.1 - z.2 ∈ FramedDeformation.spanAlgebraMapPow ϖ e (OE E) :=
  Iff.rfl

theorem fin_cgSub (fd : FiniteDimensional ℚ_[p] E) (ϖ : OE E) (e : ℕ) : Module.Finite (OE E) (cgSub ϖ e) := by
  have := noethO fd
  have : IsNoetherian (OE E) (cgSub ϖ e) :=
    isNoetherian_of_injective (cgSub ϖ e).val.toLinearMap Subtype.val_injective
  infer_instance

theorem spanAlgebraMapPow_le_maximalIdeal_integers {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {e : ℕ} (he : 1 ≤ e) :
    FramedDeformation.spanAlgebraMapPow ϖ e (OE E) ≤ maximalIdeal (OE E) := by
  refine (Ideal.span_singleton_le_iff_mem _).2 ?_
  simpa using Ideal.pow_mem_of_mem _ hϖ e he

theorem unit_of {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {e : ℕ} (he : 1 ≤ e) (b : cgSub ϖ e)
    (hb : IsUnit (b : OE E × OE E).1) : IsUnit b := by
  obtain ⟨⟨x, y⟩, hxy⟩ := b
  have hm : x - y ∈ maximalIdeal (OE E) := spanAlgebraMapPow_le_maximalIdeal_integers hϖ he hxy
  have hy : IsUnit y := by
    by_contra h
    have h1 : y ∈ maximalIdeal (OE E) := (mem_maximalIdeal _).2 h
    have h2 : x ∈ maximalIdeal (OE E) := by simpa using add_mem hm h1
    exact (mem_maximalIdeal _).1 h2 hb
  have hx1 := hb.mul_val_inv
  have hy1 := hy.mul_val_inv
  set xi : OE E := ((hb.unit⁻¹ : (OE E)ˣ) : OE E)
  set yi : OE E := ((hy.unit⁻¹ : (OE E)ˣ) : OE E)
  have hu : (xi, yi) ∈ cgSub ϖ e := by
    rw [mem_cgSub]
    have h : xi - yi = (xi * yi) * (-(x - y)) := by linear_combination (-xi) * hy1 + yi * hx1
    rw [h]; exact Ideal.mul_mem_left _ _ (neg_mem hxy)
  refine IsUnit.of_mul_eq_one ⟨(xi, yi), hu⟩ (Subtype.ext (Prod.ext ?_ ?_))
  · exact hx1
  · exact hy1


theorem locCg {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {e : ℕ} (he : 1 ≤ e) : IsLocalRing (cgSub ϖ e) := by
  refine .of_isUnit_or_isUnit_one_sub_self fun b => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (b : OE E × OE E).1 with h | h
  · exact Or.inl (unit_of hϖ he b h)
  · exact Or.inr (unit_of hϖ he (1 - b) (by simpa using h))

def congruenceFst (ϖ : OE E) (e : ℕ) : cgSub ϖ e →ₐ[OE E] OE E := (AlgHom.fst (OE E) (OE E) (OE E)).comp (cgSub ϖ e).val
def congruenceSnd (ϖ : OE E) (e : ℕ) : cgSub ϖ e →ₐ[OE E] OE E := (AlgHom.snd (OE E) (OE E) (OE E)).comp (cgSub ϖ e).val

theorem congruenceFst_apply (ϖ : OE E) (e : ℕ) (b : cgSub ϖ e) : congruenceFst ϖ e b = (b : OE E × OE E).1 := rfl
theorem congruenceSnd_apply (ϖ : OE E) (e : ℕ) (b : cgSub ϖ e) : congruenceSnd ϖ e b = (b : OE E × OE E).2 := rfl

theorem mem_max {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {e : ℕ} (he : 1 ≤ e) [IsLocalRing (cgSub ϖ e)]
    (b : cgSub ϖ e) : b ∈ maximalIdeal (cgSub ϖ e) ↔ (b : OE E × OE E).1 ∈ maximalIdeal (OE E) := by
  refine ⟨fun h => (mem_maximalIdeal _).2 fun h1 => (mem_maximalIdeal _).1 h (unit_of hϖ he b h1),
    fun h => (mem_maximalIdeal _).2 fun h1 => (mem_maximalIdeal _).1 h ?_⟩
  exact h1.map (congruenceFst ϖ e)

theorem pow_mem {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) (hu : ∀ o ∈ maximalIdeal (OE E), ϖ ∣ o) {e : ℕ}
    (he : 1 ≤ e) [IsLocalRing (cgSub ϖ e)] (x : cgSub ϖ e) (hx : x ∈ maximalIdeal (cgSub ϖ e)) :
    x ^ (e + 1) ∈ (maximalIdeal (OE E)).map (algebraMap (OE E) (cgSub ϖ e)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  have ha : a ∈ maximalIdeal (OE E) := (mem_max hϖ he _).1 hx
  have hb : b ∈ maximalIdeal (OE E) := by
    have h := sub_mem ha (spanAlgebraMapPow_le_maximalIdeal_integers hϖ he hab)
    simpa using h
  obtain ⟨a', rfl⟩ := hu a ha
  obtain ⟨b', rfl⟩ := hu b hb
  have hw : (ϖ ^ e * a' ^ (e + 1), ϖ ^ e * b' ^ (e + 1)) ∈ cgSub ϖ e := by
    rw [mem_cgSub, FramedDeformation.spanAlgebraMapPow, Ideal.mem_span_singleton]
    exact ⟨a' ^ (e + 1) - b' ^ (e + 1), by simp; ring⟩
  have h : (⟨(ϖ * a', ϖ * b'), hab⟩ : cgSub ϖ e) ^ (e + 1) =
      algebraMap (OE E) (cgSub ϖ e) ϖ * ⟨_, hw⟩ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp; ring
    · simp; ring
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hϖ)

theorem isAdicComplete_congruentPairs (fd : FiniteDimensional ℚ_[p] E) {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E))
    (hu : ∀ o ∈ maximalIdeal (OE E), ϖ ∣ o) {e : ℕ} (he : 1 ≤ e) [IsLocalRing (cgSub ϖ e)] :
    IsAdicComplete (maximalIdeal (cgSub ϖ e)) (cgSub ϖ e) := by
  have := noethO fd
  have := complO' fd
  have := fin_cgSub fd ϖ e
  have : IsNoetherianRing (cgSub ϖ e) := IsNoetherianRing.of_finite (OE E) _
  have hJ := FramedDeformation.FiniteDomainLocalComplete.adic_map (S := OE E) (C := cgSub ϖ e)
  have hle : (maximalIdeal (OE E)).map (algebraMap (OE E) (cgSub ϖ e)) ≤ maximalIdeal (cgSub ϖ e) :=
    Ideal.map_le_iff_le_comap.2 fun o ho => (mem_max hϖ he _).2 (by simpa using ho)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal (cgSub ϖ e))
    (J := (maximalIdeal (OE E)).map (algebraMap (OE E) (cgSub ϖ e)))
    (fun x hx => ⟨e + 1, pow_mem hϖ hu he x hx⟩) (Ideal.fg_of_isNoetherianRing _)
  have : IsPrecomplete (maximalIdeal (cgSub ϖ e)) (cgSub ϖ e) :=
    LocalLiftingRing.prec_cof (J := (maximalIdeal (OE E)).map (algebraMap (OE E) (cgSub ϖ e))) k
      ((Ideal.pow_le_pow_right k.le_succ).trans hk) hle
  have : IsHausdorff (maximalIdeal (cgSub ϖ e)) (cgSub ϖ e) :=
    IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal _).ne_top
  exact {}

def congruentPairCNL (fd : FiniteDimensional ℚ_[p] E) {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E))
    (hu : ∀ o ∈ maximalIdeal (OE E), ϖ ∣ o) {e : ℕ} (he : 1 ≤ e) : CompleteNoetherianLocalAlgebra E :=
  have := locCg hϖ he
  have := noethO fd
  have := fin_cgSub fd ϖ e
  have : IsNoetherianRing (cgSub ϖ e) := IsNoetherianRing.of_finite (OE E) _
  { R := cgSub ϖ e
    complete := isAdicComplete_congruentPairs fd hϖ hu he
    lam := fun o ho => (mem_max hϖ he _).2 (by simpa using mem_lam.2 ho)
    res := fun r => ⟨(r : OE E × OE E).1, (mem_max hϖ he _).2 (by simp)⟩ }

theorem congruentPairCNL_R (fd : FiniteDimensional ℚ_[p] E) {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E))
    (hu : ∀ o ∈ maximalIdeal (OE E), ϖ ∣ o) {e : ℕ} (he : 1 ≤ e) : (congruentPairCNL fd hϖ hu he).R = cgSub ϖ e := rfl

theorem p_ne : (p : OE E) ≠ 0 := fun h => l_ne (l := p) (by simpa using congrArg (fun o : OE E => (o : Ql p)) h)

theorem torsFree (ϖ : OE E) (e : ℕ) (b : cgSub ϖ e) (h : (p : cgSub ϖ e) * b = 0) : b = 0 := by
  have h1 := congrArg (congruenceFst ϖ e) h
  have h2 := congrArg (congruenceSnd ϖ e) h
  rw [map_mul, map_natCast, map_zero] at h1 h2
  exact Subtype.ext (Prod.ext ((mul_eq_zero.1 h1).resolve_left p_ne) ((mul_eq_zero.1 h2).resolve_left p_ne))

end CongruentPairRing
end PeriodModule
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PeriodModule.CongruentPairRing

noncomputable section
namespace PeriodModule
namespace CongruentPairPoints
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem unifNe {ϖ : OE E} (hU : FramedDeformation.Unif ϖ) : ϖ ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk⟩ := hU.2 (p : OE E) (by simpa using norm_natCast_coefficientRing_lt_one (l := p) (E := E))
  exact p_ne (E := E) (by rw [hk, zero_mul])

theorem spanAlgebraMapPow_le_of_le₃ (ϖ : OE E) {a b : ℕ} (h : a ≤ b) : FramedDeformation.spanAlgebraMapPow ϖ b (OE E) ≤ FramedDeformation.spanAlgebraMapPow ϖ a (OE E) :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

theorem dvd_of {ϖ a : OE E} {n : ℕ} (h : a ∈ FramedDeformation.spanAlgebraMapPow ϖ n (OE E)) : ∃ u, a = ϖ ^ n * u := by
  rw [FramedDeformation.spanAlgebraMapPow, Ideal.mem_span_singleton] at h
  exact h

theorem keyPair {ϖ : OE E} (hU : FramedDeformation.Unif ϖ) {c e : ℕ} (he : 1 ≤ e) [IsLocalRing (cgSub ϖ e)] {a b : OE E}
    (ha : a ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (OE E)) (hb : b ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (OE E))
    (hab : a - b ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + e) (OE E)) (h : (a, b) ∈ cgSub ϖ e) :
    (⟨(a, b), h⟩ : cgSub ϖ e) ∈ FramedDeformation.spanAlgebraMapPow ϖ c (cgSub ϖ e) * maximalIdeal (cgSub ϖ e) := by
  have hϖ : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 hU.1
  obtain ⟨u, rfl⟩ := dvd_of ha
  obtain ⟨u', rfl⟩ := dvd_of hb
  obtain ⟨w, hw⟩ := dvd_of hab
  have h1 : ϖ * (u - u') = ϖ ^ e * w := by
    have h2 : ϖ ^ c * (ϖ * (u - u') - ϖ ^ e * w) = 0 := by linear_combination hw
    have := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (unifNe hU))
    linear_combination this
  have hm : (ϖ * u, ϖ * u') ∈ cgSub ϖ e := by
    rw [mem_cgSub, FramedDeformation.spanAlgebraMapPow, Ideal.mem_span_singleton]
    exact ⟨w, by simp; linear_combination h1⟩
  have he2 : (⟨(ϖ ^ (c + 1) * u, ϖ ^ (c + 1) * u'), h⟩ : cgSub ϖ e) =
      algebraMap (OE E) (cgSub ϖ e) ϖ ^ c * ⟨_, hm⟩ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp; ring
    · simp; ring
  rw [he2]
  refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
  exact (mem_max hϖ he _).2 (Ideal.mul_mem_right _ _ hϖ)

theorem keyO {ϖ : OE E} {c : ℕ} {a : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) (ha : a ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (OE E)) :
    a ∈ FramedDeformation.spanAlgebraMapPow ϖ c (OE E) * maximalIdeal (OE E) := by
  obtain ⟨u, rfl⟩ := dvd_of ha
  rw [pow_succ, mul_assoc]
  exact Ideal.mul_mem_mul (by rw [FramedDeformation.spanAlgebraMapPow]; exact Ideal.mem_span_singleton_self _)
    (Ideal.mul_mem_right _ _ hϖ)

end CongruentPairPoints

open CongruentPairPoints in
theorem dilCongHolds (p : ℕ) [Fact p.Prime] : DilCong p := by
  intro E _ A Rs 𝒮 κ ι X ϖ c e d d' hU hD hS hX hA x
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [FramedDeformation.spanAlgebraMapPow]
  have fd : FiniteDimensional ℚ_[p] E := inferInstance
  have hϖ : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 hU.1
  have hu : ∀ o ∈ maximalIdeal (OE E), ϖ ∣ o := fun o ho => hU.2 o (mem_lam.1 ho)
  have := locCg hϖ he
  let B := congruentPairCNL fd hϖ hu he
  let φ : A.R →ₐ[OE E] B.R :=
    ((d.comp ι).prod (d'.comp ι)).codRestrict (cgSub ϖ e) fun a => mem_cgSub.2 (hA a)
  let y : κ → B.R := fun k => ⟨(d (X k), d' (X k)), mem_cgSub.2 (spanAlgebraMapPow_le_of_le₃ ϖ (by omega) (hX k).2.2)⟩
  obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := hD B φ y (torsFree ϖ e)
    (fun s hs => keyPair hU he (hS s hs).1 (hS s hs).2.1 (hS s hs).2.2 _)
    (fun k => keyPair hU he (hX k).1 (hX k).2.1 (hX k).2.2 _)
  let O := integersCompleteLocal E fd
  have htO : ∀ b : O.R, (p : O.R) * b = 0 → b = 0 := fun (b : OE E) (h : (p : OE E) * b = 0) =>
    (mul_eq_zero.1 h).resolve_left p_ne
  let w : Rs.R →ₐ[OE E] cgSub ϖ e := v
  have hw1 : ∀ a, w (ι a) = φ a := fun a => by
    have := congrArg (fun f => f a) hv1
    exact this
  have hw2 : ∀ k, w (X k) = y k := hv2
  have e1 : (congruenceFst ϖ e).comp w = d := by
    refine (hD O (d.comp ι) (fun k => d (X k)) htO (fun s hs => keyO hϖ (hS s hs).1)
      (fun k => keyO hϖ (hX k).1)).unique (y₁ := (congruenceFst ϖ e).comp w) (y₂ := d) ⟨?_, fun k => ?_⟩ ⟨rfl, fun k => rfl⟩
    · exact AlgHom.ext fun a => by
        show congruenceFst ϖ e (w (ι a)) = _
        rw [hw1]; rfl
    · exact congrArg (congruenceFst ϖ e) (hw2 k)
  have e2 : (congruenceSnd ϖ e).comp w = d' := by
    refine (hD O (d'.comp ι) (fun k => d' (X k)) htO (fun s hs => keyO hϖ (hS s hs).2.1)
      (fun k => keyO hϖ (hX k).2.1)).unique (y₁ := (congruenceSnd ϖ e).comp w) (y₂ := d') ⟨?_, fun k => ?_⟩ ⟨rfl, fun k => rfl⟩
    · exact AlgHom.ext fun a => by
        show congruenceSnd ϖ e (w (ι a)) = _
        rw [hw1]; rfl
    · exact congrArg (congruenceSnd ϖ e) (hw2 k)
  rw [← e1, ← e2]
  exact (w x).2

end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace DilationPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem isUniversalDilation_of_isDepthOneDilation {A Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {𝒮 : Set A.R} {κ : Type} {ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R} {X : κ → Rs.R}
    {ϖ : LocalLiftingRing.OE E} (h : IsDepthOneDilation A Rs 𝒮 κ ι X ϖ) : IsUniversalDilation p A Rs 𝒮 κ ι X ϖ 1 := by
  intro B φ x htf hs hx
  obtain ⟨v, hv1, hv2⟩ := h.ex B φ x hs hx
  exact ⟨v, ⟨hv1, hv2⟩, fun w hw => h.un B w v htf (hw.1.trans hv1.symm) fun k => (hw.2 k).trans (hv2 k).symm⟩

theorem pt_ex [fd : FiniteDimensional ℚ_[p] E] {A Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {𝒮 : Set A.R} {κ : Type}
    {ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R} {X : κ → Rs.R} {ϖ : LocalLiftingRing.OE E} (h : IsDepthOneDilation A Rs 𝒮 κ ι X ϖ) (hU : FramedDeformation.Unif ϖ)
    (y : FramedDeformation.OPt A) (x : κ → LocalLiftingRing.OE E) (hy : ∀ s ∈ 𝒮, y s ∈ FramedDeformation.spanAlgebraMapPow ϖ (1 + 1) (LocalLiftingRing.OE E))
    (hx : ∀ k, x k ∈ FramedDeformation.spanAlgebraMapPow ϖ (1 + 1) (LocalLiftingRing.OE E)) : ∃ d : FramedDeformation.OPt Rs, d.comp ι = y ∧ ∀ k, d (X k) = x k :=
  h.ex (LocalLiftingRing.integersCompleteLocal E fd) y x (fun s hs => CongruentPairPoints.keyO (LocalLiftingRing.mem_lam.2 hU.1) (hy s hs))
    (fun k => CongruentPairPoints.keyO (LocalLiftingRing.mem_lam.2 hU.1) (hx k))

theorem cong_zero [FiniteDimensional ℚ_[p] E] (hC : DilCong p) {A Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {𝒮 : Set A.R} {κ : Type}
    {ι : A.R →ₐ[LocalLiftingRing.OE E] Rs.R} {X : κ → Rs.R} {ϖ : LocalLiftingRing.OE E} (h : IsDepthOneDilation A Rs 𝒮 κ ι X ϖ) (hU : FramedDeformation.Unif ϖ)
    {c : ℕ} (hc : 1 ≤ c) (d d₀ : FramedDeformation.OPt Rs) (hs : ∀ s ∈ 𝒮, d (ι s) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E))
    (hs0 : ∀ s ∈ 𝒮, d₀ (ι s) = 0) (hx : ∀ k, d (X k) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) (hx0 : ∀ k, d₀ (X k) = 0)
    (ha : ∀ a, d (ι a) - d₀ (ι a) ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) (x : Rs.R) : d x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E) := by
  refine hC E A Rs 𝒮 κ ι X ϖ 1 c d d₀ hU (isUniversalDilation_of_isDepthOneDilation h) (fun s hs' => ?_) (fun k => ?_) ha x
  · rw [hs0 s hs', sub_zero, add_comm 1 c]
    exact ⟨CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) (hs s hs'), zero_mem _, hs s hs'⟩
  · rw [hx0 k, sub_zero, add_comm 1 c]
    exact ⟨CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) (hx k), zero_mem _, hx k⟩

theorem mem_max_of {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y : FramedDeformation.OPt A) {s : A.R} (h : y s = 0) : s ∈ maximalIdeal A.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.map y
  rw [h] at this
  exact not_isUnit_zero this

theorem map_mem_uniformizerMulMaximal {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ϖ : LocalLiftingRing.OE E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) {x : A.R} (h : x ∈ pwM ϖ A) :
    f x ∈ pwM ϖ B := by
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h
  refine Ideal.mem_span_singleton_mul.2 ⟨f z, LocalLiftingRing.A.map_max f hz, ?_⟩
  simp

theorem map_pow {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (K : ℕ) {x : A.R} (h : x ∈ maximalIdeal A.R ^ K) :
    f x ∈ maximalIdeal B.R ^ K := by
  have h1 : (maximalIdeal A.R).map f ≤ maximalIdeal B.R := Ideal.map_le_iff_le_comap.2 fun r hr => LocalLiftingRing.A.map_max f hr
  have := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h1 K this

theorem framedBlock_map {m : ℕ} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (Y : GL (Fin m) (LocalLiftingRing.OE E)) (b : Bool)
    (M : FramedDeformation.BlockMatrix₃ m A.R) : (frB A Y b M).map f = frB B Y b (M.map f) := by
  have e : ∀ N : Matrix (Fin m) (Fin m) (LocalLiftingRing.OE E),
      (N.map (algebraMap (LocalLiftingRing.OE E) A.R)).map f = N.map (algebraMap (LocalLiftingRing.OE E) B.R) := fun N => by
    ext s t; simp
  have hm : ∀ N N' : Matrix (Fin m) (Fin m) A.R, (N * N').map f = N.map f * N'.map f := fun N N' =>
    Matrix.map_mul (f := (f : A.R →+* B.R))
  unfold frB
  rw [hm, hm, e, e]
  cases b <;> rfl

def yCoord {κ V R : Type} [Zero R] {m : ℕ} (X : κ ⊕ V × Fin m → R) (v : V) (i : ℕ) : R :=
  if h : 1 ≤ i ∧ i ≤ m then X (Sum.inr (v, ⟨i - 1, by omega⟩)) else 0

theorem yOf_succ {κ V R : Type} [Zero R] {m : ℕ} (X : κ ⊕ V × Fin m → R) (v : V) (i : Fin m) :
    yCoord X v (i.val + 1) = X (Sum.inr (v, i)) := by
  have : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, i.2⟩
  simp [yCoord, this]

theorem yOf_out {κ V R : Type} [Zero R] {m : ℕ} (X : κ ⊕ V × Fin m → R) (v : V) {i : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ m)) :
    yCoord X v i = 0 := dif_neg h

theorem yOf_map {κ V R S : Type} [Zero R] [Zero S] {m : ℕ} (X : κ ⊕ V × Fin m → R) (X' : κ ⊕ V × Fin m → S)
    (f : R → S) (h0 : f 0 = 0) (h : ∀ k, f (X k) = X' k) (v : V) (i : ℕ) : f (yCoord X v i) = yCoord X' v i := by
  unfold yCoord
  split_ifs
  · exact h _
  · exact h0

theorem yOf_mem {κ V R : Type} [CommRing R] {m : ℕ} (X : κ ⊕ V × Fin m → R) (I : Ideal R) (h : ∀ k, X k ∈ I)
    (v : V) (i : ℕ) : yCoord X v i ∈ I := by
  unfold yCoord
  split_ifs
  · exact h _
  · exact zero_mem _

theorem yOf_elim {κ V R : Type} [Zero R] {m : ℕ} (σ : κ → R) (y : V → ℕ → R) (v : V) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ m) : yCoord (Sum.elim σ fun q : V × Fin m => y q.1 (q.2.val + 1)) v i = y v i := by
  have : i - 1 + 1 = i := by omega
  simp [yCoord, h1, h2, this]

theorem exists_multiplicative_extension {m : ℕ} {R₀ Em Tp R : Type} [CommRing R₀] [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R₀ Em Tp)
    (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) (b : Pd.V → ℕ → R) :
    ∃ bR : Tp → R, (∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (Pd.tU v i) ^ Pd.ex t v i) ∧ (∀ v, bR (Pd.tU v 0) = 1) ∧
      ∀ v i, 1 ≤ i → i ≤ m → bR (Pd.tU v i) = b v i := by
  let b₀ : Pd.V → Fin (m + 1) → R := fun v i => if i.val = 0 then 1 else b v i
  let bR : Tp → R := fun t => ∏ v, ∏ i : Fin (m + 1), b₀ v i ^ Pd.ex t v i
  have h0 : ∀ v, bR (Pd.tU v 0) = 1 := fun v => by simp [bR, eq_zero_of_refineMap_eq_zero_of_cocycle]
  have h1 : ∀ v (i : Fin (m + 1)), bR (Pd.tU v i) = b₀ v i := fun v i => by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · rw [h, h0]; exact (if_pos h).symm
    · simp only [bR, hex v i _ _ h]
      rw [Finset.prod_eq_single v, Finset.prod_eq_single i]
      · simp
      · intro i' _ hi; simp [hi]
      · simp
      · intro v' _ hv; simp [hv]
      · simp
  refine ⟨bR, fun t => by simp only [h1]; rfl, h0, fun v i hi1 hi2 => ?_⟩
  have := h1 v ⟨i, by omega⟩
  simp only [b₀] at this
  rw [this, if_neg (by omega)]

theorem isPeriodDeRhamPoint_comp [FiniteDimensional ℚ_[p] E] {m g : ℕ} {Rs Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (ft : Rs.R →ₐ[LocalLiftingRing.OE E] Rt.R) {k : Fld}
    {P : Ideal Zb} {j : Qb →+* Qp p} {ρs : G → Matrix (Fin m) (Fin m) Rs.R} {ρt : G → Matrix (Fin m) (Fin m) Rt.R}
    {η : ℕ → G → Rs.Rˣ} {kB : ℕ → Sg E → ℕ} {IsA : Γ p → Prop} {lo hi : Γ p → ℤ} {y : PolarisedDeformation.Pt Rt}
    (hj : PadicHodge.Ind j P) (hk : FiniteDimensional ℚ k)
    (hm : ∀ a ∈ loc k P, ∀ b ∈ loc k P, ρs (a * b) = ρs a * ρs b) (h1 : ρs 1 = 1)
    (he : ∀ h ∈ loc k P, (ρs h).map ft = ρt h)
    (hX : IsPeriodDeRhamPoint Rt k P j ρt (fun i h => Units.map ft.toRingHom.toMonoidHom (η i h)) g kB IsA lo hi y) :
    IsPeriodDeRhamPoint Rs k P j ρs η g kB IsA lo hi (y.comp ft) := by
  refine xConj p E m g Rt Rs k P j ρt ρs _ η kB IsA lo hi y (y.comp ft) 1 hj hk (fun a ha b hb => ?_) ?_ hm h1
    (fun h hh => ?_) (fun i _ _ h _ => rfl) hX
  · rw [← he a ha, ← he b hb, ← he _ (mul_mem ha hb), hm a ha b hb]
    exact Matrix.map_mul (f := (ft : Rs.R →+* Rt.R))
  · rw [← he 1 (one_mem _), h1]
    exact Matrix.map_one _ (map_zero ft) (map_one ft)
  · rw [← he h hh]
    simp only [Units.val_one, mul_one, one_mul]
    rfl

end
end DilationPoints
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace DilatedFamilyExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem famEx (hE : CharacterFamilyUnramifiedPart p) (hS : StepLocG p) {m : ℕ} {R₀ Em Tp : Type} [CommRing R₀] (Pd : ChangeOfWeight.PlacesOverPData p m R₀ Em Tp)
    (Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρs : Pd.V → G → Matrix (Fin m) (Fin m) Rs.R) {r : ℕ} (σs : Fin r → Rs.R) (Ys : Pd.V → ℕ → Rs.R)
    (d : Fin 2 → FramedDeformation.OPt Rs) (ϖ sc : LocalLiftingRing.OE E) (a : ℕ)
    (g : Pd.V → ℕ) (IsB : Pd.V → Sg E → Prop) (kB : Pd.V → ℕ → Sg E → ℕ) (IsA : Pd.V → Γ p → Prop)
    (lo hi : Pd.V → Γ p → ℤ)
    (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (ηe : Fin 2 → Pd.V → ℕ → Γ p → (PadicHodge.OE E)ˣ)
    (Θ : Pd.V → ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (wΘ : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E) (n₁ : Fin r → ℕ)
    (wt : Fin 2 → Pd.V → Γ p → Fin m → ℤ) (ew : Fin 2 → Pd.V → ℕ → Γ p → ℤ)
    (hU : FramedDeformation.Unif ϖ) (hP : Pd.Ok E) (hsc : sc ∣ (p : LocalLiftingRing.OE E) ^ a)
    (hη0 : ∀ v i, ChR (Pd.H v) (ηe 0 v i) ∧
      ∀ h ∈ Pd.H v, ‖(((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖)
    (hη1 : ∀ v i, ∀ h ∈ Pd.H v, (((ηe 1 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
      (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n₁ l)
    (hΘ : ∀ v i l, ChR (Pd.H v) (Θ v i l) ∧
      ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1)
    (hw : ∀ v i l, 1 ≤ i → i ≤ m → (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ wΘ v i l - 1)
    (hB : ∀ s v, BasePointHypotheses (Pd.H v) m (g v) (IsB v) (kB v) (IsA v) (lo v) (hi v) (ρe s v) (ηe s v) (wt s v) (ew s v))
    (hm : ∀ v, ∀ x ∈ loc Pd.k (Pd.P v), ∀ y ∈ loc Pd.k (Pd.P v), ρs v (x * y) = ρs v x * ρs v y)
    (h1 : ∀ v, ρs v 1 = 1)
    (hc : ∀ v, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc Pd.k (Pd.P v), h ∈ Gal N → ∀ s t,
      (ρs v h - 1) s t ∈ maximalIdeal Rs.R ^ K)
    (hmod : ∀ v, ∀ h ∈ loc Pd.k (Pd.P v), ∀ s t, (ρs v h - 1) s t ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) Rs.R ϖ ^ 1})
    (hσ : ∀ l, σs l ∈ pwM ϖ Rs) (hY : ∀ v i, Ys v i ∈ pwM ϖ Rs) (hY0 : ∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → Ys v i = 0)
    (hdet : ∀ s (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt (d s) D →
      (∀ v, ∀ h ∈ loc Pd.k (Pd.P v), ∀ s t, D (ρs v h s t) = 0) → (∀ l, D (σs l) = 0) →
      (∀ v i, D (Ys v i) = 0) → D = 0)
    (hval : ∀ s v, ∀ γ ∈ Pd.H v, ∀ x y, (((ρe s v γ).val x y : PadicHodge.OE E) : Qp p) = d s (ρs v (res (Pd.j v) γ) x y))
    (hdσ : ∀ l, d 0 (σs l) = 0 ∧ d 1 (σs l) = sc * (n₁ l : LocalLiftingRing.OE E))
    (hdY : ∀ v i, 1 ≤ i → i ≤ m → d 0 (Ys v i) = 0 ∧ d 1 (Ys v i) = ∏ l, wΘ v i l ^ n₁ l - 1) :
    ∃ (η : Pd.V → ℕ → G → Rs.Rˣ) (J : Ideal Rs.R),
      (∀ v i, (∀ a ∈ loc Pd.k (Pd.P v), ∀ b ∈ loc Pd.k (Pd.P v), η v i (a * b) = η v i a * η v i b) ∧
        (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc Pd.k (Pd.P v), h ∈ Gal N →
          ((η v i h : Rs.Rˣ) : Rs.R) - 1 ∈ maximalIdeal Rs.R ^ K)) ∧
      (∀ v i (E' : PadicCoeffField p) (x : Rs.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
        (∀ l, ((x (σs l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
        ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (Pd.H v) (Pd.f v) u
          (if 1 ≤ i ∧ i ≤ m then ((x (1 + Ys v i) : PadicHodge.OE E') : Qp p) / ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ n l
            else 1) ∧ ∀ γ ∈ Pd.H v,
          ((x ((η v i (res (Pd.j v) γ) : Rs.Rˣ) : Rs.R) : PadicHodge.OE E') : Qp p) =
            (((ηe 0 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
            (∏ l, (((Θ v i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p)) ∧
      (∀ s, FramedDeformation.TanLe (J ⊔ Ideal.span (Set.range fun l => σs l - algebraMap (LocalLiftingRing.OE E) Rs.R (d s (σs l))))
        (Fintype.card Pd.V * m ^ 2 + ∑ v, (Pd.H v).index * (m * (m - 1) / 2)) (d s)) ∧
      ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rs.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
        (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ ∀ v, IsPeriodDeRhamPoint Rs Pd.k (Pd.P v) (Pd.j v) (ρs v) (η v) (g v) (kB v)
          (IsA v) (lo v) (hi v) (y.comp f)) → J ≤ RingHom.ker f := by
  let w : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E := fun v i l => if 1 ≤ i ∧ i ≤ m then wΘ v i l else 1
  have hw' : ∀ v i l, (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ w v i l - 1 := fun v i l => by
    simp only [w]
    split_ifs with h
    · exact hw v i l h.1 h.2
    · simp
  have hex := fun v i => hE E Rs Pd.k (Pd.P v) (Pd.j v) (Pd.f v) a r ϖ sc (ηe 0 v i) (Θ v i) (w v i) σs (Ys v i)
    (hP.ind v) hP.fd (hP.emb v).rd hU hsc (hη0 v i).1 (fun l => (hΘ v i l).1) (hη0 v i).2 (fun l => (hΘ v i l).2)
    (hw' v i) hσ (hY v i)
  choose η e1 e2 e3 e4 e5 e6 using hex
  have hηv : ∀ s v i, ∀ γ ∈ Pd.H v, (((ηe s v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
      d s ((η v i (res (Pd.j v) γ) : Rs.Rˣ) : Rs.R) := by
    intro s v i γ hγ
    have h0 : (((ηe 0 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = d 0 ((η v i (res (Pd.j v) γ) : Rs.Rˣ) : Rs.R) := by
      rw [e6 v i (d 0) (fun _ => 0) (fun l => by simp [(hdσ l).1]) ?_ γ hγ]
      · simp
      · by_cases h : 1 ≤ i ∧ i ≤ m
        · simp [(hdY v i h.1 h.2).1]
        · simp [hY0 v i h]
    have h1 : (((ηe 1 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = d 1 ((η v i (res (Pd.j v) γ) : Rs.Rˣ) : Rs.R) := by
      rw [e6 v i (d 1) n₁ (fun l => (hdσ l).2) ?_ γ hγ, hη1 v i γ hγ]
      by_cases h : 1 ≤ i ∧ i ≤ m
      · simp only [w, if_pos h, (hdY v i h.1 h.2).2]
      · simp [hY0 v i h, w, if_neg h]
    fin_cases s
    · exact h0
    · exact h1
  obtain ⟨J, -, hJ2, hJ3⟩ := hS E m 1 Pd.V g Rs Pd.k Pd.P Pd.j ρs η r σs ϖ IsB kB IsA lo hi d ρe ηe wt ew hP.fd hP.ind
    hP.big le_rfl hU hm h1 hc hmod e1 e2 (fun v i h hh => e3 v i h hh)
    (fun s D hD hσ' v i => (e4 v i (d s) D hD hσ').1)
    (fun s D hD hρ' hσ' hη' => hdet s D hD hρ' hσ' fun v i => by
      by_cases h : 1 ≤ i ∧ i ≤ m
      · exact (e4 v i (d s) D hD hσ').2 (hη' v i h.1 h.2)
      · rw [hY0 v i h, map_zero]) hval hηv hB
  refine ⟨η, J, fun v i => ⟨e1 v i, e2 v i⟩, fun v i E' x n hE' fd hO hx => ?_, hJ2, hJ3⟩
  obtain ⟨u, hu1, hu2⟩ := e5 v i E' x n hE' fd hO hx
  refine ⟨u, ?_, hu2⟩
  by_cases h : 1 ≤ i ∧ i ≤ m
  · simpa only [w, if_pos h] using hu1
  · rw [if_neg h]
    simpa [w, if_neg h, hY0 v i h] using hu1

end
end DilatedFamilyExistence
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace DilatedUniversalRing
open DilationPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def subOneEntries {ι R : Type} [CommRing R] {m : ℕ} (H : ι → Subgroup G) (ρ : ι → G → FramedDeformation.BlockMatrix₃ m R) : Set R :=
  {x | ∃ i, ∃ h ∈ H i, ∃ s t, x = (ρ i h - 1) s t}

theorem ent_map {m : ℕ} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (M : FramedDeformation.BlockMatrix₃ m A.R) (s t : Fin m ⊕ Fin m) :
    f ((M - 1) s t) = (M.map f - 1) s t := by
  by_cases h : s = t <;> simp [Matrix.one_apply, h]

theorem prod_sub_one {R : Type} [CommRing R] (I : Ideal R) {r : ℕ} (w : Fin r → R) (n : Fin r → ℕ)
    (h : ∀ l, w l - 1 ∈ I) : ∏ l, w l ^ n l - 1 ∈ I := by
  rw [← Ideal.Quotient.eq] 
  have : ∀ l, Ideal.Quotient.mk I (w l) = 1 := fun l => by
    rw [← map_one (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq.2 (h l)
  simp [this]

theorem rings [FiniteDimensional ℚ_[p] E] (hJ : DepthOneDilationExists p) (hC : DilCong p) {m : ℕ} {ι : Type} (κ : Type) [Finite κ]
    (H : ι → Subgroup G) {R₀ Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (ρ : ι → G → FramedDeformation.BlockMatrix₃ m R₀.R) (ρp : ι → G → FramedDeformation.BlockMatrix₃ m Rp.R)
    (f : Rp.R →ₐ[LocalLiftingRing.OE E] R₀.R) (hf : ∀ i, ∀ h ∈ H i, (ρp i h).map f = ρ i h) {ϖ : LocalLiftingRing.OE E} (hU : FramedDeformation.Unif ϖ)
    {c : ℕ} (hc : 1 ≤ c) (y₀ y₁ yS : FramedDeformation.OPt R₀) (x₁ : κ → LocalLiftingRing.OE E) (hx₁ : ∀ k, x₁ k ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E))
    (hS0 : ∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) (hS : ∀ i, ∀ h ∈ H i, ∀ s t, yS ((ρ i h - 1) s t) = 0)
    (h1 : ∀ i, ∀ h ∈ H i, ∀ s t, y₁ ((ρ i h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E))
    (h1S : ∀ x, y₁ x - yS x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) :
    ∃ (Rs Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιs : Rp.R →ₐ[LocalLiftingRing.OE E] Rs.R) (ιR : R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (Xs : κ → Rs.R) (X : κ → Rt.R)
      (ft : Rs.R →ₐ[LocalLiftingRing.OE E] Rt.R) (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt),
      IsDepthOneDilation Rp Rs (subOneEntries H ρp) κ ιs Xs ϖ ∧ IsDepthOneDilation R₀ Rt (subOneEntries H ρ) κ ιR X ϖ ∧ ft.comp ιs = ιR.comp f ∧
      (∀ k, ft (Xs k) = X k) ∧ (∀ k, dg 0 (X k) = 0 ∧ dg 1 (X k) = x₁ k ∧ d₀ (X k) = 0) ∧
      (dg 0).comp ιR = y₀ ∧ (dg 1).comp ιR = y₁ ∧ d₀.comp ιR = yS ∧
      ∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E) := by
  have hfS : ∀ x ∈ subOneEntries H ρp, f x ∈ subOneEntries H ρ := by
    rintro _ ⟨i, h, hh, s, t, rfl⟩
    exact ⟨i, h, hh, s, t, by rw [ent_map, hf i h hh]⟩
  have hS' : ∀ x ∈ subOneEntries H ρ, yS x = 0 := by
    rintro _ ⟨i, h, hh, s, t, rfl⟩
    exact hS i h hh s t
  have h1' : ∀ x ∈ subOneEntries H ρ, y₁ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := by
    rintro _ ⟨i, h, hh, s, t, rfl⟩
    exact h1 i h hh s t
  have h0' : ∀ x ∈ subOneEntries H ρ, y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := fun x hx => by
    have := neg_mem (hS0 x)
    rwa [hS' x hx, zero_sub, neg_neg] at this
  have hle : FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) ≤ FramedDeformation.spanAlgebraMapPow ϖ (1 + 1) (LocalLiftingRing.OE E) := CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega)
  obtain ⟨Rs, ιs, Xs, hRs⟩ := hJ E Rp (subOneEntries H ρp) κ ϖ hU fun x hx => mem_max_of (yS.comp f) (hS' _ (hfS x hx))
  obtain ⟨Rt, ιR, X, hRt⟩ := hJ E R₀ (subOneEntries H ρ) κ ϖ hU fun x hx => mem_max_of yS (hS' x hx)
  obtain ⟨ft, hft1, hft2⟩ := hRs.ex Rt (ιR.comp f) X (fun x hx => hRt.memS _ (hfS x hx)) hRt.memX
  obtain ⟨d0, a0, b0⟩ := pt_ex hRt hU y₀ (fun _ => 0) (fun x hx => hle (h0' x hx)) fun _ => zero_mem _
  obtain ⟨d1, a1, b1⟩ := pt_ex hRt hU y₁ x₁ (fun x hx => hle (h1' x hx)) fun k => hle (hx₁ k)
  obtain ⟨d₀, aS, bS⟩ := pt_ex hRt hU yS (fun _ => 0) (fun x hx => by rw [hS' x hx]; exact zero_mem _)
    fun _ => zero_mem _
  have e0 : ∀ x, d0 (ιR x) = y₀ x := fun x => by rw [← a0]; rfl
  have e1 : ∀ x, d1 (ιR x) = y₁ x := fun x => by rw [← a1]; rfl
  have eS : ∀ x, d₀ (ιR x) = yS x := fun x => by rw [← aS]; rfl
  refine ⟨Rs, Rt, ιs, ιR, Xs, X, ft, ![d0, d1], d₀, hRs, hRt, hft1, hft2, fun k => ⟨b0 k, b1 k, bS k⟩, a0, a1, aS,
    fun s x => ?_⟩
  have c0 : d0 x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E) :=
    cong_zero hC hRt hU hc d0 d₀ (fun s hs => by rw [e0]; exact h0' s hs) (fun s hs => by rw [eS]; exact hS' s hs)
      (fun k => by rw [b0]; exact zero_mem _) bS (fun a => by
        rw [e0, eS, ← neg_sub]; exact neg_mem (CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) (hS0 a))) x
  have c1 : d1 x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E) :=
    cong_zero hC hRt hU hc d1 d₀ (fun s hs => by rw [e1]; exact h1' s hs) (fun s hs => by rw [eS]; exact hS' s hs)
      (fun k => by rw [b1]; exact hx₁ k) bS (fun a => by rw [e1, eS]; exact h1S a) x
  fin_cases s
  · exact c0
  · exact c1

theorem univ {A Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {𝒮 : Set A.R} {κ V : Type} {m : ℕ} {ι : A.R →ₐ[LocalLiftingRing.OE E] Rt.R}
    {X : κ ⊕ V × Fin m → Rt.R} {ϖ : LocalLiftingRing.OE E} (h : IsDepthOneDilation A Rt 𝒮 _ ι X ϖ) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A.R →ₐ[LocalLiftingRing.OE E] B.R)
    (σv : κ → B.R) (yv : V → ℕ → B.R) (htf : ∀ b : B.R, (p : B.R) * b = 0 → b = 0) (hφ : ∀ s ∈ 𝒮, φ s ∈ pwM ϖ B)
    (hσ : ∀ i, σv i ∈ pwM ϖ B) (hy : ∀ v i, yv v i ∈ pwM ϖ B) (hy0 : ∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0) :
    ∃! w : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, w.comp ι = φ ∧ (∀ i, w (X (Sum.inl i)) = σv i) ∧ ∀ v i, w (yCoord X v i) = yv v i := by
  obtain ⟨w, hw1, hw2⟩ := h.ex B φ (Sum.elim σv fun q : V × Fin m => yv q.1 (q.2.val + 1)) hφ
    (by rintro (i | q); exacts [hσ i, hy _ _])
  have hw3 : ∀ v i, w (yCoord X v i) = yv v i := fun v i => by
    rw [yOf_map X _ w (map_zero w) hw2]
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · exact yOf_elim σv yv v hi.1 hi.2
    · rw [yOf_out _ v hi, hy0 v i hi]
  refine ⟨w, ⟨hw1, fun i => hw2 (Sum.inl i), hw3⟩, fun w' hw' => h.un B w' w htf (hw'.1.trans hw1.symm) ?_⟩
  rintro (i | ⟨v, i⟩)
  · rw [hw'.2.1, hw2]; rfl
  · rw [← yOf_succ X v i, hw'.2.2, hw3]

end
end DilatedUniversalRing
end PeriodModule
end
