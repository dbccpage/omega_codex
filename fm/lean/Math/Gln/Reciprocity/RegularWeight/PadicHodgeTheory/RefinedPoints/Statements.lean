import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ChR {E : PadicCoeffField p} (H : Subgroup (Γ p)) (η : Γ p → (PadicHodge.OE E)ˣ) : Prop :=
  Rp H fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)
def IsUnramifiedCharWithValue₂ {E : PadicCoeffField p} (H : Subgroup (Γ p)) (f : ℕ) (u : Γ p → (PadicHodge.OE E)ˣ) (z : Qp p) : Prop :=
  ChR H u ∧ (∀ h ∈ H, Deg h 0 0 → u h = 1) ∧ ∀ h ∈ H, Deg h 0 f → (((u h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = z
def IsIntegerUniformiser {E : PadicCoeffField p} (ϖ : LocalLiftingRing.OE E) : Prop :=
  ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o
def IsIdentityOnIntegers {E E' : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (x : A.R →+* PadicHodge.OE E') : Prop :=
  ∀ o : LocalLiftingRing.OE E, ((x (algebraMap (LocalLiftingRing.OE E) A.R o) : PadicHodge.OE E') : Qp p) = o
def DerAt {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) : Prop :=
  ∀ a b, D (a * b) = (d a : Qp p) * D b + (d b : Qp p) * D a

variable (p)
def EtaAll : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (f a c r : ℕ) (ϖ : LocalLiftingRing.OE E) (η₀ : Γ p → (PadicHodge.OE E)ˣ) (Θ : Fin r → Γ p → (PadicHodge.OE E)ˣ) (σ : Fin r → A.R) (z : A.R),
  PadicHodge.Ind j P → FiniteDimensional ℚ k → RDx (localGaloisComap j k P) f → 1 ≤ c → IsIntegerUniformiser ϖ →
  ChR (localGaloisComap j k P) η₀ → (∀ l, ChR (localGaloisComap j k P) (Θ l)) →
  (∀ h ∈ localGaloisComap j k P, ‖(((η₀ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ c) →
  (∀ l, ∀ h ∈ localGaloisComap j k P, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ l, σ l ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) → z - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c} →
  ∃ η : G → A.Rˣ, (∀ g ∈ loc k P, ∀ g' ∈ loc k P, η (g * g') = η g * η g') ∧
    (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
      ((η h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K) ∧
    (∀ h ∈ loc k P, ((η h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) ∧
    (∀ (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D → (∀ l, D (σ l) = 0) →
      (∀ h ∈ loc k P ⊓ Ine P, D ((η h : A.Rˣ) : A.R) = 0) ∧
      ((∀ h ∈ loc k P, D ((η h : A.Rˣ) : A.R) = 0) → D z = 0)) ∧
    ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σ l) : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (localGaloisComap j k P) f u ((x z : PadicHodge.OE E') : Qp p) ∧ ∀ γ ∈ localGaloisComap j k P,
        ((x ((η (res j γ) : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p)

def FractionalUnitPower : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (a : ℕ) (w : LocalLiftingRing.OE E) (σ : A.R),
  (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ w - 1 → ∃ W : A.Rˣ, (p : A.R) ^ 2 * σ ∣ (W : A.R) - 1 ∧
    (∀ (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D → D σ = 0 → D (W : A.R) = 0) ∧
    ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n → ((x (W : A.R) : PadicHodge.OE E') : Qp p) = ((w : LocalLiftingRing.OE E) : Qp p) ^ n

structure CrystallineCharacterLaws : Prop where
  mul : ∀ (E : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (η η' : Γ p → (PadicHodge.OE E)ˣ) (A A' : Qp p) (e e' : Γ p → ℤ),
    Classicality.IsCrystallineCharacter H f η A e → Classicality.IsCrystallineCharacter H f η' A' e' → Classicality.IsCrystallineCharacter H f (η * η') (A * A') (e + e')
  zpow : ∀ (E : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (η : Γ p → (PadicHodge.OE E)ˣ) (A : Qp p) (e : Γ p → ℤ) (n : ℤ),
    Classicality.IsCrystallineCharacter H f η A e → Classicality.IsCrystallineCharacter H f (η ^ n) (A ^ n) (n • e)
  unr : ∀ (E : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (u : Γ p → (PadicHodge.OE E)ˣ) (z : Qp p), FiniteDimensional ℚ_[p] E →
    RDx H f → IsUnramifiedCharWithValue₂ H f u z → Classicality.IsCrystallineCharacter H f u z 0
  one : ∀ (E : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (u : Γ p → (PadicHodge.OE E)ˣ), FiniteDimensional ℚ_[p] E →
    RDx H f → IsUnramifiedCharWithValue₂ H f u 1 → ∀ h ∈ H, u h = 1
  fld : ∀ (E E' : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (η : Γ p → (PadicHodge.OE E)ˣ) (η' : Γ p → (PadicHodge.OE E')ˣ) (A : Qp p)
    (e : Γ p → ℤ), FiniteDimensional ℚ_[p] E → FiniteDimensional ℚ_[p] E' →
    (∀ h ∈ H, (((η' h : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p) = (((η h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p)) →
    Classicality.IsCrystallineCharacter H f η A e → Classicality.IsCrystallineCharacter H f η' A e

def ChrDir : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f a : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p), Big H E → Classicality.EmbeddingRepresentatives H f T π → (∀ δ ∈ T, π δ ∈ E) → ∃ M : ℕ, 0 < M ∧ ∀ d : Γ p → ℤ,
    (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → d δ = d δ') → ∃ Θ : Γ p → (PadicHodge.OE E)ˣ,
      Classicality.IsCrystallineCharacter H f Θ (∏ δ ∈ T, π δ ^ ((M : ℤ) * d δ)) (fun δ => M * d δ) ∧
      ∀ h ∈ H, (p : PadicHodge.OE E) ^ a ∣ ((Θ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1

def FinPtEx : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : PolarisedDeformation.Pt A),
  ∃ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E'), E ≤ E' ∧ FinPt A y E' x ∧ IsIdentityOnIntegers x

def RefinedPointIsPeriodDeRhamPoint : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m g f : ℕ) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb)
  (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop)
  (lo hi : Γ p → ℤ) (y : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (W : Γ p → Fin m → ℤ) (α : Fin m → Qp p)
  (ew : ℕ → Γ p → ℤ), PadicHodge.Ind j P → FiniteDimensional ℚ k → Big (localGaloisComap j k P) E → RDx (localGaloisComap j k P) f →
  E ≤ E' → FinPt A y E' x → (∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) → ρ 1 = 1 →
  Classicality.IsRefinedCrystallinePoint (localGaloisComap j k P) f W α (mL fun γ => (ρ (res j γ)).map x) →
  (∀ i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (localGaloisComap j k P) f (fun γ => Units.map x.toMonoidHom (η i (res j γ)))
    (∏ l : Fin m, if l.val < i then α l else 1) (ew i)) →
  (∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (W δ) i) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB i σ : ℤ) ≤ g + partialWeightSum (W δ) i - ew i δ) →
  (∀ δ, IsA δ → ∀ l, lo δ ≤ W δ l ∧ W δ l ≤ hi δ) → IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi y

def CurveFam : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (m n₀ a c : ℕ) (ϖ : LocalLiftingRing.OE E) (ρ₀ : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E)) (blk : Fin m → Fin n₀)
  (Θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ) (σ : A.R), PadicHodge.Ind j P → FiniteDimensional ℚ k → IsIntegerUniformiser ϖ →
  Rp (localGaloisComap j k P) ρ₀ → (∀ b, ChR (localGaloisComap j k P) (Θ b)) → (∀ h ∈ localGaloisComap j k P, ∀ s t, ρ₀ h s t ≠ 0 → blk s = blk t) →
  (∀ h ∈ localGaloisComap j k P, ∀ s t, ‖(((ρ₀ h - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 1)) →
  (∀ b, ∀ h ∈ localGaloisComap j k P, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  σ ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c} →
  ∃ ρ : G → Matrix (Fin m) (Fin m) A.R, (∀ g ∈ loc k P, ∀ g' ∈ loc k P, ρ (g * g') = ρ g * ρ g') ∧ ρ 1 = 1 ∧
    (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ s t,
      (ρ h - 1) s t ∈ IsLocalRing.maximalIdeal A.R ^ K) ∧
    (∀ h ∈ loc k P, ∀ s t, (ρ h - 1) s t ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ (c + 1)}) ∧
    ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n → ∀ γ ∈ localGaloisComap j k P, ∀ s t,
        ((x (ρ (res j γ) s t) : PadicHodge.OE E') : Qp p) =
          (((Θ (blk s) γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n * ((ρ₀ γ s t : PadicHodge.OE E) : Qp p)

def DiscDens : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], (∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (u : B.R), FramedDeformation.IsDisc B u) ∧
  ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (u : B.R), FramedDeformation.IsDisc B u → IsDomain B.R ∧ (p : B.R) ≠ 0 ∧ u ∈ IsLocalRing.maximalIdeal B.R ∧
    (∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ∃ b : FramedDeformation.OPt B, b u = o) ∧
    ∀ b : ℕ → FramedDeformation.OPt B, Function.Injective (fun n => b n u) → ∀ x : B.R, x ≠ 0 → ∃ n, b n x ≠ 0

def TangentBoundFixedParameters : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (J : Ideal A.R) (r d : ℕ) (σ : Fin r → A.R)
  (y : FramedDeformation.OPt A), FramedDeformation.TanLe (J ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (LocalLiftingRing.OE E) A.R (y (σ l)))) d y →
  ∀ k ≤ r, FramedDeformation.TanLe (J ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
    x = σ i - algebraMap (LocalLiftingRing.OE E) A.R (y (σ i))}) (d + (r - k)) y

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def twistedBlockSum {E : PadicCoeffField p} {m m' : ℕ} (n j : ℤ) (ρ : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E))
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (PadicHodge.OE E)) : Γ p → Matrix (Fin (m + m')) (Fin (m + m')) (Qp p) := fun h =>
  (cyclotomicTwist₂ (-n) (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ j ρ' h))) h).map
    (PadicHodge.OE E).val

variable (p)
def SenLimG : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f N m M : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p) (V : Γ p → GL (Fin N) (PadicHodge.OE E)) (w s : Γ p → Fin N → ℤ) (A : ℕ → Qp p) (δ : Γ p) (W : Fin N → ℤ),
  Rp H (fun h => (V h).val) → PhiModuleTheory.T.DBs (toL V) δ W →
  Classicality.LimPts H f T π m M (fun h => (V h).val.map (PadicHodge.OE E).val) w s A →
  Finset.univ.val.map (w δ) = Finset.univ.val.map W

def SenLim : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m m' m₀ M : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p) (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (ρ' : Γ p → GL (Fin m') (PadicHodge.OE E)) (n j : ℤ)
  (w s : Γ p → Fin (m + m') → ℤ) (A : ℕ → Qp p) (δ : Γ p) (wt : Fin m → ℤ) (wt' : Fin m' → ℤ),
  Rp H (fun h => (ρ h).val) → Rp H (fun h => (ρ' h).val) → PhiModuleTheory.T.DBs (toL ρ) δ wt → PhiModuleTheory.T.DBs (toL ρ') δ wt' →
  Classicality.LimPts H f T π m₀ M (twistedBlockSum n j (fun h => (ρ h).val) fun h => (ρ' h).val) w s A →
  Finset.univ.val.map (w δ) = (Finset.univ.val.map fun l => wt l + n) + (Finset.univ.val.map fun l => wt' l - j + n) ∧
  ((∀ l l', w δ (Fin.castAdd m' l) < w δ (Fin.natAdd m l') ∧ wt l < wt' l' - j) →
    (Finset.univ.val.map fun l => w δ (Fin.castAdd m' l)) = Finset.univ.val.map fun l => wt l + n)

def PerFin2 : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p), Big H E → Classicality.EmbeddingRepresentatives H f T π → (∀ δ ∈ T, π δ ∈ E) → ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (m m' : ℕ) (H' : Subgroup (Γ p)) (E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (ρ : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E'))
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (PadicHodge.OE E')) (η : Γ p → (PadicHodge.OE E')ˣ) (A : Qp p) (e : Γ p → ℤ) (g i : ℕ),
    H' ≤ H → RDx H' f → E ≤ E' → Big H' E' → Rp H' ρ → Rp H' ρ' → 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter H' f η A e →
    ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ) (A' : ℕ → Qp p) (k : Sg E' → ℕ), M₀ ∣ M →
      (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → s δ = s δ') → Classicality.LimPts H f T π m M (twistedBlockSum n j ρ ρ') w s A' →
      A' i = (((p : Qp p) ^ f) ^ n) ^ i * A → (∀ δ, e δ + n * i ≤ g + partialWeightSum (w δ) i) →
      (∀ δ σ, Cmp δ σ → (k σ : ℤ) ≤ g + partialWeightSum (w δ) i - n * i - e δ) →
      HasPer H' (twistedExteriorPower₂ i ρ η) (AlgHom.id ℤ_[p] (PadicHodge.OE E')) g k

def RefinedLimitFirstBlock : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (k : Fld) (P : Ideal Zb) (j₀ : Qb →+* Qp p) (f : ℕ)
  (T : Finset (Γ p)) (π : Γ p → Qp p), PadicHodge.Ind j₀ P → FiniteDimensional ℚ k → Big (localGaloisComap j₀ k P) E →
  Classicality.EmbeddingRepresentatives (localGaloisComap j₀ k P) f T π → (∀ δ ∈ T, π δ ∈ E) → ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (m m' g : ℕ) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (kB : ℕ → Sg E → ℕ)
    (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (y : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E')
    (ρ₁ : Γ p → GL (Fin m) (PadicHodge.OE E')) (ρ' : Γ p → GL (Fin m') (PadicHodge.OE E')) (wt w₁ : Γ p → Fin m → ℤ)
    (wt' : Γ p → Fin m' → ℤ) (a : ℕ → Qp p) (ew : ℕ → Γ p → ℤ), E ≤ E' → FinPt A y E' x →
    (∀ γ ∈ localGaloisComap j₀ k P, (ρ₁ γ).val = (ρ (res j₀ γ)).map x) →
    Rp (localGaloisComap j₀ k P) (fun h => (ρ₁ h).val) → Rp (localGaloisComap j₀ k P) (fun h => (ρ' h).val) →
    (∀ δ, PhiModuleTheory.T.DBs (toL ρ₁) δ (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ') δ (wt' δ)) →
    (∀ i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (localGaloisComap j₀ k P) f (fun γ => Units.map x.toMonoidHom (η i (res j₀ γ))) (a i) (ew i)) →
    (∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (w₁ δ) i) →
    (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB i σ : ℤ) ≤ g + partialWeightSum (w₁ δ) i - ew i δ) →
    (∀ δ, IsA δ → ∀ l, lo δ ≤ w₁ δ l ∧ w₁ δ l ≤ hi δ) →
    ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ) (A' : ℕ → Qp p), M₀ ∣ M →
      (∀ δ δ', Classicality.SameFixedFieldEmbedding (localGaloisComap j₀ k P) δ δ' → s δ = s δ') → (∀ δ l, w δ (Fin.castAdd m' l) = w₁ δ l + n) →
      (∀ δ l l', w δ (Fin.castAdd m' l) < w δ (Fin.natAdd m l') ∧ wt δ l < wt' δ l' - j) →
      Classicality.LimPts (localGaloisComap j₀ k P) f T π m M (twistedBlockSum n j (fun h => (ρ₁ h).val) fun h => (ρ' h).val) w s A' →
      (∀ i, 1 ≤ i → i ≤ m → A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i) →
      IsPeriodDeRhamPoint A k P j₀ ρ η g kB IsA lo hi y

def RamChr : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ) (A : Qp p) (E : PadicCoeffField p), IsOpen (H : Set (Γ p)) → RDx H f → A ≠ 0 →
  FiniteDimensional ℚ_[p] E → ∃ (H' : Subgroup (Γ p)) (E' : PadicCoeffField p) (η : Γ p → (PadicHodge.OE E')ˣ) (e : Γ p → ℤ),
    H' ≤ H ∧ IsOpen (H' : Set (Γ p)) ∧ RDx H' f ∧ E ≤ E' ∧ FiniteDimensional ℚ_[p] E' ∧ Big H' E' ∧
    Classicality.IsCrystallineCharacter H' f η A e ∧ ∀ δ δ', Classicality.SameFixedFieldEmbedding H' δ δ' → e δ = e δ'

def IdentL : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p), Big H E → Classicality.EmbeddingRepresentatives H f T π → (∀ δ ∈ T, π δ ∈ E) → ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (m m' : ℕ) (χ : Fin m → Γ p → (PadicHodge.OE E)ˣ) (α : Fin m → Qp p) (wt w₁ : Γ p → Fin m → ℤ)
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (PadicHodge.OE E)) (a : ℕ → Qp p),
    (∀ l, Classicality.IsCrystallineCharacter H f (χ l) (α l) fun δ => wt δ l) → Rp H ρ' → (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → w₁ δ = w₁ δ') →
    (∀ i, 1 ≤ i → i ≤ m → a i ≠ 0) →
    ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ) (A' : ℕ → Qp p), M₀ ∣ M →
      (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → s δ = s δ') → (∀ δ l, w δ (Fin.castAdd m' l) = w₁ δ l + n) →
      Classicality.LimPts H f T π m M (twistedBlockSum n j (fun h => (dgG χ h).val) ρ') w s A' →
      (∀ i, 1 ≤ i → i ≤ m → A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i) →
      ∀ i, 1 ≤ i → i ≤ m → ∃ I : Finset (Fin m), I.card = i ∧ a i = ∏ l ∈ I, α l

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def RefinedPointConjugationInvariance : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m g : ℕ) (A A' : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb)
  (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (ρ' : G → Matrix (Fin m) (Fin m) A'.R) (η : ℕ → G → A.Rˣ)
  (η' : ℕ → G → A'.Rˣ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (y : PolarisedDeformation.Pt A) (y' : PolarisedDeformation.Pt A')
  (β : GL (Fin m) (Qp p)), PadicHodge.Ind j P → FiniteDimensional ℚ k →
  (∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) → ρ 1 = 1 →
  (∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ' (a * b) = ρ' a * ρ' b) → ρ' 1 = 1 →
  (∀ h ∈ loc k P, (ρ' h).map y' * β.val = β.val * (ρ h).map y) →
  (∀ i, 1 ≤ i → i ≤ m → ∀ h ∈ loc k P, y' ((η' i h : A'.Rˣ) : A'.R) = y ((η i h : A.Rˣ) : A.R)) →
  IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi y → IsPeriodDeRhamPoint A' k P j ρ' η' g kB IsA lo hi y'

def RefinedPointFrameIndependent : Prop := ∀ (H : Subgroup (Γ p)) (f N : ℕ) (β : GL (Fin N) (Qp p)), IsOpen (H : Set (Γ p)) →
  (∀ (W : Γ p → Fin N → ℤ) (α : Fin N → Qp p) (r r' : LRep p N), (∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) →
    (∀ h ∈ H, ∀ s t, ‖(r' h).val s t‖ ≤ 1) → Classicality.IsRefinedCrystallinePoint H f W α r → Classicality.IsRefinedCrystallinePoint H f W α r') ∧
  ∀ (T : Finset (Γ p)) (π : Γ p → Qp p) (m M : ℕ) (V V' : Γ p → Matrix (Fin N) (Fin N) (Qp p)) (w s : Γ p → Fin N → ℤ)
    (A : ℕ → Qp p), (∀ h ∈ H, V' h * β.val = β.val * V h) → (∀ h ∈ H, ∀ a b, ‖V' h a b‖ ≤ 1) →
    Classicality.LimPts H f T π m M V w s A → Classicality.LimPts H f T π m M V' w s A

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge Polynomial

namespace PeriodModule
namespace SameEmbeddingWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inv_mul_mem_of_sameEmbedding {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') :
    δ⁻¹ * δ' ∈ H := by
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have : δ⁻¹ * δ' ∈ (IntermediateField.fixedField H).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx' : ∀ g ∈ H, g x = x := fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 hx g hg
    show δ⁻¹ (δ' x) = x
    rw [← h x hx']; simp
  rw [e] at this
  exact this

theorem roots_wPol {n : ℕ} (w : Fin n → ℤ) :
    (PhiModuleTheory.T.wPol (p := p) w).roots = (Finset.univ.val.map w).map (fun a : ℤ => (a : Qp p)) := by
  have : PhiModuleTheory.T.wPol (p := p) w = (((Finset.univ.val.map w).map (fun a : ℤ => (a : Qp p))).map (fun a => X - C a)).prod := by
    simp only [PhiModuleTheory.T.wPol, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem of_wPol {n n' : ℕ} {w : Fin n → ℤ} {w' : Fin n' → ℤ} (h : PhiModuleTheory.T.wPol (p := p) w = PhiModuleTheory.T.wPol (p := p) w') :
    Finset.univ.val.map w = Finset.univ.val.map w' := by
  have := congrArg Polynomial.roots h
  rw [roots_wPol, roots_wPol] at this
  exact Multiset.map_injective (fun a b e => by exact_mod_cast e) this

theorem weight_multiset_eq_of_dbs (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) {n : ℕ} {ρ : LRep p n} {δ : Γ p} {w w' : Fin n → ℤ}
    (h : PhiModuleTheory.T.DBs ρ δ w) (h' : PhiModuleTheory.T.DBs ρ δ w') : Finset.univ.val.map w = Finset.univ.val.map w' :=
  of_wPol (hS.uq n ρ δ _ _ (hS.isSen_of_hodgeBasis n ρ δ w (hD.hb n ρ δ w h)) (hS.isSen_of_hodgeBasis n ρ δ w' (hD.hb n ρ δ w' h')))

theorem weight_eq_of_sameEmbedding (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ψ : Γ p → (OE E)ˣ} (hr : IsRepL H (chL ψ)) {e : Γ p → ℤ} (he : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![e δ]) {δ δ' : Γ p}
    (h : Classicality.SameFixedFieldEmbedding H δ δ') : e δ = e δ' := by
  have hs := inv_mul_mem_of_sameEmbedding hH h
  have h2 : PhiModuleTheory.T.DBs (chL ψ) (δ * (δ⁻¹ * δ')) ![e δ'] := by rw [mul_inv_cancel_left]; exact he δ'
  have h3 := (hD.dep 1 H (chL ψ) δ ![e δ'] hr _ hs).1 h2
  have := weight_multiset_eq_of_dbs hD hS (he δ) h3
  simpa using this

theorem sameK_of_cmp {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hB : Big H E) {δ δ' : Γ p} {σ : Sg E} (h : Cmp δ σ)
    (h' : Cmp δ' σ) : Classicality.SameFixedFieldEmbedding H δ δ' := by
  intro a ha
  have hm := hB a ha δ
  have e1 := h ⟨δ a, hm⟩
  have e2 := h' ⟨δ a, hm⟩
  rw [e1] at e2
  simp only [AlgEquiv.symm_apply_apply] at e2
  have := congrArg δ' e2
  simp at this
  exact this.symm

end
end SameEmbeddingWeights
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def H1t : Prop := ∀ (U : Subgroup (Γ p)) (n : ℕ) (c : Γ p → BdRPlus p), IsOpen (U : Set (Γ p)) → 1 ≤ n →
  (∀ a ∈ U, ∀ b ∈ U, c (a * b) = c a + σDp a (c b)) →
  (∀ h ∈ U, aD p (xi p) ^ n ∣ c h) →
  (∀ κ m : ℕ, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ h ∈ U, h ∈ V →
    ∃ r d, c h = (p : BdRPlus p) ^ m * aD p r + aD p (xi p) ^ κ * d) →
  ∃ y : BdRPlus p, aD p (xi p) ^ n ∣ y ∧ ∀ h ∈ U, c h = σDp h y - y

variable {p}
def HasBdRPlusEigenbasis {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] (V : Γ p → Matrix ι ι (PadicHodge.OE E)) (δ : Γ p) (w : ι → ℤ) : Prop :=
  ∃ (U : Subgroup (Γ p)) (M : GL ι (BdRPlus p)), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U,
    (V g).map (fun x => G.fD p (δ⁻¹ ((x : PadicHodge.OE E) : Qp p))) * M.val.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val
def IsTwistedInvariant {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι (PadicHodge.OE E)) (N : ℕ)
    (y : ι → BmaxPlusWithCoefficients p (PadicHodge.OE E)) : Prop :=
  ∀ h ∈ H, (V h).map (BreuilKisin.aB (p := p) (PadicHodge.OE E)) *ᵥ (fun i => BreuilKisin.gB (PadicHodge.OE E) h (y i)) = (PadicHodge.W.zB p (PadicHodge.OE E) (chi h) ^ N) • y

variable (p)
def CyclotomicCrystallineFrobenius₂ : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ), IsOpen (H : Set (Γ p)) → RDx H f →
  Crys H (dgL fun _ : Fin 1 => epsL) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => epsL) f (Matrix.scalar (Fin 1) ((p : Qp p) ^ f)⁻¹)
def PerTr : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (n f : ℕ) (ρ : Γ p → GL (Fin n) (PadicHodge.OE E)),
  Big H E → Rp H (fun h => (ρ h).val) → Crys H (toL ρ) → RDx H f →
  (∃ v : Fin n → EichlerShimuraIwahori.BQ p, v ≠ 0 ∧ (∀ h ∈ H, (toL ρ h).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) *ᵥ (fun l => algClosureTensorMap (σB h) (v l)) = v) ∧
    EichlerShimuraIwahori.phi f v = v) →
  ∃ (N : ℕ) (y : Fin n → BmaxPlusWithCoefficients p (PadicHodge.OE E)), y ≠ 0 ∧ IsTwistedInvariant H (fun h => (ρ h).val) N y ∧
    ∀ l, (BreuilKisin.fB (p := p) (PadicHodge.OE E))^[f] (y l) = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (f * N) * y l
def FrobeniusPowerDescent : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι (PadicHodge.OE E)) (f N : ℕ) (y : ι → BmaxPlusWithCoefficients p (PadicHodge.OE E)), Big H E → Rp H V → RDx H f → y ≠ 0 →
  IsTwistedInvariant H V N y → (∀ l, (BreuilKisin.fB (p := p) (PadicHodge.OE E))^[f] (y l) = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (f * N) * y l) →
  ∃ x, x ≠ 0 ∧ IsTwistedInvariant H V N x ∧ ∀ l, BreuilKisin.fB (p := p) (PadicHodge.OE E) (x l) = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ N * x l
def InvariantGivesPeriod : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι (PadicHodge.OE E)) (g N : ℕ) (k : Sg E → ℕ) (w : Γ p → ι → ℤ) (x : ι → BmaxPlusWithCoefficients p (PadicHodge.OE E)),
  Big H E → Rp H V → (∀ δ, HasBdRPlusEigenbasis V δ (w δ)) → (∀ δ s, -(g : ℤ) ≤ w δ s) → (∀ δ σ s, Cmp δ σ → (k σ : ℤ) ≤ g + w δ s) →
  g ≤ N → x ≠ 0 → IsTwistedInvariant H V N x → (∀ l, BreuilKisin.fB (p := p) (PadicHodge.OE E) (x l) = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ N * x l) →
  HasPer H V (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k

end
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ClAe : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (E : PadicCoeffField p) (δ : Γ p) (A : Type) [CommRing A] [Algebra ℤ_[p] A]
  (o : OE E →ₐ[ℤ_[p]] A) (ρ : Γ p → GL (Fin n) A), IsOpen (H : Set (Γ p)) → FiniteDimensional ℚ_[p] E →
  (∀ a : Qp p, (∀ g ∈ H, g a = a) → δ a ∈ E) → Coef p A → BreuilKisin.Hom H ρ → BreuilKisin.IsPadicContinuousAtOne H ρ →
  ∀ a b : ℤ, ∃ S : Finset A,
    (∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'), FiniteDimensional ℚ_[p] E' → x.comp o = inc h →
      (PhiModuleTheory.T.IsTauDeRham H (PhiModuleTheory.T.spc x ρ) δ a b ↔ ∀ s ∈ S, x s = 0)) ∧
    ∀ (E' : PadicCoeffField p) (h : E ≤ E') (y : A →ₐ[ℤ_[p]] IntegralDualNumber E') (B : LRep p (n + n)), FiniteDimensional ℚ_[p] E' →
      y.comp o = (inE E').comp (inc h) → (∀ s ∈ S, y s = 0) →
      (∀ g ∈ H, (B g).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (((ρ g).val.map (prE E' ∘ y)).map (OE E').val) (((ρ g).val.map (epsP ∘ y)).map (OE E').val) 0
          (((ρ g).val.map (prE E' ∘ y)).map (OE E').val))) →
      PhiModuleTheory.T.IsTauDeRham H B δ a b

end
end PeriodModule
end
section

namespace PeriodModule
noncomputable section

theorem xK1 (p : ℕ) [Fact p.Prime] : PeriodIdealVanishing p := by
  intro E _ m A B k P j ρ η g kB IsA lo hi f _ hy a ha
  rw [RingHom.mem_ker]
  by_contra hne
  obtain ⟨y, hya, hX⟩ := hy (f a) hne
  apply hya
  have hmem : a ∈ RingHom.ker (y.comp f) := by
    have h1 : PeriodPointIdeal A k P j ρ η g kB IsA lo hi ≤ RingHom.ker (y.comp f) := by
      unfold PeriodPointIdeal PolarisedDeformation.van
      exact iInf₂_le (y.comp f) hX
    exact h1 ha
  rw [RingHom.mem_ker] at hmem
  simpa using hmem

end
end PeriodModule
end
section

open IsLocalRing

namespace PeriodModule
namespace TorsionFreeQuotientRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicHodge.PadicCoeffField p}

theorem mem_integerRing_iff {x : PadicHodge.Qp p} : x ∈ PadicHodge.OE E ↔ x ∈ LocalLiftingRing.OE E := LocalLiftingRing.mem_coefficientRing_iff.symm

def zO (E : PadicHodge.PadicCoeffField p) : ℤ_[p] →+* LocalLiftingRing.OE E :=
  (algebraMap ℤ_[p] (PadicHodge.Qp p)).codRestrict (LocalLiftingRing.OE E) fun a => mem_integerRing_iff.1 ((PadicHodge.OE E).algebraMap_mem a)

def eqv (E : PadicHodge.PadicCoeffField p) : LocalLiftingRing.OE E ≃+* PadicHodge.OE E where
  toFun o := ⟨o, mem_integerRing_iff.2 o.2⟩
  invFun o := ⟨o, mem_integerRing_iff.1 o.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem eqv_val (o : LocalLiftingRing.OE E) : ((eqv E o : PadicHodge.OE E) : PadicHodge.Qp p) = o := rfl
@[simp] theorem eqv_symm_val (o : PadicHodge.OE E) : (((eqv E).symm o : LocalLiftingRing.OE E) : PadicHodge.Qp p) = o := rfl

scoped instance zA (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Algebra ℤ_[p] A.R := ((algebraMap (LocalLiftingRing.OE E) A.R).comp (zO E)).toAlgebra

theorem algebraMap_padicInt_eq_algebraMap_zO (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (a : ℤ_[p]) : algebraMap ℤ_[p] A.R a = algebraMap (LocalLiftingRing.OE E) A.R (zO E a) := rfl

def tI (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Ideal A.R where
  carrier := {a | ∃ n : ℕ, (p : A.R) ^ n * a = 0}
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨k, hk⟩
    exact ⟨n + k, by rw [pow_add]; linear_combination (p : A.R) ^ k * hn + (p : A.R) ^ n * hk⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨n, hn⟩
    exact ⟨n, by rw [smul_eq_mul, mul_left_comm, hn, mul_zero]⟩

theorem mem_primePowerTorsion_iff {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {a : A.R} : a ∈ tI A ↔ ∃ n : ℕ, (p : A.R) ^ n * a = 0 := Iff.rfl

abbrev Q (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Type := A.R ⧸ tI A

theorem p_mem (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : (p : A.R) ∈ maximalIdeal A.R := by
  have h := A.lam (zO E p) (by
    show ‖((p : ℤ_[p]) : PadicHodge.Qp p)‖ < 1
    have : ((p : ℤ_[p]) : PadicHodge.Qp p) = (p : PadicHodge.Qp p) := by simp
    rw [this]; exact LocalLiftingRing.norm_l)
  have e : algebraMap (LocalLiftingRing.OE E) A.R (zO E p) = (p : A.R) := by
    rw [← algebraMap_padicInt_eq_algebraMap_zO, map_natCast]
  rwa [e] at h

theorem tf (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (a : Q A) : (p : Q A) * a = 0 → a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  intro h
  rw [← map_natCast (Ideal.Quotient.mk (tI A)), ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨n, hn⟩ := h
  exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨n + 1, by rw [pow_succ, mul_assoc, hn]⟩

end
end TorsionFreeQuotientRing
end PeriodModule
end
