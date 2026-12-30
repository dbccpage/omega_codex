import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements

open scoped Matrix Classical
open PadicHodge Polynomial Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
variable {p : ℕ} [Fact p.Prime]
def monomialValue₃ (b : ℕ → Qp p) (e : ℕ →₀ ℕ) : Qp p := e.prod fun i k => b i ^ k
def IsRelationLimit (H : Subgroup (Γ p)) {N : ℕ} (ρ : LRep p N) (a : ℕ → Qp p) (Φ : LRep p N → (ℕ → Qp p) → Prop) : Prop :=
  ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (σ : J → LRep p N) (b : J → ℕ → Qp p), (∀ j, Φ (σ j) (b j)) ∧
    ∀ c : Γ p × (ℕ →₀ ℕ) →₀ Qp p, (∀ z ∈ c.support, z.1 ∈ H ∧ ‖c z‖ ≤ 1) →
      ((∀ j, (c.sum fun z y => (y * monomialValue₃ (b j) z.2) • (σ j z.1).val) = 0) →
        ∀ s t, ‖(c.sum fun z y => (y * monomialValue₃ a z.2) • (ρ z.1).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m) ∧
      ((∀ j, (c.sum fun z y => y * monomialValue₃ (b j) z.2 * (σ j z.1).val.det) = 0) →
        ‖c.sum fun z y => y * monomialValue₃ a z.2 * (ρ z.1).val.det‖ ≤ ‖(p : Qp p)‖ ^ m)
def IsIntegralRepOverFiniteExt (H : Subgroup (Γ p)) {N : ℕ} (ρ : LRep p N) : Prop :=
  IsRepL H ρ ∧ (∀ g ∈ H, ∀ s t, ‖(ρ g).val s t‖ ≤ 1 ∧ ‖((ρ g)⁻¹).val s t‖ ≤ 1) ∧
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ s t, (ρ g).val s t ∈ E
def IsCrystallineKilledByPolynomial (H : Subgroup (Γ p)) (f : ℕ) {N : ℕ} (W : Γ p → Fin N → ℤ) (κ : Qp p) (σ : LRep p N) (b : ℕ → Qp p) : Prop :=
  IsIntegralRepOverFiniteExt H σ ∧ Crys H σ ∧ (∀ δ, PhiModuleTheory.T.DBs σ δ (W δ)) ∧ EichlerShimuraIwahori.ScalarFrobeniusSumKills H σ f (N + 1) b ∧ b N = κ ∧ (∀ e, ‖b e‖ ≤ 1) ∧
    ∀ A, EichlerShimuraIwahori.HasFrobeniusMatrix H σ f A → κ * A.det = (-1) ^ N * b 0
def IsRefinedCrystallinePoint (H : Subgroup (Γ p)) (f : ℕ) {N : ℕ} (W : Γ p → Fin N → ℤ) (α : Fin N → Qp p) (ρ : LRep p N) : Prop :=
  IsIntegralRepOverFiniteExt H ρ ∧ Crys H ρ ∧ (∀ δ, StrictMono (W δ) ∧ PhiModuleTheory.T.DBs ρ δ (W δ)) ∧ Function.Injective α ∧
    ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A ∧ A.charpoly = ∏ l, (X - C (α l))
def SameFixedFieldEmbedding (H : Subgroup (Γ p)) (δ δ' : Γ p) : Prop := ∀ a : Qp p, (∀ h ∈ H, h a = a) → δ a = δ' a
structure EmbeddingRepresentatives (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) : Prop where
  op : IsOpen (H : Set (Γ p))
  rd : PeriodModule.RDx H f
  rep : ∀ δ, ∃! δ', δ' ∈ T ∧ SameFixedFieldEmbedding H δ δ'
  abs : ∀ δ ∈ T, ‖π δ‖ ^ T.card = ‖(p : Qp p)‖ ^ f
def IsCrystallineCharacter {E : PadicCoeffField p} (H : Subgroup (Γ p)) (f : ℕ) (η : Γ p → (OE E)ˣ) (A : Qp p) (e : Γ p → ℤ) : Prop :=
  PeriodModule.Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : (OE E)ˣ) : OE E)) ∧ Crys H (PeriodModule.chL η) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix H (PeriodModule.chL η) f (Matrix.scalar (Fin 1) A) ∧ ∀ δ, PhiModuleTheory.T.DBs (PeriodModule.chL η) δ ![e δ]
def LimPts (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (m M : ℕ) {N : ℕ} (ρ : Γ p → Matrix (Fin N) (Fin N) (Qp p))
    (w s : Γ p → Fin N → ℤ) (A : ℕ → Qp p) : Prop :=
  ∃ (r : ℕ → LRep p N) (k : ℕ → ℕ) (α : ℕ → Fin N → Qp p), Tendsto k atTop atTop ∧
    (∀ n, IsRefinedCrystallinePoint H f (fun δ l => w δ l + M * p ^ k n * s δ l) (α n) (r n)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g ∈ H, ∀ a b, ‖(r n g).val a b - ρ g a b‖ ≤ ε) ∧
    ∀ i ≤ m, Tendsto (fun n => (∏ l : Fin N, if l.val < i then α n l else 1) / ∏ δ ∈ T, π δ ^ ((M * p ^ k n : ℕ) * PeriodModule.partialWeightSum (s δ) i))
      atTop (nhds (A i))
namespace T
variable (p)
def LocPer : Prop := ∀ (H : Subgroup (Γ p)) (f N : ℕ) (ρ : LRep p N) (W : Γ p → Fin N → ℤ) (κ : Qp p) (a : ℕ → Qp p)
  (α : Fin N → Qp p), IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → IsIntegralRepOverFiniteExt H ρ → κ ≠ 0 → (∀ e, ‖a e‖ ≤ 1) → (∀ δ δ', SameFixedFieldEmbedding H δ δ' → W δ = W δ') →
  (∀ δ, StrictMono (W δ) ∧ ∀ n : Fin N → ℕ, ∑ l, n l = N → ∑ l, (n l : ℤ) * W δ l = ∑ l, W δ l → n = 1) →
  ∑ e ∈ Finset.range (N + 1), C (a e) * X ^ e = C κ * ∏ l, (X - C (α l)) → Function.Injective α →
  (∀ n : Fin N → ℕ, ∑ l, n l = N → ∏ l, α l ^ n l = ∏ l, α l → n = 1) →
  IsRelationLimit H ρ a (IsCrystallineKilledByPolynomial H f W κ) → IsRefinedCrystallinePoint H f W α ρ
def EtaLim : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p),
  PeriodModule.Big H E → EmbeddingRepresentatives H f T π → ∃ M > 0, ∀ (η : Γ p → (OE E)ˣ) (A : Qp p) (e s : Γ p → ℤ) (N : ℕ), IsCrystallineCharacter H f η A e →
  (∀ δ δ', SameFixedFieldEmbedding H δ δ' → s δ = s δ') → ∃ k₀, ∀ k ≥ k₀, ∀ c : Qp p, ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ k₀ →
    ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (η' : Γ p → (OE E')ˣ), E ≤ E' ∧
      IsCrystallineCharacter H f η' (A * c * ∏ δ ∈ T, π δ ^ ((M * p ^ k : ℕ) * s δ)) (fun δ => e δ + M * p ^ k * s δ) ∧
      ∀ h ∈ H, ‖(((η' h : (OE E')ˣ) : OE E') : Qp p) - (((η h : (OE E)ˣ) : OE E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ N
def PerFin : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m m' : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p),
  PeriodModule.Big H E → EmbeddingRepresentatives H f T π → ∃ M₀ > 0, ∀ (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E)) (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E))
  (η : ℕ → Γ p → (OE E)ˣ) (A : ℕ → Qp p) (e : ℕ → Γ p → ℤ) (g : ℕ), PeriodModule.Rp H ρ → PeriodModule.Rp H ρ' → (∀ i ≤ m, IsCrystallineCharacter H f (η i) (A i) (e i)) →
  (∀ i δ δ', SameFixedFieldEmbedding H δ δ' → e i δ = e i δ') →
  ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ) (k : ℕ → Sg E → ℕ), M₀ ∣ M →
    (∀ δ δ', SameFixedFieldEmbedding H δ δ' → w δ = w δ' ∧ s δ = s δ') →
    LimPts H f T π m M (fun h => (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (PeriodModule.cyclotomicTwist₂ j ρ' h))).map (OE E).val) w s A →
    (∀ i δ, 1 ≤ i → i ≤ m → e i δ ≤ g + PeriodModule.partialWeightSum (w δ) i) →
    (∀ i δ σ, 1 ≤ i → i ≤ m → PeriodModule.Cmp δ σ → (k i σ : ℤ) ≤ g + PeriodModule.partialWeightSum (w δ) i - e i δ) →
    ∀ i, 1 ≤ i → i ≤ m → PeriodModule.HasPer H (PeriodModule.twistedExteriorPower₂ i ρ (η i)) (AlgHom.id ℤ_[p] (OE E)) g (k i)
end T
end Classicality
