import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

structure StepCongruentAtDepth (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (C : Fin n₀ → LRep p m) (H' : Subgroup (Γ p)) (E : PadicCoeffField p) (d : ℕ) : Prop where
  fd : FiniteDimensional ℚ_[p] E
  op : IsOpen (H' : Set (Γ p))
  pt : ∀ h ∈ H', ∀ s t, (S.pt C 0 h).val s t ∈ E ∧ ‖((S.pt C 0 h).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ d
  th : ∀ a, ∀ h ∈ H', ((S.θ a h : (Qp p)ˣ) : Qp p) ∈ E ∧ ‖((S.θ a h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ d
  et : ∀ i ≤ n₀ * m, ∀ h ∈ H', ((S.η i h : (Qp p)ˣ) : Qp p) ∈ E ∧ ‖((S.η i h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ d
  cyc : ∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1
  nrm : ∀ (f : ℕ) (T : Finset (Γ p)) (ϖ : Qp p), RDx H' f → (∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H' δ δ') → SemistableCompatibility.UnifOf H' ϖ →
    (∀ a, ‖S.bθ a ^ f / ∏ δ ∈ T, δ ϖ ^ S.dθ a δ - 1‖ ≤ ‖(p : Qp p)‖ ^ d) ∧
    ∀ i ≤ n₀ * m, ‖(∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) ^ f / ∏ δ ∈ T, δ ϖ ^ S.ew i δ - 1‖ ≤ ‖(p : Qp p)‖ ^ d
  base : ∀ [FiniteDimensional ℚ_[p] E], ∀ k ≤ 1, ∀ (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ),
    Big H' E → (∀ h ∈ H', toL ρ h = S.pt C k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) → (∀ i, n₀ * m < i → η i = 1) →
    (∀ h ∈ H', ∀ a b, (p : OE E) ∣ ((ρ h).val - 1) a b) →
    BasePointHypotheses H' (n₀ * m) S.g (fun σ => S.IsB (SemistableCompatibility.dOf σ)) (fun i σ => S.kB i (SemistableCompatibility.dOf σ)) (fun δ => ¬ S.IsB δ) S.lo S.hi ρ η
      (S.wt k) fun i => if i ≤ n₀ * m then S.shiftedStepWeight k i else 0
  curveCondition : ∀ [FiniteDimensional ℚ_[p] E], ∀ (k : ℕ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ),
    Big H' E → (∀ h ∈ H', toL ρ h = S.pt C k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) →
    (∀ i, 1 ≤ i → i ≤ n₀ * m → HasPer H' (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) S.g
      fun σ => S.kB i (SemistableCompatibility.dOf σ)) ∧ ∀ δ, ¬ S.IsB δ → PhiModuleTheory.T.IsTauDeRham H' (toL ρ) δ (S.lo δ) (S.hi δ)

variable (p)
def StepCongruentOnDeepGroups : Prop := ∀ (n₀ m : ℕ) (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) (c d : ℕ),
  S.Ok H C c → ∃ H₁ ≤ H, IsOpen (H₁ : Set (Γ p)) ∧ ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧
    ∀ H' ≤ H₁, IsOpen (H' : Set (Γ p)) → ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → E₀ ≤ E → StepCongruentAtDepth S C H' E d

end
end PeriodModule
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def toSizeMulOne {n : ℕ} (ρ : LRep p n) : LRep p (n * 1) := fun g =>
  Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr (Nat.mul_one n).symm)).toMonoidHom (ρ g)
def IsGenericTuple {N : ℕ} (b : Fin N → Qp p) : Prop :=
  ∀ (e : Fin N → ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ l, b l ^ (e l * k) = (p : Qp p) ^ j → e = 0
variable (p)
def DiagLoc : Prop := ∀ (n c : ℕ) (H : Subgroup (Γ p)) (χ' χ : Fin n → Γ p → (Qp p)ˣ) (a' a : Γ p → Fin n → ℤ)
  (E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₀], IsOpen (H : Set (Γ p)) → 0 < n → PhiModuleTheory.P.Chr H χ' a' → PhiModuleTheory.P.Chr H χ a →
  (∀ γ, Function.Injective (a' γ)) → (∀ γ, Function.Injective (a γ)) →
  (∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk a' k) → (∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk a k) →
  ∃ (H' : Subgroup (Γ p)) (S : Fin 2 → SemistableCompatibility.WeightChangeStepData p n 1), H' ≤ H ∧ IsOpen (H' : Set (Γ p)) ∧
    (∃ δ, (S 0).IsB δ) ∧ (∃ δ, ¬ (S 0).IsB δ) ∧ SemistableCompatibility.LocalWeightChangeData H' (fun _ => 1) c 2 S ∧
    (∀ (k : Fin 2) (e : ℕ) δ, e ≤ 1 →
      ((S k).IsB δ → StrictMono ((S k).wt e δ)) ∧ (¬ (S k).IsB δ → StrictAnti ((S k).wt e δ)) ∧
      HasHT H' ((S k).pt (fun _ => 1) e) δ (Finset.univ.val.map ((S k).wt e δ))) ∧
    (∀ δ, Finset.univ.val.map ((S 0).wt 0 δ) = Finset.univ.val.map (a' δ) ∧
      Finset.univ.val.map ((S 1).wt 0 δ) = Finset.univ.val.map ((S 0).wt 1 δ) ∧
      Finset.univ.val.map ((S 1).wt 1 δ) = Finset.univ.val.map (a δ)) ∧
    Rel (toSizeMulOne (dgL χ')) ((S 0).pt (fun _ => 1) 0) ∧ Rel ((S 1).pt (fun _ => 1) 1) (toSizeMulOne (dgL χ)) ∧
    (∀ (k : Fin 2) (e : ℕ), e ≤ 1 → IsGenericTuple ((S k).twistedFrobeniusEigenvalue e)) ∧
    (∀ (k : Fin 2) (e : ℕ) (g : Γ p) (d : ℕ), e ≤ 1 → g ∈ H' → 0 < d → Deg g 0 d → (∀ i : ℕ, 0 < i → epsL g ^ i ≠ 1) →
      ∀ (x y : Fin n) (ee : ℤ), (x ≠ y ∨ ee ≠ 0) → (S k).chi e x g ≠ epsL g ^ ee * (S k).chi e y g) ∧
    (∀ (k k' : Fin 2) (e e' : ℕ) (g g' : Γ p) (d d' : ℕ), e ≤ 1 → e' ≤ 1 → g ∈ H' → g' ∈ H' → 0 < d → 0 < d' →
      Deg g 0 d → Deg g' 0 d' → ∀ x y : Fin n, (((S k).chi e x g : (Qp p)ˣ) : Qp p) ∉ E₀ ∧
        ((((S k).chi e x g * (S k').chi e' y g' : (Qp p)ˣ)) : Qp p) ∉ E₀) ∧
    (∀ k : Fin 2, (∀ δ l, ¬ (S k).IsB δ → (S k).lo δ + (n * 1 : ℕ) ≤ (S k).w δ l ∧ (S k).w δ l + (n * 1 : ℕ) ≤ (S k).hi δ) ∧
      (∀ i δ, (S k).ew i δ = partialWeightSum ((S k).w δ) i) ∧ (∀ i δ, (S k).kB i δ = if (S k).IsB δ then (S k).g else 0) ∧
      ∀ i h, (S k).η i h = ∏ l : Fin (n * 1), if l.val < i then (S k).χ ((S k).blk l) h else 1) ∧
    (∀ (k : Fin 2) (b : Fin n) (H'' : Subgroup (Γ p)) (f'' : ℕ) (T'' : Finset (Γ p)) (ϖ : Qp p), H'' ≤ H' →
      IsOpen (H'' : Set (Γ p)) → RDx H'' f'' → (∀ δ, ∃! δ', δ' ∈ T'' ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → (∀ h ∈ H'', h ϖ = ϖ) →
      ‖ϖ‖ ^ T''.card = ‖(p : Qp p)‖ ^ f'' →
      ‖(S k).bθ b ^ f'' / ∏ δ ∈ T'', (δ ϖ) ^ (S k).dθ b δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    (∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E), E₀ ≤ E ∧ Big H' E ∧ ∀ (k : Fin 2) (e : ℕ), e ≤ 1 →
      ∃ χE : Fin (n * 1) → Γ p → (OE E)ˣ, ∀ x, Classicality.IsCrystallineCharacter H' (S k).f (χE x) ((S k).twistedFrobeniusEigenvalue e x ^ (S k).f) (fun δ => (S k).wt e δ x) ∧
        ∀ h ∈ H', (((χE x h : (OE E)ˣ) : OE E) : Qp p) = (S k).chi e ((S k).blk x) h) ∧
    (∀ (k : Fin 2) (i : ℕ) δ, 1 ≤ i → i ≤ n * 1 → ¬ (S k).IsB δ → (S k).ew i δ ≤ (S k).g + i * (S k).lo δ) ∧
    ∀ (k : Fin 2) (b : Fin n) (H'' : Subgroup (Γ p)) (T : Finset (Γ p)), H'' ≤ H' → IsOpen (H'' : Set (Γ p)) →
      (∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → ∀ x : Qp p, ‖x‖ = 1 → (∀ h ∈ H'', h x = x) →
      ‖∏ δ ∈ T, (δ x) ^ (S k).dθ b δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖

section sub
def sortIncreasing {n : ℕ} (v : Fin n → ℤ) : Fin n → ℤ := fun l => ((Finset.univ.val.map v).sort (· ≤ ·)).getD l.val 0
def sortDecreasing {n : ℕ} (v : Fin n → ℤ) : Fin n → ℤ := fun l => sortIncreasing v (Fin.rev l)

def ExistsOpenSubgroupTwoEmbeddings : Prop := ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) →
  ∃ H₁ : Subgroup (Γ p), H₁ ≤ H ∧ IsOpen (H₁ : Set (Γ p)) ∧ ∃ δ δ', ¬ Classicality.SameFixedFieldEmbedding H₁ δ δ'

def SortingNoBreak : Prop := (∀ (n : ℕ) (v : Fin n → ℤ), Function.Injective v → StrictMono (sortIncreasing v) ∧ StrictAnti (sortDecreasing v) ∧
    Finset.univ.val.map (sortIncreasing v) = Finset.univ.val.map v ∧ Finset.univ.val.map (sortDecreasing v) = Finset.univ.val.map v) ∧
  ∀ (n : ℕ) (B : Γ p → Prop) (w : Γ p → Fin n → ℤ), (∃ δ, B δ) → (∃ δ, ¬ B δ) → (∀ δ, B δ → StrictMono (w δ)) →
    (∀ δ, ¬ B δ → StrictAnti (w δ)) → ∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk w k

def CrystallineCharactersWithWeights : Prop := ∀ (c r : ℕ) (H : Subgroup (Γ p)) (d : Fin r → Γ p → ℤ), IsOpen (H : Set (Γ p)) →
  (∀ i δ, ∀ s ∈ H, d i (δ * s) = d i δ) →
  ∃ (H' : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (θ : Fin r → Γ p → (Qp p)ˣ) (bθ : Fin r → Qp p),
    H' ≤ H ∧ Classicality.EmbeddingRepresentatives H' f T π ∧ ∀ i, SemistableCompatibility.IsIntegralCrystallineCharacter H' (θ i) (bθ i) (d i) ∧
      (∀ h ∈ H', ‖((θ i h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖bθ i ^ f / ∏ δ ∈ T, π δ ^ d i δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖

def CharacterProductRestriction : Prop := (∀ (H : Subgroup (Γ p)) (ψ ψ' : Γ p → (Qp p)ˣ) (b b' : Qp p) (w w' : Γ p → ℤ),
    SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b w → SemistableCompatibility.IsIntegralCrystallineCharacter H ψ' b' w' → SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ * ψ') (b * b') (w + w')) ∧
  (∀ (H : Subgroup (Γ p)) (f : ℕ), IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → SemistableCompatibility.IsIntegralCrystallineCharacter H 1 1 0) ∧
  ∀ (H H' : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (b : Qp p) (w : Γ p → ℤ), H' ≤ H → IsOpen (H' : Set (Γ p)) →
    SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b w → SemistableCompatibility.IsIntegralCrystallineCharacter H' ψ b w

def CrystallineFormsOverFiniteExtension : Prop := ∀ (N : ℕ) (H : Subgroup (Γ p)) (f : ℕ) (E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₀]
  (ψ : Fin N → Γ p → (Qp p)ˣ) (b : Fin N → Qp p)
  (w : Fin N → Γ p → ℤ), IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → (∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ x) (b x) (w x)) →
  ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (ψE : Fin N → Γ p → (OE E)ˣ), E₀ ≤ E ∧ Big H E ∧
    ∀ x, Classicality.IsCrystallineCharacter H f (ψE x) (b x ^ f) (w x) ∧ ∀ h ∈ H, (((ψE x h : (OE E)ˣ) : OE E) : Qp p) = ψ x h

def GenericUnramifiedTwists : Prop := ∀ (M n f c : ℕ) (H : Subgroup (Γ p)) (E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₀]
  (ψ : Fin M → Fin n → Γ p → (Qp p)ˣ) (b : Fin M → Fin n → Qp p)
  (w : Fin M → Fin n → Γ p → ℤ), IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → (∀ j x, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ j x) (b j x) (w j x)) →
  ∃ (z : Fin n → Qp p) (u : Fin n → Γ p → (Qp p)ˣ), (∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (u x) (z x) 0 ∧ (∀ h ∈ H, Deg h 0 0 → u x h = 1) ∧
      ∀ h ∈ H, ‖((u x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    ∀ j, IsGenericTuple (fun x => b j x * z x) ∧ ∀ g ∈ H, ∀ d : ℕ, 0 < d → Deg g 0 d →
      ((∀ i : ℕ, 0 < i → epsL g ^ i ≠ 1) →
        ∀ (x y : Fin n) (e : ℤ), (x ≠ y ∨ e ≠ 0) → ψ j x g * u x g ≠ epsL g ^ e * (ψ j y g * u y g)) ∧
      ∀ x, (((ψ j x g * u x g : (Qp p)ˣ)) : Qp p) ∉ E₀ ∧ ∀ (j' : Fin M) (y : Fin n) (d' : ℕ), ∀ g' ∈ H, 0 < d' → Deg g' 0 d' →
        (((ψ j x g * u x g * (ψ j' y g' * u y g') : (Qp p)ˣ)) : Qp p) ∉ E₀

def DiagonalStepGenericFrobenius : Prop := ∀ (n c : ℕ) (S : SemistableCompatibility.WeightChangeStepData p n 1) (H : Subgroup (Γ p)) (b : Fin n → Qp p) (wa : Fin n → Γ p → ℤ),
  IsOpen (H : Set (Γ p)) → Classicality.EmbeddingRepresentatives H S.f S.T S.π →
  (∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.χ a) (b a) (wa a)) → (∀ l, S.β l = b (S.blk l)) → (∀ δ l, S.w δ l = wa (S.blk l) δ) →
  (∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a) ∧ ∀ δ, ¬ S.IsB δ → S.dθ a δ = 0) →
  (∀ a, (∀ h ∈ H, ‖((S.θ a h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    ‖S.bθ a ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ a δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) →
  (∀ i h, S.η i h = ∏ l : Fin (n * 1), if l.val < i then S.χ (S.blk l) h else 1) →
  (∀ i δ, S.ew i δ = partialWeightSum (S.w δ) i) → (∀ i δ, S.kB i δ = if S.IsB δ then S.g else 0) →
  (∀ δ l, ¬ S.IsB δ → S.lo δ + (n * 1 : ℕ) ≤ S.w δ l ∧ S.w δ l + (n * 1 : ℕ) ≤ S.hi δ) →
  (∀ (i : ℕ) δ, 1 ≤ i → i ≤ n * 1 → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ) →
  (∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ (∀ a, wa a (δ * s) = wa a δ ∧ S.dθ a (δ * s) = S.dθ a δ) ∧
    S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ) →
  (∀ (e : ℕ) δ, e ≤ 1 → (S.IsB δ → StrictMono (S.wt e δ)) ∧ (¬ S.IsB δ → StrictAnti (S.wt e δ))) →
  (∀ e : ℕ, e ≤ 1 → IsGenericTuple (S.twistedFrobeniusEigenvalue e)) →
  S.Ok H (fun _ => 1) c

def DiagonalAdmissibleOrders : Prop := ∀ (n f : ℕ) (H : Subgroup (Γ p)) (ψ : Fin n → Γ p → (Qp p)ˣ) (b : Fin n → Qp p)
  (w : Fin n → Γ p → ℤ) (α : Fin (n * 1) → Qp p), IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → 0 < f →
  (∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ a) (b a) (w a)) → IsGenericTuple b → SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f (SemistableCompatibility.sumCharTensor ψ fun _ => 1) α →
  ∃ s : Fin (n * 1) ≃ Fin n, ∀ l, α l = b (s l) ^ f

def DiagonalPointsRelated : Prop := ∀ (n : ℕ) (H H' : Subgroup (Γ p)) (χ' : Fin n → Γ p → (Qp p)ˣ) (a' : Γ p → Fin n → ℤ)
  (ψ : Fin n → Γ p → (Qp p)ˣ) (b : Fin n → Qp p) (w : Γ p → Fin n → ℤ), IsOpen (H : Set (Γ p)) → H' ≤ H →
  IsOpen (H' : Set (Γ p)) → PhiModuleTheory.P.Chr H χ' a' → (∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (ψ x) (b x) fun δ => w δ x) →
  (∀ γ, Function.Injective (a' γ)) → (∀ γ, Function.Injective (w γ)) →
  (∀ γ, Finset.univ.val.map (w γ) = Finset.univ.val.map (a' γ)) →
  (∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk a' k) → (∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk w k) →
  Rel (toSizeMulOne (dgL χ')) (SemistableCompatibility.sumCharTensor ψ fun _ => 1) ∧ Rel (SemistableCompatibility.sumCharTensor ψ fun _ => 1) (toSizeMulOne (dgL χ'))

def CrystallineCharacterUnitCongruence : Prop := ∀ (c : ℕ) (H : Subgroup (Γ p)) (θ : Γ p → (Qp p)ˣ) (bθ : Qp p) (d : Γ p → ℤ), IsOpen (H : Set (Γ p)) →
  SemistableCompatibility.IsIntegralCrystallineCharacter H θ bθ d → (∀ h ∈ H, ‖((θ h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) →
  ∀ (H'' : Subgroup (Γ p)) (T : Finset (Γ p)), H'' ≤ H → IsOpen (H'' : Set (Γ p)) →
    (∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → ∀ x : Qp p, ‖x‖ = 1 → (∀ h ∈ H'', h x = x) →
    ‖∏ δ ∈ T, (δ x) ^ d δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖

def CrystallineFrobeniusCongruence : Prop := ∀ (c : ℕ) (H : Subgroup (Γ p)) (θ : Γ p → (Qp p)ˣ) (bθ : Qp p) (d : Γ p → ℤ),
  IsOpen (H : Set (Γ p)) → SemistableCompatibility.IsIntegralCrystallineCharacter H θ bθ d → (∀ h ∈ H, ‖((θ h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) →
  ∀ (H'' : Subgroup (Γ p)) (f'' : ℕ) (T'' : Finset (Γ p)) (ϖ : Qp p), H'' ≤ H → IsOpen (H'' : Set (Γ p)) → RDx H'' f'' →
    (∀ δ, ∃! δ', δ' ∈ T'' ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → (∀ h ∈ H'', h ϖ = ϖ) → ‖ϖ‖ ^ T''.card = ‖(p : Qp p)‖ ^ f'' →
    ‖bθ ^ f'' / ∏ δ ∈ T'', (δ ϖ) ^ d δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖

def HodgeTateWeightsEmbeddingInvariant : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (a : Γ p → Fin n → ℤ),
  IsOpen (H : Set (Γ p)) → PhiModuleTheory.P.Chr H χ a → ∀ γ γ', Classicality.SameFixedFieldEmbedding H γ γ' → a γ = a γ'

def HodgeTateWeightsCharacterSum : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ψ : Fin n → Γ p → (Qp p)ˣ) (b : Fin n → Qp p) (w : Fin n → Γ p → ℤ),
  IsOpen (H : Set (Γ p)) → (∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ x) (b x) (w x)) →
  ∀ δ, HasHT H (SemistableCompatibility.sumCharTensor (m := 1) ψ fun _ => 1) δ (Finset.univ.val.map fun x => w x δ)
def EpsDeg : Prop := ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) →
  ∃ g ∈ H, ∃ d : ℕ, 0 < d ∧ Deg g 0 d ∧ ∀ i : ℕ, 0 < i → epsL g ^ i ≠ 1
end sub

section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
def DiagEx : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (μ μ' : HodgeTateWeightFamily l) (R R' : Rep (n * 1) (Ol l)) (lo hi : ℤ),
  1 < n → FiniteDimensional ℚ K → IsRep (Gal K) R → IsRep (Gal K) R' → DeRhamReciprocity.IsPotCrystallineWithWeights K μ R → DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R' →
  DworkFamily.IsRegularHodgeTate (n * 1) μ → DeRhamReciprocity.IsBreakFreeDiagonalisable R → DeRhamReciprocity.IsBreakFreeDiagonalisable R' → (∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) →
  ∀ c : ℕ, ∃ (W : Type) (_ : Fintype W) (P : W → Ideal Zb) (j : W → Qb →+* Ql l) (H : W → Subgroup (Γ l))
    (S : W → Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) (X : W → Fin 3 → Rep (n * 1) (Ol l)),
    (∀ w, (P w).IsMaximal ∧ PadicHodge.Ind (j w) (P w) ∧ H w ≤ localGaloisComap (j w) K (P w) ∧ SemistableCompatibility.LocalWeightChangeData (H w) (fun _ => 1) c 2 (S w)) ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃! w, Same K (P w) P') ∧
    (∀ w, (∀ k : Fin 2, k.val = 0 → SemistableCompatibility.Real (j w) (H w) (X w 0) ((S w k).pt (fun _ => 1) 0)) ∧
      ∀ k : Fin 2, SemistableCompatibility.Real (j w) (H w) (X w k.succ) ((S w k).pt (fun _ => 1) 1)) ∧
    (∀ w δ, (∀ k : Fin 2, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = μ' ((δ : Ql l →+* Ql l).comp (j w))) ∧
      (∀ k : Fin 2, k.val + 1 = 2 → Finset.univ.val.map ((S w k).wt 1 δ) = μ ((δ : Ql l →+* Ql l).comp (j w))) ∧
      ∀ (k k' : Fin 2), k'.val = k.val + 1 →
        Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    (FramedDeformation.crystallineBoxCondition l (n * 1) lo hi).Fam P (fun _ => R') (fun w => X w 0) ∧
    (FramedDeformation.crystallineBoxCondition l (n * 1) lo hi).Fam P (fun w => X w (Fin.last 2)) (fun _ => R) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ w (k : Fld), FiniteDimensional ℚ k → loc k (P w) ≤ Gal N →
      ∀ σ ∈ insert R' (Set.range (X w)), IsRep (loc k (P w)) σ ∧ FramedDeformation.crystallineBoxCondition l (n * 1) lo hi k (P w) σ ∧
        (FramedDeformation.crystallineBoxCondition l (n * 1) lo hi).TanAt k (P w) σ (PerfectRingCohomology.deg l k (P w) * (n * 1 * (n * 1 - 1) / 2))) ∧
    (∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, P (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t s, ∃ lam : Fin (n * 1) → Ql l, (gen (X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly =
          ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n * 1) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, (gen (X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))) ∧
    (∀ w, (∃ δ, (S w 0).IsB δ) ∧ (∃ δ, ¬ (S w 0).IsB δ) ∧
      (∀ (k : Fin 2) (e : ℕ) δ, e ≤ 1 →
        ((S w k).IsB δ → StrictMono ((S w k).wt e δ)) ∧ (¬ (S w k).IsB δ → StrictAnti ((S w k).wt e δ))) ∧
      (∀ (k : Fin 2) (e : ℕ), e ≤ 1 → IsGenericTuple ((S w k).twistedFrobeniusEigenvalue e)) ∧
      (∀ k : Fin 2, (∀ δ l, ¬ (S w k).IsB δ → (S w k).lo δ + (n * 1 : ℕ) ≤ (S w k).w δ l ∧
          (S w k).w δ l + (n * 1 : ℕ) ≤ (S w k).hi δ) ∧
        (∀ i δ, (S w k).ew i δ = partialWeightSum ((S w k).w δ) i) ∧ (∀ i δ, (S w k).kB i δ = if (S w k).IsB δ then (S w k).g else 0) ∧
        ∀ i h, (S w k).η i h = ∏ l : Fin (n * 1), if l.val < i then (S w k).χ ((S w k).blk l) h else 1) ∧
      (∀ (k : Fin 2) (b : Fin n) (H'' : Subgroup (Γ l)) (f'' : ℕ) (T'' : Finset (Γ l)) (ϖ : Qp l), H'' ≤ H w →
        IsOpen (H'' : Set (Γ l)) → RDx H'' f'' → (∀ δ, ∃! δ', δ' ∈ T'' ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → (∀ h ∈ H'', h ϖ = ϖ) →
        ‖ϖ‖ ^ T''.card = ‖(l : Qp l)‖ ^ f'' →
        ‖(S w k).bθ b ^ f'' / ∏ δ ∈ T'', (δ ϖ) ^ (S w k).dθ b δ - 1‖ ≤ ‖(4 * (l : Qp l) ^ c)‖) ∧
      (∀ (k : Fin 2) (e : ℕ) (g : Γ l) (d : ℕ), e ≤ 1 → g ∈ H w → 0 < d → Deg g 0 d → (∀ i : ℕ, 0 < i → epsL g ^ i ≠ 1) →
        ∀ (x y : Fin n) (ee : ℤ), (x ≠ y ∨ ee ≠ 0) → (S w k).chi e x g ≠ epsL g ^ ee * (S w k).chi e y g) ∧
      (∀ (k : Fin 2) (i : ℕ) δ, 1 ≤ i → i ≤ n * 1 → ¬ (S w k).IsB δ → (S w k).ew i δ ≤ (S w k).g + i * (S w k).lo δ) ∧
      (∀ (k : Fin 2) (e : ℕ), e ≤ 1 → ∃ (E : PadicHodge.PadicCoeffField l) (_ : FiniteDimensional ℚ_[l] E)
        (χE : Fin (n * 1) → Γ l → (PadicHodge.OE E)ˣ), Big (H w) E ∧ ∀ x, Classicality.IsCrystallineCharacter (H w) (S w k).f (χE x)
          ((S w k).twistedFrobeniusEigenvalue e x ^ (S w k).f) (fun δ => (S w k).wt e δ x) ∧
          ∀ h ∈ H w, (((χE x h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp l) = (S w k).chi e ((S w k).blk x) h) ∧
      ∀ (k : Fin 2) (b : Fin n) (H'' : Subgroup (Γ l)) (T : Finset (Γ l)), H'' ≤ H w → IsOpen (H'' : Set (Γ l)) →
        (∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → ∀ x : Qp l, ‖x‖ = 1 → (∀ h ∈ H'', h x = x) →
        ‖∏ δ ∈ T, (δ x) ^ (S w k).dθ b δ - 1‖ ≤ ‖(4 * (l : Qp l) ^ c)‖)
def DiagonalGlobalOfLocal : Prop := (∀ (p : ℕ) [Fact p.Prime], DiagLoc p) → (∀ (p : ℕ) [Fact p.Prime], EpsDeg p) → FramedDeformation.T.CrystallineFamilies →
  FramedDeformation.T.BoxLaw → DiagEx
end glob

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace BreakReindexing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def reIdx {n m : ℕ} (e : n = m) (ρ : LRep p n) : LRep p m := fun g =>
  Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr e)).toMonoidHom (ρ g)

theorem reIdx_rfl {n : ℕ} (ρ : LRep p n) : reIdx rfl ρ = ρ := by
  funext g
  ext i j
  simp [reIdx]

theorem rel_reIdx {n m : ℕ} (e : n = m) {ρ ρ' : LRep p n} (h : Rel ρ ρ') : Rel (reIdx e ρ) (reIdx e ρ') := by
  subst e
  rw [reIdx_rfl, reIdx_rfl]
  exact h

theorem toSizeMulOne_eq_reindex {n : ℕ} (ρ : LRep p n) : toSizeMulOne ρ = reIdx (Nat.mul_one n).symm ρ := rfl

theorem divNat_one {n : ℕ} (k : Fin (n * 1)) : k.divNat = Fin.cast (Nat.mul_one n) k :=
  Fin.ext (by simp [Fin.divNat])

theorem sumCharTensor_one {n : ℕ} (ψ : Fin n → Γ p → (Qp p)ˣ) : (SemistableCompatibility.sumCharTensor ψ fun _ => (1 : LRep p 1)) = toSizeMulOne (dgL ψ) := by
  funext g
  ext i j
  simp [SemistableCompatibility.sumCharTensor, toSizeMulOne, dgL, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply, Matrix.diagonal_apply]
  simp only [divNat_one, Fin.cast_inj]
  rw [if_pos (Subsingleton.elim i.modNat j.modNat)]

theorem chr_res {n : ℕ} {H H' : Subgroup (Γ p)} {χ : Fin n → Γ p → (Qp p)ˣ} {a : Γ p → Fin n → ℤ}
    (h : PhiModuleTheory.P.Chr H χ a) (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : PhiModuleTheory.P.Chr H' χ a := by
  have L := local_admissibility_laws p
  intro l
  have R := L.res 1 H H' (dgL fun _ : Fin 1 => χ l) (dgL fun _ : Fin 1 => χ l) 1 1 ho
    (by simpa using fun g hg => hle hg) (by simp)
  refine ⟨R.1 (h l).1, fun γ => ?_⟩
  have e := (R.2.2.2.1 (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ (h l).1))).2 γ {a γ l}
  rw [mul_one] at e
  exact e.1 ((h l).2 γ)

theorem character_tuple_of_crystallineCharacter (hHT : HodgeTateWeightsCharacterSum p) {n : ℕ} {H : Subgroup (Γ p)} {ψ : Fin n → Γ p → (Qp p)ˣ} {b : Fin n → Qp p}
    {w : Γ p → Fin n → ℤ} (ho : IsOpen (H : Set (Γ p))) (h : ∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ x) (b x) fun δ => w δ x) :
    PhiModuleTheory.P.Chr H ψ w := by
  intro x
  refine ⟨(h x).1, fun γ => ?_⟩
  have e := hHT 1 H (fun _ => ψ x) (fun _ => b x) (fun _ δ => w δ x) ho (fun _ => h x) γ
  rw [sumCharTensor_one, toSizeMulOne_eq_reindex] at e
  have e' : reIdx (Nat.mul_one 1).symm (dgL fun _ : Fin 1 => ψ x) = dgL fun _ : Fin 1 => ψ x := reIdx_rfl _
  rw [e'] at e
  simpa using e

theorem break_zero {G : Type} {n : ℕ} (a : G → Fin n → ℤ) : PhiModuleTheory.P.Brk a 0 :=
  ⟨∅, by simp, fun _ i hi => by simp at hi⟩

theorem isBreak_top₂ {G : Type} {n : ℕ} (a : G → Fin n → ℤ) : PhiModuleTheory.P.Brk a n :=
  ⟨Finset.univ, by simp, fun _ _ _ j hj => absurd (Finset.mem_univ j) hj⟩

theorem not_break_of_lt {G : Type} {n k : ℕ} (a : G → Fin n → ℤ) (hk : n < k) : ¬ PhiModuleTheory.P.Brk a k := by
  rintro ⟨I, hI, -⟩
  have := I.card_le_univ
  simp at this
  omega

theorem break_iff_of_no_interior_break {G : Type} {n : ℕ} {a b : G → Fin n → ℤ} (ha : ∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk a k)
    (hb : ∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk b k) (k : ℕ) : PhiModuleTheory.P.Brk a k ↔ PhiModuleTheory.P.Brk b k := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact iff_of_true (break_zero a) (break_zero b)
  rcases lt_trichotomy k n with h | rfl | h
  · exact iff_of_false (ha k h0 h) (hb k h0 h)
  · exact iff_of_true (isBreak_top₂ a) (isBreak_top₂ b)
  · exact iff_of_false (not_break_of_lt a h) (not_break_of_lt b h)

theorem range_eq {n : ℕ} {v v' : Fin n → ℤ} (h : Finset.univ.val.map v = Finset.univ.val.map v') :
    Set.range v' = Set.range v := by
  ext x
  have e := congrArg (x ∈ ·) h
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at e
  simp only [Set.mem_range]
  exact Iff.of_eq e.symm

end
end BreakReindexing

theorem diagonalPointsRelated_of_hodgeTate (p : ℕ) [Fact p.Prime] (hHT : HodgeTateWeightsCharacterSum p) : DiagonalPointsRelated p := by
  intro n H H' χ' a' ψ b w _ hle hH' hχ hψ ia _ hm nb' nbw
  have r := PhiModuleTheory.P.crystalline_character_sums_potentially_connected p n H' χ' ψ a' w (BreakReindexing.chr_res hχ hle hH') (BreakReindexing.character_tuple_of_crystallineCharacter hHT hH' hψ) ia
    (fun γ => BreakReindexing.range_eq (hm γ)) (BreakReindexing.break_iff_of_no_interior_break nb' nbw)
  have r' : Rel (toSizeMulOne (dgL χ')) (SemistableCompatibility.sumCharTensor ψ fun _ => 1) := by
    rw [BreakReindexing.sumCharTensor_one, BreakReindexing.toSizeMulOne_eq_reindex, BreakReindexing.toSizeMulOne_eq_reindex]
    exact BreakReindexing.rel_reIdx _ r
  exact ⟨r', rel_symm (local_admissibility_laws p) r'⟩

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace DiagonalRepresentationReindex
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def reindexRep {n m : ℕ} (e : n = m) (ρ : LRep p n) : LRep p m := fun g =>
  Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr e)).toMonoidHom (ρ g)

theorem reindexRep_rfl {n : ℕ} (ρ : LRep p n) : reindexRep rfl ρ = ρ := by
  funext g
  ext i j
  simp [reindexRep]

theorem hasHT_reindexRep {n m : ℕ} (e : n = m) {H : Subgroup (Γ p)} {ρ : LRep p n} {δ : Γ p} {M : Multiset ℤ}
    (h : HasHT H ρ δ M) : HasHT H (reindexRep e ρ) δ M := by
  subst e
  rw [reindexRep_rfl]
  exact h

theorem sumCharTensor_one {n : ℕ} (ψ : Fin n → Γ p → (Qp p)ˣ) :
    (SemistableCompatibility.sumCharTensor ψ fun _ => (1 : LRep p 1)) = reindexRep (Nat.mul_one n).symm (dgL ψ) := by
  funext g
  ext i j
  simp [SemistableCompatibility.sumCharTensor, reindexRep, dgL, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply, Matrix.diagonal_apply]
  have hd : ∀ k : Fin (n * 1), k.divNat = Fin.cast (Nat.mul_one n) k := fun k => Fin.ext (by simp [Fin.divNat])
  have hm : ∀ k l : Fin (n * 1), k.modNat = l.modNat := fun _ _ => Subsingleton.elim _ _
  simp only [hm i j, if_true, hd, Fin.cast_inj]

theorem isRep_diagonal {n : ℕ} {H : Subgroup (Γ p)} {ψ : Fin n → Γ p → (Qp p)ˣ} (hH : IsOpen (H : Set (Γ p)))
    (h : ∀ x, IsRepL H (dgL fun _ : Fin 1 => ψ x)) : IsRepL H (dgL ψ) := by
  refine ⟨hH, fun a ha b hb => ?_, ?_⟩
  · ext i j
    simp only [dgL, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs
    · exact SemistableCompatibility.DiagonalCharacterDiscriminant.chi_mul (h i) a ha b hb
    · rfl
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      refine (SemistableCompatibility.DiagonalCharacterDiscriminant.chi_cont (h i)).congr fun g _ => ?_
      simp [dgL]
    · refine (continuousOn_const (c := (0 : Qp p))).congr fun g _ => ?_
      simp [dgL, hij]

theorem main (n : ℕ) (H : Subgroup (Γ p)) (ψ : Fin n → Γ p → (Qp p)ˣ) (b : Fin n → Qp p) (w : Fin n → Γ p → ℤ)
    (hH : IsOpen (H : Set (Γ p))) (hB : ∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ x) (b x) (w x)) (δ : Γ p) :
    HasHT H (SemistableCompatibility.sumCharTensor (m := 1) ψ fun _ => 1) δ (Finset.univ.val.map fun x => w x δ) := by
  rw [sumCharTensor_one]
  refine hasHT_reindexRep _ ?_
  have hd : PhiModuleTheory.T.DBs (dgL ψ) δ fun x => w x δ :=
    DiagonalDeRhamWeights.dbs_diagonal_characters (PhiModuleTheory.T.deRhamBasis_laws p) δ n ψ _ fun x => (hB x).2.2.2.1 δ
  exact W.HasWeightEigenbasis₂.has ((PhiModuleTheory.T.deRhamBasis_laws p).hb n _ δ _ hd) (isRep_diagonal hH fun x => (hB x).1.1)

end
end DiagonalRepresentationReindex

theorem hodgeTateWeightsCharacterSum_holds (p : ℕ) [Fact p.Prime] : HodgeTateWeightsCharacterSum p := DiagonalRepresentationReindex.main

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CrysGen : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m : ℕ)
  (ρ₀ : Γ p → GL (Fin m) (PadicHodge.OE E)) (ρ : LRep p m) (α : Fin m → Qp p), Big H E → RDx H f → Rp H (fun h => (ρ₀ h).val) →
  (∀ h ∈ H, ρ h = toL ρ₀ h) → Crys H ρ → SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f ρ α →
  (∀ g' : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g' 0) →
  (∀ a, α a ≠ 0) ∧ ∀ a b, α a ≠ (p : Qp p) ^ f * α b

end
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace PadicGaloisFixedElements
variable {p : ℕ} [Fact p.Prime]

theorem not_sq_p (q : ℚ_[p]) : q ^ 2 ≠ (p : ℚ_[p]) := by
  intro h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h.symm)
  have h1 := congrArg norm h
  rw [norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hq, ← zpow_natCast, ← zpow_mul] at h1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← zpow_neg_one] at h1
  have := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp1.ne' h1
  omega

theorem fix_all (x : Qp p) (h : ∀ δ : Γ p, δ x = x) : ∃ q : ℚ_[p], algebraMap ℚ_[p] (Qp p) q = x := by
  have hx : x ∈ IntermediateField.fixedField (⊥ : IntermediateField ℚ_[p] (Qp p)).fixingSubgroup :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun f _ => h f
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hx
  exact IntermediateField.mem_bot.1 hx

end PadicGaloisFixedElements
end PeriodModule

namespace PeriodModule
open PadicGaloisFixedElements in
theorem existsOpenSubgroupTwoEmbeddings_holds (p : ℕ) [Fact p.Prime] : ExistsOpenSubgroupTwoEmbeddings p := by
  intro H hH
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : Qp p) (by norm_num : 0 < 2)
  let M : IntermediateField ℚ_[p] (Qp p) := IntermediateField.adjoin ℚ_[p] {s}
  have : FiniteDimensional ℚ_[p] M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  refine ⟨H ⊓ M.fixingSubgroup, inf_le_left, ?_, ?_⟩
  · exact hH.inter (IntermediateField.fixingSubgroup_isOpen M)
  · by_contra hc
    push Not at hc
    have hsM : s ∈ M := IntermediateField.subset_adjoin _ _ (Set.mem_singleton s)
    have hfix : ∀ δ : Γ p, δ s = s := fun δ =>
      (hc δ 1 s fun h hh => (IntermediateField.mem_fixingSubgroup_iff M h).1 hh.2 s hsM).trans rfl
    obtain ⟨q, hq⟩ := fix_all s hfix
    apply not_sq_p q
    apply (algebraMap ℚ_[p] (Qp p)).injective
    rw [map_pow, hq, hs, map_natCast]
end PeriodModule
end
section

namespace PeriodModule
namespace SortedWeightsNoBreak

noncomputable def sortVals {n : ℕ} (v : Fin n → ℤ) : List ℤ := (Finset.univ.val.map v).sort (· ≤ ·)

theorem sortVals_len {n : ℕ} (v : Fin n → ℤ) : (sortVals v).length = n := by
  simp [sortVals]

theorem sortVals_coe {n : ℕ} (v : Fin n → ℤ) : ((sortVals v : List ℤ) : Multiset ℤ) = Finset.univ.val.map v :=
  Multiset.sort_eq _ _

theorem sortVals_lt {n : ℕ} (v : Fin n → ℤ) (hv : Function.Injective v) : (sortVals v).SortedLT := by
  rw [List.sortedLT_iff_nodup_and_sortedLE]
  refine ⟨?_, (Multiset.pairwise_sort _ _).sortedLE⟩
  have h : (Finset.univ.val.map v).Nodup := Multiset.Nodup.map hv Finset.univ.nodup
  rw [← sortVals_coe] at h
  exact Multiset.coe_nodup.mp h

theorem sortIncreasing_eq {n : ℕ} (v : Fin n → ℤ) (l : Fin n) :
    sortIncreasing v l = (sortVals v).get ⟨l.val, by rw [sortVals_len]; exact l.2⟩ := by
  simp only [sortIncreasing, List.get_eq_getElem]
  exact List.getD_eq_getElem _ _ _

theorem ofFn_sortIncreasing {n : ℕ} (v : Fin n → ℤ) : List.ofFn (sortIncreasing v) = sortVals v := by
  apply List.ext_getElem
  · simp [sortVals_len]
  · intro i h1 h2
    simp [sortIncreasing_eq]

theorem map_sortIncreasing {n : ℕ} (v : Fin n → ℤ) :
    Finset.univ.val.map (sortIncreasing v) = Finset.univ.val.map v := by
  rw [← sortVals_coe v, ← ofFn_sortIncreasing v, List.ofFn_eq_map, ← Multiset.map_coe]
  rfl

theorem sortIncreasing_mono {n : ℕ} (v : Fin n → ℤ) (hv : Function.Injective v) : StrictMono (sortIncreasing v) := by
  intro a b h
  rw [sortIncreasing_eq, sortIncreasing_eq]
  exact (sortVals_lt v hv).strictMono_get (show (⟨a.val, _⟩ : Fin (sortVals v).length) < ⟨b.val, _⟩ from h)

theorem map_sortDecreasing {n : ℕ} (v : Fin n → ℤ) :
    Finset.univ.val.map (sortDecreasing v) = Finset.univ.val.map v := by
  have e : sortDecreasing v = sortIncreasing v ∘ (Fin.revPerm : Fin n → Fin n) := rfl
  rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv, map_sortIncreasing]

theorem noBrk {n : ℕ} {G : Type} (B : G → Prop) (w : G → Fin n → ℤ) (h1 : ∃ δ, B δ) (h2 : ∃ δ, ¬ B δ)
    (hB : ∀ δ, B δ → StrictMono (w δ)) (hN : ∀ δ, ¬ B δ → StrictAnti (w δ)) (k : ℕ) (hk : 0 < k)
    (hkn : k < n) : ¬ PhiModuleTheory.P.Brk w k := by
  rintro ⟨I, hI, hL⟩
  obtain ⟨δ, hδ⟩ := h1
  obtain ⟨δ', hδ'⟩ := h2
  obtain ⟨i, hi⟩ : I.Nonempty := Finset.card_pos.mp (hI ▸ hk)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    have : I = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hI
    omega
  have a1 := (hB δ hδ).lt_iff_lt.mp (hL δ i hi j hj)
  exact lt_asymm ((hN δ' hδ') a1) (hL δ' i hi j hj)

end SortedWeightsNoBreak

theorem sortingNoBreak_holds (p : ℕ) [Fact p.Prime] : SortingNoBreak p :=
  ⟨fun _ v hv => ⟨SortedWeightsNoBreak.sortIncreasing_mono v hv, (SortedWeightsNoBreak.sortIncreasing_mono v hv).comp_strictAnti Fin.rev_strictAnti,
    SortedWeightsNoBreak.map_sortIncreasing v, SortedWeightsNoBreak.map_sortDecreasing v⟩,
   fun _ B w h1 h2 hB hN k hk hkn => SortedWeightsNoBreak.noBrk B w h1 h2 hB hN k hk hkn⟩

end PeriodModule
end
section

namespace PeriodModule

theorem characterProductRestriction_holds (p : ℕ) [Fact p.Prime] : CharacterProductRestriction p :=
  ⟨fun _ _ _ _ _ _ _ h h' => EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_mul h h',
    fun _ _ ho _ => EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_one ho,
    fun _ _ _ _ _ hl ho h => EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup h hl ho⟩

end PeriodModule
end
