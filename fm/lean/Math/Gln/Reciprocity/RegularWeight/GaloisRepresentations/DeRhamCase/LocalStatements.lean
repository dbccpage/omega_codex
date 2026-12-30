import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.RepeatedBlocks
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamWeightShiftStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles IsRealisedByMonodromyDatum IsTensorOn OrbitConnected reindexedKronecker₂)
open SemistableCompatibility.I (HasWp)

structure DeRhamLocalHypotheses (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
    (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
    (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p) : Prop where
  c0 : 0 < c
  n0 : 0 < N
  m0 : 0 < m
  fl₁ : SplitFieldPair p L M₁ σ₁ B₀
  le : M₁ ≤ M
  cosetRepresentatives : IsCosetRepresentativeSystem M₁ M σ₂
  fl : SplitFieldPair p L M (prG σ₁ σ₂) B₀
  wt : BasicCharacterWeights L M₁ M σ₁ σ₂ (c * N) bu bg bd
  ch : ResiduallyTrivialCharacters ι M (c * N) bu bg bd t θ
  rX : IsRep (Gal M₁) X
  rX' : IsRep (Gal M₁) X'
  dX : DrW M₁ ν X
  dX' : DrW M₁ ν' X'
  rA : IsRep (Gal L) A
  pA : IsPotCrystallineWithWeights L νA A
  nd : ∀ j j', (multisetSumset (ν j) (νA j')).Nodup ∧ (multisetSumset (ν' j) (νA j')).Nodup
  ty : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ x x' : Fin c → Multiset ℤ,
    (∀ i, HasWp M₁ ((σ₁ i)⁻¹ • P) X (x i) ∧ HasWp M₁ ((σ₁ i)⁻¹ • P) X' (x' i)) ∧ ∑ i, x i = ∑ i, x' i

def LocalBaseConditionAt {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} (R' R : Rep (n₀ * m) (Ol p)) (P : Ideal Zb) (j : Qb →+* Ql p) : Prop :=
  ∃ (H : Subgroup (PadicHodge.Γ p)) (C : PadicHodge.LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
    (χ χ' : Fin n₀ → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ), IsRealisedByMonodromyDatum H C J G ∧ SemistableCompatibility.IsClusteredCrystallineTuple H m G χ ∧ SemistableCompatibility.IsClusteredCrystallineTuple H m G χ' ∧
    ∀ τ τ', IsTensorOn Set.univ (PadicHodge.dgL χ) C τ → IsTensorOn Set.univ (PadicHodge.dgL χ') C τ' →
      OrbitConnected (reindexedKronecker₂ 1 J) (PadicHodge.localPullbackRep j R) τ ∧ OrbitConnected (reindexedKronecker₂ 1 J) (PadicHodge.localPullbackRep j R') τ'

def StAt (p c N m : ℕ) [Fact p.Prime] (L M : Fld) (σ₁ : Fin c → G) (σ₂ : Fin (2 * (c * N)) → G)
    (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ) (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (a b e : ℕ) (P : Ideal Zb)
    (j : Qb →+* Ql p) : Prop :=
  ∀ (N'' : ℕ) (eB : Fin N'' ≃ (Fin c × Fin (2 * (c * N))) × Fin N) (ρ B : Rep N'' (Ol p)),
    IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X (θ a b e)) ρ → IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X' (θ a b e)) B →
    IsRep (Gal L) ρ → IsRep (Gal L) B →
    ∀ h : N'' * m = 2 * m * (c * N) * (c * N), LocalBaseConditionAt (h ▸ tn B A) (h ▸ tn ρ A) P j

def InducedWeightsNodup {p c N : ℕ} [Fact p.Prime] (σ₁ : Fin c → G) (σ₂ : Fin (2 * (c * N)) → G) (bu bg bd : (Qb →+* Ql p) → ℤ)
    (t : ℕ) (ν ν' νA : HodgeTateWeightFamily p) (a b e : ℕ) : Prop :=
  ∀ j, (multisetSumset (inducedWeights (prG σ₁ σ₂) (fun j => (ν j).map (· + (((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j +
      (t * e : ℕ) * bd j))) j) (νA j)).Nodup ∧
    (multisetSumset (inducedWeights (prG σ₁ σ₂) (fun j => (ν' j).map (· + (((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j +
      (t * e : ℕ) * bd j))) j) (νA j)).Nodup

def EventuallyInThreeVariables (Q : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ A₀ : ℕ, ∀ a ≥ A₀, ∃ B₁ : ℕ, ∀ b ≥ B₁, Even b → ∃ E₁ : ℕ, ∀ e ≥ E₁, Q a b e

def InducedWeightsEventuallyNodup : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  EventuallyInThreeVariables fun a b e => InducedWeightsNodup σ₁ σ₂ bu bg bd t ν ν' νA a b e
def LocalPairAtPlace : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    EventuallyInThreeVariables fun a b e => StAt p c N m L M σ₁ σ₂ θ X X' A a b e P j
def FinitelyManyPlacesSuffice : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  ∃ S : List (Ideal Zb × (Qb →+* Ql p)), (∀ x ∈ S, x.1.IsMaximal ∧ (p : Zb) ∈ x.1 ∧ PadicHodge.Ind x.2 x.1) ∧
    ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ x ∈ S,
      ∀ a b e, StAt p c N m L M σ₁ σ₂ θ X X' A a b e x.1 x.2 → StAt p c N m L M σ₁ σ₂ θ X X' A a b e P j

end DeRhamWeightShiftStatements
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace EventuallyThreeParameters
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements

theorem eventually_triple_and {Q Q' : ℕ → ℕ → ℕ → Prop} (h : EventuallyInThreeVariables Q) (h' : EventuallyInThreeVariables Q') : EventuallyInThreeVariables fun a b e => Q a b e ∧ Q' a b e := by
  obtain ⟨A₀, hA⟩ := h
  obtain ⟨A₀', hA'⟩ := h'
  refine ⟨max A₀ A₀', fun a ha => ?_⟩
  obtain ⟨B₁, hB⟩ := hA a (le_of_max_le_left ha)
  obtain ⟨B₁', hB'⟩ := hA' a (le_of_max_le_right ha)
  refine ⟨max B₁ B₁', fun b hb hev => ?_⟩
  obtain ⟨E₁, hE⟩ := hB b (le_of_max_le_left hb) hev
  obtain ⟨E₁', hE'⟩ := hB' b (le_of_max_le_right hb) hev
  exact ⟨max E₁ E₁', fun e he => ⟨hE e (le_of_max_le_left he), hE' e (le_of_max_le_right he)⟩⟩

theorem eventually_triple_forall_mem_list {α : Type} (F : α → ℕ → ℕ → ℕ → Prop) :
    ∀ S : List α, (∀ x ∈ S, EventuallyInThreeVariables (F x)) → EventuallyInThreeVariables fun a b e => ∀ x ∈ S, F x a b e
  | [], _ => ⟨0, fun _ _ => ⟨0, fun _ _ _ => ⟨0, fun _ _ x hx => absurd hx (List.not_mem_nil)⟩⟩⟩
  | y :: S, h => by
    have h2 := eventually_triple_and (h y (List.mem_cons_self ..)) (eventually_triple_forall_mem_list F S fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨A₀, hA⟩ := h2
    refine ⟨A₀, fun a ha => ?_⟩
    obtain ⟨B₁, hB⟩ := hA a ha
    refine ⟨B₁, fun b hb hev => ?_⟩
    obtain ⟨E₁, hE⟩ := hB b hb hev
    refine ⟨E₁, fun e he x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hE e he).1
    · exact (hE e he).2 x hx

theorem exists_of_eventually_triple {Q : ℕ → ℕ → ℕ → Prop} (h : EventuallyInThreeVariables Q) (K : ℕ) : ∃ a b e, 0 < b ∧ b * K < e ∧ Q a b e := by
  obtain ⟨A₀, hA⟩ := h
  obtain ⟨B₁, hB⟩ := hA A₀ le_rfl
  obtain ⟨E₁, hE⟩ := hB (2 * (B₁ + 1)) (by omega) ⟨B₁ + 1, by ring⟩
  refine ⟨A₀, 2 * (B₁ + 1), max E₁ (2 * (B₁ + 1) * K + 1), by omega, ?_, hE _ (le_max_left _ _)⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

end EventuallyThreeParameters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalPairStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH
open SemistableCompatibility (IsRealisedByMonodromyDatum IsTensorOn OrbitConnected reindexedKronecker₂ IsClusteredCrystallineTuple grid rkJ TyL)
open SemistableCompatibility.I (twL)
open DeRhamWeightShiftStatements

variable {p : ℕ} [Fact p.Prime]

def LocalPairFirstHypotheses {c N : ℕ} (H : Subgroup (Γ p)) (X X' : Fin c → LRep p N) (J J' : Fin c → Matrix (Fin N) (Fin N) ℤ) : Prop :=
  IsOpen (H : Set (Γ p)) ∧ (∀ w, SSt H (X w) ∧ IsIntegralRepOn H (X w) ∧ TyL (J w) H (X w) ∧ DeR H (X w) ∧
    SSt H (X' w) ∧ IsIntegralRepOn H (X' w) ∧ TyL (J' w) H (X' w) ∧ DeR H (X' w)) ∧
  ∀ k, ∑ w, rkJ (J w) k = ∑ w, rkJ (J' w) k

def LocalPairNumericalConditions (c N m : ℕ) (μ μ' : Fin c → Γ p → Multiset ℤ) (νA : Γ p → Multiset ℤ) (u : Fin c → ℤ) (G : ℕ)
    (δ₁ δ₂ : Γ p → ℤ) : Prop :=
  (∀ γ, ∀ x ∈ multisetSumset (∑ w, (μ w γ).map (· + u w)) (νA γ), ∀ y ∈ multisetSumset (∑ w, (μ w γ).map (· + u w)) (νA γ),
      |x - y| + 4 * (2 * m * (c * N)) * (c * N) < G) ∧
  (∀ γ, ∀ x ∈ multisetSumset (∑ w, (μ' w γ).map (· + u w)) (νA γ), ∀ y ∈ multisetSumset (∑ w, (μ' w γ).map (· + u w)) (νA γ),
      |x - y| + 4 * (2 * m * (c * N)) * (c * N) < G) ∧
  (∀ γ, (multisetSumset (∑ w, (μ w γ).map (· + u w)) (νA γ)).Nodup ∧ (multisetSumset (∑ w, (μ' w γ).map (· + u w)) (νA γ)).Nodup) ∧
  ∀ γ, (((c * N) * G : ℕ) : ℤ) + 2 * G < |δ₂ γ - δ₁ γ|

structure LocalPairSecondHypotheses {c N : ℕ} (m : ℕ) (H : Subgroup (Γ p)) (X X' : Fin c → LRep p N) (u : Fin c → ℤ) (G : ℕ)
    (A : LRep p m) (νA : Γ p → Multiset ℤ) (H' : Subgroup (Γ p)) (θ : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ)
    (aθ : Fin c → Fin (2 * (c * N)) → Γ p → ℤ) (δ₁ δ₂ : Γ p → ℤ) (δc₁ δc₂ : Γ p → (Qp p)ˣ)
    (μ μ' : Fin c → Γ p → Multiset ℤ) (e : Fin (c * (2 * (c * N)) * N) ≃ (Fin c × Fin (2 * (c * N))) × Fin N)
    (ρ B : LRep p (c * (2 * (c * N)) * N)) (R R' : LRep p (c * (2 * (c * N)) * N * m)) : Prop where
  le : H' ≤ H
  op : IsOpen (H' : Set (Γ p))
  cA : Crys H' A ∧ IsIntegralRepOn H' A ∧ ∀ γ, HasHT H' A γ (νA γ)
  ht : ∀ w γ, HasHT H' (X w) γ (μ w γ) ∧ HasHT H' (X' w) γ (μ' w γ)
  ch : ∀ w, SemistableCompatibility.CrystallineCharacterClusters H' (θ w) (aθ w)
  inv : ∀ γ, ∀ s ∈ H', δ₁ (γ * s) = δ₁ γ ∧ δ₂ (γ * s) = δ₂ γ
  c₁ : Crys H' (dgL fun _ : Fin 1 => δc₁) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => δc₁) ∧
    ∀ γ, HasHT H' (dgL fun _ : Fin 1 => δc₁) γ {δ₁ γ}
  c₂ : Crys H' (dgL fun _ : Fin 1 => δc₂) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => δc₂) ∧
    ∀ γ, HasHT H' (dgL fun _ : Fin 1 => δc₂) γ {δ₂ γ}
  grd : ∀ w γ, Finset.univ.val.map (fun y => aθ w y γ) = (grid (c * N) G (δ₁ γ) (δ₂ γ)).map (· + u w)
  opp : ∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂
  bl : SemistableCompatibility.IsBlk H' e (fun x => twL (θ x.1 x.2) (X x.1)) ρ
  bl' : SemistableCompatibility.IsBlk H' e (fun x => twL (θ x.1 x.2) (X' x.1)) B
  tn : IsTensorOn H' ρ A R
  tn' : IsTensorOn H' B A R'

def Con (c N m : ℕ) (G : ℕ) (H' : Subgroup (Γ p)) (R R' : LRep p (c * (2 * (c * N)) * N * m)) : Prop :=
  ∃ (C : LRep p (c * N)) (Jc : Matrix (Fin (c * N)) (Fin (c * N)) ℤ) (χ χ' : Fin (2 * m * (c * N)) → Γ p → (Qp p)ˣ)
    (H'' : Subgroup (Γ p)), H'' ≤ H' ∧ IsRealisedByMonodromyDatum H'' C Jc G ∧ IsClusteredCrystallineTuple H'' (c * N) G χ ∧ IsClusteredCrystallineTuple H'' (c * N) G χ' ∧
    ∀ (h : c * (2 * (c * N)) * N * m = 2 * m * (c * N) * (c * N)) (τ τ' : LRep p (2 * m * (c * N) * (c * N))),
      IsTensorOn Set.univ (dgL χ) C τ → IsTensorOn Set.univ (dgL χ') C τ' →
      OrbitConnected (reindexedKronecker₂ 1 Jc) (h ▸ R) τ ∧ OrbitConnected (reindexedKronecker₂ 1 Jc) (h ▸ R') τ'

def LocalPairFin (p : ℕ) [Fact p.Prime] : Prop := ∀ (c N : ℕ) (H : Subgroup (Γ p)) (X X' : Fin c → LRep p N)
  (J J' : Fin c → Matrix (Fin N) (Fin N) ℤ) (u : Fin c → ℤ), 0 < c → 0 < N → LocalPairFirstHypotheses H X X' J J' →
  ∃ G₀ : ℕ, ∀ G ≥ G₀, Even G → ∀ (m : ℕ) (A : LRep p m) νA H' θ aθ δ₁ δ₂ δc₁ δc₂ (μ μ' : Fin c → Γ p → Multiset ℤ) e
    (ρ B : LRep p (c * (2 * (c * N)) * N)) (R R' : LRep p (c * (2 * (c * N)) * N * m)),
    LocalPairSecondHypotheses m H X X' u G A νA H' θ aθ δ₁ δ₂ δc₁ δc₂ μ μ' e ρ B R R' → LocalPairNumericalConditions c N m μ μ' νA u G δ₁ δ₂ → Con c N m G H' R R'

def LocalFormAtEmbedding : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ (H : Subgroup (Γ p)) (Xl Xl' : Fin c → LRep p N) (J J' : Fin c → Matrix (Fin N) (Fin N) ℤ) (uP : Fin c → ℤ)
    (μ μ' : Fin c → Γ p → Multiset ℤ) (νAl : Γ p → Multiset ℤ),
    LocalPairFirstHypotheses H Xl Xl' J J' ∧ Function.Injective uP ∧ (∃ C : ℤ, ∀ w γ, ∀ x ∈ μ w γ + μ' w γ + νAl γ, |x| ≤ C) ∧
    (∀ w γ, (multisetSumset (μ w γ) (νAl γ)).Nodup ∧ (multisetSumset (μ' w γ) (νAl γ)).Nodup) ∧
    ∀ (a b e N'' : ℕ) (eB : Fin N'' ≃ (Fin c × Fin (2 * (c * N))) × Fin N) (ρ B : Rep N'' (Ol p)),
      IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X (θ a b e)) ρ → IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X' (θ a b e)) B →
      IsRep (Gal L) ρ → IsRep (Gal L) B → b * (c * N) < e → ∀ h : N'' * m = 2 * m * (c * N) * (c * N),
      ∃ (A' : LRep p m) (H' : Subgroup (Γ p)) (θl : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ)
        (aθ : Fin c → Fin (2 * (c * N)) → Γ p → ℤ) (δ₁ δ₂ : Γ p → ℤ) (δc₁ δc₂ : Γ p → (Qp p)ˣ)
        (eL : Fin (c * (2 * (c * N)) * N) ≃ (Fin c × Fin (2 * (c * N))) × Fin N)
        (ρl Bl : LRep p (c * (2 * (c * N)) * N)) (R R' : LRep p (c * (2 * (c * N)) * N * m)),
        LocalPairSecondHypotheses m H Xl Xl' (fun w => ((t * a : ℕ) : ℤ) * uP w) (2 * t * b) A' νAl H' θl aθ δ₁ δ₂ δc₁ δc₂ μ μ' eL ρl Bl R R' ∧
        (∀ γ, |δ₂ γ - δ₁ γ| = 2 * ((t * e : ℕ) : ℤ)) ∧
        ∀ (h' : c * (2 * (c * N)) * N * m = 2 * m * (c * N) * (c * N)) (Jc : Matrix (Fin (c * N)) (Fin (c * N)) ℤ)
          (τ : LRep p (2 * m * (c * N) * (c * N))) (H₀ : Subgroup (Γ p)), SSt H₀ τ → TyL (reindexedKronecker₂ 1 Jc) H₀ τ → IsIntegralRepOn H₀ τ →
          (OrbitConnected (reindexedKronecker₂ 1 Jc) (h' ▸ R) τ → OrbitConnected (reindexedKronecker₂ 1 Jc) (PadicHodge.localPullbackRep j (h ▸ tn ρ A)) τ) ∧
          (OrbitConnected (reindexedKronecker₂ 1 Jc) (h' ▸ R') τ → OrbitConnected (reindexedKronecker₂ 1 Jc) (PadicHodge.localPullbackRep j (h ▸ tn B A)) τ)
def LocalPairNumericalHyp : Prop := ∀ (p : ℕ) [Fact p.Prime] (c N m t : ℕ) (μ μ' : Fin c → Γ p → Multiset ℤ) (νAl : Γ p → Multiset ℤ)
  (uP : Fin c → ℤ), 0 < t → Function.Injective uP → (∃ C : ℤ, ∀ w γ, ∀ x ∈ μ w γ + μ' w γ + νAl γ, |x| ≤ C) →
  (∀ w γ, (multisetSumset (μ w γ) (νAl γ)).Nodup ∧ (multisetSumset (μ' w γ) (νAl γ)).Nodup) →
  EventuallyInThreeVariables fun a b e => ∀ δ₁ δ₂ : Γ p → ℤ, (∀ γ, |δ₂ γ - δ₁ γ| = 2 * ((t * e : ℕ) : ℤ)) →
    LocalPairNumericalConditions c N m μ μ' νAl (fun w => ((t * a : ℕ) : ℤ) * uP w) (2 * t * b) δ₁ δ₂

def TwistSemistableIntegral : Prop := ∀ (p : ℕ) [Fact p.Prime] (n m G : ℕ) (H : Subgroup (Γ p)) (C : LRep p m)
  (Jc : Matrix (Fin m) (Fin m) ℤ) (χ : Fin n → Γ p → (Qp p)ˣ) (τ : LRep p (n * m)),
  IsRealisedByMonodromyDatum H C Jc G → IsClusteredCrystallineTuple H m G χ → IsTensorOn Set.univ (dgL χ) C τ → SSt H τ ∧ TyL (reindexedKronecker₂ 1 Jc) H τ ∧ IsIntegralRepOn H τ

end LocalPairStatements
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightShiftLocalReduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements LocalPairStatements

theorem localPairAtPlace_of (hF : ∀ (p : ℕ) [Fact p.Prime], LocalPairFin p) (hTa : TwistSemistableIntegral) (hX : LocalFormAtEmbedding) (hN : LocalPairNumericalHyp) : LocalPairAtPlace := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj
  obtain ⟨Hs, Xl, Xl', J, J', uP, μ, μ', νAl, h1, hinj, hC, hnd, h2⟩ :=
    hX p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj
  have ht : 0 < t := H.ch.pos
  obtain ⟨A₀, hA⟩ := hN p c N m t μ μ' νAl uP ht hinj hC hnd
  refine ⟨A₀, fun a ha => ?_⟩
  obtain ⟨B₁, hB⟩ := hA a ha
  obtain ⟨G₀, hG⟩ := hF p c N Hs Xl Xl' J J' (fun w => ((t * a : ℕ) : ℤ) * uP w) H.c0 H.n0 h1
  refine ⟨max B₁ G₀, fun b hb hev => ?_⟩
  obtain ⟨E₁, hE⟩ := hB b (le_of_max_le_left hb) hev
  refine ⟨max E₁ (b * (c * N) + 1), fun e he => ?_⟩
  intro N'' eB ρ B hρ hB hρr hBr h
  obtain ⟨A', H', θl, aθ, δ₁, δ₂, δc₁, δc₂, eL, ρl, Bl, R, R', hs2, hgap, htr⟩ :=
    h2 a b e N'' eB ρ B hρ hB hρr hBr (by have := le_of_max_le_right he; omega) h
  have hb' : G₀ ≤ b := le_of_max_le_right hb
  have hGe : G₀ ≤ 2 * t * b := by nlinarith
  have hEv : Even (2 * t * b) := ⟨t * b, by ring⟩
  obtain ⟨C, Jc, χ, χ', H'', -, hgood, hT, hT', hrel⟩ :=
    hG (2 * t * b) hGe hEv m A' νAl H' θl aθ δ₁ δ₂ δc₁ δc₂ μ μ' eL ρl Bl R R' hs2 (hE e (le_of_max_le_left he) δ₁ δ₂ hgap)
  have hh : c * (2 * (c * N)) * N * m = 2 * m * (c * N) * (c * N) := by ring
  refine ⟨H'', C, Jc, 2 * t * b, χ, χ', hgood, hT, hT', fun τ τ' hτ hτ' => ?_⟩
  obtain ⟨r1, r2⟩ := hrel hh τ τ' hτ hτ'
  obtain ⟨s1, y1, i1⟩ := hTa p (2 * m * (c * N)) (c * N) (2 * t * b) H'' C Jc χ τ hgood hT hτ
  obtain ⟨s2, y2, i2⟩ := hTa p (2 * m * (c * N)) (c * N) (2 * t * b) H'' C Jc χ' τ' hgood hT' hτ'
  exact ⟨(htr hh Jc τ H'' s1 y1 i1).1 r1, (htr hh Jc τ' H'' s2 y2 i2).2 r2⟩

end WeightShiftLocalReduction
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamStepExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH
open SemistableCompatibility (IsRealisedByMonodromyDatum IsTensorOn OrbitConnected reindexedKronecker₂ IsClusteredCrystallineTuple grid rkJ TyL)
open SemistableCompatibility.I (twL)
open DeRhamWeightShiftStatements LocalPairStatements

def xl {p : ℕ} [Fact p.Prime] {c N : ℕ} (j : Qb →+* Ql p) (σ₁ : Fin c → G) (X : Rep N (Ol p)) : Fin c → LRep p N :=
  fun i => PadicHodge.localPullbackRep (j.comp (σ₁ i : Qb →+* Qb)) X

def LocalFirstStageAtEmbedding : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ (H : Subgroup (Γ p)) (J J' : Fin c → Matrix (Fin N) (Fin N) ℤ) (uP : Fin c → ℤ)
    (μ μ' : Fin c → Γ p → Multiset ℤ) (νAl : Γ p → Multiset ℤ),
    LocalPairFirstHypotheses H (xl j σ₁ X) (xl j σ₁ X') J J' ∧ Function.Injective uP ∧
    (∀ i y, bu (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = uP i) ∧
    (∃ C : ℤ, ∀ w γ, ∀ x ∈ μ w γ + μ' w γ + νAl γ, |x| ≤ C) ∧
    (∀ w γ, (multisetSumset (μ w γ) (νAl γ)).Nodup ∧ (multisetSumset (μ' w γ) (νAl γ)).Nodup) ∧
    ∀ H' : Subgroup (Γ p), H' ≤ H → IsOpen (H' : Set (Γ p)) →
      (Crys H' (PadicHodge.localPullbackRep j A) ∧ IsIntegralRepOn H' (PadicHodge.localPullbackRep j A) ∧ ∀ γ, HasHT H' (PadicHodge.localPullbackRep j A) γ (νAl γ)) ∧
      ∀ w γ, HasHT H' (xl j σ₁ X w) γ (μ w γ) ∧ HasHT H' (xl j σ₁ X' w) γ (μ' w γ)

def LinkT {p : ℕ} [Fact p.Prime] {c N : ℕ} (j : Qb →+* Ql p) (σ₁ : Fin c → G) (σ₂ : Fin (2 * (c * N)) → G)
    (ψ : G → (Ol p)ˣ) (H₂ : Subgroup (Γ p)) (θl : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ) : Prop :=
  ∀ i y, ∀ γ ∈ H₂, dgL (fun _ : Fin 1 => θl i y) γ = PadicHodge.localPullbackRep (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) (c1 ψ) γ

def LocalCharactersAndGrid : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∀ uP : Fin c → ℤ, (∀ i y, bu (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = uP i) →
  ∀ a b e : ℕ, b * (c * N) < e →
  ∃ (H₂ : Subgroup (Γ p)) (θl : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ)
    (aθ : Fin c → Fin (2 * (c * N)) → Γ p → ℤ) (δ₁ δ₂ : Γ p → ℤ) (δc₁ δc₂ : Γ p → (Qp p)ˣ),
    IsOpen (H₂ : Set (Γ p)) ∧ LinkT j σ₁ σ₂ (θ a b e) H₂ θl ∧ (∀ γ, |δ₂ γ - δ₁ γ| = 2 * ((t * e : ℕ) : ℤ)) ∧
    (∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂) ∧
    (∀ w γ, Finset.univ.val.map (fun y => aθ w y γ) =
      (grid (c * N) (2 * t * b) (δ₁ γ) (δ₂ γ)).map (· + ((t * a : ℕ) : ℤ) * uP w)) ∧
    ∀ H' : Subgroup (Γ p), H' ≤ H₂ → IsOpen (H' : Set (Γ p)) →
      (∀ w, SemistableCompatibility.CrystallineCharacterClusters H' (θl w) (aθ w)) ∧ (∀ γ, ∀ s ∈ H', δ₁ (γ * s) = δ₁ γ ∧ δ₂ (γ * s) = δ₂ γ) ∧
      (Crys H' (dgL fun _ : Fin 1 => δc₁) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => δc₁) ∧
        ∀ γ, HasHT H' (dgL fun _ : Fin 1 => δc₁) γ {δ₁ γ}) ∧
      (Crys H' (dgL fun _ : Fin 1 => δc₂) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => δc₂) ∧
        ∀ γ, HasHT H' (dgL fun _ : Fin 1 => δc₂) γ {δ₂ γ})

def LocalBlockFormTransport : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∀ (a b e : ℕ) (H₂ : Subgroup (Γ p)) (θl : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ), IsOpen (H₂ : Set (Γ p)) →
  LinkT j σ₁ σ₂ (θ a b e) H₂ θl →
  ∀ (N'' : ℕ) (eB : Fin N'' ≃ (Fin c × Fin (2 * (c * N))) × Fin N) (ρ B : Rep N'' (Ol p)),
    IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X (θ a b e)) ρ → IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X' (θ a b e)) B →
    IsRep (Gal L) ρ → IsRep (Gal L) B → ∀ h : N'' * m = 2 * m * (c * N) * (c * N),
    ∃ H₃ : Subgroup (Γ p), IsOpen (H₃ : Set (Γ p)) ∧ ∀ H' : Subgroup (Γ p), H' ≤ H₂ → H' ≤ H₃ →
      IsOpen (H' : Set (Γ p)) →
      ∃ (eL : Fin (c * (2 * (c * N)) * N) ≃ (Fin c × Fin (2 * (c * N))) × Fin N)
        (ρl Bl : LRep p (c * (2 * (c * N)) * N)) (R R' : LRep p (c * (2 * (c * N)) * N * m)),
        SemistableCompatibility.IsBlk H' eL (fun x => twL (θl x.1 x.2) (xl j σ₁ X x.1)) ρl ∧
        SemistableCompatibility.IsBlk H' eL (fun x => twL (θl x.1 x.2) (xl j σ₁ X' x.1)) Bl ∧
        IsTensorOn H' ρl (PadicHodge.localPullbackRep j A) R ∧ IsTensorOn H' Bl (PadicHodge.localPullbackRep j A) R' ∧
        ∀ (h' : c * (2 * (c * N)) * N * m = 2 * m * (c * N) * (c * N)) (Jc : Matrix (Fin (c * N)) (Fin (c * N)) ℤ)
          (τ : LRep p (2 * m * (c * N) * (c * N))) (H₀ : Subgroup (Γ p)), SSt H₀ τ → TyL (reindexedKronecker₂ 1 Jc) H₀ τ → IsIntegralRepOn H₀ τ →
          (OrbitConnected (reindexedKronecker₂ 1 Jc) (h' ▸ R) τ → OrbitConnected (reindexedKronecker₂ 1 Jc) (PadicHodge.localPullbackRep j (h ▸ tn ρ A)) τ) ∧
          (OrbitConnected (reindexedKronecker₂ 1 Jc) (h' ▸ R') τ → OrbitConnected (reindexedKronecker₂ 1 Jc) (PadicHodge.localPullbackRep j (h ▸ tn B A)) τ)

end DeRhamStepExistence
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightShiftLocalForm
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements LocalPairStatements DeRhamStepExistence

theorem localFormAtEmbedding_of (h1 : LocalFirstStageAtEmbedding) (h2 : LocalCharactersAndGrid) (h3 : LocalBlockFormTransport) : LocalFormAtEmbedding := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj
  obtain ⟨Hs, J, J', uP, μ, μ', νAl, hs1, hinj, hu, hC, hnd, hloc⟩ :=
    h1 p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj
  refine ⟨Hs, xl j σ₁ X, xl j σ₁ X', J, J', uP, μ, μ', νAl, hs1, hinj, hC, hnd, ?_⟩
  intro a b e N'' eB ρ B hρ hB hρr hBr hbe h
  obtain ⟨H₂, θl, aθ, δ₁, δ₂, δc₁, δc₂, hH₂, hlink, hgap, hopp, hgrd, hx2⟩ :=
    h2 p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj uP hu a b e hbe
  obtain ⟨H₃, hH₃, hx3⟩ :=
    h3 p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj a b e H₂ θl hH₂ hlink
      N'' eB ρ B hρ hB hρr hBr h
  have hop : IsOpen ((Hs ⊓ H₂ ⊓ H₃ : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hs1.1.inter hH₂).inter hH₃
  have l1 : Hs ⊓ H₂ ⊓ H₃ ≤ Hs := le_trans inf_le_left inf_le_left
  have l2 : Hs ⊓ H₂ ⊓ H₃ ≤ H₂ := le_trans inf_le_left inf_le_right
  have l3 : Hs ⊓ H₂ ⊓ H₃ ≤ H₃ := inf_le_right
  obtain ⟨eL, ρl, Bl, R, R', hbl, hbl', htn, htn', htr⟩ := hx3 _ l2 l3 hop
  obtain ⟨hcA, hht⟩ := hloc _ l1 hop
  obtain ⟨hch, hinv, hc₁, hc₂⟩ := hx2 _ l2 hop
  exact ⟨PadicHodge.localPullbackRep j A, Hs ⊓ H₂ ⊓ H₃, θl, aθ, δ₁, δ₂, δc₁, δc₂, eL, ρl, Bl, R, R',
    ⟨l1, hop, hcA, hht, hch, hinv, hc₁, hc₂, hgrd, hopp, hbl, hbl', htn, htn'⟩, hgap, htr⟩

end WeightShiftLocalForm
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightShiftInertialType
open SemistableCompatibility LocalPairStatements

theorem twistSemistableIntegral_of (hS : T.SemistableLocalLaws) : TwistSemistableIntegral := by
  intro p _ n m G H C Jc χ τ hC hT hτ
  obtain ⟨sC, iC, tC, -⟩ := hC
  obtain ⟨a, hc, ic, -⟩ := hT
  exact SemistableTypeKroneckerChain.semistable_type_of_isTen hS sC iC tC hc ic hτ

end WeightShiftInertialType
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace PullbackCastConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open SemistableCompatibility

variable {p : ℕ} [Fact p.Prime]

theorem pull_cast {n n' : ℕ} (h : n = n') (j : Qb →+* Ql p) (r : Rep n (Ol p)) :
    PadicHodge.localPullbackRep j (h ▸ r : Rep n' (Ol p)) = (h ▸ PadicHodge.localPullbackRep j r : LRep p n') := by
  subst h; rfl

theorem tr_conj (hS : T.SemistableLocalLaws) {n : ℕ} {J : Matrix (Fin n) (Fin n) ℤ} {A' B' τ : LRep p n} {H H₀ : Subgroup (Γ p)}
    (ho : IsOpen (H : Set (Γ p))) (Y : GL (Fin n) (Qp p)) (hA : IsIntegralRepOn H A') (hB : IsIntegralRepOn H B')
    (hc : ∀ g ∈ H, B' g = Y * A' g * Y⁻¹) (s : SSt H₀ τ) (t : TyL J H₀ τ) (i : IsIntegralRepOn H₀ τ) (hr : OrbitConnected J A' τ) :
    OrbitConnected J B' τ := by
  obtain ⟨-, -, hR, -⟩ := hS p
  obtain ⟨H1, s1, t1⟩ := SemistableTypeKroneckerChain.start hS s t i hr
  have ho' : IsOpen ((H1 ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact s1.1.1.inter ho
  have R0 := RestrictedTypeWeight.localConditions_restrict_subgroup (ρ := A') (PadicHodge.local_admissibility_laws p) ho' inf_le_left
  have c : AreLatticesInSemistableOfType J A' B' :=
    ⟨_, Y, R0.1 s1, R0.2.2.1 _ t1, fun g hg => hA g hg.2, fun g hg => hB g hg.2, fun g hg => hc g hg.2⟩
  exact (hR.symm n J _ _ (Relation.ReflTransGen.single (Or.inl c))).trans hr

theorem tr_cast (hS : T.SemistableLocalLaws) {n n' : ℕ} (h : n = n') {J : Matrix (Fin n') (Fin n') ℤ} {A' B' : LRep p n}
    {τ : LRep p n'} {H H₀ : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (Y : GL (Fin n) (Qp p))
    (hA : IsIntegralRepOn H A') (hB : IsIntegralRepOn H B') (hc : ∀ g ∈ H, B' g = Y * A' g * Y⁻¹) (s : SSt H₀ τ) (t : TyL J H₀ τ)
    (i : IsIntegralRepOn H₀ τ) (hr : OrbitConnected J (h ▸ A' : LRep p n') τ) : OrbitConnected J (h ▸ B' : LRep p n') τ := by
  subst h
  exact tr_conj hS ho Y hA hB hc s t i hr

end PullbackCastConjugation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
