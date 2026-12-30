import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
variable {p : ℕ} [Fact p.Prime]

def LimLoc2 (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) {E' : PadicCoeffField p} {m : ℕ}
    (ρ₁ ρ' : Γ p → GL (Fin m) (PadicHodge.OE E')) (w₁ : Γ p → Fin m → ℤ) (a : ℕ → Qp p) : Prop :=
  ∃ wt wt' : Γ p → Fin m → ℤ,
    PeriodModule.Rp H (fun h => (ρ₁ h).val) ∧ PeriodModule.Rp H (fun h => (ρ' h).val) ∧
    (∀ δ, PhiModuleTheory.T.DBs (toL ρ₁) δ (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ') δ (wt' δ)) ∧
    ∀ M₀ : ℕ, 0 < M₀ → ∀ Z : Finset ℤ, ∃ j ∉ Z, ∃ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m) → ℤ) (A' : ℕ → Qp p),
      M₀ ∣ M ∧ (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → w δ = w δ' ∧ s δ = s δ') ∧ (∀ δ l, w δ (Fin.castAdd m l) = w₁ δ l + n) ∧
      (∀ δ l l', w δ (Fin.castAdd m l) < w δ (Fin.natAdd m l') ∧ wt δ l < wt' δ l' - j) ∧
      Classicality.LimPts H f T π m M (PeriodModule.twistedBlockSum n j (fun h => (ρ₁ h).val) fun h => (ρ' h).val) w s A' ∧
      ∀ i, 1 ≤ i → i ≤ m → A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i
def LimAt2 (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) {m : ℕ}
    (ρ ρ₂ : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (w₁ : Γ p → Fin m → ℤ) (a : ℕ → Qp p) : Prop :=
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (ρ₁ ρ' : Γ p → GL (Fin m) (PadicHodge.OE E')) (β β' : GL (Fin m) (Qp p)),
    (∀ h ∈ H, ρ h * β.val = β.val * (ρ₁ h).val.map (PadicHodge.OE E').val) ∧
    (∀ h ∈ H, ρ₂ h * β'.val = β'.val * (ρ' h).val.map (PadicHodge.OE E').val) ∧ LimLoc2 H f T π ρ₁ ρ' w₁ a

namespace T
variable (p)
def LimAt2Of : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (m : ℕ)
  (ρ ρ₂ : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (w₁ : Γ p → Fin m → ℤ) (a : ℕ → Qp p),
  LimAt2 H f T π ρ ρ₂ w₁ a → LimAt H f T π ρ w₁ a
def IdentB : Prop := ∀ (n₀ m c : ℕ) (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m)
  (H' : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p)
  (ρ ρ₂ : Γ p → Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (Qp p)) (x₂ : LRep p (n₀ * m)) (w₁ : Γ p → Fin (n₀ * m) → ℤ)
  (a : ℕ → Qp p), S.Ok H C c → H' ≤ H → IsOpen (H' : Set (Γ p)) → PeriodModule.RDx H' f → Classicality.EmbeddingRepresentatives H' f T π →
  (∃ β : GL (Fin (n₀ * m)) (Qp p), ∀ h ∈ H', ρ h * β.val = β.val * (S.pt C 0 h).val) →
  (∀ h ∈ H', ρ₂ h = (x₂ h).val) → PadicHodge.SSt H' x₂ → (∀ i ≤ n₀ * m, a i ≠ 0) → a 0 = 1 →
  LimAt2 H' f T π ρ ρ₂ w₁ a →
  ∃ α : Fin (n₀ * m) → Qp p, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H' f (S.pt C 0) α ∧ ∀ i ≤ n₀ * m, a i = ∏ l : Fin (n₀ * m), if l.val < i then α l else 1
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open PadicHodge
noncomputable section
namespace ChangeOfWeight
namespace T
variable (p : ℕ) [Fact p.Prime]
def AllowedSwapPath : Prop := ∀ (m : ℕ) (R Em Tp : Type) [CommRing R] (Pd : PlacesOverPData p m R Em Tp) (lam : Em → Fin m → ℤ)
  (α α' : Pd.V → Fin m → Qp p) (u u' : Tp → Qp p),
  (∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) → (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) → (∀ v l, α v l ≠ 0) →
  (∀ v, SemistableCompatibility.SwapPath ((p : Qp p) ^ Pd.f v) (α v) (α' v)) → Pd.Ord lam α (fun _ => 1) u → Pd.Ord lam α' (fun _ => 1) u' →
  Relation.ReflTransGen (Pd.IsAdjacentSwap lam) u u'
end T
end ChangeOfWeight
end
end
