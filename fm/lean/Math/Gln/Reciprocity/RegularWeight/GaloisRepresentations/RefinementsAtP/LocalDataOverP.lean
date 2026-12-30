import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.SenTheorem
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.DeepLevelAction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.WeilDeligneFrobenius
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.TensorPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IdempotentInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LimitPeriods
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LimitFlags
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.AutomorphySemistable
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.AutomorphyAtOnePlace
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.CharacteristicPolynomial
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
section loc
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
def sumCharTensor (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) : LRep p (n₀ * m) := fun g =>
  Units.map ((Matrix.reindexAlgEquiv (Qp p) (Qp p) ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv)).toMonoidHom.comp
    (Matrix.blockDiagonal'RingHom (fun _ : Fin n₀ => Fin m) (Qp p)).toMonoidHom)
    (MulEquiv.piUnits.symm fun a => Units.map (Matrix.scalar (Fin m) : Qp p →+* Matrix (Fin m) (Fin m) (Qp p)).toMonoidHom (χ a g) * C a g)
def sumCharTensorOrdered (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) : LRep p (n₀ * m) :=
  fun g => ⟨Matrix.reindex (o.trans finProdFinEquiv).symm (o.trans finProdFinEquiv).symm (sumCharTensor χ C g).val,
    Matrix.reindex (o.trans finProdFinEquiv).symm (o.trans finProdFinEquiv).symm (sumCharTensor χ C g)⁻¹.val,
    by rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv],
    by rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]⟩
def SwapPath {N : ℕ} (q : Qp p) : (Fin N → Qp p) → (Fin N → Qp p) → Prop :=
  Relation.ReflTransGen fun β β' => ∃ i j : Fin N, j.val = i.val + 1 ∧ β' = β ∘ Equiv.swap i j ∧
    β i ≠ β j ∧ β i ≠ q * β j ∧ β j ≠ q * β i
def IsStableFlagFrobeniusEigenvalues {N : ℕ} (H : Subgroup (Γ p)) (f : ℕ) (x : LRep p N) (α : Fin N → Qp p) : Prop :=
  IsSemistableWithWeilDeligneFlag H f x fun i => ∏ l : Fin N, if l.val < i.val then α l else 1
def IsIntegralCrystallineCharacter (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (b : Qp p) (e : Γ p → ℤ) : Prop :=
  Crys H (ch1 ψ) ∧ IsIntegralRepOn H (ch1 ψ) ∧ b ≠ 0 ∧ (∀ δ, PhiModuleTheory.T.DBs (ch1 ψ) δ ![e δ]) ∧
    ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → EichlerShimuraIwahori.HasFrobeniusMatrix H' (ch1 ψ) f (Matrix.scalar (Fin 1) (b ^ f))
structure WeightChangeStepData (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) where
  IsB : Γ p → Prop
  χ : Fin n₀ → Γ p → (Qp p)ˣ
  θ : Fin n₀ → Γ p → (Qp p)ˣ
  bθ : Fin n₀ → Qp p
  dθ : Fin n₀ → Γ p → ℤ
  ord : Fin (n₀ * m) ≃ Fin n₀ × Fin m
  β : Fin (n₀ * m) → Qp p
  w : Γ p → Fin (n₀ * m) → ℤ
  η : ℕ → Γ p → (Qp p)ˣ
  ew : ℕ → Γ p → ℤ
  g : ℕ
  kB : ℕ → Γ p → ℕ
  lo : Γ p → ℤ
  hi : Γ p → ℤ
  f : ℕ
  T : Finset (Γ p)
  π : Γ p → Qp p
namespace WeightChangeStepData
variable (S : WeightChangeStepData p n₀ m)
def blk (l : Fin (n₀ * m)) : Fin n₀ := (S.ord l).1
def cnt (i : ℕ) (a : Fin n₀) : ℕ := (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i ∧ S.blk l = a).card
def chi (k : ℕ) : Fin n₀ → Γ p → (Qp p)ˣ := fun a h => S.χ a h * S.θ a h ^ k
def pt (C : Fin n₀ → LRep p m) (k : ℕ) : LRep p (n₀ * m) := sumCharTensor (S.chi k) C
def eta (k i : ℕ) : Γ p → (Qp p)ˣ := fun h => S.η i h * ∏ a, S.θ a h ^ (k * S.cnt i a)
def twistedFrobeniusEigenvalue (k : ℕ) : Fin (n₀ * m) → Qp p := fun l => S.β l * S.bθ (S.blk l) ^ k
def wt (k : ℕ) : Γ p → Fin (n₀ * m) → ℤ := fun δ l => S.w δ l + k * S.dθ (S.blk l) δ
def shiftedStepWeight (k i : ℕ) : Γ p → ℤ := fun δ => S.ew i δ + k * ∑ a, S.cnt i a * S.dθ a δ
end WeightChangeStepData
def dOf {E : PadicCoeffField p} (σ : Sg E) : Γ p := Classical.epsilon fun δ => PeriodModule.Cmp δ σ
structure WeightChangeStepData.Ok (S : WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) (c : ℕ) : Prop where
  op : IsOpen (H : Set (Γ p))
  emb : Classicality.EmbeddingRepresentatives H S.f S.T S.π
  cong : ∀ a, (∀ h ∈ H, ‖((S.θ a h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    ‖S.bθ a ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ a δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖
  inv : ∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ S.w (δ * s) = S.w δ ∧ (∀ a, S.dθ a (δ * s) = S.dθ a δ) ∧
    (∀ i, S.ew i (δ * s) = S.ew i δ ∧ S.kB i (δ * s) = S.kB i δ) ∧ S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ
  repC : ∀ a, IsRepL H (C a) ∧ IsIntegralRepOn H (C a)
  repχ : ∀ a, IsRepL H (ch1 (S.χ a)) ∧ IsIntegralRepOn H (ch1 (S.χ a))
  th : ∀ a, IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a) ∧ ∀ δ, ¬ S.IsB δ → S.dθ a δ = 0
  et : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i)
  pole : ∀ (i : ℕ) δ, 1 ≤ i → i ≤ n₀ * m → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ
  box : ∀ δ l, ¬ S.IsB δ → S.lo δ + (n₀ * m : ℕ) ≤ S.w δ l ∧ S.w δ l + (n₀ * m : ℕ) ≤ S.hi δ
  gen : m = 1 → ∀ k ≤ 1, ∀ f, 0 < f → ∀ a b, a ≠ b → S.twistedFrobeniusEigenvalue k a ^ f ≠ (p : Qp p) ^ f * S.twistedFrobeniusEigenvalue k b ^ f
  base : ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k ≤ 1, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = S.pt C k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) → (∀ i, n₀ * m < i → η i = 1) →
    (∀ h ∈ H', ∀ a b, (p : OE E) ∣ ((ρ h).val - 1) a b) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n₀ * m) S.g (fun σ => S.IsB (dOf σ)) (fun i σ => S.kB i (dOf σ)) (fun δ => ¬ S.IsB δ) S.lo S.hi ρ η
      (S.wt k) fun i => if i ≤ n₀ * m then S.shiftedStepWeight k i else 0
  curveCondition : ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k : ℕ, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = S.pt C k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) →
    (∀ h ∈ H', ∀ a b, ‖((S.pt C 0 h).val - 1) a b‖ ≤ ‖(p : Qp p)‖) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    (∀ i, 1 ≤ i → i ≤ n₀ * m → PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) S.g
      fun σ => S.kB i (dOf σ)) ∧ ∀ δ, ¬ S.IsB δ → PhiModuleTheory.T.IsTauDeRham H' (toL ρ) δ (S.lo δ) (S.hi δ)
  adm : ∀ k ≤ 1, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → IsStableFlagFrobeniusEigenvalues H' f (S.pt C k) fun l => S.twistedFrobeniusEigenvalue k l ^ f
structure LocalWeightChangeData (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) (c K : ℕ) (S : Fin K → WeightChangeStepData p n₀ m) : Prop where
  pos : 0 < K
  ok : ∀ k, (S k).Ok H C c
  part : ∀ δ, ∃! k, (S k).IsB δ
  mid : ∀ (k k' : Fin K), k'.val = k.val + 1 → ∀ a, ∀ h ∈ H, (S k').χ a h = (S k).chi 1 a h
  admissibleOrderMovesToFirstStep : ∀ k : Fin K, k.val = 0 → ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ∀ α, IsStableFlagFrobeniusEigenvalues H' f ((S k).pt C 0) α →
    SwapPath ((p : Qp p) ^ f) α fun l => (S k).twistedFrobeniusEigenvalue 0 l ^ f
  swp : ∀ (k k' : Fin K), k'.val = k.val + 1 → ∀ f, 0 < f →
    SwapPath ((p : Qp p) ^ f) (fun l => (S k).twistedFrobeniusEigenvalue 1 l ^ f) fun l => (S k').twistedFrobeniusEigenvalue 0 l ^ f
end loc
section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}
def Real (j : Qb →+* Ql l) (H : Subgroup (Γ l)) {N : ℕ} (X : Rep N (Ol l)) (x : LRep l N) : Prop :=
  ∀ γ ∈ H, localPullbackRep j X γ = x γ
def WeightChangeHypothesisAtL (K : Fld) (R' R : Rep (n₀ * m) (Ol l)) (ν' ν : HodgeTateWeightFamily l) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * m)) : Prop := ∃ Ks : ℕ, ∀ c : ℕ,
  ∃ (W : Type) (_ : Fintype W) (P : W → Ideal Zb) (j : W → Qb →+* Ql l) (H : W → Subgroup (Γ l))
    (C : W → Fin n₀ → LRep l m) (S : W → Fin Ks → WeightChangeStepData l n₀ m) (X : W → Fin (Ks + 1) → Rep (n₀ * m) (Ol l)),
    (∀ w, (P w).IsMaximal ∧ PadicHodge.Ind (j w) (P w) ∧ H w ≤ localGaloisComap (j w) K (P w) ∧ LocalWeightChangeData (H w) (C w) c Ks (S w)) ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃! w, Same K (P w) P') ∧
    (∀ w, (∀ k : Fin Ks, k.val = 0 → Real (j w) (H w) (X w 0) ((S w k).pt (C w) 0)) ∧
      ∀ k : Fin Ks, Real (j w) (H w) (X w k.succ) ((S w k).pt (C w) 1)) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (j w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (j w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    𝒞.Fam P (fun _ => R') (fun w => X w 0) ∧ 𝒞.Fam P (fun w => X w (Fin.last Ks)) (fun _ => R) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ w (k : Fld), FiniteDimensional ℚ k → loc k (P w) ≤ Gal N →
      ∀ σ ∈ insert R' (Set.range (X w)), IsRep (loc k (P w)) σ ∧ 𝒞 k (P w) σ ∧
        𝒞.TanAt k (P w) σ (PerfectRingCohomology.deg l k (P w) * (n₀ * m * (n₀ * m - 1) / 2))) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, P (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t s, ∃ lam : Fin (n₀ * m) → Ql l, (gen (X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly =
          ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * m) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, (gen (X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))
end glob
end SemistableCompatibility
end
end
section

open scoped Classical
open Polynomial PadicHodge

namespace SemistableCompatibility.DegreeUniquenessResidue
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deg_uniq {g : Γ p} {a b a' b' : ℕ} (h : Deg g a b) (h' : Deg g a' b') : a + b' = a' + b := by
  have hp := (Fact.out : p.Prime)
  let N := a + b' + a' + b + 2
  obtain ⟨Q, hQ⟩ : ∃ Q, p ^ N = Q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  have h0 : 0 < Q := by have := Nat.one_lt_pow (show N ≠ 0 by omega) hp.one_lt; omega
  have : NeZero (Q : Fl p) := ⟨fun e => by
    have := congrArg (Nat.cast (R := Fl p)) hQ
    simp [e, show N ≠ 0 by omega] at this⟩
  obtain ⟨ζ, hζ⟩ := fl1.root (cyclotomic Q (Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 h0)
  rw [isRoot_cyclotomic_iff] at hζ
  have hb : IsFrobeniusPeriodic ζ := ⟨N, by omega, by rw [hQ, pow_succ, hζ.pow_eq_one, one_mul]⟩
  have e1 := LocalCoefficients.Gal.galois_pow_eq_pow_of_deg h hb
  have e2 := LocalCoefficients.Gal.galois_pow_eq_pow_of_deg h' hb
  have e3 : ζ ^ p ^ (a + b') = ζ ^ p ^ (a' + b) := by
    rw [pow_add, pow_mul, ← e1, ← pow_mul, ← pow_add, add_comm b b', pow_add, pow_mul, e2, ← pow_mul,
      ← pow_add]
  have lt : ∀ k, k < N - 1 → p ^ k < Q := fun k hk => by
    have : p ^ k * 2 ≤ p ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.two_le
    have : p ^ (k + 1) ≤ p ^ (N - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have : p ^ (N - 1) * 2 ≤ p ^ N := by
      rw [show N = N - 1 + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ hp.two_le
    have : 0 < p ^ k := pow_pos hp.pos _
    omega
  exact Nat.pow_right_injective hp.two_le (hζ.pow_inj (lt _ (by omega)) (lt _ (by omega)) e3)

theorem root_int (x : Qp p) (hx : ‖x‖ ≤ 1) (k : ℕ) : ∃ y : Qp p, y ^ p ^ k = x ∧ ‖y‖ ≤ 1 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos k)
  refine ⟨y, hy, ?_⟩
  have : ‖y‖ ^ p ^ k ≤ 1 := by rw [← norm_pow, hy]; exact hx
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos k).ne').1 this

theorem deg_lo {g : Γ p} {a b : ℕ} (h : Deg g a b) (hab : a ≤ b) : Deg g 0 (b - a) := fun x hx => by
  obtain ⟨y, rfl, hy⟩ := root_int x hx a
  have := h y hy
  rwa [pow_zero, pow_one, map_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hab]

theorem deg_hi {g : Γ p} {a b : ℕ} (h : Deg g a b) (hab : b ≤ a) : Deg g⁻¹ 0 (a - b) := fun x hx => by
  have hz : ‖g⁻¹ x‖ ≤ 1 := by rw [norm_gal]; exact hx
  obtain ⟨y, hy, hy1⟩ := root_int (g⁻¹ x) hz b
  have := h y hy1
  have e1 : g y ^ p ^ b = x := by
    rw [← map_pow, hy, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e2 : y ^ p ^ a = (g⁻¹ x) ^ p ^ (a - b) := by
    rw [← hy, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hab]
  rw [e1, e2, norm_sub_rev] at this
  rwa [pow_zero, pow_one]

theorem residueDegree_of_mem_of_deg {H : Subgroup (Γ p)} {g : Γ p} (hg : g ∈ H) {f : ℕ} (f0 : 0 < f) (hd : Deg g 0 f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f :=
  ⟨f0, fun x hx hn => by
    have := hd x hn
    rwa [hx g hg, pow_zero, pow_one] at this⟩

theorem dvd_deg {H : Subgroup (Γ p)} {f : ℕ} (hf : PeriodModule.RDx H f) {g : Γ p} (hg : g ∈ H) {a b : ℕ}
    (h : Deg g a b) : (f : ℤ) ∣ (b : ℤ) - a := by
  rcases lt_trichotomy a b with hl | he | hg'
  · have := hf.2 _ (residueDegree_of_mem_of_deg hg (by omega) (deg_lo h hl.le))
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by push_cast [Nat.cast_sub hl.le] at hc ⊢; omega⟩
  · subst he; simp
  · have := hf.2 _ (residueDegree_of_mem_of_deg (H.inv_mem hg) (by omega) (deg_hi h hg'.le))
    obtain ⟨c, hc⟩ := this
    have hc' : ((a - b : ℕ) : ℤ) = f * c := by exact_mod_cast hc
    rw [Nat.cast_sub hg'.le] at hc'
    exact ⟨-c, by linarith⟩

end
end SemistableCompatibility.DegreeUniquenessResidue
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension

namespace SemistableCompatibility.LocalCharacterContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem crisToSt_frobenius (x : Qp p ⊗[ℤ_[p]] Bcris p) : inS (coeffTensorMap (Qp p) (φB (p := p)) x) = algClosureTensorMap φS (inS x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [inS, coeffTensorMap, algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    exact (φS_C b).symm
  | add a b h h' => simp only [map_add, h, h']

theorem monodromy_crisToSt_eq_zero (y : Qp p ⊗[ℤ_[p]] Bcris p) : BstMonodromy.baseChange (Qp p) (inS y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [inS, BstMonodromy]
  | add a b h h' => simp only [map_add, h, h', add_zero]

theorem crisToSt_frobenius_iterate (k : ℕ) (x : Qp p ⊗[ℤ_[p]] Bcris p) :
    inS ((coeffTensorMap (Qp p) (φB (p := p)))^[k] x) = (algClosureTensorMap (φS (p := p)))^[k] (inS x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, crisToSt_frobenius]

theorem algHom_iterate_mul_algebraMap {A : Type} [CommRing A] [Algebra (Qp p) A] (T : A →ₐ[Qp p] A) (k : ℕ) (x : A) (c : Qp p) :
    (⇑T)^[k] (x * algebraMap _ _ c) = (⇑T)^[k] x * algebraMap _ _ c := by
  rw [← AlgHom.coe_pow, map_mul, AlgHom.commutes]

theorem frobenius_algHom_iterate_add_mul_of_eigen {A : Type} [CommRing A] [Algebra (Qp p) A] (T : A →ₐ[Qp p] A) {f : ℕ} {u : A} {c : Qp p}
    (hu : (⇑T)^[f] u = u * algebraMap _ _ c) (a k : ℕ) :
    (⇑T)^[a + f * k] u = (⇑T)^[a] u * algebraMap _ _ (c ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + f * (k + 1) = f + (a + f * k) by ring, Function.iterate_add_apply, ih, algHom_iterate_mul_algebraMap,
      ← Function.iterate_add_apply, add_comm f a, Function.iterate_add_apply, hu, algHom_iterate_mul_algebraMap, mul_assoc, ← map_mul,
      ← pow_succ']

theorem frob_z {A : Type} [CommRing A] [Algebra (Qp p) A] (T : A →ₐ[Qp p] A) {f : ℕ} {u : A} {c : Qp p}
    (hc : c ≠ 0) (hu : (⇑T)^[f] u = u * algebraMap _ _ (c ^ f)) {a b : ℕ} (hd : (f : ℤ) ∣ (b : ℤ) - a) :
    (⇑T)^[b] u = (⇑T)^[a] u * algebraMap _ _ (c ^ ((b : ℤ) - a)) := by
  rcases le_total a b with h | h
  · have hd' : f ∣ b - a := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub h]; exact hd
    obtain ⟨m, hm⟩ := hd'
    have e : b = a + f * m := by omega
    have ez : (b : ℤ) - a = ((f * m : ℕ) : ℤ) := by rw [e]; push_cast; ring
    rw [ez, zpow_natCast, pow_mul, ← frobenius_algHom_iterate_add_mul_of_eigen T hu a m, ← e]
  · have hd' : f ∣ a - b := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub h, ← dvd_neg, neg_sub]; exact hd
    obtain ⟨m, hm⟩ := hd'
    have e : a = b + f * m := by omega
    have ez : (b : ℤ) - a = -((f * m : ℕ) : ℤ) := by rw [e]; push_cast; ring
    have hcm : (c ^ f) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc)
    rw [ez, zpow_neg, zpow_natCast, pow_mul, e, frobenius_algHom_iterate_add_mul_of_eigen T hu b m, mul_assoc, ← map_mul, mul_inv_cancel₀ hcm,
      map_one, mul_one]

def dz (g : Γ p) : ℤ := if h : InWeilGroup g then (h.choose_spec.choose : ℤ) - h.choose else 0

theorem degree_eq_sub_of_deg {g : Γ p} {a b : ℕ} (h : Deg g a b) : dz g = (b : ℤ) - a := by
  have hw : InWeilGroup g := ⟨a, b, h⟩
  rw [dz, dif_pos hw]
  have := DegreeUniquenessResidue.deg_uniq h hw.choose_spec.choose_spec
  omega

end
end SemistableCompatibility.LocalCharacterContinuity

namespace SemistableCompatibility.LocalCharacterContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension

theorem chr_data {H H' : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (Qp p)ˣ} {c : Qp p} {e : Γ p → ℤ}
    (hψ : IsIntegralCrystallineCharacter H ψ c e) (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) (hf : PeriodModule.RDx H' f) :
    ∃ u v : EichlerShimuraIwahori.BQ p, u * v = 1 ∧ (∀ g ∈ H', algebraMap (Qp p) _ (ψ g : Qp p) * algClosureTensorMap (σB g) u = u) ∧
      (coeffTensorMap (Qp p) (φB (p := p)))^[f] u = u * algebraMap _ _ (c ^ f) := by
  obtain ⟨W, w1, w2⟩ := hψ.2.2.2.2 H' hle ho f hf
  refine ⟨W.val 0 0, W⁻¹.val 0 0, ?_, fun g hg => ?_, ?_⟩
  · have h1 : W.val * W⁻¹.val = 1 := Units.mul_inv W
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.mul_apply] using this
  · have := congrFun (congrFun (w1 g hg) 0) 0
    simpa [act, Matrix.mul_apply, dgL] using this
  · have := congrFun (congrFun w2 0) 0
    simpa [Matrix.mul_apply, Matrix.scalar_apply] using this

theorem chr_mul {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (ch1 ψ)) :
    ∀ x ∈ H, ∀ y ∈ H, (ψ (x * y) : Qp p) = ψ x * ψ y := fun x hx y hy => by
  have h1 : (ch1 ψ (x * y)).val = (ch1 ψ x).val * (ch1 ψ y).val := by rw [h.2.1 x hx y hy, Units.val_mul]
  have := congrFun (congrFun h1 0) 0
  simpa [dgL, Matrix.mul_apply] using this

theorem chr_cont {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (ch1 ψ)) :
    ContinuousOn (fun g => (ψ g : Qp p)) H := by
  have := continuousOn_pi.1 (continuousOn_pi.1 h.2.2 0) 0
  simpa [dgL] using this

end
end SemistableCompatibility.LocalCharacterContinuity
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension

namespace SemistableCompatibility.TwistWeilDeligneFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem zpow_eig {A : Type} [CommRing A] [Algebra (Qp p) A] (T : A →ₐ[Qp p] A) (v : Aˣ) (l : (Qp p)ˣ)
    (h : T v.val = algebraMap (Qp p) A l * v.val) (m : ℤ) :
    T (v ^ m).val = algebraMap (Qp p) A ((l ^ m : (Qp p)ˣ) : Qp p) * (v ^ m).val := by
  have h1 : Units.map T.toRingHom.toMonoidHom v = Units.map (algebraMap (Qp p) A).toMonoidHom l * v :=
    Units.ext h
  have := congrArg Units.val (congrArg (· ^ m) h1)
  simp only [← map_zpow, mul_zpow] at this
  exact this

theorem algHom_iterate_of_eigenvector {A : Type} [CommRing A] [Algebra (Qp p) A] (T : A →ₐ[Qp p] A) (u : A) (c : Qp p)
    (h : T u = algebraMap (Qp p) A c * u) (k : ℕ) : (⇑T)^[k] u = algebraMap (Qp p) A (c ^ k) * u := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_mul, h, AlgHom.commutes, pow_succ, map_mul]; ring

theorem algHom_iterate_mul {A : Type} [CommRing A] [Algebra (Qp p) A] (T : A →ₐ[Qp p] A) (k : ℕ) (x y : A) :
    (⇑T)^[k] (x * y) = (⇑T)^[k] x * (⇑T)^[k] y := by
  rw [← AlgHom.coe_pow, map_mul]

theorem monodromy_mul_crisToSt (y : Qp p ⊗[ℤ_[p]] Bst p) (c : Qp p ⊗[ℤ_[p]] Bcris p) :
    BstMonodromy.baseChange (Qp p) (y * inS c) = BstMonodromy.baseChange (Qp p) y * inS c := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' => simp only [add_mul, map_add, h, h']
  | tmul a b =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d h h' => simp only [mul_add, map_add, h, h']
    | tmul c d =>
      simp only [inS, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.baseChange_tmul, BstMonodromy, LinearMap.neg_apply, LinearMap.coe_restrictScalars]
      simp [Polynomial.derivative_mul, TensorProduct.tmul_neg]

variable (p) in
def tUnit : (EichlerShimuraIwahori.BQ p)ˣ := EichlerShimuraIwahori.CyclotomicPeriodAction.isUnit_tPer.unit

variable (p) in
def cPow (m : ℤ) : (Qp p ⊗[ℤ_[p]] Bst p)ˣ := Units.map (inS (p := p)).toRingHom.toMonoidHom (tUnit p ^ m)

theorem cPow_val (m : ℤ) : (cPow p m).val = inS (tUnit p ^ m).val := rfl

theorem cPow_σ (g : Γ p) (m : ℤ) :
    algClosureTensorMap (σS g) (cPow p m).val = algebraMap (Qp p) _ ((epsL g ^ m : (Qp p)ˣ) : Qp p) * (cPow p m).val := by
  rw [cPow_val, ← inS_tmap_galois, zpow_eig (algClosureTensorMap (σB g)) (tUnit p) (epsL g) (EichlerShimuraIwahori.CyclotomicPeriodAction.galois_tPer_eq_cyclotomic_mul g) m, map_mul,
    AlgHom.commutes]

theorem cPow_φ (m : ℤ) :
    algClosureTensorMap φS (cPow p m).val = algebraMap (Qp p) _ ((p : Qp p) ^ m) * (cPow p m).val := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h : coeffTensorMap (Qp p) (φB (p := p)) (tUnit p).val = algebraMap (Qp p) _ (Units.mk0 (p : Qp p) hp : (Qp p)ˣ) *
      (tUnit p).val := by
    rw [Units.val_mk0, map_natCast]; exact EichlerShimuraIwahori.CyclotomicPeriodAction.frobenius_tPer
  rw [cPow_val, ← SemistableCompatibility.LocalCharacterContinuity.crisToSt_frobenius, zpow_eig _ (tUnit p) _ h m, map_mul, AlgHom.commutes, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

theorem smul_map_frobenius_iterate (k : ℕ) (s : Qp p ⊗[ℤ_[p]] Bst p) (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    (s • M).map (⇑(algClosureTensorMap φS))^[k] = (⇑(algClosureTensorMap φS))^[k] s • M.map (⇑(algClosureTensorMap φS))^[k] :=
  Matrix.map_smul' _ _ _ (algHom_iterate_mul _ k)

theorem frobenius_iterate_cPow (m : ℤ) (k : ℕ) :
    (⇑(algClosureTensorMap φS))^[k] (cPow p m).val = algebraMap (Qp p) _ (((p : Qp p) ^ m) ^ k) * (cPow p m).val :=
  algHom_iterate_of_eigenvector _ _ _ (cPow_φ m) k

theorem act_tw {ρ ρj : LRep p n} {j : ℤ} {g : Γ p}
    (e : (ρj g).val = ((epsL g ^ j : (Qp p)ˣ) : Qp p) • (ρ g).val) (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σS ρj g ((cPow p (-j)).val • M) = (cPow p (-j)).val • act σS ρ g M := by
  rw [act, act, e, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), smul_mul_smul_comm, cPow_σ]
  congr 1
  rw [← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one,
    one_mul]

theorem twistWeilDeligne_holds : LowWeightSumCharacters.TwistWeilDeligne p := by
  intro n H ρ ρj j r N e hw
  obtain ⟨hR, H', W, ho, hle, hinv, hN, hF⟩ := hw
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let W' : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p) :=
    Units.map (algebraMap _ (Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p))).toMonoidHom (cPow p (-j)) * W
  have hW' : W'.val = (cPow p (-j)).val • W.val := (Algebra.smul_def _ _).symm
  refine ⟨fun g => (p : Qp p) ^ (-(j * SemistableCompatibility.LocalCharacterContinuity.dz g)) • r g,
    ⟨PadicHodge.W.rep_twist e hR, H', W', ho, hle, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩, fun g hg a b hd => ?_⟩
  · rw [hW', act_tw (e g (hle hg)), hinv g hg]
  · rw [hW']
    have : ((cPow p (-j)).val • W.val).map (BstMonodromy.baseChange (Qp p)) =
        (cPow p (-j)).val • W.val.map (BstMonodromy.baseChange (Qp p)) := by
      ext i k
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, cPow_val, monodromy_mul_crisToSt, mul_comm]
    rw [this, hN]
    ext i k
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · rw [hW', act_tw (e g hg), smul_map_frobenius_iterate, smul_map_frobenius_iterate, hF g hg a b hd, frobenius_iterate_cPow, frobenius_iterate_cPow, Matrix.map_smul' _ _ _ (map_mul _)]
    have key : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) (((p : Qp p) ^ (-j)) ^ b) * (cPow p (-j)).val =
        algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) (((p : Qp p) ^ (-j)) ^ a) * (cPow p (-j)).val *
          algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((p : Qp p) ^ (-(j * SemistableCompatibility.LocalCharacterContinuity.dz g))) := by
      rw [mul_right_comm, ← map_mul]
      congr 2
      rw [SemistableCompatibility.LocalCharacterContinuity.degree_eq_sub_of_deg hd, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hp]
      congr 1
      ring
    rw [key]
    ext i k
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · show (p : Qp p) ^ (-(j * SemistableCompatibility.LocalCharacterContinuity.dz g)) • r g = _
    rw [SemistableCompatibility.LocalCharacterContinuity.degree_eq_sub_of_deg hd]
    congr 2
    ring

end
end SemistableCompatibility.TwistWeilDeligneFrobenius
end
section

namespace SemistableCompatibility.WeilDeligneTwistLaws
variable (p : ℕ) [Fact p.Prime]

theorem residueDegreeFixesTeichmuller_holds₂ : LowWeightSumCharacters.ResidueDegreeFixesTeichmuller p := ResidueDegreeFixesRoots.residueDegreeFixesTeichmuller_holds
theorem lowWeight_twistWeilDeligne_holds : LowWeightSumCharacters.TwistWeilDeligne p := TwistWeilDeligneFrobenius.twistWeilDeligne_holds
theorem twSSt : LowWeightSumCharacters.CyclotomicTwistSemistable p := SemistableTwistWeilDeligne.semistable_cyclotomic_twist
theorem wdFin : LowWeightSumCharacters.WdFin p := SemistableTwistWeilDeligne.wdFin

end SemistableCompatibility.WeilDeligneTwistLaws
end
section

namespace SemistableCompatibility.BlockE
variable (p : ℕ) [Fact p.Prime]
theorem perL : T.IntegralPeriodLimit p := SemistableCompatibility.integralPeriodLimit_holds
theorem perT : T.BoundedPolePeriodLimit p := SemistableCompatibility.perT_of (perL p)
theorem limF : T.CrystallineFrobeniusFlagLimit p :=
  SemistableCompatibility.limit_flag_of_laws (perT p) SemistableCompatibility.fStr_holds SemistableCompatibility.wedgeFlagLinearAlgebra_holds SemistableCompatibility.eig_holds SemistableCompatibility.filB_holds (PhiModuleTheory.X.mono p) (A.weilDeligneLaws_holds p)
theorem limFm : T.PartialFlagLimitUpTo p :=
  SemistableCompatibility.limFm_of (perT p) SemistableCompatibility.fStr_holds SemistableCompatibility.flagAm_holds SemistableCompatibility.eig_holds SemistableCompatibility.filB_holds (PhiModuleTheory.X.mono p) (A.weilDeligneLaws_holds p)
theorem theta : T.Theta p := SemistableCompatibility.theta_holds
theorem identL : T.IdentL p := SemistableCompatibility.identL_of (A.weilDeligneLaws_holds p) (A.lawN p)
theorem identLm : T.IdentLm p := SemistableCompatibility.identLm_of (A.weilDeligneLaws_holds p) (A.lawN p)
theorem idFin : T.IdFin p :=
  SemistableCompatibility.idFin_of (limFm p) (identLm p) (PeriodModule.etaLim p (EichlerShimuraIwahori.laws_holds p) (EichlerShimuraIwahori.slope1T p)) (A.weilDeligneLaws_holds p) (A.lawN p)
    (PhiModuleTheory.T.deRhamBasis_laws p) (WeilDeligneTwistLaws.residueDegreeFixesTeichmuller_holds₂ p) (WeilDeligneTwistLaws.lowWeight_twistWeilDeligne_holds p) (WeilDeligneTwistLaws.twSSt p) (WeilDeligneTwistLaws.wdFin p)
end SemistableCompatibility.BlockE
end
section

namespace SemistableCompatibility.BlockE
theorem localGlobalIwahoriDefinite_holds : T.LocalGlobalIwahoriDefinite := SemistableCompatibility.localGlobalIwahoriDefinite_of_limF_theta NonPolarizableAndCovers.weightInterpolation_holds NonPolarizableAndCovers.sphericalPointProperty_holds NonPolarizableAndCovers.geometricDefinite_holds NonPolarizableAndCovers.largeGapsForceSphericity_holds₂ NonPolarizableAndCovers.iwLoc NonPolarizableAndCovers.glue EichlerShimuraIwahori.rDw
  fun p _ => ⟨PhiModuleTheory.T.pLim p, EichlerShimuraIwahori.cpT p, EichlerShimuraIwahori.laws_holds p, EichlerShimuraIwahori.slope1T p, limF p, theta p⟩
theorem autS : T.AutS := SemistableCompatibility.automorphy_semistable_of_tower NonPolarizableAndCovers.towS NonPolarizableAndCovers.cuspFormPointExists_holds localGlobalIwahoriDefinite_holds NonPolarizableAndCovers.iwLoc
theorem autB : T.IwahoriCuspFormGaloisRep := SemistableCompatibility.autB_of_localGlobalIwahoriDefinite NonPolarizableAndCovers.cuspFormPointExists_holds localGlobalIwahoriDefinite_holds
theorem matchB : T.MatchB := SemistableCompatibility.matchB_of NonPolarizableAndCovers.cuspFormPointExists_holds NonPolarizableAndCovers.iwLoc localGlobalIwahoriDefinite_holds
end SemistableCompatibility.BlockE
end
