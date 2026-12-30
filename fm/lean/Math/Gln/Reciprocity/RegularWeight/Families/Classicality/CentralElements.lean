import Gln.Reciprocity.RegularWeight.Families.Classicality.UnipotentSubgroups
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.PrismHomotopy
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlternatingMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.DecayStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace CentralElementTrivialAction
open IntegralDuality IntegralDuality.PrismHomotopyIdentity IntegralDuality.PrismCochainHomotopy
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ)

theorem snd_img (γ : Γ) (hf : ∀ z : Y, γ • z = z) (A : Set (Γ × Y)) : Prod.snd '' ((fun y => γ • y) '' A) = Prod.snd '' A := by
  rw [Set.image_image]
  exact Set.image_congr fun y _ => hf y.2

def mG (γ : Γ) (hc : ∀ g, Commute γ g) (hf : ∀ z : Y, γ • z = z) : Mor 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr where
  φ := MonoidHom.id Γ
  ψ y := γ • y
  eqv g y := by
    show γ • g • y = g • γ • y
    rw [smul_smul, smul_smul, (hc g).eq]
  hA A h := by show 𝒜.mem _; rw [snd_img γ hf]; exact h
  hB A h h' := by show ℬ.mem _; rw [snd_img γ hf]; exact h'

def mI : Mor 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr := Mor.ofLe (fun _ h => h) fun _ _ h => h

theorem uni (γ : Γ) (hc : ∀ g, Commute γ g) (hf : ∀ z : Y, γ • z = z) (A : Set (Γ × Y)) :
    Prod.snd '' ((mI 𝒜 ℬ).ψ '' A ∪ (mG 𝒜 ℬ γ hc hf).ψ '' A) = Prod.snd '' A := by
  rw [Set.image_union, show (mG 𝒜 ℬ γ hc hf).ψ = fun y => γ • y from rfl, snd_img γ hf,
    show (mI 𝒜 ℬ).ψ = id from rfl, Set.image_id, Set.union_self]

theorem rho_sub (γ : Γ) (hc : ∀ g, Commute γ g) (hf : ∀ z : Y, γ • z = z) (n : ℕ) (f : coch 𝒜.fr ℬ.fr N n)
    (hd : dCo 𝒜.fr ℬ.fr N n f = 0) (y : Fin (n + 1) → Γ × Y) :
    N.ρ γ (f.1 y) - f.1 y = if 𝒜.fr.mem (Set.range y) then
      alternatingFaceSum n (prism (mI 𝒜 ℬ).ψ (mG 𝒜 ℬ γ hc hf).ψ n f.1) y else 0 := by
  have h := diff (M := N) (mI 𝒜 ℬ) (mG 𝒜 ℬ γ hc hf) (𝟙 N) (𝟙 N) (fun _ => rfl)
    (fun A h => by show 𝒜.mem _; rw [uni 𝒜 ℬ γ hc hf]; exact h) n f hd y
  replace h : (if 𝒜.fr.mem (Set.range y) then f.1 (fun i => γ • y i) else 0) -
      (if 𝒜.fr.mem (Set.range y) then f.1 y else 0) = if 𝒜.fr.mem (Set.range y) then
      alternatingFaceSum n (prism (mI 𝒜 ℬ).ψ (mG 𝒜 ℬ γ hc hf).ψ n f.1) y else 0 := h
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · rw [if_pos hy, if_pos hy] at h
    rw [← h, ← f.2.1 γ y]; rfl
  · rw [f.2.2 y (Or.inl hy), map_zero, sub_zero, if_neg hy]

theorem in_B (γ : Γ) (hc : ∀ g, Commute γ g) (hf : ∀ z : Y, γ • z = z) (n : ℕ) (f : coch 𝒜.fr ℬ.fr N n)
    (hd : dCo 𝒜.fr ℬ.fr N n f = 0) (g : coch 𝒜.fr ℬ.fr N n) (hg : ∀ y, g.1 y = N.ρ γ (f.1 y)) :
    g - f ∈ (cyC 𝒜 ℬ N).B n := by
  cases n with
  | zero =>
    have key : g = f := Subtype.ext (funext fun y => ?_)
    · rw [key, sub_self]; exact Submodule.zero_mem _
    rw [hg, ← sub_eq_zero, rho_sub 𝒜 ℬ N γ hc hf 0 f hd y, prism_zero₂, alternatingSum_zero]
    split_ifs <;> rfl
  | succ k =>
    refine ⟨prismC (mI 𝒜 ℬ) (mG 𝒜 ℬ γ hc hf) (𝟙 N) rfl
      (fun A h h' => by show ℬ.mem _; rw [uni 𝒜 ℬ γ hc hf]; exact h') k f, Subtype.ext (funext fun y => ?_)⟩
    refine Eq.trans (dCo_prismC (mI 𝒜 ℬ) (mG 𝒜 ℬ γ hc hf) (𝟙 N) rfl _ k f y) ?_
    show _ = g.1 y - f.1 y
    rw [hg, rho_sub 𝒜 ℬ N γ hc hf (k + 1) f hd y]
    rfl

def apC (L : N.V →ₗ[T] N.V) (hL : ∀ g v, L (N.ρ g v) = N.ρ g (L v)) (n : ℕ) (f : coch 𝒜.fr ℬ.fr N n) : coch 𝒜.fr ℬ.fr N n :=
  ⟨fun y => L (f.1 y), fun g y => by show L (f.1 (g • y)) = N.ρ g (L (f.1 y)); rw [f.2.1, hL], fun y h => by
    show L (f.1 y) = 0; rw [f.2.2 y h, map_zero]⟩

theorem aeval_smul_rho_comm (γ : Γ) (hc : ∀ g, Commute γ g) (c : T) (Φ : Polynomial T) (g : Γ) (v : N.V) :
    Polynomial.aeval (c • N.ρ γ : Module.End T N.V) Φ (N.ρ g v) = N.ρ g (Polynomial.aeval (c • N.ρ γ : Module.End T N.V) Φ v) := by
  have h : Commute (c • N.ρ γ : Module.End T N.V) (N.ρ g) := by
    refine Commute.smul_left ?_ c
    show N.ρ γ * N.ρ g = N.ρ g * N.ρ γ
    rw [← map_mul, ← map_mul, (hc g).eq]
  have h2 : Commute (Polynomial.aeval (c • N.ρ γ : Module.End T N.V) Φ) (N.ρ g) := by
    induction Φ using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial m a => rw [Polynomial.aeval_monomial]; exact (Algebra.commute_algebraMap_left a _).mul_left (h.pow_left m)
  exact congrArg (fun L : Module.End T N.V => L v) h2.eq

theorem pow_fix (γ : Γ) (hf : ∀ z : Y, γ • z = z) (m : ℕ) (z : Y) : γ ^ m • z = z := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, hf, ih]

theorem eval_B (γ : Γ) (hc : ∀ g, Commute γ g) (hf : ∀ z : Y, γ • z = z) (c : T) (Φ : Polynomial T) (n : ℕ)
    (f : coch 𝒜.fr ℬ.fr N n) (hd : dCo 𝒜.fr ℬ.fr N n f = 0) :
    apC 𝒜 ℬ N _ (aeval_smul_rho_comm N γ hc c Φ) n f - Φ.eval c • f ∈ (cyC 𝒜 ℬ N).B n := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : apC 𝒜 ℬ N _ (aeval_smul_rho_comm N γ hc c (p + q)) n f - (p + q).eval c • f =
        (apC 𝒜 ℬ N _ (aeval_smul_rho_comm N γ hc c p) n f - p.eval c • f) + (apC 𝒜 ℬ N _ (aeval_smul_rho_comm N γ hc c q) n f - q.eval c • f) :=
      Subtype.ext (funext fun y => by
        simp only [apC, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          map_add, Polynomial.eval_add, add_smul, LinearMap.add_apply]
        abel)
    rw [e]; exact add_mem hp hq
  | monomial m a =>
    have e : apC 𝒜 ℬ N _ (aeval_smul_rho_comm N γ hc c (Polynomial.monomial m a)) n f - (Polynomial.monomial m a).eval c • f =
        (a * c ^ m) • ((apC 𝒜 ℬ N (N.ρ (γ ^ m)) (fun g v => by rw [← Module.End.mul_apply, ← map_mul, ((hc g).pow_left m).eq, map_mul]; rfl) n f) - f) :=
      Subtype.ext (funext fun y => by
        simp only [apC, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, Polynomial.aeval_monomial,
          Polynomial.eval_monomial, smul_sub, map_pow, smul_pow, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, mul_smul])
    rw [e]
    exact Submodule.smul_mem _ _ (in_B 𝒜 ℬ N (γ ^ m) (fun g => (hc g).pow_left m) (pow_fix γ hf m) n f hd _ fun y => rfl)

theorem central_element_acts_trivially : UnipotentCohomologyStatements.T.CentralElementActsTrivially := by
  intro T Γ Y _ _ _ 𝒜 ℬ N γ c Φ hc hf h0 j x
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (Submodule.Quotient.mk (Φ.eval c • v) : (cyC 𝒜 ℬ N).H j) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hB := eval_B 𝒜 ℬ N γ hc hf c Φ j v.1 v.2
    have e : apC 𝒜 ℬ N _ (aeval_smul_rho_comm N γ hc c Φ) j v.1 = 0 := Subtype.ext (funext fun y => by
      show Polynomial.aeval (c • N.ρ γ : Module.End T N.V) Φ (v.1.1 y) = 0
      rw [h0]; rfl)
    rw [e, zero_sub] at hB
    exact (Submodule.neg_mem_iff _).1 hB
end CentralElementTrivialAction
end Classicality
end
end
section

namespace Classicality
theorem uGrp_holds (h1 : UnipotentCohomologyStatements.T.CoSpec) (h2 : UnipotentCohomologyStatements.T.CoBij) (h3 : UnipotentCohomologyStatements.T.CoEig) (h5 : UnipotentCohomologyStatements.T.UnipotentCohomologyInduced₂) : Classicality.T.UnipotentCohomologyGroups :=
  UnipotentGroupKilling.uGrp_of h1 h2 h3 CentralElementTrivialAction.central_element_acts_trivially h5 KernelRepresentationCoboundary.trans ConstantCoefficientFiniteness.finiteModuleFiniteness_holds

theorem uTop_holds (h1 : UnipotentCohomologyStatements.T.CoSpec) (h2 : UnipotentCohomologyStatements.T.CoBij) (h3 : UnipotentCohomologyStatements.T.CoEig) (h5 : UnipotentCohomologyStatements.T.UnipotentCohomologyInduced₂)
    (h8 : UnipotentCohomologyStatements.T.CoNat) (h9 : UnipotentCohomologyStatements.T.MainCoefficientSurjection) (hc : Classicality.T.Calc) (hf : Classicality.T.Coef) : Classicality.T.UnipotentTopCohomology :=
  UnipotentTopDegree.uTop_of h1 h2 h3 CentralElementTrivialAction.central_element_acts_trivially h5 KernelRepresentationCoboundary.trans ConstantCoefficientFiniteness.finiteModuleFiniteness_holds h8 h9 KernelRepresentationCoboundary.towerSurjectionKernel_holds hc hf
end Classicality

end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LatticeCoordinateStatements
theorem hprd_zero_eq_one {G : Type} [Group G] {n : ℕ} (f : Fin n → G) : UnipotentCohomologyStatements.prefixProduct f 0 = 1 := by simp [UnipotentCohomologyStatements.prefixProduct]
theorem hprd_succ_eq_castSucc_mul {G : Type} [Group G] {n : ℕ} (f : Fin n → G) (j : Fin n) :
    UnipotentCohomologyStatements.prefixProduct f j.succ = UnipotentCohomologyStatements.prefixProduct f j.castSucc * f j := by
  simp [UnipotentCohomologyStatements.prefixProduct, List.take_add_one]
section defs
variable {G X : Type} [Group G] [AddCommGroup X]
def inhomogeneousRestriction (H : Subgroup G) {b : ℕ} (w : (Fin (b + 1) → G) → X) (γ : Fin b → H) : X :=
  w (UnipotentCohomologyStatements.prefixProduct fun j => (γ j : G))
def IsLeftInvariantCochain (H : Subgroup G) {n : ℕ} (w : (Fin n → G) → X) : Prop := ∀ u ∈ H, ∀ g, w (fun i => u * g i) = w g
def IsInvariantCoboundary (H : Subgroup G) : ∀ b : ℕ, ((Fin (b + 1) → G) → X) → Prop
  | 0, w => w = 0
  | b + 1, w => ∃ g : (Fin (b + 1) → G) → X, IsLeftInvariantCochain H g ∧ IntegralDuality.alternatingFaceSum (b + 1) g = w
end defs
def toPadicInt₂ {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : ℤ_[p] :=
  ⟨if ‖x‖ ≤ 1 then x else 0, by split_ifs with h <;> simp [h]⟩
def yCoord (p : ℕ) [Fact p.Prime] (k : ℕ) {G : Type} {ρ : ℕ} (Y : G → Fin ρ → ℚ_[p]) (γ : G) (i : Fin ρ) :
    ZMod (p ^ (k + 1)) := PadicInt.toZModPow (k + 1) (toPadicInt₂ (Y γ i))
namespace T
def Lat : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (ρ : ℕ) (Y : G → Fin ρ → ℚ_[p]) (k : ℕ),
  UnipotentCohomologyStatements.IsRationalLattice Y → ∃ H : Subgroup G, (∀ u, u ∈ H ↔ UnipotentCohomologyStatements.HasIntegralCoordinates (Y u)) ∧ WeightedShifting.HasLatticeOfIndexPrimeTo p (ZMod (p ^ (k + 1))) H (yCoord p k Y)
def ShapiroHomogeneousCochains : Prop := ∀ (G Λ X : Type) [Group G] [CommRing Λ] [AddCommGroup X] [Module Λ X] (H : Subgroup G) (b : ℕ),
  (∀ w : (Fin (b + 1) → G) → X, IsLeftInvariantCochain H w →
    inhomogeneousRestriction H (IntegralDuality.alternatingFaceSum (b + 1) w) = (inhomogeneousCochains.d (Rep.trivial Λ H X) b).hom (inhomogeneousRestriction H w)) ∧
  (∀ c : (Fin b → H) → X, ∃ w : (Fin (b + 1) → G) → X, IsLeftInvariantCochain H w ∧ inhomogeneousRestriction H w = c ∧
    (ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H X) b c → IntegralDuality.alternatingFaceSum (b + 1) w = 0)) ∧
  ∀ w : (Fin (b + 1) → G) → X, IsLeftInvariantCochain H w → IntegralDuality.alternatingFaceSum (b + 1) w = 0 → inhomogeneousRestriction H w = 0 → IsInvariantCoboundary H b w
def AlternatingFormFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (T X : Type) [CommRing T] [AddCommGroup X] [Module T X] (ρ b k : ℕ)
  (a : ℤ_[p] →+* T) [Module (ZMod (p ^ (k + 1))) X], (∀ v : X, (p : T) ^ k • v = 0) →
  ∀ (f : (Fin b → Fin ρ) → X) (z : Fin b → Fin ρ → ℤ_[p]),
    WeightedShifting.AlternatingMapExtension.alternatingOfStrictMonoValues (Λ := ZMod (p ^ (k + 1))) f (fun j i => PadicInt.toZModPow (k + 1) (z j i)) =
      UnipotentCohomologyStatements.alternatingFormOfCoeffs a (fun I => f (I.1.orderEmbOfFin I.2)) z
end T
end LatticeCoordinateStatements
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InvariantAlternatingCochains
open UnipotentCohomologyStatements LatticeCoordinateStatements
section gen
variable {G X : Type} [Group G] [AddCommGroup X]

theorem isLeftInvariantCochain_altS (H : Subgroup G) {n : ℕ} (w : (Fin n → G) → X) (hw : IsLeftInvariantCochain H w) : IsLeftInvariantCochain H (IntegralDuality.alternatingFaceSum n w) := by
  intro u hu g
  unfold IntegralDuality.alternatingFaceSum
  exact Finset.sum_congr rfl fun i _ => by rw [hw u hu]

theorem isLeftInvariantCochain_sub (H : Subgroup G) {n : ℕ} (w w' : (Fin n → G) → X) (hw : IsLeftInvariantCochain H w) (hw' : IsLeftInvariantCochain H w') :
    IsLeftInvariantCochain H (w - w') := fun u hu g => by simp only [Pi.sub_apply, hw u hu, hw' u hu]

theorem isLeftInvariantCochain_add (H : Subgroup G) {n : ℕ} (w w' : (Fin n → G) → X) (hw : IsLeftInvariantCochain H w) (hw' : IsLeftInvariantCochain H w') :
    IsLeftInvariantCochain H (w + w') := fun u hu g => by simp only [Pi.add_apply, hw u hu, hw' u hu]

omit [Group G] in
theorem altS_add (n : ℕ) (w w' : (Fin n → G) → X) : IntegralDuality.alternatingFaceSum n (w + w') = IntegralDuality.alternatingFaceSum n w + IntegralDuality.alternatingFaceSum n w' := by
  funext x; simp [IntegralDuality.alternatingFaceSum, smul_add, Finset.sum_add_distrib]

theorem inhomogeneousRestriction_sub (H : Subgroup G) {b : ℕ} (w w' : (Fin (b + 1) → G) → X) : LatticeCoordinateStatements.inhomogeneousRestriction H (w - w') = LatticeCoordinateStatements.inhomogeneousRestriction H w - LatticeCoordinateStatements.inhomogeneousRestriction H w' := rfl

theorem inhomogeneousRestriction_zero (H : Subgroup G) {b : ℕ} : LatticeCoordinateStatements.inhomogeneousRestriction H (0 : (Fin (b + 1) → G) → X) = 0 := rfl

end gen
section loc
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ} (Y : G → Fin ρ → ℚ_[p]) (H : Subgroup G)
  (hH : ∀ u, u ∈ H ↔ HasIntegralCoordinates (Y u))
include hH

theorem invt_iff {X : Type} [AddCommGroup X] {n : ℕ} (w : (Fin n → G) → X) : Invt Y w ↔ IsLeftInvariantCochain H w :=
  ⟨fun h u hu => h u ((hH u).1 hu), fun h u hu => h u ((hH u).2 hu)⟩

theorem cobd_of {X : Type} [AddCommGroup X] (b : ℕ) (w : (Fin (b + 1) → G) → X) (h : IsInvariantCoboundary H b w) : Cobd Y b w := by
  cases b with
  | zero => exact h
  | succ b => obtain ⟨g, hg, rfl⟩ := h; exact ⟨g, (invt_iff Y H hH g).2 hg, rfl⟩

theorem mem_of {b : ℕ} (γ : Fin b → G) (z : Fin b → Fin ρ → ℤ_[p]) (hz : ∀ j i, Y (γ j) i = z j i) (j : Fin b) :
    γ j ∈ H := (hH _).2 fun i => by rw [hz j i]; exact PadicInt.norm_le_one _

end loc

theorem yCoord_eq {p : ℕ} [Fact p.Prime] (k : ℕ) {G : Type} {ρ : ℕ} (Y : G → Fin ρ → ℚ_[p]) (γ : G) (z : Fin ρ → ℤ_[p])
    (hz : ∀ i, Y γ i = z i) (i : Fin ρ) : yCoord p k Y γ i = PadicInt.toZModPow (k + 1) (z i) := by
  have h1 : ‖Y γ i‖ ≤ 1 := by rw [hz i]; exact PadicInt.norm_le_one _
  have h2 : toPadicInt₂ (Y γ i) = z i := by
    apply PadicInt.ext
    show (if ‖Y γ i‖ ≤ 1 then Y γ i else 0) = _
    rw [if_pos h1, hz i]
  unfold yCoord
  rw [h2]


theorem isCob_zero {Λ Γ : Type} [CommRing Λ] [Group Γ] (M : Rep Λ Γ) : ∀ b, ArithmeticGroupCohomology.IsCob M b 0
  | 0 => rfl
  | b + 1 => ⟨0, map_zero _⟩

theorem isInvariantCoboundary_of_isCob (hS : LatticeCoordinateStatements.T.ShapiroHomogeneousCochains) {G X : Type} [Group G] [AddCommGroup X] (Λ : Type) [CommRing Λ] [Module Λ X]
    (H : Subgroup G) {b : ℕ} (w : (Fin (b + 1) → G) → X) (hw : IsLeftInvariantCochain H w) (hc : IntegralDuality.alternatingFaceSum (b + 1) w = 0)
    (hr : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ H X) b (LatticeCoordinateStatements.inhomogeneousRestriction H w)) : IsInvariantCoboundary H b w := by
  cases b with
  | zero => exact (hS G Λ X H 0).2.2 w hw hc hr
  | succ b =>
    obtain ⟨c, hc'⟩ := hr
    obtain ⟨w', hw'i, hw'r, -⟩ := (hS G Λ X H b).2.1 c
    have h1 : IsLeftInvariantCochain H (w - IntegralDuality.alternatingFaceSum (b + 1) w') := isLeftInvariantCochain_sub H _ _ hw (isLeftInvariantCochain_altS H w' hw'i)
    have h2 : IntegralDuality.alternatingFaceSum (b + 1 + 1) (w - IntegralDuality.alternatingFaceSum (b + 1) w') = 0 := by
      rw [IntegralDuality.alternatingFaceSum_sub, hc, IntegralDuality.alternatingFaceSum_alternatingFaceSum, sub_zero]
    have h3 : LatticeCoordinateStatements.inhomogeneousRestriction H (w - IntegralDuality.alternatingFaceSum (b + 1) w') = 0 := by
      rw [inhomogeneousRestriction_sub, (hS G Λ X H b).1 w' hw'i, hw'r, hc', sub_self]
    obtain ⟨g, hg, hg'⟩ := (hS G Λ X H (b + 1)).2.2 _ h1 h2 h3
    refine ⟨g + w', isLeftInvariantCochain_add H _ _ hg hw'i, ?_⟩
    rw [altS_add, hg', sub_add_cancel]

section main
variable {p : ℕ} [Fact p.Prime] {G T X : Type} [Group G] [CommRing T] [AddCommGroup X] [Module T X] {ρ : ℕ}
  (a : ℤ_[p] →+* T) (Y : G → Fin ρ → ℚ_[p]) (k : ℕ) (H : Subgroup G) [Module (ZMod (p ^ (k + 1))) X]

theorem antisymmetrise_res {b : ℕ} (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) (hγ : ∀ j, γ j ∈ H) :
    antisymmetrise w γ = ∑ τ : Equiv.Perm (Fin b),
      ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • LatticeCoordinateStatements.inhomogeneousRestriction H w (fun j => (⟨γ (τ j), hγ (τ j)⟩ : H)) := rfl

include a in
theorem antisymmetrise_cob (hZ : UnipotentCohomologyStatements.T.AntisymmetrizationKillsCoboundaries) (hS : LatticeCoordinateStatements.T.ShapiroHomogeneousCochains) (hQ : IsRationalLattice Y) (hk : ∀ v : X, (p : T) ^ k • v = 0)
    (hH : ∀ u, u ∈ H ↔ HasIntegralCoordinates (Y u)) {b : ℕ} (c : (Fin b → H) → X) (γ : Fin (b + 1) → G)
    (z : Fin (b + 1) → Fin ρ → ℤ_[p]) (hz : ∀ j i, Y (γ j) i = z j i) :
    ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) •
      (inhomogeneousCochains.d (Rep.trivial (ZMod (p ^ (k + 1))) H X) b).hom c
        (fun j => (⟨γ (τ j), mem_of Y H hH γ z hz (τ j)⟩ : H)) = 0 := by
  obtain ⟨w', hw'i, hw'r, -⟩ := (hS G (ZMod (p ^ (k + 1))) X H b).2.1 c
  have hc : Cobd Y (b + 1) (IntegralDuality.alternatingFaceSum (b + 1) w') := ⟨w', (invt_iff Y H hH w').2 hw'i, rfl⟩
  have h1 := hZ p G T X ρ a Y k hQ hk (b + 1) _ hc γ z hz
  have h2 : alternatingFormOfCoeffs a (0 : Subs ρ (b + 1) → X) z = 0 := by simp [alternatingFormOfCoeffs]
  rw [h2, antisymmetrise_res H _ γ (mem_of Y H hH γ z hz), (hS G (ZMod (p ^ (k + 1))) X H b).1 w' hw'i, hw'r] at h1
  exact h1

theorem char_of (hZ : UnipotentCohomologyStatements.T.AntisymmetrizationKillsCoboundaries) (hS : LatticeCoordinateStatements.T.ShapiroHomogeneousCochains) (hF : LatticeCoordinateStatements.T.AlternatingFormFormula) (hQ : IsRationalLattice Y)
    (hk : ∀ v : X, (p : T) ^ k • v = 0) (hH : ∀ u, u ∈ H ↔ HasIntegralCoordinates (Y u)) {b : ℕ} (w : (Fin (b + 1) → G) → X)
    (f' : (Fin b → Fin ρ) → X)
    (hv : ArithmeticGroupCohomology.IsCob (Rep.trivial (ZMod (p ^ (k + 1))) H X) b
      (LatticeCoordinateStatements.inhomogeneousRestriction H w - WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f')) :
    Char a Y w (fun I => f' (I.1.orderEmbOfFin I.2)) := by
  intro γ z hz
  have hγ := mem_of Y H hH γ z hz
  have hs : ∑ τ : Equiv.Perm (Fin b), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) •
      (LatticeCoordinateStatements.inhomogeneousRestriction H w - WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f') (fun j => (⟨γ (τ j), hγ (τ j)⟩ : H)) = 0 := by
    cases b with
    | zero =>
      have hv' : (LatticeCoordinateStatements.inhomogeneousRestriction H w - WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f') = 0 := hv
      rw [hv']; simp
    | succ b =>
      obtain ⟨c, hc⟩ := hv
      rw [← hc]
      exact antisymmetrise_cob a Y k H hZ hS hQ hk hH c γ z hz
  have e2 : ∑ τ : Equiv.Perm (Fin b), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) •
      WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f' (fun j => (⟨γ (τ j), hγ (τ j)⟩ : H)) =
      WeightedShifting.AlternatingMapExtension.alternatingOfStrictMonoValues (Λ := ZMod (p ^ (k + 1))) f' (fun j => yCoord p k Y (γ j)) :=
    WeightedShifting.LatticeMonomialCochains.alternating_sum_monomialCochain H (yCoord p k Y) f' (fun j => ⟨γ j, hγ j⟩)
  have e3 : (fun j => yCoord p k Y (γ j)) = fun j i => PadicInt.toZModPow (k + 1) (z j i) :=
    funext fun j => funext fun i => yCoord_eq k Y (γ j) (z j) (hz j) i
  rw [e3, hF p T X ρ b k a hk f' z] at e2
  rw [antisymmetrise_res H w γ hγ, ← e2, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hs]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.sub_apply, smul_sub]

end main

section altf

theorem smul_toZModPow {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] (k : ℕ)
    (a : ℤ_[p] →+* T) [Module (ZMod (p ^ (k + 1))) X] (hk : ∀ v : X, (p : T) ^ k • v = 0) (t : ℤ_[p]) (x : X) :
    (PadicInt.toZModPow (k + 1) t : ZMod (p ^ (k + 1))) • x = a t • x := by
  set n := (PadicInt.toZModPow (k + 1) t : ZMod (p ^ (k + 1))).val with hn
  have h1 : (PadicInt.toZModPow (k + 1) t : ZMod (p ^ (k + 1))) = (n : ZMod (p ^ (k + 1))) := by
    rw [hn, ZMod.natCast_zmod_val]
  have h2 : t - (n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (k + 1) : ℤ_[p] →+* ZMod (p ^ (k + 1))) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ← h1, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
  obtain ⟨s, hs⟩ := h2
  have h3 : t = (n : ℤ_[p]) + (p : ℤ_[p]) ^ (k + 1) * s := by rw [← hs]; ring
  rw [h1, Nat.cast_smul_eq_nsmul, h3, map_add, map_mul, map_pow, map_natCast, map_natCast, add_smul,
    Nat.cast_smul_eq_nsmul, mul_comm, mul_smul, pow_succ', mul_smul, hk, smul_zero, smul_zero, add_zero]

theorem alternatingFormFormula_holds : LatticeCoordinateStatements.T.AlternatingFormFormula := by
  intro p _ T X _ _ _ ρ b k a _ hk f z
  rw [WeightedShifting.AlternatingMapExtension.alternatingOfStrictMonoValues_apply]
  unfold alternatingFormOfCoeffs
  symm
  refine Finset.sum_bij' (fun I _ => ⇑(I.1.orderEmbOfFin I.2))
    (fun E hE => ⟨Finset.univ.image E, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.1 hE).2.injective]; simp⟩)
    (fun I _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (I.1.orderEmbOfFin I.2).strictMono⟩)
    (fun E hE => Finset.mem_univ _)
    (fun I _ => Subtype.ext (Finset.image_orderEmbOfFin_univ I.1 I.2))
    (fun E hE => (Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_image_of_mem E (Finset.mem_univ x))
      (Finset.mem_filter.1 hE).2).symm) ?_
  intro I _
  have hd : Matrix.det (Matrix.of fun i j => PadicInt.toZModPow (k + 1) (z i ((I.1.orderEmbOfFin I.2) j))) =
      PadicInt.toZModPow (k + 1) (columnMinor₂ z I) := by
    unfold columnMinor₂
    rw [RingHom.map_det]
    rfl
  rw [hd, smul_toZModPow k a hk]

end altf
end InvariantAlternatingCochains
end Classicality
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace HomogeneousCocycleExtension
open UnipotentCohomologyStatements LatticeCoordinateStatements
section chn

theorem quot_hprd {G : Type} [Group G] {n : ℕ} (γ : Fin n → G) : IntegralDuality.quot (UnipotentCohomologyStatements.prefixProduct γ) = γ := by
  funext i
  simp only [IntegralDuality.quot, LatticeCoordinateStatements.hprd_succ_eq_castSucc_mul, inv_mul_cancel_left]

theorem mul_hprd_quot {G : Type} [Group G] {n : ℕ} (y : Fin (n + 1) → G) (i : Fin (n + 1)) :
    y 0 * UnipotentCohomologyStatements.prefixProduct (IntegralDuality.quot y) i = y i := by
  induction i using Fin.induction with
  | zero => rw [LatticeCoordinateStatements.hprd_zero_eq_one, mul_one]
  | succ i ih => rw [LatticeCoordinateStatements.hprd_succ_eq_castSucc_mul, ← mul_assoc, ih, IntegralDuality.quot, mul_inv_cancel_left]

theorem hprd_coe_subgroup {G : Type} [Group G] (H : Subgroup G) {n : ℕ} (γ : Fin n → H) (i : Fin (n + 1)) :
    UnipotentCohomologyStatements.prefixProduct (fun j => (γ j : G)) i = ((UnipotentCohomologyStatements.prefixProduct γ i : H) : G) := by
  induction i using Fin.induction with
  | zero => rw [LatticeCoordinateStatements.hprd_zero_eq_one, LatticeCoordinateStatements.hprd_zero_eq_one]; rfl
  | succ i ih => rw [LatticeCoordinateStatements.hprd_succ_eq_castSucc_mul, LatticeCoordinateStatements.hprd_succ_eq_castSucc_mul, ih, Subgroup.coe_mul]

theorem contract_coe {G : Type} [Group G] (H : Subgroup G) {n : ℕ} (γ : Fin (n + 1) → H) (j : Fin (n + 1)) :
    (fun i => ((Fin.contractNth j (· * ·) γ i : H) : G)) = Fin.contractNth j (· * ·) (fun i => (γ i : G)) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.contractNth_apply_of_eq _ _ _ _ h, Subgroup.coe_mul]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]

theorem inv_eval {G X : Type} [Group G] [AddCommGroup X] (H : Subgroup G) {n : ℕ} (w : (Fin (n + 1) → G) → X)
    (hw : IsLeftInvariantCochain H w) (y : Fin (n + 1) → G) (hy : y 0 ∈ H) : w y = w (UnipotentCohomologyStatements.prefixProduct (IntegralDuality.quot y)) := by
  rw [← hw (y 0) hy (UnipotentCohomologyStatements.prefixProduct (IntegralDuality.quot y))]
  congr 1
  funext i
  exact (mul_hprd_quot y i).symm

theorem sign_smul {Λ X : Type} [CommRing Λ] [AddCommGroup X] [Module Λ X] (n : ℕ) (v : X) :
    ((-1 : ℤ) ^ n) • v = ((-1 : Λ) ^ n) • v := by
  rw [← Int.cast_smul_eq_zsmul Λ]
  push_cast
  rfl

theorem chain {G Λ X : Type} [Group G] [CommRing Λ] [AddCommGroup X] [Module Λ X] (H : Subgroup G) (b : ℕ)
    (w : (Fin (b + 1) → G) → X) (hw : IsLeftInvariantCochain H w) :
    LatticeCoordinateStatements.inhomogeneousRestriction H (IntegralDuality.alternatingFaceSum (b + 1) w) =
      (inhomogeneousCochains.d (Rep.trivial Λ H X) b).hom (LatticeCoordinateStatements.inhomogeneousRestriction H w) := by
  funext γ
  rw [inhomogeneousCochains.d_hom_apply]
  unfold LatticeCoordinateStatements.inhomogeneousRestriction
  rw [IntegralDuality.alternatingFaceSum, Fin.sum_univ_succ]
  congr 1
  · show _ = w (UnipotentCohomologyStatements.prefixProduct fun i => ((γ i.succ : H) : G))
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    rw [inv_eval H w hw]
    · congr 2
      funext i
      simp only [IntegralDuality.quot]
      rw [Fin.succ_castSucc, LatticeCoordinateStatements.hprd_succ_eq_castSucc_mul (fun j => (γ j : G)) i.succ, inv_mul_cancel_left]
    · rw [LatticeCoordinateStatements.hprd_succ_eq_castSucc_mul, Fin.castSucc_zero, LatticeCoordinateStatements.hprd_zero_eq_one, one_mul]
      exact (γ 0).2
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, sign_smul (Λ := Λ)]
    congr 1
    rw [inv_eval H w hw]
    · rw [IntegralDuality.quot_face (UnipotentCohomologyStatements.prefixProduct fun i => (γ i : G)) j, quot_hprd, ← contract_coe H γ j]
    · rw [Fin.succ_succAbove_zero, LatticeCoordinateStatements.hprd_zero_eq_one]
      exact H.one_mem

end chn
section retr
variable {G : Type} [Group G] (H : Subgroup G)

def sRep (g : G) : G := if g ∈ H then 1 else (Quotient.mk (QuotientGroup.rightRel H) g).out

theorem sRep_mem (g : G) : g * (sRep H g)⁻¹ ∈ H := by
  unfold sRep
  split_ifs with h
  · simpa using h
  · have := Quotient.mk_out (s := QuotientGroup.rightRel H) g
    rw [QuotientGroup.rightRel_apply] at this
    exact this

theorem sRep_mul {u : G} (hu : u ∈ H) (g : G) : sRep H (u * g) = sRep H g := by
  unfold sRep
  by_cases h : g ∈ H
  · rw [if_pos h, if_pos (H.mul_mem hu h)]
  · have h' : u * g ∉ H := fun h2 => h (by simpa using H.mul_mem (H.inv_mem hu) h2)
    rw [if_neg h, if_neg h']
    congr 1
    apply Quotient.sound
    show (QuotientGroup.rightRel H) (u * g) g
    rw [QuotientGroup.rightRel_apply]
    simpa using H.inv_mem hu

def retr (g : G) : H := ⟨g * (sRep H g)⁻¹, sRep_mem H g⟩

theorem retr_mul {u : G} (hu : u ∈ H) (g : G) : retr H (u * g) = ⟨u, hu⟩ * retr H g :=
  Subtype.ext (by simp only [retr, sRep_mul H hu, Subgroup.coe_mul, mul_assoc])

theorem retr_mem {g : G} (hg : g ∈ H) : retr H g = ⟨g, hg⟩ := Subtype.ext (by simp [retr, sRep, hg])

end retr
section ext
variable {G X : Type} [Group G] [AddCommGroup X] (H : Subgroup G)

def extC {b : ℕ} (c : (Fin b → H) → X) (x : Fin (b + 1) → G) : X := c (IntegralDuality.quot fun i => retr H (x i))

theorem extC_inv {b : ℕ} (c : (Fin b → H) → X) : IsLeftInvariantCochain H (extC H c) := by
  intro u hu g
  unfold extC
  congr 1
  funext i
  simp only [IntegralDuality.quot, retr_mul H hu, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem extC_res {b : ℕ} (c : (Fin b → H) → X) : LatticeCoordinateStatements.inhomogeneousRestriction H (extC H c) = c := by
  funext γ
  unfold LatticeCoordinateStatements.inhomogeneousRestriction extC
  have h : (fun i => retr H (UnipotentCohomologyStatements.prefixProduct (fun j => (γ j : G)) i)) = UnipotentCohomologyStatements.prefixProduct γ := by
    funext i
    rw [hprd_coe_subgroup H γ i, retr_mem H (UnipotentCohomologyStatements.prefixProduct γ i).2]
  rw [h, quot_hprd]

end ext
section cocy
variable {G X : Type} [Group G] [AddCommGroup X] (H : Subgroup G) {Λ : Type} [CommRing Λ] [Module Λ X]

theorem mem_all₂ {Γ Y : Type} [Group Γ] [MulAction Γ Y] (A : Set Y) : (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y).mem A := trivial

theorem mem_fr_all {Γ Y : Type} [Group Γ] [MulAction Γ Y] (A : Set (Γ × Y)) : (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y).fr.mem A := trivial

theorem homog_triv (n : ℕ) (c : (Fin n → H) → X) (y : Fin (n + 1) → H × Unit) :
    (IntegralDuality.homog (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H Unit) (Rep.trivial Λ H X) n c).1 y = c (IntegralDuality.quot fun i => (y i).1) := by
  rw [IntegralDuality.homog_val, if_pos (mem_fr_all _)]
  rfl

theorem altS_extC_eq_zero_of_isCoc {b : ℕ} (c : (Fin b → H) → X) (hc : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H X) b c) :
    IntegralDuality.alternatingFaceSum (b + 1) (extC H c) = 0 := by
  funext x
  have h := congrArg (fun f => f.1 (fun i => (retr H (x i), ())))
    (IntegralDuality.homog_d (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H Unit) (Rep.trivial Λ H X) b c)
  simp only at h
  rw [IntegralDuality.dCo_val, if_pos (mem_fr_all _), homog_triv] at h
  unfold ArithmeticGroupCohomology.IsCoc at hc
  rw [hc, Pi.zero_apply] at h
  rw [Pi.zero_apply]
  refine Eq.trans ?_ h
  unfold IntegralDuality.alternatingFaceSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homog_triv]
  rfl

end cocy
end HomogeneousCocycleExtension
end Classicality
end
end
section

open scoped Classical
open Matrix

noncomputable section
namespace Classicality
namespace PadicMatrixRationalApproximation

variable {p : ℕ} [Fact p.Prime]

theorem coe_toZp {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ((LatticeCoordinateStatements.toPadicInt₂ x : ℤ_[p]) : ℚ_[p]) = x := by
  show (if ‖x‖ ≤ 1 then x else 0) = x
  rw [if_pos h]

theorem toZp_one_eq_one : LatticeCoordinateStatements.toPadicInt₂ (1 : ℚ_[p]) = 1 := Subtype.ext (coe_toZp (by simp))

theorem toZp_zero_eq_zero : LatticeCoordinateStatements.toPadicInt₂ (0 : ℚ_[p]) = 0 := Subtype.ext (coe_toZp (by simp))

theorem toZp_add_of_norm_le_one {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    LatticeCoordinateStatements.toPadicInt₂ (x + y) = LatticeCoordinateStatements.toPadicInt₂ x + LatticeCoordinateStatements.toPadicInt₂ y := by
  have hxy : ‖x + y‖ ≤ 1 := (Padic.nonarchimedean x y).trans (max_le hx hy)
  apply Subtype.ext
  rw [PadicInt.coe_add, coe_toZp hx, coe_toZp hy, coe_toZp hxy]

theorem red_congr (k : ℕ) {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :
    PadicInt.toZModPow (k + 1) (LatticeCoordinateStatements.toPadicInt₂ x) = PadicInt.toZModPow (k + 1) (LatticeCoordinateStatements.toPadicInt₂ y) := by
  have hn : ‖LatticeCoordinateStatements.toPadicInt₂ x - LatticeCoordinateStatements.toPadicInt₂ y‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, coe_toZp hx, coe_toZp hy]
    exact hxy
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero] at hn
  exact hn

theorem sum_le_one {ι : Type} (s : Finset ι) (f : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ 1) (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb))
    (by simp) h

theorem den_coprime (r : ℚ) (h : ‖(r : ℚ_[p])‖ ≤ 1) : r.den.Coprime p := by
  apply Nat.Coprime.symm
  apply (Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) _).resolve_right
  rw [← Int.natCast_dvd_natCast, ← PadicInt.norm_int_lt_one_iff_dvd, not_lt]
  apply ge_of_eq
  rw [← PadicInt.isUnit_iff]
  simpa using PadicInt.isUnit_den r h

theorem contract {ρ : ℕ} (D : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (δ : ℝ) (hD : ∀ i j, ‖(D - 1) i j‖ ≤ δ)
    (hδ : (ρ : ℝ) * δ < 1) (z : Fin ρ → ℚ_[p]) (r : ℝ) (hz : ∀ i, ‖(D *ᵥ z) i‖ ≤ r) : ∀ i, ‖z i‖ ≤ r := by
  by_contra hc
  simp only [not_forall, not_le] at hc
  obtain ⟨i1, hi1⟩ := hc
  have : Nonempty (Fin ρ) := ⟨i1⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖z i‖)
  set m := ‖z i0‖ with hm
  have hmr : r < m := hi1.trans_le (hi0 i1)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hz i0)
  have hm0 : 0 < m := hr0.trans_lt hmr
  have hE : ‖((D - 1) *ᵥ z) i0‖ ≤ (ρ : ℝ) * δ * m := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ l ∈ (Finset.univ : Finset (Fin ρ)), ‖(D - 1) i0 l * z l‖ ≤ δ * m := by
      intro l _
      rw [norm_mul]
      exact mul_le_mul (hD i0 l) (hi0 l) (norm_nonneg _) ((norm_nonneg _).trans (hD i0 l))
    refine (Finset.sum_le_sum this).trans ?_
    simp [mul_assoc]
  have hsplit : z i0 = (D *ᵥ z) i0 + -(((D - 1) *ᵥ z) i0) := by
    simp [Matrix.sub_mulVec]
  have h1 : ‖(D *ᵥ z) i0 + -(((D - 1) *ᵥ z) i0)‖ ≤ max r ((ρ : ℝ) * δ * m) :=
    (Padic.nonarchimedean _ _).trans (max_le_max (hz i0) (by rw [norm_neg]; exact hE))
  rw [← hsplit, ← hm] at h1
  have h2 : (ρ : ℝ) * δ * m < m := by nlinarith
  rcases le_max_iff.mp h1 with h | h <;> linarith

theorem approx {ρ : ℕ} (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (hB : IsUnit B.det) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : Matrix (Fin ρ) (Fin ρ) ℚ, ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ := by
  set S : ℝ := ∑ i, ∑ l, ‖B i l‖ + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ ∑ i, ∑ l, ‖B i l‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
    linarith
  have hε : 0 < δ / S := div_pos hδ (by linarith)
  choose r hr using fun l j => Padic.rat_dense (p := p) (B⁻¹ l j) hε
  refine ⟨Matrix.of r, fun i j => ?_⟩
  have hinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have heq : B * (Matrix.of r).map (fun q : ℚ => (q : ℚ_[p])) - 1 =
      B * ((Matrix.of r).map (fun q : ℚ => (q : ℚ_[p])) - B⁻¹) := by
    rw [Matrix.mul_sub, hinv]
  rw [heq, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hl : ∀ l ∈ (Finset.univ : Finset (Fin ρ)),
      ‖B i l * ((Matrix.of r).map (fun q : ℚ => (q : ℚ_[p])) - B⁻¹) l j‖ ≤ ‖B i l‖ * (δ / S) := by
    intro l _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, norm_sub_rev]
    exact (hr l j).le
  refine (Finset.sum_le_sum hl).trans ?_
  rw [← Finset.sum_mul]
  have hrow : ∑ l, ‖B i l‖ ≤ S := by
    have : ∑ l, ‖B i l‖ ≤ ∑ i, ∑ l, ‖B i l‖ :=
      Finset.single_le_sum (f := fun i => ∑ l, ‖B i l‖)
        (fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  calc (∑ l, ‖B i l‖) * (δ / S) ≤ S * (δ / S) := mul_le_mul_of_nonneg_right hrow hε.le
    _ = δ := by field_simp

end PadicMatrixRationalApproximation
end Classicality
end
end
section

open scoped Classical
open Matrix

noncomputable section
namespace Classicality
namespace LatticeCoordinateHom

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ}

def coord (e : Multiplicative (Fin ρ → ℚ) ≃* G) (u : G) : Fin ρ → ℚ := Multiplicative.toAdd (e.symm u)

def ratVectorToPadic (v : Fin ρ → ℚ) : Fin ρ → ℚ_[p] := fun i => (v i : ℚ_[p])

theorem coord_mul (e : Multiplicative (Fin ρ → ℚ) ≃* G) (u v : G) : coord e (u * v) = coord e u + coord e v := by
  simp [coord]

theorem coord_apply (e : Multiplicative (Fin ρ → ℚ) ≃* G) (x : Fin ρ → ℚ) :
    coord e (e (Multiplicative.ofAdd x)) = x := by
  simp [coord]

theorem y_eq (e : Multiplicative (Fin ρ → ℚ) ≃* G) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Y : G → Fin ρ → ℚ_[p])
    (hY : ∀ x, Y (e (Multiplicative.ofAdd x)) = B *ᵥ fun i => (x i : ℚ_[p])) (u : G) :
    Y u = B *ᵥ ratVectorToPadic (coord e u) := by
  have := hY (coord e u)
  simp only [coord, ofAdd_toAdd, MulEquiv.apply_symm_apply] at this
  exact this

theorem ratVectorToPadic_add (v w : Fin ρ → ℚ) : (ratVectorToPadic (v + w) : Fin ρ → ℚ_[p]) = ratVectorToPadic v + ratVectorToPadic w := by
  funext i; simp [ratVectorToPadic]

theorem ratVectorToPadic_mulVec (C : Matrix (Fin ρ) (Fin ρ) ℚ) (v : Fin ρ → ℚ) :
    (ratVectorToPadic (C *ᵥ v) : Fin ρ → ℚ_[p]) = C.map (fun q : ℚ => (q : ℚ_[p])) *ᵥ ratVectorToPadic v := by
  funext i
  simp [ratVectorToPadic, Matrix.mulVec, dotProduct]

def intSub (Y : G → Fin ρ → ℚ_[p]) (hmul : ∀ u v, Y (u * v) = Y u + Y v) : Subgroup G where
  carrier := {u | UnipotentCohomologyStatements.HasIntegralCoordinates (Y u)}
  mul_mem' := by
    intro a b ha hb i
    show ‖Y (a * b) i‖ ≤ 1
    rw [hmul, Pi.add_apply]
    exact (Padic.nonarchimedean _ _).trans (max_le (ha i) (hb i))
  one_mem' := by
    intro i
    have h1 : Y 1 = 0 := by
      have := hmul 1 1
      rw [one_mul] at this
      exact (left_eq_add.mp this)
    show ‖Y 1 i‖ ≤ 1
    simp [h1]
  inv_mem' := by
    intro a ha i
    have h1 : Y a⁻¹ = - Y a := by
      have h0 := hmul 1 1
      rw [one_mul] at h0
      have h2 := hmul a⁻¹ a
      rw [inv_mul_cancel, left_eq_add.mp h0] at h2
      exact eq_neg_of_add_eq_zero_left h2.symm
    show ‖Y a⁻¹ i‖ ≤ 1
    rw [h1, Pi.neg_apply, norm_neg]
    exact ha i

theorem mem_intSub (Y : G → Fin ρ → ℚ_[p]) (hmul : ∀ u v, Y (u * v) = Y u + Y v) (u : G) :
    u ∈ intSub Y hmul ↔ UnipotentCohomologyStatements.HasIntegralCoordinates (Y u) := Iff.rfl

def phiHom (e : Multiplicative (Fin ρ → ℚ) ≃* G) (C : Matrix (Fin ρ) (Fin ρ) ℚ) :
    Multiplicative (Fin ρ → ℤ) →* G where
  toFun n := e (Multiplicative.ofAdd (C *ᵥ fun i => ((Multiplicative.toAdd n i : ℤ) : ℚ)))
  map_one' := by
    show e (Multiplicative.ofAdd (C *ᵥ fun i => ((Multiplicative.toAdd (1 : Multiplicative (Fin ρ → ℤ)) i : ℤ) : ℚ))) = 1
    rw [show (fun i => ((Multiplicative.toAdd (1 : Multiplicative (Fin ρ → ℤ)) i : ℤ) : ℚ)) = 0 by funext i; simp]
    simp
  map_mul' := by
    intro a b
    rw [← map_mul, ← ofAdd_add, ← Matrix.mulVec_add]
    congr 3
    funext i
    simp

theorem coord_phi (e : Multiplicative (Fin ρ → ℚ) ≃* G) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (n) :
    coord e (phiHom e C n) = C *ᵥ fun i => ((Multiplicative.toAdd n i : ℤ) : ℚ) := coord_apply e _

end LatticeCoordinateHom
end Classicality
end
end
section

open scoped Classical
open Matrix

noncomputable section
namespace Classicality
namespace IntegerLatticeBasis
open LatticeCoordinateHom

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ}

def intVectorToRat (n : Multiplicative (Fin ρ → ℤ)) : Fin ρ → ℚ := fun i => ((Multiplicative.toAdd n i : ℤ) : ℚ)

theorem y_phi (e : Multiplicative (Fin ρ → ℚ) ≃* G) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Y : G → Fin ρ → ℚ_[p])
    (hY : ∀ x, Y (e (Multiplicative.ofAdd x)) = B *ᵥ fun i => (x i : ℚ_[p])) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (n) :
    Y (phiHom e C n) = (B * C.map (fun q : ℚ => (q : ℚ_[p]))) *ᵥ ratVectorToPadic (intVectorToRat n) := by
  rw [y_eq e B Y hY, coord_phi, ratVectorToPadic_mulVec, Matrix.mulVec_mulVec]
  rfl

theorem key_bound (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (δ : ℝ)
    (hD : ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ) (hδ : (ρ : ℝ) * δ < 1)
    (v : Fin ρ → ℚ) (r : ℝ) (h : ∀ i, ‖(B *ᵥ ratVectorToPadic (C *ᵥ v)) i‖ ≤ r) : ∀ i, ‖((v i : ℚ) : ℚ_[p])‖ ≤ r := by
  rw [ratVectorToPadic_mulVec, Matrix.mulVec_mulVec] at h
  exact PadicMatrixRationalApproximation.contract _ δ hD hδ (ratVectorToPadic v) r h

theorem mulVec_inj (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (δ : ℝ)
    (hD : ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ) (hδ : (ρ : ℝ) * δ < 1)
    (v : Fin ρ → ℚ) (hv : C *ᵥ v = 0) : v = 0 := by
  have h := key_bound B C δ hD hδ v 0 (by
    intro i
    rw [hv, show (ratVectorToPadic (0 : Fin ρ → ℚ) : Fin ρ → ℚ_[p]) = 0 by funext j; simp [ratVectorToPadic]]
    simp)
  funext i
  have := norm_le_zero_iff.mp (h i)
  simpa using this

theorem entry_le (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (δ : ℝ)
    (hD : ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ) (hδ1 : δ ≤ 1) (i j : Fin ρ) :
    ‖(B * C.map (fun q : ℚ => (q : ℚ_[p]))) i j‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) i j‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have := Padic.nonarchimedean ((B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j) ((1 : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) i j)
  rw [Matrix.sub_apply, sub_add_cancel] at this
  exact this.trans (max_le ((hD i j).trans hδ1) h1)

theorem phi_mem (e : Multiplicative (Fin ρ → ℚ) ≃* G) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Y : G → Fin ρ → ℚ_[p])
    (hY : ∀ x, Y (e (Multiplicative.ofAdd x)) = B *ᵥ fun i => (x i : ℚ_[p])) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (δ : ℝ)
    (hD : ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ) (hδ1 : δ ≤ 1) (n) :
    UnipotentCohomologyStatements.HasIntegralCoordinates (Y (phiHom e C n)) := by
  intro j
  rw [y_phi e B Y hY]
  simp only [Matrix.mulVec, dotProduct]
  apply PadicMatrixRationalApproximation.sum_le_one
  intro l _
  rw [norm_mul]
  refine mul_le_one₀ (entry_le B C δ hD hδ1 j l) (norm_nonneg _) ?_
  simp only [ratVectorToPadic, intVectorToRat, Rat.cast_intCast]
  exact Padic.norm_int_le_one _

theorem phi_basis (k : ℕ) (e : Multiplicative (Fin ρ → ℚ) ≃* G) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p])
    (Y : G → Fin ρ → ℚ_[p]) (hY : ∀ x, Y (e (Multiplicative.ofAdd x)) = B *ᵥ fun i => (x i : ℚ_[p]))
    (C : Matrix (Fin ρ) (Fin ρ) ℚ) (δ : ℝ) (hD : ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ)
    (hδ1 : δ ≤ 1) (hδp : δ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (i : Fin ρ) :
    LatticeCoordinateStatements.yCoord p k Y (phiHom e C (Multiplicative.ofAdd (Pi.single i 1))) = Pi.single i 1 := by
  funext j
  unfold LatticeCoordinateStatements.yCoord
  rw [y_phi e B Y hY]
  have hcol : ((B * C.map (fun q : ℚ => (q : ℚ_[p]))) *ᵥ ratVectorToPadic (intVectorToRat (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))) j =
      (B * C.map (fun q : ℚ => (q : ℚ_[p]))) j i := by
    simp only [Matrix.mulVec, dotProduct, ratVectorToPadic, intVectorToRat, toAdd_ofAdd, Pi.single_apply]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have h1 : ‖(1 : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) j i‖ ≤ 1 := by
    by_cases hij : j = i <;> simp [Matrix.one_apply, hij]
  have hsub : ‖(B * C.map (fun q : ℚ => (q : ℚ_[p]))) j i - (1 : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) j i‖ ≤
      (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [← Matrix.sub_apply]; exact (hD j i).trans hδp
  rw [hcol, PadicMatrixRationalApproximation.red_congr k (entry_le B C δ hD hδ1 j i) h1 hsub]
  by_cases hji : j = i
  · subst hji; simp [PadicMatrixRationalApproximation.toZp_one_eq_one]
  · simp [hji, PadicMatrixRationalApproximation.toZp_zero_eq_zero]

end IntegerLatticeBasis
end Classicality
end
end
section

open scoped Classical
open Matrix

noncomputable section
namespace Classicality
namespace CoordinateInjectivityRoots
open LatticeCoordinateHom IntegerLatticeBasis

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ}

theorem coord_inj (e : Multiplicative (Fin ρ → ℚ) ≃* G) {u v : G} (h : coord e u = coord e v) : u = v :=
  e.symm.injective (Multiplicative.toAdd.injective h)

theorem coord_pow (e : Multiplicative (Fin ρ → ℚ) ≃* G) (u : G) (n : ℕ) : coord e (u ^ n) = n • coord e u := by
  simp [coord]

theorem root_mem (e : Multiplicative (Fin ρ → ℚ) ≃* G) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Y : G → Fin ρ → ℚ_[p])
    (hY : ∀ x, Y (e (Multiplicative.ofAdd x)) = B *ᵥ fun i => (x i : ℚ_[p])) (C : Matrix (Fin ρ) (Fin ρ) ℚ) (δ : ℝ)
    (hD : ∀ i j, ‖(B * C.map (fun q : ℚ => (q : ℚ_[p])) - 1) i j‖ ≤ δ) (hδ : (ρ : ℝ) * δ < 1)
    (a : G) (ha : UnipotentCohomologyStatements.HasIntegralCoordinates (Y a)) : ∃ n : ℕ, n.Coprime p ∧ a ^ n ∈ (phiHom e C).range := by
  have hdet : C.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (mulVec_inj B C δ hD hδ v hv)
  have hCz : C *ᵥ (C⁻¹ *ᵥ coord e a) = coord e a := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  set z := C⁻¹ *ᵥ coord e a with hz
  have hzi : ∀ i, ‖((z i : ℚ) : ℚ_[p])‖ ≤ 1 :=
    key_bound B C δ hD hδ z 1 (by rw [hCz, ← y_eq e B Y hY]; exact ha)
  refine ⟨∏ i, (z i).den, Nat.Coprime.prod_left (fun i _ => PadicMatrixRationalApproximation.den_coprime _ (hzi i)), ?_⟩
  refine ⟨Multiplicative.ofAdd (fun i => ((∏ j ∈ Finset.univ.erase i, (z j).den : ℕ) : ℤ) * (z i).num), ?_⟩
  apply coord_inj e
  rw [coord_phi, coord_pow, ← hCz, ← Matrix.mulVec_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ← Finset.mul_prod_erase Finset.univ (fun j => (z j).den) (Finset.mem_univ i)]
  simp only [toAdd_ofAdd]
  push_cast
  rw [← Rat.mul_den_eq_num (z i)]
  ring

end CoordinateInjectivityRoots
end Classicality
end
end
section

open scoped Classical
open Matrix

noncomputable section
namespace Classicality
namespace LatticeApproximationConstant
open LatticeCoordinateHom IntegerLatticeBasis CoordinateInjectivityRoots

theorem delta_facts (p ρ k : ℕ) [Fact p.Prime] :
    let δ : ℝ := (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / ((ρ : ℝ) + 1)
    0 < δ ∧ δ ≤ 1 ∧ δ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ∧ (ρ : ℝ) * δ < 1 := by
  intro δ
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 < (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos (by linarith) _
  have hw1 : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hp (by omega)
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hδp : δ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := div_le_self hw0.le (by linarith)
  refine ⟨div_pos hw0 (by linarith), hδp.trans hw1, hδp, ?_⟩
  show (ρ : ℝ) * ((p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / ((ρ : ℝ) + 1)) < 1
  rw [mul_div_assoc', div_lt_one (by linarith)]
  nlinarith

end LatticeApproximationConstant

open LatticeCoordinateHom IntegerLatticeBasis CoordinateInjectivityRoots in

theorem LatticeCoordinateStatements.lat_holds : LatticeCoordinateStatements.T.Lat := by
  intro p _ G _ ρ Y k h
  obtain ⟨e, B, hB, hY⟩ := h
  have hmul : ∀ u v, Y (u * v) = Y u + Y v := by
    intro u v
    rw [y_eq e B Y hY u, y_eq e B Y hY v, y_eq e B Y hY (u * v), coord_mul, ratVectorToPadic_add, Matrix.mulVec_add]
  obtain ⟨hδ0, hδ1, hδp, hρδ⟩ := LatticeApproximationConstant.delta_facts p ρ k
  obtain ⟨C, hC⟩ := PadicMatrixRationalApproximation.approx B hB _ hδ0
  have hinj : Function.Injective (phiHom e C) := by
    intro a b hab
    have h2 := congrArg (coord e) hab
    rw [coord_phi, coord_phi] at h2
    have h3 := mulVec_inj B C _ hC hρδ ((fun i => ((Multiplicative.toAdd a i : ℤ) : ℚ)) -
      (fun i => ((Multiplicative.toAdd b i : ℤ) : ℚ))) (by rw [Matrix.mulVec_sub, h2, sub_self])
    apply Multiplicative.toAdd.injective
    funext i
    have := congr_fun h3 i
    simpa [sub_eq_zero] using this
  refine ⟨intSub Y hmul, mem_intSub Y hmul, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine ⟨coord_inj e (by rw [coord_mul, coord_mul, add_comm]), ?_⟩
    funext i
    simp only [LatticeCoordinateStatements.yCoord, hmul, Pi.add_apply]
    rw [PadicMatrixRationalApproximation.toZp_add_of_norm_le_one (ha i) (hb i), map_add]
  · intro a ha n hn han
    apply coord_inj e
    have h1 := congrArg (coord e) han
    rw [coord_pow] at h1
    have h0 : coord e (1 : G) = 0 := by simp [coord]
    rw [h0] at h1 ⊢
    funext i
    have := congr_fun h1 i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · omega
    · exact h
  · refine ⟨(phiHom e C).range, ?_, ⟨ρ, MonoidHom.ofInjective hinj, Pi.basisFun _ _, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact phi_mem e B Y hY C _ hC hδ1 n
    · intro i
      rw [Pi.basisFun_apply, MonoidHom.ofInjective_apply, phi_basis k e B Y hY C _ hC hδ1 hδp i]
    · intro a ha
      exact root_mem e B Y hY C _ hC hρδ a ha

end Classicality

end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace RetractionHomotopyAlternating
open UnipotentCohomologyStatements LatticeCoordinateStatements InvariantAlternatingCochains HomogeneousCocycleExtension
section htps
variable {G X : Type} [Group G] [AddCommGroup X] (H : Subgroup G) (Λ : Type) [CommRing Λ] [Module Λ X]

def identityMorphism : IntegralDuality.Mor (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily H G) where
  φ := MonoidHom.id H
  ψ := id
  eqv _ _ := rfl
  hA _ _ := trivial
  hB _ _ h := h

def mRet : IntegralDuality.Mor (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily H G) where
  φ := MonoidHom.id H
  ψ g := (retr H g : G)
  eqv γ y := by
    show ((retr H ((γ : G) * y)) : G) = (γ : G) * (retr H y : G)
    rw [retr_mul H γ.2 y]
    rfl
  hA _ _ := trivial
  hB _ _ h := h

def fCoch {n : ℕ} (w : (Fin (n + 1) → G) → X) (hw : IsLeftInvariantCochain H w) :
    IntegralDuality.coch (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily H G) (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily H G) (Rep.trivial Λ H X) n :=
  ⟨w, fun γ y => hw γ γ.2 y, fun y h => (h.resolve_left (not_not.2 trivial)).elim⟩

include Λ in
theorem coboundary_of_cocycle_of_res_eq_zero (hE : IntegralDuality.Elem) (hHt : IntegralDuality.ContiguousMapsAgree) (b : ℕ) (w : (Fin (b + 1 + 1) → G) → X) (hw : IsLeftInvariantCochain H w)
    (hc : IntegralDuality.alternatingFaceSum (b + 1 + 1) w = 0) (hr : LatticeCoordinateStatements.inhomogeneousRestriction H w = 0) : IsInvariantCoboundary H (b + 1) w := by
  have hdf : IntegralDuality.dCo _ _ _ (b + 1) (fCoch H Λ w hw) = 0 :=
    Subtype.ext (funext fun y => by rw [IntegralDuality.dCo_val, if_pos (mem_all₂ _)]; exact congrFun hc y)
  obtain ⟨x, hx⟩ := ((hE.1 H G Λ _ _ (Rep.trivial Λ H X) (b + 1)).1 (fCoch H Λ w hw)).1 hdf
  have h1 := hE.2 H H G G Λ _ _ _ _ (Rep.trivial Λ H X) (Rep.trivial Λ H X) (identityMorphism H) (𝟙 _) (b + 1) _ x hx
  have h2 := hE.2 H H G G Λ _ _ _ _ (Rep.trivial Λ H X) (Rep.trivial Λ H X) (mRet H) (𝟙 _) (b + 1) _ x hx
  have e1 : (identityMorphism H).pull (𝟙 _) (b + 1) (fCoch H Λ w hw) = fCoch H Λ w hw :=
    Subtype.ext (funext fun y => by rw [IntegralDuality.Mor.pull_val, if_pos (mem_all₂ _)]; rfl)
  have e2 : (mRet H).pull (𝟙 _) (b + 1) (fCoch H Λ w hw) = 0 := by
    refine Subtype.ext (funext fun y => ?_)
    rw [IntegralDuality.Mor.pull_val, if_pos (mem_all₂ _)]
    show w (fun i => (retr H (y i) : G)) = 0
    rw [inv_eval H w hw _ (retr H (y 0)).2]
    have e3 : IntegralDuality.quot (fun i => (retr H (y i) : G)) = fun i => ((IntegralDuality.quot (fun i => retr H (y i)) i : H) : G) := by
      funext i; simp [IntegralDuality.quot]
    rw [e3]
    exact congrFun hr _
  have e4 := hHt H H G G Λ _ _ _ _ (Rep.trivial Λ H X) (Rep.trivial Λ H X) (identityMorphism H) (𝟙 _) (mRet H) (𝟙 _) rfl
    (fun _ => rfl) (fun _ _ => trivial) (fun _ _ h => h) (b + 1) x
  have h3 := ((hE.1 H G Λ _ _ (Rep.trivial Λ H X) (b + 1)).2.2.1 _ _ _ _ h1 h2).1.1 e4
  obtain ⟨g, hg⟩ := h3
  refine ⟨g.1, fun u hu y => g.2.1 ⟨u, hu⟩ y, ?_⟩
  funext y
  have k0 := congrArg (fun f => f.1 y) hg
  have k1 := congrArg (fun f => f.1 y) e1
  have k2 := congrArg (fun f => f.1 y) e2
  dsimp only at k0 k1 k2
  rw [IntegralDuality.dCo_val, if_pos (mem_all₂ _), Submodule.coe_sub, Pi.sub_apply] at k0
  refine k0.trans ((congrArg₂ (fun s t : X => s - t) k1 k2).trans ?_)
  show w y - 0 = w y
  exact sub_zero _

theorem eq_zero_of_cocycle_of_restriction_eq_zero (w : (Fin 1 → G) → X) (hc : IntegralDuality.alternatingFaceSum 1 w = 0) (hr : LatticeCoordinateStatements.inhomogeneousRestriction H w = 0) : w = 0 := by
  funext g
  have h1 := congrFun hc (Fin.cons 1 g)
  rw [IntegralDuality.alternatingFaceSum_cons] at h1
  have h2 : IntegralDuality.alternatingFaceSum 0 (fun z => w (Fin.cons 1 z)) g =
      w (UnipotentCohomologyStatements.prefixProduct fun j : Fin 0 => ((Fin.elim0 j : H) : G)) := by
    rw [IntegralDuality.alternatingFaceSum, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i, Fin.cons_zero, LatticeCoordinateStatements.hprd_zero_eq_one]
  have h3 : LatticeCoordinateStatements.inhomogeneousRestriction H w Fin.elim0 = 0 := congrFun hr _
  unfold LatticeCoordinateStatements.inhomogeneousRestriction at h3
  rw [h2, h3, sub_zero] at h1
  exact h1

theorem shap_of_elem_of_htp (hE : IntegralDuality.Elem) (hHt : IntegralDuality.ContiguousMapsAgree) : LatticeCoordinateStatements.T.ShapiroHomogeneousCochains := by
  intro G Λ X _ _ _ _ H b
  refine ⟨fun w hw => chain H b w hw, fun c => ⟨extC H c, extC_inv H c, extC_res H c, altS_extC_eq_zero_of_isCoc H c⟩, ?_⟩
  intro w hw hc hr
  cases b with
  | zero => exact eq_zero_of_cocycle_of_restriction_eq_zero H w hc hr
  | succ b => exact coboundary_of_cocycle_of_res_eq_zero H Λ hE hHt b w hw hc hr

end htps

theorem body (hZ : UnipotentCohomologyStatements.T.AntisymmetrizationKillsCoboundaries) (hU : UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique) (hS : LatticeCoordinateStatements.T.ShapiroHomogeneousCochains) (hF : LatticeCoordinateStatements.T.AlternatingFormFormula)
    {p : ℕ} [Fact p.Prime] {G T X : Type} [Group G] [CommRing T] [AddCommGroup X] [Module T X] {ρ : ℕ}
    (a : ℤ_[p] →+* T) (Y : G → Fin ρ → ℚ_[p]) (k : ℕ) (hQ : IsRationalLattice Y) (hk : ∀ v : X, (p : T) ^ k • v = 0)
    (H : Subgroup G) (hH : ∀ u, u ∈ H ↔ HasIntegralCoordinates (Y u)) [Module (ZMod (p ^ (k + 1))) X]
    (hP : WeightedShifting.HasLatticeOfIndexPrimeTo p (ZMod (p ^ (k + 1))) H (yCoord p k Y)) (hMon : WeightedShifting.HasMonomialCohomologyBasis (ZMod (p ^ (k + 1))) H (yCoord p k Y))
    (b : ℕ) :
    (∀ w : (Fin (b + 1) → G) → X, Invt Y w → IntegralDuality.alternatingFaceSum (b + 1) w = 0 → (∃ f, Char a Y w f) ∧ (Char a Y w 0 → Cobd Y b w)) ∧
    ∀ f : Subs ρ b → X, ∃ w : (Fin (b + 1) → G) → X, Invt Y w ∧ IntegralDuality.alternatingFaceSum (b + 1) w = 0 ∧ Char a Y w f := by
  refine ⟨fun w hw hcoc => ?_, fun f => ?_⟩
  · have hwH := (invt_iff Y H hH w).1 hw
    have hcR : ArithmeticGroupCohomology.IsCoc (Rep.trivial (ZMod (p ^ (k + 1))) H X) b (LatticeCoordinateStatements.inhomogeneousRestriction H w) := by
      unfold ArithmeticGroupCohomology.IsCoc
      rw [← (hS G (ZMod (p ^ (k + 1))) X H b).1 w hwH, hcoc]
      rfl
    obtain ⟨f', hf'⟩ := (hMon X b).2 (LatticeCoordinateStatements.inhomogeneousRestriction H w) hcR
    have hch := char_of a Y k H hZ hS hF hQ hk hH w f' hf'
    refine ⟨⟨_, hch⟩, fun h0 => ?_⟩
    have hf0 : (fun I : Subs ρ b => f' (I.1.orderEmbOfFin I.2)) = 0 := by
      apply (hU p G T X ρ a Y k hQ hk b).1
      intro z
      obtain ⟨γ, z', hz', -, hzz⟩ := (hU p G T X ρ a Y k hQ hk b).2 z 0
      rw [← hzz, ← hch γ z' hz', h0 γ z' hz']
      simp [alternatingFormOfCoeffs]
    have hf'0 : ∀ e : Fin b → Fin ρ, StrictMono e → f' e = 0 := by
      intro e he
      have hc : (Finset.univ.image e).card = b := by
        rw [Finset.card_image_of_injective _ he.injective]; simp
      have h1 := congrFun hf0 ⟨_, hc⟩
      simp only [Pi.zero_apply] at h1
      rwa [← Finset.orderEmbOfFin_unique hc (fun x => Finset.mem_image_of_mem e (Finset.mem_univ x)) he] at h1
    have hcf : WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f' = 0 := by
      funext γ
      simp only [WeightedShifting.LatticeMonomialCochains.cf, Pi.zero_apply]
      exact Finset.sum_eq_zero fun e he => by rw [hf'0 e (Finset.mem_filter.1 he).2, smul_zero]
    change ArithmeticGroupCohomology.IsCob (Rep.trivial (ZMod (p ^ (k + 1))) H X) b (LatticeCoordinateStatements.inhomogeneousRestriction H w - WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f') at hf'
    rw [hcf, sub_zero] at hf'
    exact cobd_of Y H hH b w (isInvariantCoboundary_of_isCob hS (ZMod (p ^ (k + 1))) H w hwH hcoc hf')
  · let f' : (Fin b → Fin ρ) → X := fun e => if h : StrictMono e then
      f ⟨Finset.univ.image e, by rw [Finset.card_image_of_injective _ h.injective]; simp⟩ else 0
    have hy : ∀ x ∈ H, ∀ y ∈ H, yCoord p k Y (x * y) = yCoord p k Y x + yCoord p k Y y :=
      fun x hx y hy => (hP.1 x hx y hy).2
    have hcoc := WeightedShifting.LatticeMonomialCochains.isCocycle_monomialCochain H (yCoord p k Y) hy f'
    obtain ⟨w, hwi, hwr, hwc⟩ := (hS G (ZMod (p ^ (k + 1))) X H b).2.1 (WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f')
    have hv : ArithmeticGroupCohomology.IsCob (Rep.trivial (ZMod (p ^ (k + 1))) H X) b
        (LatticeCoordinateStatements.inhomogeneousRestriction H w - WeightedShifting.LatticeMonomialCochains.cf H (yCoord p k Y) f') := by
      rw [hwr, sub_self]; exact isCob_zero _ b
    have hch := char_of a Y k H hZ hS hF hQ hk hH w f' hv
    have hff : (fun I : Subs ρ b => f' (I.1.orderEmbOfFin I.2)) = f := by
      funext I
      simp only [f']
      rw [dif_pos (I.1.orderEmbOfFin I.2).strictMono]
      congr 1
      exact Subtype.ext (Finset.image_orderEmbOfFin_univ I.1 I.2)
    exact ⟨w, (invt_iff Y H hH w).2 hwi, hwc hcoc, hff ▸ hch⟩

theorem altL_of (hZ : UnipotentCohomologyStatements.T.AntisymmetrizationKillsCoboundaries) (hU : UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique) (hL : LatticeCoordinateStatements.T.Lat) (hS : LatticeCoordinateStatements.T.ShapiroHomogeneousCochains)
    (hF : LatticeCoordinateStatements.T.AlternatingFormFormula) : UnipotentCohomologyStatements.T.ShapiroLatticeCohomology := by
  intro p _ G T X _ _ _ _ ρ a Y k hQ hk b
  obtain ⟨H, hH, hP⟩ := hL p G ρ Y k hQ
  have hkk : ∀ v : X, (p ^ (k + 1)) • v = 0 := fun v => by
    rw [← Nat.cast_smul_eq_nsmul T, Nat.cast_pow, pow_succ, mul_comm, mul_smul, hk, smul_zero]
  let _ : Module (ZMod (p ^ (k + 1))) X := AddCommGroup.zmodModule hkk
  have hpz : (p : ZMod (p ^ (k + 1))) ^ (k + 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hMon := WeightedShifting.altCoh_holds G (ZMod (p ^ (k + 1))) p (k + 1) ρ H (LatticeCoordinateStatements.yCoord p k Y) Fact.out hpz hP
  exact RetractionHomotopyAlternating.body hZ hU hS hF a Y k hQ hk H hH hP hMon b

end RetractionHomotopyAlternating
namespace UnipotentCohomologyStatements

theorem altL_holds (hZ : UnipotentCohomologyStatements.T.AntisymmetrizationKillsCoboundaries) (hU : UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique) (hE : IntegralDuality.Elem) (hHt : IntegralDuality.ContiguousMapsAgree) : UnipotentCohomologyStatements.T.ShapiroLatticeCohomology :=
  RetractionHomotopyAlternating.altL_of hZ hU LatticeCoordinateStatements.lat_holds (RetractionHomotopyAlternating.shap_of_elem_of_htp hE hHt) InvariantAlternatingCochains.alternatingFormFormula_holds

end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial CategoryTheory IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarActionMatrixLimit

theorem cone_sq (hL : Classicality.T.TwLaw) {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (b θ : ∀ n, R n)
    (hb : ∀ j, T.KillsCohomology₂ U j b) (q : ℕ) (x : (T.cone θ).L U q) : (b * b) • x = 0 := by
  have h := hL R U
  obtain ⟨-, -, -, hk, hc, -⟩ := h
  obtain ⟨-, -, -, -, -, h0, hs, -⟩ := hc T θ
  cases q with
  | zero => rw [mul_smul, hk _ 0 b (h0 b (hb 0)) x, smul_zero]
  | succ j => exact hk _ (j + 1) _ (hs j b b (hb j) (hb (j + 1))) x

theorem mem_of_kill {T : Type} [CommRing T] (z : Ideal T) (hz : z.IsPrime) (M : Type) [AddCommGroup M] [Module T M]
    (hn : ¬ ZeroAt z M) (b : T) (hb : ∀ x : M, (b * b) • x = 0) : b ∈ z := by
  by_contra h
  exact hn fun x => ⟨b * b, fun hm => h ((hz.mem_or_mem hm).elim id id), hb x⟩



section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

def toS (f : Ind P F M) : IndS P F M := f

theorem smul_C (r : R) (f : Ind P F M) : toS P F M ((C r : MvPolynomial σ R) • f) = r • toS P F M f := by
  show indA P F M (C r) (toS P F M f) = r • toS P F M f
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

theorem cen_act (γ : Γ) (hk : P.ι γ ∈ P.K) (hc : ∀ g, Commute (P.ι γ) g) (f : Ind P F M) (g : 𝒢) :
    (toS P F M f).1 (P.ι γ⁻¹ * g) = fm F (M.act ⟨P.ι γ, P.le _ hk⟩) ((toS P F M f).1 g) := by
  have h := (toS P F M f).2 (P.ι γ) hk (g * (P.ι γ)⁻¹)
  rw [inv_mul_cancel_right] at h
  rw [h, map_inv, (hc g).inv_left.eq]

theorem rho_scal (γ : Γ) (hk : P.ι γ ∈ P.K) (hc : ∀ g, Commute (P.ι γ) g) (c : R) (s : A →+* R)
    (hsm : ∀ (a : A) v, fm F (a • LinearMap.id : M.X →ₗ[A] M.X) v = s a • v)
    (hop : ∀ v : (F.obj (ModuleCat.of A M.X)).V, c • (F.obj (ModuleCat.of A M.X)).ρ γ v = v)
    (lam : A) (hl : ∀ v, M.act ⟨P.ι γ, P.le _ hk⟩ v = lam • v) (f : (indRep P F M).V) :
    (C c : MvPolynomial σ R) • (indRep P F M).ρ γ f = (C (s lam) : MvPolynomial σ R) • f := by
  apply Subtype.ext
  funext g
  have h1 := congrArg (fun x : IndS P F M => x.1 g) (smul_C P F M c ((indRep P F M).ρ γ f))
  have h2 := congrArg (fun x : IndS P F M => x.1 g) (smul_C P F M (s lam) f)
  refine h1.trans (Eq.trans ?_ h2.symm)
  show c • (F.obj (ModuleCat.of A M.X)).ρ γ ((toS P F M f).1 (P.ι γ⁻¹ * g)) = s lam • (toS P F M f).1 g
  rw [cen_act P F M γ hk hc f g]
  have e : M.act ⟨P.ι γ, P.le _ hk⟩ = lam • LinearMap.id := LinearMap.ext hl
  rw [e, hsm, map_smul, smul_comm, hop]

end

theorem kil_cR_sub_cA_of_acts_as_scalar (hG : UnipotentCohomologyStatements.T.CentralElementActsTrivially) {p : ℕ} [Fact p.Prime] {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢]
    [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
    (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (γ : ℕ → Γ) (c : ∀ n, R n) (hc : CentralAdjointLimitData p Y 𝒳 P γ c) (lam : A)
    (hs : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ v, M.act ⟨P.ι (γ n), P.le _ (hc.mem n)⟩ v - lam • v ∈ M.F i) (j : ℕ) :
    ((𝒳.tw P M).cy 𝒜 ℬ).KillsCohomology₂ U j (cR σ c - 𝒳.cA σ lam) := by
  intro i
  filter_upwards [hs i] with n hn
  intro x
  have hl : ∀ v, (M.q i).act ⟨P.ι (γ n), P.le _ (hc.mem n)⟩ v = lam • v := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      exact ((Submodule.Quotient.eq (M.F i)).2 (hn v)).trans (Submodule.Quotient.mk_smul (M.F i) lam v)
  have key := hG (MvPolynomial σ (R n)) Γ Y 𝒜 ℬ (indRep P (𝒳.F n) (M.q i)) (γ n) (C (c n))
    (Polynomial.X - Polynomial.C (C (𝒳.s n lam))) (hc.cen n) (hc.fix n) (by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
      refine LinearMap.ext fun f => ?_
      rw [LinearMap.smul_apply, Module.algebraMap_end_apply]
      exact rho_scal P (𝒳.F n) (M.q i) (γ n) (hc.mem n) (hc.commute_inclusion n) (c n) (𝒳.s n)
        (fun a v => 𝒳.smul n (M.q i).X a v) (hc.op n (M.q i).X) lam hl f) j x
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at key
  exact key


section padic
variable {p : ℕ} [Fact p.Prime]

theorem det_near {ι : Type} [Fintype ι] [DecidableEq ι] (Bm Zm : Matrix ι ι ℤ_[p]) (k : ℕ)
    (h : ∀ i l, Bm i l - Zm i l ∈ Ideal.span {(p : ℤ_[p]) ^ k}) : Bm.det - Zm.det ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i l
  exact Ideal.Quotient.eq.2 (h i l)

theorem chi_near {ρ : ℕ} (ζ : Fin ρ → ℤ_[p]ˣ) (I₀ : Finset (Fin ρ)) (k : ℕ) (A : Matrix (Fin ρ) (Fin ρ) ℚ_[p])
    (hA : ∀ i l, ‖A i l - ((Matrix.diagonal fun l => (ζ l : ℤ_[p])) i l : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k)
    (u : ℤ_[p]) (hu : (u : ℚ_[p]) * (A.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det = 1) :
    u - (((∏ l ∈ I₀, ζ l)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  set Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p] := Matrix.diagonal fun l => (ζ l : ℤ_[p]) with hZ
  have hp1 : ‖(p : ℚ_[p])‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  have hint : ∀ i l, ‖A i l‖ ≤ 1 := fun i l => by
    have e : A i l = (A i l - (Z i l : ℚ_[p])) + (Z i l : ℚ_[p]) := by ring
    rw [e]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hA i l).trans hp1) (Z i l).2)
  let Bm : Matrix I₀ I₀ ℤ_[p] := fun i l => ⟨A i l, hint i l⟩
  let Zs : Matrix I₀ I₀ ℤ_[p] := Z.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)
  have hd : ((Bm.det : ℤ_[p]) : ℚ_[p]) = (A.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det := by
    rw [show ((Bm.det : ℤ_[p]) : ℚ_[p]) = PadicInt.Coe.ringHom Bm.det from rfl, RingHom.map_det]
    rfl
  have hu' : u * Bm.det = 1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, hd, PadicInt.coe_one]
    exact hu
  have hZs : Zs.det = ((∏ l ∈ I₀, ζ l : ℤ_[p]ˣ) : ℤ_[p]) := by
    simp only [Zs, hZ, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal, Function.comp_apply,
      Units.coe_prod]
    exact Finset.prod_coe_sort I₀ fun l => (ζ l : ℤ_[p])
  have hnear : Bm.det - Zs.det ∈ Ideal.span {(p : ℤ_[p]) ^ k} := det_near Bm Zs k fun i l => by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def, PadicInt.coe_sub]
    calc _ = ‖A i l - (Z i l : ℚ_[p])‖ := rfl
      _ ≤ _ := hA i l
      _ = _ := by rw [← norm_pow, Padic.norm_p_pow]
  set w := (((∏ l ∈ I₀, ζ l)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hw : w * ((∏ l ∈ I₀, ζ l : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : u - w = -(u * w) * (Bm.det - Zs.det) := by
    rw [hZs]
    linear_combination w * hu' - u * hw
  rw [e]
  exact Ideal.mul_mem_left _ _ hnear

end padic


theorem core {B : Type} [CommRing B] (𝔪 : Ideal B) (i : ℕ) (Φ P W E c a : B) (hΦ : Φ ∈ 𝔪) (hP : P ∈ 𝔪)
    (ha : Φ ^ i ∣ a - E) (hc : P ^ i ∣ c - W) : c * a - W * E ∈ 𝔪 ^ i := by
  obtain ⟨y, hy⟩ := ha
  obtain ⟨x, hx⟩ := hc
  have e : c * a - W * E = c * (a - E) + (c - W) * E := by ring
  rw [e, hy, hx]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hΦ i)))
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hP i)))

theorem mat_lim {p : ℕ} [Fact p.Prime] {B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V : Type} [CommRing B₀] [Algebra ℤ_[p] B₀]
    [CommRing B] [IsLocalRing B] [Algebra ℤ_[p] B] [Group Γ] [Group Γ'] [Group 𝒢t] [Group 𝔓] [Group 𝒢] [Fintype V]
    {π : Γ →* Γ'} {s : Γ' →* Γ} {Pt : HeckeMonoidDatum Γ 𝒢t σt} {PG : HeckeMonoidDatum Γ' 𝒢 σ} {ϖ : B₀} {deg : Mo → ℕ} {deg' : Mo' → ℕ} {C : ℕ}
    {𝔞 : MonoidActionMatrices B₀ Pt.Δ Mo ϖ deg C} {𝔟 : MonoidActionMatrices B₀ PG.Δ Mo' ϖ deg' C} {a₀ : σt} {r ρ : ℕ}
    (d : ClassicalityData p B₀ Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V π s Pt PG ϖ 𝔞 𝔟 a₀ r ρ) (f : B₀ →ₐ[ℤ_[p]] B) (U : Ultrafilter ℕ)
    (γ : ℕ → Γ') (g : ℕ → (d.Q d.c₀).Δ) (ε : (V → ℤ) → B₀) (ζ : Fin ρ → ℤ_[p]ˣ)
    (hϖ : f ϖ ∈ maximalIdeal B) (hp : (p : B) ∈ maximalIdeal B) (hmem : ∀ n, PG.ι (γ n) ∈ PG.K)
    (hg : ∀ n, (g n : 𝔓) = d.sc (PG.ι (γ n))) (hW : ActsByWeightInLimit 𝔞 U (fun n => d.φ d.c₀ (g n)) (d.wt d.c₀) ε)
    (hL : MatrixUltralimit₂ U (fun n => d.Ad d.c₀ (PG.ι (γ n))) (Matrix.diagonal fun l => (ζ l : ℤ_[p]))) (i : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ j l, f (𝔟.a ⟨PG.ι (γ n), PG.le _ (hmem n)⟩ j l) -
      (if j = l then f (ε 0 * algebraMap ℤ_[p] B₀ ((∏ l ∈ d.I₀, ζ l)⁻¹ : ℤ_[p]ˣ)) else 0) ∈ maximalIdeal B ^ i := by
  filter_upwards [hW i, hL i] with n hWn hLn
  intro j l
  have hk : (d.φ₀ (g n) : 𝒢) = PG.ι (γ n) := by rw [d.ext.phi, hg, (d.un d.c₀).sec]
  have hkK : (d.φ₀ (g n) : 𝒢) ∈ PG.K := hk ▸ hmem n
  have hψ : d.ψ (d.φ₀ (g n)) = ⟨PG.ι (γ n), PG.le _ (hmem n)⟩ := Subtype.ext ((d.hψ _).trans hk)
  have hres : 𝔞.a (d.φ d.c₀ (g n)) (d.ι j) (d.ι l) = d.χa (d.φ₀ (g n)) * 𝔟.a (d.ψ (d.φ₀ (g n))) j l :=
    d.res.2.2 (g n) j l
  have htriv := d.triv (d.φ₀ (g n)) hkK
  rw [hψ] at hres
  have hb : 𝔟.a ⟨PG.ι (γ n), PG.le _ (hmem n)⟩ j l = characterToAlgebra B₀ d.χ (d.φ₀ (g n)) * 𝔞.a (d.φ d.c₀ (g n)) (d.ι j) (d.ι l) := by
    rw [hres, ← mul_assoc, htriv, one_mul]
  have hwt : ∀ j, d.wt d.c₀ (d.ι j) = 0 := fun j => by
    have h : d.ι j ∈ {l | d.wt d.c₀ l = 0} := d.rng ▸ ⟨j, rfl⟩
    exact h
  have hW' := hWn (d.ι j) (d.ι l) (by rw [hwt, hwt])
  have hK' : PG.ι (γ n) ∈ d.Pw.K := d.pw.2 ▸ hmem n
  have hchi := PhiModuleTheory.BlockIntegralDeterminant.chi_det d.ext hK'
  have he : (⟨PG.ι (γ n), d.Pw.le _ hK'⟩ : d.Pw.Δ) = d.φ₀ (g n) := Subtype.ext hk.symm
  rw [he] at hchi
  have hnear := chi_near ζ d.I₀ i _ hLn _ hchi
  rw [Ideal.mem_span_singleton] at hnear
  rw [hb, map_mul]
  have hcf : f (characterToAlgebra B₀ d.χ (d.φ₀ (g n))) = algebraMap ℤ_[p] B (d.χ (d.φ₀ (g n)) : ℤ_[p]) := f.commutes _
  rw [hcf]
  have key := core (maximalIdeal B) i (f ϖ) (p : B) (algebraMap ℤ_[p] B (((∏ l ∈ d.I₀, ζ l)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
    (f (if d.ι j = d.ι l then ε (d.wt d.c₀ (d.ι j)) else 0)) (algebraMap ℤ_[p] B (d.χ (d.φ₀ (g n)) : ℤ_[p]))
    (f (𝔞.a (d.φ d.c₀ (g n)) (d.ι j) (d.ι l))) hϖ hp (by rw [← map_pow, ← map_sub]; exact map_dvd _ hW')
    (by rw [← map_natCast (algebraMap ℤ_[p] B), ← map_pow, ← map_sub]; exact map_dvd _ hnear)
  convert key using 2
  by_cases h : j = l
  · subst h
    simp [hwt, map_mul, mul_comm]
  · simp [h, d.res.1.ne h]



theorem scal {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    (𝔟 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (M : ProfiniteCoefficientModule B Δ) (hϖ : f ϖ ∈ maximalIdeal B) (hM : IsMono 𝔟 f Set.univ M)
    (U : Ultrafilter ℕ) (δ : ℕ → Δ) (lam : B)
    (hmat : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j l, f (𝔟.a (δ n) j l) - (if j = l then lam else 0) ∈ maximalIdeal B ^ i) :
    ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ v, M.act (δ n) v - lam • v ∈ M.F i := by
  intro i
  filter_upwards [hmat i] with n hn v
  rw [PhiModuleTheory.AdicSeparatedExtensionality.mem_F hM]
  intro j
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) ?_
  set T := PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔟 Set.univ (deg j + C * i)
  obtain ⟨y, hy⟩ := PhiModuleTheory.AdicSeparatedExtensionality.act_dvd_ball hM (δ n) v j i
  have hj : j ∈ T := (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball 𝔟).2 (Nat.le_add_right _ _)
  have hs : ∑ l ∈ T, f (𝔟.a (δ n) j l) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v l - lam * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v j =
      ∑ l ∈ T, (f (𝔟.a (δ n) j l) - (if (j : Mo) = l then lam else 0)) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v l := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Subtype.val_inj]
    rw [Finset.sum_ite_eq T j (fun x => lam * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v x), if_pos hj]
  have e : PhiModuleTheory.AdicSeparatedExtensionality.coord hM (M.act (δ n) v) j - lam * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v j =
      (PhiModuleTheory.AdicSeparatedExtensionality.coord hM (M.act (δ n) v) j - ∑ l ∈ T, f (𝔟.a (δ n) j l) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v l) +
      (∑ l ∈ T, f (𝔟.a (δ n) j l) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v l - lam * PhiModuleTheory.AdicSeparatedExtensionality.coord hM v j) := by ring
  rw [e, hs, hy]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ i))
    (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hn j l))

end ScalarActionMatrixLimit
end Classicality
end
end
section

open ChangeOfWeight Filter IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralKillingStatements

theorem mainCellAnnihilation_holds : T.MainCellAnnihilation := by
  intro p _ B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V _ _ _ _ _ _ _ _ _ _ _ π s Pt PG ϖ deg deg' C 𝔞 𝔟 a₀ r ρ d f U R _ 𝒳 M γ c g ε ζ
    hMA hTL hB hI hp hM hg hW hL Y _ 𝒜 ℬ θ' z' q hc hz hn
  have hpm : (p : B) ∈ maximalIdeal B := hI ▸ hp
  have hmat := fun i => ScalarActionMatrixLimit.mat_lim d f U γ g ε ζ hB.mem hpm hc.mem hg hW (hL d.c₀) i
  have hs := ScalarActionMatrixLimit.scal 𝔟 (f : B₀ →+* B) M hB.mem hM U (fun n => ⟨PG.ι (γ n), PG.le _ (hc.mem n)⟩)
    (f (ε 0 * algebraMap ℤ_[p] B₀ ((∏ l ∈ d.I₀, ζ l)⁻¹ : ℤ_[p]ˣ))) hmat
  have hk := fun j => ScalarActionMatrixLimit.kil_cR_sub_cA_of_acts_as_scalar CentralElementTrivialAction.central_element_acts_trivially 𝒳 PG M 𝒜 ℬ γ c hc _ hs j
  exact ScalarActionMatrixLimit.mem_of_kill z' hz _ hn _ (ScalarActionMatrixLimit.cone_sq hTL U _ _ θ' hk q)

end CentralKillingStatements
end Classicality

end
end
