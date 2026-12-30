import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesStatement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicLifts
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.TensorProduct
import Gln.Results.Clauses.Motives.Projectors.NewtonIdentities
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Pure
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
namespace Formal

variable {k : Fld} [NumberField k] {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A : Isob k}

theorem exists_sum {m' : ℕ} {r' : GL (Fin n) ℂ →* GL (Fin m') ℂ} (a : IsAlgebraic r) (a' : IsAlgebraic r') :
    ∃ t : GL (Fin n) ℂ →* GL (Fin (m + m')) ℂ, IsAlgebraic t ∧ ∀ g, (t g).val.charpoly = (r g).val.charpoly * (r' g).val.charpoly := by
  let f : GL (Fin n) ℂ →* Matrix (Fin (m + m')) (Fin (m + m')) ℂ :=
    { toFun g := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (r g).val 0 0 (r' g).val)
      map_one' := by simp only [map_one, Units.val_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
      map_mul' g h := by
        simp only [map_mul, Units.val_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] }
  refine ⟨f.toHomUnits, fun i j => ?_, fun g => (charpoly_reindex _ _).trans (charpoly_fromBlocks_zero₁₂ ..)⟩
  show (fun g => fromBlocks (r g).val 0 0 (r' g).val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) ∈ _
  rcases finSumFinEquiv.symm i with p | p <;> rcases finSumFinEquiv.symm j with q | q
  exacts [a p q, SatoTateMaximalCompact.ZariskiClosure.const_mem 0, SatoTateMaximalCompact.ZariskiClosure.const_mem 0, a' p q]

abbrev Has (A : Isob k) (G : AutomorphicTensorProduct.Pl k → GL (Fin n) ℂ) : Prop := ∀ᶠ v in cofinite, (G v).val.charpoly.roots = satI A v

theorem exists_has (rk : AutomorphicTensorProduct.rank A = n) : ∃ G : AutomorphicTensorProduct.Pl k → GL (Fin n) ℂ, Has A G := by
  choose V p using Std.exists_rec rk
  exact ⟨fun v => (V v).ρ.toHomUnits ⟨_, (weil.phi (ptV k v)).1⟩, (Std.frobenius A).mono fun v a => a _ (p v)⟩

variable {G : AutomorphicTensorProduct.Pl k → GL (Fin n) ℂ} (h : Has A G)
include h

theorem lift_iff (al : St_alg) (L : AlgebraicLifts) (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) (Y) : IsLift r A Y ↔ Has Y fun v => r (G v) :=
  ((L k n m r A alg rk).2.2.2.2 Y).1.trans (eventually_congr (h.mono fun _ e => ⟨fun y => y _ e, fun y g e' => (congrArg _ (al.charpoly n m r g _ alg
    (((System.pol_iff (charpoly_monic _)).2 e').trans ((System.pol_iff (charpoly_monic _)).2 e).symm))).trans y⟩))

theorem Has.inv : Has (dualI A) fun v => (G v)⁻¹ := by
  filter_upwards [h, Transfer.Finite.unr_ae A, Transfer.Finite.unr_ae (dualI A)] with v e a b
  rw [DualFunctionalEquation.roots_inv (G v).inv_mul, e, ← a.2, ← b.2, (Grand.dual_par A).1]
  exact ((LocalCoefficients.wlf.laws _).sat_dual a.1).symm

theorem Has.pow {K : Fld} [NumberField K] (i : k ≤ K) (B) : AutomorphicTensorProduct.WBC i A B ↔ Has B fun w => G (AutomorphicTensorProduct.und i w) ^ AutomorphicTensorProduct.fd i w :=
  eventually_congr ((BaseChangeAndInduction.eventually_placeUnder (h := i) h).mono fun w e => by
    rw [Units.val_pow_eq_pow_val, Projector.Image.roots_pow, e]
    exact eq_comm)

end Formal
open Formal

theorem formalLifts (al : St_alg) (P : Products) (bc : Transfer.BaseChange) (L : AlgebraicLifts) : FormalLifts := fun k _ n m r A Y alg rk y => by
  obtain ⟨G, h⟩ := exists_has rk
  have hy := (lift_iff h al L alg rk Y).1 y
  have du : IsAlgebraic (dual r) := fun i j => by
    show (fun g => (r g)⁻¹.val j i) ∈ _
    simpa only [map_inv] using SatoTateMaximalCompact.ZariskiClosure.inv _ (alg j i)
  refine ⟨(lift_iff (r := .id _) h al L SatoTateMaximalCompact.ZariskiClosure.entry_mem rk A).2 h, du, (lift_iff h al L du rk _).2 (hy.inv.mono fun v e => (congrArg _ (charpoly_transpose _)).trans e),
    (lift_iff h.inv al L alg ((congrArg Multiset.sum (Multiset.map_map ..)).trans rk) _).2 (by simpa only [map_inv] using hy.inv), fun l r' alg' => ?_,
    fun m' r' Y' alg' y' => ?_, fun K _ i B Z b => ?_⟩
  · have c := al.comp n m l r r' alg alg'
    exact ⟨c, fun Z => (lift_iff hy al L alg' (((L k n m r A alg rk).2.2.2.2 Y).2 y).1 Z).trans (lift_iff h al L c rk Z).symm⟩
  · have hy' := (lift_iff h al L alg' rk Y').1 y'
    refine ⟨System.exists_isTensor r r', exists_sum alg alg', fun t e => ?_, fun l t a e => (lift_iff h al L a rk _).2 ((hy.and hy').mono fun v c => ?_)⟩
    · have a : IsAlgebraic t := fun i j => by
        rw [show (fun g => (t g).val i j) = _ from funext fun g => congrFun₂ (e g) i j]
        exact SatoTateMaximalCompact.ZariskiClosure.mul_mem' (alg (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1) (alg' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)
      refine ⟨a, fun Z => (lift_iff h al L a rk Z).trans (.trans (eventually_congr ((hy.and hy').mono fun v c => ?_)) (((P k Y).1 Y').2 Z).1.symm)⟩
      rw [e, charpoly_reindex, System.roots_kronecker, c.1, c.2]
      exact eq_comm
    · rw [e, Polynomial.roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero, c.1, c.2]
      exact (Multiset.add_bind ..).symm
  · have b' := (bc k K i A).2 B
    rw [lift_iff ((h.pow i B).1 (b'.1.1 b)) al L alg ((b'.2 b).1.trans rk), ((bc k K i Y).2 Z).1, hy.pow]
    simp only [map_pow]

theorem pureComposite (L : AlgebraicLifts) : ForPairs PureComposite := fun F _ i ℓ n _ σ ρ A _ w d m r τ Y ex alg deg c y => by
  have u : AutomorphicTensorProduct.Unit (A.map (normTwist (w / 2))) := Factor.unit ex
  obtain ⟨-, -, -, ⟨Y₀, y₀, -⟩, l⟩ := L F n m r (A.map (normTwist (w / 2))) alg ((rank_twist ..).trans ex.rank)
  obtain ⟨u₀, -, l⟩ := ((l Y₀).2 y₀).2 u
  obtain ⟨y₁, ri⟩ := l (-(w / 2)) d deg
  have e : (A.map (normTwist (w / 2))).map (normTwist (-(w / 2) : ℝ)) = A := by
    refine (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun π _ => (LFunctionPoles.twist_twist _ _ π).trans ?_).trans (Multiset.map_id' A))
    rw [ofReal_neg, Factor.half, add_neg_cancel, LFunctionPoles.twist_zero]
  have e' : ((d * -(w / 2) : ℝ) : ℂ) = -(d * w / 2) := by push_cast; ring
  rw [e, e'] at y₁
  rw [e', show (d * -(w / 2) : ℝ) = -(d * w / 2) by ring] at ri
  obtain rfl := (L F n m r A alg ex.rank).2.2.2.1.unique y y₁
  obtain ⟨wt, ex'⟩ := c.exact
  refine ⟨ex'.congr_weight fun π mem => ?_, Y₀, u, u₀, y₀, rfl, ri⟩
  obtain ⟨π₁, p, eq, -⟩ := ex'.tempered π mem
  obtain ⟨π₀, mem₀, rfl⟩ := Multiset.mem_map.1 mem
  generalize wt _ = a at eq ⊢
  obtain rfl : (π₀.f.twAbs (-(d * w / 2))).twAbs ((a : ℂ) / 2) = π₁ := Subtype.ext ((Cusp.twAbs_val _ _).trans eq.symm)
  have := CyclicBaseChange.ExponentSymmetry.x_zero compatibilityPrerequisites_holds.inn π₀.f π₀.2 (u₀ π₀ mem₀) (-(d * w / 2) + a / 2) (by
    push_cast
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add π₀.f _ _ ▸ p.2)
  exact Int.cast_injective (α := ℝ) (by push_cast; linarith)

end MainClauses.ArithmeticGeometry.FunctorialOperations
