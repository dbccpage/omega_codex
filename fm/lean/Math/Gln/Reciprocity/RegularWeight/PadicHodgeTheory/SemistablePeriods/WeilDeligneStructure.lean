import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.SenTheorem
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.AlgebraicInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
section

open scoped TensorProduct Classical Matrix
open Polynomial

namespace SemistableCompatibility.BmaxToBcris
open PadicHodge PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_G2 (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧ (∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) ∧
    ∀ y, G (algebraMap (AmaxWithCoefficients p (OE E)) _ (cM p _ y)) = 1 ⊗ₜ cB (eA good_φ y) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi E
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  have a4 : ∀ z, G ((mφ p _).M z) = coeffTensorMap _ (eA good_φ) (G z) := M_ext E ht (fun _ => haus_dvd _) (G.comp (mφ p _).M)
    ((coeffTensorMap _ (eA good_φ)).toRingHom.comp G) (fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mφ]) fun b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]; simp [coeffTensorMap, mφ, eA_aC_eq_aC_map]
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ f (h : Good f) x, o (coeffTensorMap _ (eA h) x) = algClosureTensorMap (extB h) (o x) := fun f h x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mφ p _).B)
      (k := (algClosureTensorMap φB).toRingHom.comp F) (RingHom.ext fun z => ?_)), fun y => ?_⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h1]; rfl
  · refine (hF _).trans ?_
    rw [PhiModuleTheory.X.CrystallineCoefficientTwist.psi_cM E G (fun b => a2 b), ho]; rfl

abbrev fbot : BmaxPlusWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p (OE (⊥ : PadicCoeffField p)) := (mx (Algebra.ofId ℤ_[p] (OE (⊥ : PadicCoeffField p)))).B

theorem base_map_padic_int (a : ℤ_[p]) : fbot (p := p) (zB p ℤ_[p] a) = zB p (OE (⊥ : PadicCoeffField p)) a := by
  change (mx (Algebra.ofId ℤ_[p] _)).B (rB p ℤ_[p] (iR p ℤ_[p] _)) = rB p _ (iR p _ _)
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  rfl

theorem ex_F : ∃ F : PadicHodge.Z.TT p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ g x, F (algClosureTensorMap (σT _ g) x) = algClosureTensorMap (σB g) (F x)) ∧ (∀ x, F (algClosureTensorMap PadicHodge.Z.φT x) = algClosureTensorMap φB (F x)) ∧
    ∀ g, F (PadicHodge.Z.cT g) = 1 ⊗ₜ cB ((p : Acris p) * logT (kummerCocycle₃ g)) := by
  obtain ⟨G, a1, hu, a3, a4, a5⟩ := ex_G2 (p := p) (⊥ : PadicCoeffField p)
  let G0 : BmaxPlusWithCoefficients p ℤ_[p] →+* Qp p ⊗[ℤ_[p]] Bcris p := G.comp fbot
  have u : IsUnit (G0 (tB p ℤ_[p])) := by simp only [G0, RingHom.comp_apply, coeffMap_period_t]; exact hu
  have s0 : ∀ g z, G0 ((mσ _ g).B z) = algClosureTensorMap (σB g) (G0 z) := fun g z => by
    simp only [G0, RingHom.comp_apply, coeffMap_galois_comm, a3]
  have f0 : ∀ z, G0 ((mφ p _).B z) = algClosureTensorMap φB (G0 z) := fun z => by
    simp only [G0, RingHom.comp_apply, coeffMap_frobenius_comm, a4]
  have az : ∀ a, G0 (zB p _ a) = algebraMap (Qp p) _ (algebraMap ℤ_[p] (Qp p) a) := fun a => by
    simp only [G0, RingHom.comp_apply, base_map_padic_int]
    simp only [zB, RingHom.comp_apply]; rw [← aR_alg, a1]; rfl
  obtain ⟨κ, hκ⟩ : ∃ κ : BmaxInvertT p ℤ_[p] →+* _, ∀ x, κ (bT p _ x) = G0 x :=
    ⟨IsLocalization.Away.lift (tB p _) (g := G0) u, IsLocalization.Away.lift_eq _ _⟩
  have hs : ∀ g x, κ (σT _ g x) = algClosureTensorMap (σB g) (κ x) := fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (tB p ℤ_[p]))
      (j := κ.comp (σT _ g).toRingHom) (k := (algClosureTensorMap (σB g)).toRingHom.comp κ) (RingHom.ext fun z => by
        change κ (σT _ g (bT p _ z)) = algClosureTensorMap (σB g) (κ (bT p _ z))
        rw [σT_b, hκ, hκ, s0]))
  have hf : ∀ x, κ (PadicHodge.Z.φT x) = algClosureTensorMap φB (κ x) := RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (tB p ℤ_[p]))
      (j := κ.comp PadicHodge.Z.φT.toRingHom) (k := (algClosureTensorMap φB).toRingHom.comp κ) (RingHom.ext fun z => by
        change κ (PadicHodge.Z.φT (bT p _ z)) = algClosureTensorMap φB (κ (bT p _ z))
        rw [PadicHodge.Z.φT_b, hκ, hκ, f0]))
  obtain ⟨F, hF⟩ : ∃ F : PadicHodge.Z.TT p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p, ∀ a b, F (a ⊗ₜ b) = algebraMap _ _ a * κ b :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨κ, fun a => (hκ _).trans (az a)⟩
      fun _ _ => .all _ _, fun _ _ => rfl⟩
  refine ⟨F, fun g x => ?_, fun x => ?_, fun g => ?_⟩
  · induction x with
    | zero => simp
    | tmul a b => rw [hF, map_mul, AlgHom.commutes, ← hs, ← hF]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction x with
    | zero => simp
    | tmul a b => rw [hF, map_mul, AlgHom.commutes, ← hf, ← hF]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · rw [PadicHodge.Z.cT, hF, map_one, one_mul, hκ]
    simp only [G0, RingHom.comp_apply]
    rw [show PadicHodge.Z.cK g = SemistableCompatibility.logKummerCocycle ℤ_[p] g from rfl, SemistableCompatibility.baseChange_logKummerCocycle]
    rw [SemistableCompatibility.logKummerCocycle, a5]
    congr 2
    exact frobenius_logTeichmuller (galois_pb_eq_kum_mul_and_untilt_kum g).2

end
end SemistableCompatibility.BmaxToBcris
end
section

open scoped TensorProduct Classical Matrix
open Polynomial

namespace SemistableCompatibility.MonodromyDerivation
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime] (F : PadicHodge.Z.TT p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p)

def ScaledEvalToTensorBst : (PadicHodge.Z.TT p)[X] →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p :=
  eval₂AlgHom (inS.comp F) (1 ⊗ₜ ((p : Bst p) * X)) fun _ => Commute.all _ _

theorem scaledEvalToTensorBst_C (a : PadicHodge.Z.TT p) : ScaledEvalToTensorBst F (C a) = inS (F a) := eval₂_C _ _
theorem scaledEvalToTensorBst_X : ScaledEvalToTensorBst F X = 1 ⊗ₜ ((p : Bst p) * X) := eval₂_X _ _

theorem tensorBcrisInclusion_frobenius (x : Qp p ⊗[ℤ_[p]] Bcris p) : inS (algClosureTensorMap φB x) = algClosureTensorMap φS (inS x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [inS, algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    exact (φS_C b).symm
  | add a b h h' => simp only [map_add, h, h']

theorem scaledEvalToTensorBst_galois (hs : ∀ g x, F (algClosureTensorMap (σT _ g) x) = algClosureTensorMap (σB g) (F x))
    (hc : ∀ g, F (PadicHodge.Z.cT g) = 1 ⊗ₜ cB ((p : Acris p) * logT (kummerCocycle₃ g))) (g : Γ p) (x : (PadicHodge.Z.TT p)[X]) :
    ScaledEvalToTensorBst F (PadicHodge.Z.σX g x) = algClosureTensorMap (σS g) (ScaledEvalToTensorBst F x) :=
  PadicHodge.Z.X_ext (f := (ScaledEvalToTensorBst F).comp (PadicHodge.Z.σX g)) (g := (algClosureTensorMap (σS g)).comp (ScaledEvalToTensorBst F)) (fun a => by
      simp only [AlgHom.comp_apply, PadicHodge.Z.σX_C, scaledEvalToTensorBst_C, hs, inS_tmap_galois]) (by
      simp only [AlgHom.comp_apply, PadicHodge.Z.σX_X, map_add, scaledEvalToTensorBst_X, scaledEvalToTensorBst_C, hc, bcrisToBst_one_tmul]
      simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_natCast, galois_bst_X]
      first | rfl | rw [mul_add, TensorProduct.tmul_add]) x

theorem scaledEvalToTensorBst_frobenius (hf : ∀ x, F (algClosureTensorMap PadicHodge.Z.φT x) = algClosureTensorMap φB (F x)) (x : (PadicHodge.Z.TT p)[X]) :
    ScaledEvalToTensorBst F (PadicHodge.Z.φX x) = algClosureTensorMap φS (ScaledEvalToTensorBst F x) :=
  PadicHodge.Z.X_ext (f := (ScaledEvalToTensorBst F).comp PadicHodge.Z.φX) (g := (algClosureTensorMap φS).comp (ScaledEvalToTensorBst F)) (fun a => by
      simp only [AlgHom.comp_apply, PadicHodge.Z.φX_C, scaledEvalToTensorBst_C, hf, tensorBcrisInclusion_frobenius]) (by
      simp only [AlgHom.comp_apply, PadicHodge.Z.φX_X, map_mul, map_natCast, scaledEvalToTensorBst_X]
      simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_natCast, φS_X]
      simp only [one_mul_p]) x

theorem monodromy_tensorBcrisInclusion (y : Qp p ⊗[ℤ_[p]] Bcris p) : BstMonodromy.baseChange (Qp p) (inS y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [inS, BstMonodromy]
  | add a b h h' => simp only [map_add, h, h', add_zero]

theorem monodromy_mul_p_mul_X (y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (y * (1 ⊗ₜ ((p : Bst p) * X))) =
      BstMonodromy.baseChange (Qp p) y * (1 ⊗ₜ ((p : Bst p) * X)) - (p : Qp p ⊗[ℤ_[p]] Bst p) * y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.baseChange_tmul, BstMonodromy, LinearMap.neg_apply,
      LinearMap.coe_restrictScalars, derivative_mul, derivative_X, derivative_natCast, zero_mul, zero_add,
      mul_one]
    have hp : (p : Qp p ⊗[ℤ_[p]] Bst p) = 1 ⊗ₜ (p : Bst p) := by
      rw [← mul_one (p : Bst p), one_mul_p, ← Algebra.TensorProduct.one_def, mul_one]
    rw [show (p : Qp p ⊗[ℤ_[p]] Bst p) * (a ⊗ₜ b) = a ⊗ₜ ((p : Bst p) * b) by
      rw [hp, Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    rw [← TensorProduct.tmul_sub]
    congr 1
    ring
  | add a b h h' => simp only [add_mul, map_add, h, h']; ring

theorem monodromy_scaledEvalToTensorBst (x : (PadicHodge.Z.TT p)[X]) :
    BstMonodromy.baseChange (Qp p) (ScaledEvalToTensorBst F x) = (p : Qp p ⊗[ℤ_[p]] Bst p) * ScaledEvalToTensorBst F (-derivative x) := by
  induction x using Polynomial.induction_on with
  | C a => simp [scaledEvalToTensorBst_C, monodromy_tensorBcrisInclusion]
  | add f g hf hg => simp only [map_add, hf, hg, neg_add, mul_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, scaledEvalToTensorBst_X, monodromy_mul_p_mul_X, h]
    simp only [derivative_mul, derivative_X, mul_one, map_neg, map_add, map_mul, scaledEvalToTensorBst_X]
    ring

end
end SemistableCompatibility.MonodromyDerivation
end
section

open scoped TensorProduct Classical Matrix
open Polynomial

namespace SemistableCompatibility.MonodromyScalarCompatibility
open PadicHodge PadicHodge.W SemistableCompatibility.MonodromyDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : LRep p n} (F : PadicHodge.Z.TT p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p)

theorem map_mul_map_algebraMap {T : Type} [CommRing T] [Algebra (Qp p) T] (f : T →ₐ[Qp p] T) (M : Matrix (Fin n) (Fin n) T)
    (c : Matrix (Fin n) (Fin n) (Qp p)) : (M * c.map (algebraMap _ _)).map f = M.map f * c.map (algebraMap _ _) := by
  rw [Matrix.map_mul, Matrix.map_map]
  congr 2
  exact funext fun a => f.commutes a

theorem act_alg (g : Γ p) (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) (c : Matrix (Fin n) (Fin n) (Qp p)) :
    act σS ρ g (M * c.map (algebraMap _ _)) = act σS ρ g M * c.map (algebraMap _ _) := by
  rw [act, act, map_mul_map_algebraMap, Matrix.mul_assoc]

theorem galoisAction_map_scaledEvalToTensorBst (hs : ∀ g x, F (algClosureTensorMap (σT _ g) x) = algClosureTensorMap (σB g) (F x))
    (hc : ∀ g, F (PadicHodge.Z.cT g) = 1 ⊗ₜ cB ((p : Acris p) * logT (kummerCocycle₃ g))) (g : Γ p)
    (M : Matrix (Fin n) (Fin n) (PadicHodge.Z.TT p)[X]) :
    act σS ρ g (M.map (ScaledEvalToTensorBst F)) = (acT PadicHodge.Z.σX ρ g M).map (ScaledEvalToTensorBst F) := by
  simp only [act, acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, scaledEvalToTensorBst_galois F hs hc]

theorem frobenius_pow_scaledEvalToTensorBst (hf : ∀ x, F (algClosureTensorMap PadicHodge.Z.φT x) = algClosureTensorMap φB (F x)) (k : ℕ) (x : (PadicHodge.Z.TT p)[X]) :
    (algClosureTensorMap φS ^ k) (ScaledEvalToTensorBst F x) = ScaledEvalToTensorBst F ((PadicHodge.Z.φX ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, ← scaledEvalToTensorBst_frobenius F hf, pow_succ', AlgHom.mul_apply]

theorem N_alg (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) (c : Matrix (Fin n) (Fin n) (Qp p)) :
    (M * c.map (algebraMap _ _)).map (BstMonodromy.baseChange (Qp p)) =
      M.map (BstMonodromy.baseChange (Qp p)) * c.map (algebraMap _ _) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ∀ (x : Qp p ⊗[ℤ_[p]] Bst p) (a : Qp p), x * algebraMap (Qp p) _ a = a • x := fun x a => by
    rw [mul_comm]; exact (Algebra.smul_def a x).symm
  rw [h1, h1, LinearMap.map_smul]

end
end SemistableCompatibility.MonodromyScalarCompatibility
end
section

open scoped TensorProduct Classical Matrix
open Polynomial

namespace SemistableCompatibility.WeilDeligneCriterion
open PadicHodge PadicHodge.W SemistableCompatibility.MonodromyDerivation SemistableCompatibility.MonodromyScalarCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : LRep p n}

theorem isWD_conj₂ {H U : Subgroup (Γ p)} (hρ : IsRepL H ρ) (hU : IsOpen (U : Set (Γ p))) (le : U ≤ H)
    (W : GL (Fin n) (PadicHodge.Z.TT p)[X]) (N0 : Matrix (Fin n) (Fin n) (Qp p)) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p))
    (hW : ∀ g ∈ U, acT PadicHodge.Z.σX ρ g W.val = W.val)
    (hD : SemistableCompatibility.FrobeniusIterateDerivation.DmX W.val = W.val * N0.map (algebraMap _ _))
    (hr : ∀ g ∈ H, ∀ a b, Deg g a b →
      (acT PadicHodge.Z.σX ρ g W.val).map (PadicHodge.Z.φX ^ b) = W.val.map (PadicHodge.Z.φX ^ a) * (r g).map (algebraMap _ _))
    (Y : GL (Fin n) (Qp p)) :
    IsWeilDeligneRepOf H ρ (fun g => Y⁻¹.val * r g * Y.val) (Y⁻¹.val * ((p : Qp p) • N0) * Y.val) := by
  obtain ⟨F, hs, hf, hc⟩ := BmaxToBcris.ex_F (p := p)
  let W' := Matrix.GeneralLinearGroup.map (ScaledEvalToTensorBst F).toRingHom W *
    Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) Y
  have e : W'.val = W.val.map (ScaledEvalToTensorBst F) * Y.val.map (algebraMap _ _) := rfl
  have hYY : Y.val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) * Y⁻¹.val.map (algebraMap _ _) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ (M : Matrix (Fin n) (Fin n) (PadicHodge.Z.TT p)[X]) (k : ℕ),
      (M.map (ScaledEvalToTensorBst F)).map ⇑(algClosureTensorMap φS ^ k) = (M.map (PadicHodge.Z.φX ^ k)).map (ScaledEvalToTensorBst F) := fun M k => by
    rw [Matrix.map_map, Matrix.map_map]
    congr 1
    funext x
    exact frobenius_pow_scaledEvalToTensorBst F hf k x
  refine ⟨hρ, U, W', hU, le, fun g hg => ?_, ?_, fun g hg a b d => ?_⟩
  · rw [e, act_alg, galoisAction_map_scaledEvalToTensorBst F hs hc, hW g hg]
  · have hN : (W.val.map (ScaledEvalToTensorBst F)).map (BstMonodromy.baseChange (Qp p)) =
        W.val.map (ScaledEvalToTensorBst F) * ((p : Qp p) • N0).map (algebraMap _ _) := by
      refine Matrix.ext fun i j => ?_
      have hij := congrFun (congrFun hD i) j
      simp only [SemistableCompatibility.FrobeniusIterateDerivation.DmX, Matrix.map_apply, Matrix.mul_apply] at hij
      simp only [Matrix.map_apply, monodromy_scaledEvalToTensorBst, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
      rw [hij, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, AlgHom.commutes]
      ring
    rw [e, N_alg, hN, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [alg_mul' , alg_mul', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYY, Matrix.one_mul]
  · rw [e, act_alg, galoisAction_map_scaledEvalToTensorBst F hs hc, ← AlgHom.coe_pow, ← AlgHom.coe_pow, map_mul_map_algebraMap, map_mul_map_algebraMap, key, key,
      hr g hg a b d, alg_mapc]
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [alg_mul', alg_mul', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYY, Matrix.one_mul]
where
  alg_mapc {T T' : Type} [CommRing T] [Algebra (Qp p) T] [CommRing T'] [Algebra (Qp p) T'] (f : T →ₐ[Qp p] T')
      (M : Matrix (Fin n) (Fin n) T) (c : Matrix (Fin n) (Fin n) (Qp p)) :
      (M * c.map (algebraMap _ _)).map f = M.map f * c.map (algebraMap _ _) := by
    rw [Matrix.map_mul, Matrix.map_map]
    congr 2
    exact funext fun a => f.commutes a
  alg_mul' (c d : Matrix (Fin n) (Fin n) (Qp p)) :
      (c * d).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) = c.map (algebraMap _ _) * d.map (algebraMap _ _) :=
    Matrix.map_mul

end
end SemistableCompatibility.WeilDeligneCriterion
end
section

open scoped TensorProduct Classical Matrix
open Polynomial

namespace SemistableCompatibility
namespace MonodromyNilpotent
open PadicHodge PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem nil_of (W : GL (Fin n) (PadicHodge.Z.TT p)[X]) (N0 : Matrix (Fin n) (Fin n) (Qp p))
    (hD : SemistableCompatibility.FrobeniusIterateDerivation.DmX W.val = W.val * N0.map (algebraMap _ _)) : IsNilpotent N0 := by
  have it : ∀ k, W.val.map (fun f => (-1) ^ k * derivative^[k] f) = W.val * (N0 ^ k).map (algebraMap _ _) :=
    fun k => by
    induction k with
    | zero => simp [Matrix.map_one _ (map_zero _) (map_one _)]
    | succ k ih =>
      rw [pow_succ' N0, Matrix.map_mul, ← Matrix.mul_assoc, ← show SemistableCompatibility.FrobeniusIterateDerivation.DmX W.val = _ from hD, SemistableCompatibility.FrobeniusIterateDerivation.DmX,
        PadicHodge.Z.map_algebraMap_polynomial_eq_map_C, ← PadicHodge.Z.der_mul, ← PadicHodge.Z.map_algebraMap_polynomial_eq_map_C, ← ih]
      ext1 i j
      simp [Function.iterate_succ_apply', pow_succ, derivative_pow]
      ring
  obtain ⟨k, hk⟩ := (Set.finite_range fun x : Fin n × Fin n => (W.val x.1 x.2).natDegree).bddAbove
  exact ⟨k + 1, PadicHodge.Z.alg_inj (by
    simpa using W.isUnit.mul_right_eq_zero.1 ((it (k + 1)).symm.trans (Matrix.ext fun i j => by
      rw [Matrix.map_apply, iterate_derivative_eq_zero (Nat.lt_succ_of_le (hk ⟨(i, j), rfl⟩)), mul_zero]; rfl)))⟩

end
end MonodromyNilpotent

open PadicHodge PadicHodge.W MonodromyNilpotent in
theorem wd_ex (p : ℕ) [Fact p.Prime]
    (hj : ∀ (F : Type) [Field F] [CharZero F] n (N N' : Matrix (Fin n) (Fin n) F), IsNilpotent N →
      (∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ i, (N ^ i).rank = rkJ J i) ∧
      ((∀ i, (N ^ i).rank = (N' ^ i).rank) → ∃ Y : GL (Fin n) F, N' * Y.val = Y.val * N) ∧
      ∀ J : Matrix (Fin n) (Fin n) ℤ, (RkLe J N ↔ ∀ i, (N ^ i).rank ≤ rkJ J i) ∧
        ∀ i, ((J.map (Int.castRingHom F)) ^ i).rank = rkJ J i) :
    ∀ n (H H' : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ → H' ≤ H → SSt H' ρ →
      ∃ r, ∃ J : Matrix (Fin n) (Fin n) ℤ, IsWeilDeligneRepOf H ρ r (J.map (Int.castRingHom _)) := by
  intro n H H' ρ hρ le hs
  obtain ⟨hρ', W0, hW0⟩ := hs
  have ho := hρ'.1
  have := H'.quotient_finite_of_isOpen ho
  have := H'.finiteIndex_of_finite_quotient
  have hUo : IsOpen ((H'.normalCore : Subgroup (Γ p)) : Set (Γ p)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ ho))
  have hUH : H'.normalCore ≤ H := (Subgroup.normalCore_le _).trans le
  let V := Matrix.GeneralLinearGroup.map (PadicHodge.Z.ΨX (p := p)).toRingHom W0
  have hV : ∀ g ∈ H'.normalCore, acT PadicHodge.Z.σX ρ g V.val = V.val := fun g hg =>
    (PadicHodge.Z.ac_Ψ g _).trans (congrArg (·.map PadicHodge.Z.ΨX) (hW0 g (Subgroup.normalCore_le _ hg)))
  obtain ⟨W, N0, r, hW, hD, hr⟩ := WeilDeligneBasis.basis_core hρ hUo hUH V hV
  have hN : IsNilpotent ((p : Qp p) • N0) := (nil_of W N0 hD).smul _
  obtain ⟨J, hJ⟩ := (hj (Qp p) n _ ((p : Qp p) • N0) hN).1
  obtain ⟨Y0, hY0⟩ := (hj (Qp p) n ((p : Qp p) • N0) (J.map (Int.castRingHom _)) hN).2.1 fun i =>
    (hJ i).trans (((hj (Qp p) n _ ((p : Qp p) • N0) hN).2.2 J).2 i).symm
  have h := WeilDeligneCriterion.isWD_conj₂ hρ hUo hUH W N0 r hW hD hr Y0⁻¹
  refine ⟨fun g => Y0⁻¹⁻¹.val * r g * Y0⁻¹.val, J, ?_⟩
  convert h using 1
  rw [inv_inv, ← hY0, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
end SemistableCompatibility
end
section

open scoped Matrix
open Matrix PadicHodge PadicHodge.W

namespace SemistableCompatibility.BlockSumRepresentation₃
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}

section blocks
@[simp] theorem castAdd_ne_natAdd₄ (i : Fin n) (j : Fin n') : Fin.castAdd n' i ≠ Fin.natAdd n j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[simp] theorem natAdd_ne_castAdd₅ (i : Fin n) (j : Fin n') : Fin.natAdd n j ≠ Fin.castAdd n' i := fun h => castAdd_ne_natAdd₄ i j h.symm
variable {R : Type} [CommRing R]
@[simp] theorem blockSum_castAdd_castAdd₂ (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (i j : Fin n) :
    reindexedBlockSum P Q (Fin.castAdd n' i) (Fin.castAdd n' j) = P i j := by simp [reindexedBlockSum]
@[simp] theorem blockSum_castAdd_natAdd₂ (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (i : Fin n) (j : Fin n') :
    reindexedBlockSum P Q (Fin.castAdd n' i) (Fin.natAdd n j) = 0 := by simp [reindexedBlockSum]
@[simp] theorem blockSum_natAdd_castAdd₂ (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (i : Fin n') (j : Fin n) :
    reindexedBlockSum P Q (Fin.natAdd n i) (Fin.castAdd n' j) = 0 := by simp [reindexedBlockSum]
@[simp] theorem blockSum_natAdd_natAdd₂ (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (i j : Fin n') :
    reindexedBlockSum P Q (Fin.natAdd n i) (Fin.natAdd n j) = Q i j := by simp [reindexedBlockSum]
theorem blockSum_mul₄ (P P' : Matrix (Fin n) (Fin n) R) (Q Q' : Matrix (Fin n') (Fin n') R) :
    reindexedBlockSum P Q * reindexedBlockSum P' Q' = reindexedBlockSum (P * P') (Q * Q') := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem blockSum_one₄ : reindexedBlockSum (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n') (Fin n') R) = 1 := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [Matrix.one_apply]
theorem blockSum_map₅ {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (P : Matrix (Fin n) (Fin n) R)
    (Q : Matrix (Fin n') (Fin n') R) : (reindexedBlockSum P Q).map f = reindexedBlockSum (P.map f) (Q.map f) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [hf]
theorem diagonal_append_eq_bsum (a : Fin n → R) (a' : Fin n' → R) :
    diagonal (Fin.append a a') = reindexedBlockSum (diagonal a) (diagonal a') := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [diagonal_apply]
variable {m : ℕ}
theorem top_mul (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (N : Matrix (Fin (n + n')) (Fin m) R) :
    (reindexedBlockSum P Q * N).submatrix (Fin.castAdd n') id = P * N.submatrix (Fin.castAdd n') id := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem bot_mul (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (N : Matrix (Fin (n + n')) (Fin m) R) :
    (reindexedBlockSum P Q * N).submatrix (Fin.natAdd n) id = Q * N.submatrix (Fin.natAdd n) id := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem mul_left (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (N : Matrix (Fin m) (Fin (n + n')) R) :
    (N * reindexedBlockSum P Q).submatrix id (Fin.castAdd n') = N.submatrix id (Fin.castAdd n') * P := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem mul_right (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin n') (Fin n') R) (N : Matrix (Fin m) (Fin (n + n')) R) :
    (N * reindexedBlockSum P Q).submatrix id (Fin.natAdd n) = N.submatrix id (Fin.natAdd n) * Q := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_add]
end blocks

section adm
variable {T : Type} [CommRing T] [Algebra (Qp p) T] {σ : Γ p → T →ₐ[Qp p] T} {H : Subgroup (Γ p)}

theorem admissible_of_equivariant_matrices {ρ : LRep p n} {m : ℕ} (A : Matrix (Fin n) (Fin m) T) (B : Matrix (Fin m) (Fin n) T)
    (hAB : A * B = 1) (hA : ∀ g ∈ H, (ρ g).val.map (algebraMap _ T) * A.map (σ g) = A)
    (hB : ∀ g ∈ H, B.map (σ g) = B * (ρ g).val.map (algebraMap _ T))
    (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x) : IsAdmissibleOver σ H ρ := by
  obtain ⟨C, Y, hY⟩ := SemistableCompatibility.ColumnFrameConstruction.frame (k := Qp p) A B hAB fun i l => hi _ fun g hg => by
    have : (B * A).map (σ g) = B * A := by
      rw [Matrix.map_mul, hB g hg, Matrix.mul_assoc, hA g hg]
    exact congrFun (congrFun this i) l
  have hV := mul_eq_one_comm.1 hY
  refine ⟨⟨_, Y, hV, hY⟩, fun g hg => ?_⟩
  have hC : (C.map (algebraMap (Qp p) T)).map (σ g) = C.map (algebraMap (Qp p) T) := by
    ext i j; simp
  show (ρ g).val.map _ * (A * C.map (algebraMap (Qp p) T)).map (σ g) = A * C.map (algebraMap (Qp p) T)
  rw [Matrix.map_mul, hC, ← Matrix.mul_assoc, hA g hg]

theorem inv_act {m : ℕ} {τ : LRep p m} {W : GL (Fin m) T} {g : Γ p} (h : acT σ τ g W.val = W.val) :
    W⁻¹.val.map (σ g) = W⁻¹.val * (τ g).val.map (algebraMap _ T) := by
  have h2 : W.val.map (σ g) * W⁻¹.val.map (σ g) = 1 := by
    rw [← Matrix.map_mul, W.mul_inv]; exact Matrix.map_one _ (map_zero _) (map_one _)
  calc W⁻¹.val.map (σ g) = (W⁻¹.val * (τ g).val.map (algebraMap _ T) * W.val.map (σ g)) * W⁻¹.val.map (σ g) := by
        rw [Matrix.mul_assoc W⁻¹.val, show (τ g).val.map (algebraMap _ T) * W.val.map (σ g) = W.val from h,
          W.inv_mul, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

variable {ρ : LRep p n} {ρ' : LRep p n'} {τ : LRep p (n + n')}
theorem admissible_left_of_isSum (e : IsSum H ρ ρ' τ) (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x)
    (h : IsAdmissibleOver σ H τ) : IsAdmissibleOver σ H ρ := by
  obtain ⟨W, hW⟩ := h
  refine admissible_of_equivariant_matrices (W.val.submatrix (Fin.castAdd n') id) (W⁻¹.val.submatrix id (Fin.castAdd n')) ?_
    (fun g hg => ?_) (fun g hg => ?_) hi
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, W.mul_inv,
      Matrix.submatrix_one _ (Fin.castAdd_injective _ _)]
  · have := congrArg (·.submatrix (Fin.castAdd n') id) (hW g hg)
    simpa [acT, e g hg, blockSum_map₅ _ (map_zero (algebraMap (Qp p) T)), top_mul, Matrix.submatrix_map] using this
  · have := congrArg (·.submatrix id (Fin.castAdd n')) (inv_act (hW g hg))
    simpa [e g hg, blockSum_map₅ _ (map_zero (algebraMap (Qp p) T)), mul_left, Matrix.submatrix_map] using this
theorem admissible_right_of_isSum (e : IsSum H ρ ρ' τ) (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x)
    (h : IsAdmissibleOver σ H τ) : IsAdmissibleOver σ H ρ' := by
  obtain ⟨W, hW⟩ := h
  refine admissible_of_equivariant_matrices (W.val.submatrix (Fin.natAdd n) id) (W⁻¹.val.submatrix id (Fin.natAdd n)) ?_
    (fun g hg => ?_) (fun g hg => ?_) hi
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, W.mul_inv,
      Matrix.submatrix_one _ (Fin.natAdd_injective _ _)]
  · have := congrArg (·.submatrix (Fin.natAdd n) id) (hW g hg)
    simpa [acT, e g hg, blockSum_map₅ _ (map_zero (algebraMap (Qp p) T)), bot_mul, Matrix.submatrix_map] using this
  · have := congrArg (·.submatrix id (Fin.natAdd n)) (inv_act (hW g hg))
    simpa [e g hg, blockSum_map₅ _ (map_zero (algebraMap (Qp p) T)), mul_right, Matrix.submatrix_map] using this
theorem admissible_of_isSum (e : IsSum H ρ ρ' τ) (h : IsAdmissibleOver σ H ρ) (h' : IsAdmissibleOver σ H ρ') : IsAdmissibleOver σ H τ := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨W', hW'⟩ := h'
  refine ⟨⟨reindexedBlockSum W.val W'.val, reindexedBlockSum W⁻¹.val W'⁻¹.val, by rw [blockSum_mul₄, W.mul_inv, W'.mul_inv, blockSum_one₄],
    by rw [blockSum_mul₄, W.inv_mul, W'.inv_mul, blockSum_one₄]⟩, fun g hg => ?_⟩
  show (τ g).val.map _ * (reindexedBlockSum W.val W'.val).map (σ g) = reindexedBlockSum W.val W'.val
  rw [e g hg, blockSum_map₅ _ (map_zero _), blockSum_map₅ _ (map_zero _), blockSum_mul₄]
  exact congrArg₂ reindexedBlockSum (hW g hg) (hW' g hg)
end adm

section rep
variable {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : LRep p n'} {τ : LRep p (n + n')}
theorem rep_left (e : IsSum H ρ ρ' τ) (h : IsRepL H τ) : IsRepL H ρ := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    (continuousOn_pi.1 (continuousOn_pi.1 h.2.2 (Fin.castAdd n' i)) (Fin.castAdd n' j)).congr
      fun g hg => by simp [e g hg]⟩
  ext i j
  have := congrArg (fun M => M (Fin.castAdd n' i) (Fin.castAdd n' j)) (congrArg Units.val (h.2.1 a ha b hb))
  simpa [e _ (mul_mem ha hb), e a ha, e b hb, blockSum_mul₄] using this
theorem rep_right (e : IsSum H ρ ρ' τ) (h : IsRepL H τ) : IsRepL H ρ' := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    (continuousOn_pi.1 (continuousOn_pi.1 h.2.2 (Fin.natAdd n i)) (Fin.natAdd n j)).congr
      fun g hg => by simp [e g hg]⟩
  ext i j
  have := congrArg (fun M => M (Fin.natAdd n i) (Fin.natAdd n j)) (congrArg Units.val (h.2.1 a ha b hb))
  simpa [e _ (mul_mem ha hb), e a ha, e b hb, blockSum_mul₄] using this
theorem rep_sum (e : IsSum H ρ ρ' τ) (h : IsRepL H ρ) (h' : IsRepL H ρ') : IsRepL H τ := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_⟩
  · rw [Units.val_mul, e _ (mul_mem ha hb), e a ha, e b hb, h.2.1 a ha b hb, h'.2.1 a ha b hb, Units.val_mul,
      Units.val_mul, blockSum_mul₄]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (continuousOn_pi.1 (continuousOn_pi.1 h.2.2 i) j).congr fun g hg => by simp [e g hg]
    · exact (continuousOn_const (c := (0 : Qp p))).congr fun g hg => by simp [e g hg]
    · exact (continuousOn_const (c := (0 : Qp p))).congr fun g hg => by simp [e g hg]
    · exact (continuousOn_pi.1 (continuousOn_pi.1 h'.2.2 i) j).congr fun g hg => by simp [e g hg]
end rep

end
end SemistableCompatibility.BlockSumRepresentation₃
end
section

open scoped Matrix
open Matrix PadicHodge PadicHodge.W

namespace SemistableCompatibility
noncomputable section

namespace HodgeTateDirectSum
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : LRep p n'}
  {τ : LRep p (n + n')}
open BlockSumRepresentation₃

theorem univ_append (a : Fin n → ℤ) (a' : Fin n' → ℤ) :
    Finset.univ.val.map (Fin.append a a') = Finset.univ.val.map a + Finset.univ.val.map a' := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append, ← Multiset.coe_add]

theorem hodgeWeights_append_of_isSum (e : IsSum H ρ ρ' τ) (ho : IsOpen (H : Set (Γ p))) {δ : Γ p} {a : Fin n → ℤ} {a' : Fin n' → ℤ}
    (h : HasWeightEigenbasis₂ ρ δ a) (h' : HasWeightEigenbasis₂ ρ' δ a') : HasWeightEigenbasis₂ τ δ (Fin.append a a') := by
  obtain ⟨U, A, hU, hA⟩ := h
  obtain ⟨U', A', hU', hA'⟩ := h'
  refine ⟨U ⊓ U' ⊓ H, ⟨reindexedBlockSum A.val A'.val, reindexedBlockSum A⁻¹.val A'⁻¹.val, by rw [blockSum_mul₄, A.mul_inv, A'.mul_inv, blockSum_one₄],
    by rw [blockSum_mul₄, A.inv_mul, A'.inv_mul, blockSum_one₄]⟩, (hU.inter hU').inter ho, fun g hg => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := hg
  have hd : (fun l => G.eC g ^ Fin.append a a' l) = Fin.append (fun l => G.eC g ^ a l) (fun l => G.eC g ^ a' l) := by
    funext l; refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp
  show (τ g).val.map (cI δ) * (reindexedBlockSum A.val A'.val).map (σC g) * diagonal (fun l => G.eC g ^ Fin.append a a' l) =
    reindexedBlockSum A.val A'.val
  rw [e g g3, hd, diagonal_append_eq_bsum, blockSum_map₅ _ (map_zero _), blockSum_map₅ _ (map_zero _), blockSum_mul₄, blockSum_mul₄, hA g g1, hA' g g2]

theorem semistable_iff_of_isSum (e : IsSum H ρ ρ' τ) : SSt H τ ↔ SSt H ρ ∧ SSt H ρ' :=
  ⟨fun h => ⟨⟨rep_left e h.1, (admissible_left_of_isSum e (fun x hx => SemistableCompatibility.BstInvariantsAlgebraic.int_S h.1.1 x hx) (ad h.2)).adm⟩,
      ⟨rep_right e h.1, (admissible_right_of_isSum e (fun x hx => SemistableCompatibility.BstInvariantsAlgebraic.int_S h.1.1 x hx) (ad h.2)).adm⟩⟩,
    fun h => ⟨rep_sum e h.1.1 h.2.1, (admissible_of_isSum e (ad h.1.2) (ad h.2.2)).adm⟩⟩

theorem crys_sum (e : IsSum H ρ ρ' τ) : Crys H τ ↔ Crys H ρ ∧ Crys H ρ' :=
  ⟨fun h => ⟨⟨rep_left e h.1, cris_T.2 (admissible_left_of_isSum e (fun x hx => inv_int_T h.1.1 x hx) (ad (cris_T.1 h.2))).adm⟩,
      ⟨rep_right e h.1, cris_T.2 (admissible_right_of_isSum e (fun x hx => inv_int_T h.1.1 x hx) (ad (cris_T.1 h.2))).adm⟩⟩,
    fun h => ⟨rep_sum e h.1.1 h.2.1, (admissible_of_isSum e (ad h.1.2) (ad h.2.2)).adm⟩⟩

theorem der_sum (e : IsSum H ρ ρ' τ) : DeR H τ ↔ DeR H ρ ∧ DeR H ρ' :=
  ⟨fun h => ⟨⟨rep_left e h.1, (admissible_left_of_isSum e (fun x hx => inv_int h.1.1 x hx) (ad h.2)).adm⟩,
      ⟨rep_right e h.1, (admissible_right_of_isSum e (fun x hx => inv_int h.1.1 x hx) (ad h.2)).adm⟩⟩,
    fun h => ⟨rep_sum e h.1.1 h.2.1, (admissible_of_isSum e (ad h.1.2) (ad h.2.2)).adm⟩⟩

theorem ht_sum (e : IsSum H ρ ρ' τ) (hρ : IsHodgeTateLocal H ρ) (hρ' : IsHodgeTateLocal H ρ') (γ : Γ p) (M M' : Multiset ℤ)
    (k : HasHT H ρ γ M) (k' : HasHT H ρ' γ M') : HasHT H τ γ (M + M') := by
  obtain ⟨a, rfl, ha⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal hρ k
  obtain ⟨a', rfl, ha'⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal hρ' k'
  rw [← univ_append]
  exact (hodgeWeights_append_of_isSum e hρ.1.1 ha ha').has (rep_sum e hρ.1 hρ'.1)
end HodgeTateDirectSum

open HodgeTateDirectSum

theorem law_cris (p : ℕ) [Fact p.Prime] : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → SSt H ρ :=
  fun _ _ _ h => ⟨h.1, adm_map (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)) (fun g x => (galois_bst_C g x).symm) h.2⟩

theorem law_tens (p : ℕ) [Fact p.Prime] : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ,
    IsTensorOn H ρ ρ' τ → SSt H ρ → SSt H ρ' → SSt H τ :=
  fun _ _ _ _ _ _ e h h' => ⟨rep_tens e h.1 h'.1, ((ad h.2).tens e (ad h'.2)).adm⟩

theorem law_dual (p : ℕ) [Fact p.Prime] : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n),
    (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) → SSt H ρ → SSt H τ :=
  fun _ _ _ _ e h => ⟨rep_dual e h.1, ((ad h.2).dual e).adm⟩

theorem law_sum (p : ℕ) [Fact p.Prime] : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ,
    IsSum H ρ ρ' τ →
    (SSt H τ ↔ SSt H ρ ∧ SSt H ρ') ∧ (Crys H τ ↔ Crys H ρ ∧ Crys H ρ') ∧ (DeR H τ ↔ DeR H ρ ∧ DeR H ρ') ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H ρ' → ∀ γ M M', HasHT H ρ γ M → HasHT H ρ' γ M' → HasHT H τ γ (M + M')) :=
  fun _ _ _ _ _ _ e => ⟨semistable_iff_of_isSum e, crys_sum e, der_sum e, fun hρ hρ' γ M M' => ht_sum e hρ hρ' γ M M'⟩


end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Polynomial Matrix

namespace SemistableCompatibility.WeilDeligneUniqueness
open W WeilDeligneFrobeniusIterate WeilDeligneStructure
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

theorem φX_iter_C (k : ℕ) (a : TT p) : (⇑φX)^[k] (C a) = C ((⇑(algClosureTensorMap (φT (p := p))))^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, φX_C, ih, Function.iterate_succ_apply]

theorem Φ_C (k : ℕ) (A : Matrix (Fin n) (Fin n) (TT p)[X]) (c : Matrix (Fin n) (Fin n) (TT p)) :
    (A * c.map C).map (⇑φX)^[k] = A.map (⇑φX)^[k] * (c.map (⇑(algClosureTensorMap (φT (p := p))))^[k]).map C := by
  rw [φk_mul k A (c.map C)]
  congr 1
  exact Matrix.ext fun i j => φX_iter_C k (c i j)

theorem matrixDerivative_mul_map_C (A : Matrix (Fin n) (Fin n) (TT p)[X]) (c : Matrix (Fin n) (Fin n) (TT p)) :
    NegDerivativeMatrix (A * c.map C) = NegDerivativeMatrix A * c.map C := der_mul A c

theorem matrix_map_C_injective_tensor {A B : Matrix (Fin n) (Fin n) (TT p)} (h : A.map C = B.map C) : A = B :=
  Matrix.map_injective C_injective h

theorem exists_invariant_monodromy_intertwiner {r N r' N'} (h : IsWeilDeligneRepOf H ρ r N) (h' : IsWeilDeligneRepOf H ρ r' N') :
    ∃ (U : Subgroup (Γ p)) (c : Matrix (Fin n) (Fin n) (TT p)), IsOpen (U : Set (Γ p)) ∧ IsUnit c.det ∧
      (∀ g ∈ U, ∀ i j, algClosureTensorMap (σT _ g) (c i j) = c i j) ∧
      N'.map (algebraMap _ _) * c = c * N.map (algebraMap _ _) ∧
      ∀ g ∈ H, ∀ a b, Deg g a b → c.map (⇑(algClosureTensorMap (φT (p := p))))^[a] * (r g).map (algebraMap _ _) =
        (r' g).map (algebraMap _ _) * (c.map (algClosureTensorMap (σT _ g))).map (⇑(algClosureTensorMap (φT (p := p))))^[b] := by
  obtain ⟨H1, V, a1, -, a3, a4, a5⟩ := wd_full h
  obtain ⟨H2, V', b1, -, b3, b4, b5⟩ := wd_full h'
  have hU : IsOpen ((H1 ⊓ H2 : Subgroup (Γ p)) : Set (Γ p)) := a1.inter b1
  obtain ⟨c, c1, c2⟩ := quot hU V' V.val (fun g hg => b3 g hg.2) (fun g hg => a3 g hg.1)
  refine ⟨H1 ⊓ H2, c, hU, ?_, fun g hg i j => congrFun (congrFun (c2 g hg) i) j, ?_, fun g hg a b hd => ?_⟩
  · have u : IsUnit (c.map C) := by
      rw [show c.map C = (V'⁻¹ * V).val by rw [Units.val_mul, c1, V'.inv_mul_cancel_left]]
      exact Units.isUnit _
    rw [Matrix.isUnit_iff_isUnit_det] at u
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at u
    exact Polynomial.isUnit_C.1 u
  · have e := a4
    rw [c1, matrixDerivative_mul_map_C, b4, mul_assoc, mul_assoc] at e
    have e2 := V'.isUnit.mul_left_cancel e
    rw [Z.map_algebraMap_polynomial_eq_map_C, Z.map_algebraMap_polynomial_eq_map_C, ← Matrix.map_mul, ← Matrix.map_mul] at e2
    exact matrix_map_C_injective_tensor e2
  · have e := a5 g hg a b hd
    rw [c1, ac_mul, Φ_C, b5 g hg a b hd, Φ_C, Z.map_algebraMap_polynomial_eq_map_C, Z.map_algebraMap_polynomial_eq_map_C, mul_assoc, mul_assoc, ← Matrix.map_mul,
      ← Matrix.map_mul] at e
    exact (matrix_map_C_injective_tensor ((unitΦ a V'.isUnit).mul_left_cancel e)).symm

theorem weilDeligne_unique_up_to_conj {r N r' N'} (h : IsWeilDeligneRepOf H ρ r N) (h' : IsWeilDeligneRepOf H ρ r' N') :
    ∃ Y : GL (Fin n) (Qp p), N' * Y.val = Y.val * N ∧ ∀ g ∈ H, InWeilGroup g → r' g * Y.val = Y.val * r g := by
  obtain ⟨U, c, hU, hc, hinv, hN, hr⟩ := exists_invariant_monodromy_intertwiner h h'
  obtain ⟨-, -, m1, -, U1, -, one1⟩ := wd_str h
  obtain ⟨-, -, m2, -, U2, -, one2⟩ := wd_str h'
  have r1 : r 1 = 1 := one1 1 (one_mem _) (one_mem _) WeilGroupFrobeniusDegree.deg_one
  have r1' : r' 1 = 1 := one2 1 (one_mem _) (one_mem _) WeilGroupFrobeniusDegree.deg_one
  have frob : ∀ {g : Γ p} {k : ℕ}, Deg g 0 k →
      (c.map (algClosureTensorMap (σT _ g))).map (⇑(algClosureTensorMap (φT (p := p))))^[k] = c := fun hk =>
    Matrix.ext fun i j => GaloisActionAsFrobeniusIterate.tensor_frobenius_iterate_galois_of_invariant hU (fun u hu => hinv u hu i j) hk
  have z0 : c.map (⇑(algClosureTensorMap (φT (p := p))))^[0] = c := Matrix.ext fun _ _ => rfl
  have matrix_one_map_ringHom : ∀ {A B : Matrix (Fin n) (Fin n) (Qp p)}, A * B = 1 →
      A.map (algebraMap (Qp p) (TT p)) * B.map (algebraMap (Qp p) (TT p)) = 1 := fun e => by
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ g ∈ H, InWeilGroup g → (r' g).map (algebraMap (Qp p) (TT p)) * c = c * (r g).map (algebraMap _ _) := by
    rintro g hg ⟨a, b, hd⟩
    obtain ⟨k, hk | hk⟩ := WeilGroupFrobeniusDegree.deg_norm hd
    · have hi := WeilGroupFrobeniusDegree.deg_inv hk
      have e := hr g⁻¹ (inv_mem hg) 0 k hi
      rw [frob hi, z0] at e
      have w1 := matrix_one_map_ringHom (show r g⁻¹ * r g = 1 by
        rw [← m1 g⁻¹ (inv_mem hg) g hg ⟨_, _, hi⟩ ⟨_, _, hk⟩, inv_mul_cancel, r1])
      have w2 := matrix_one_map_ringHom (show r' g * r' g⁻¹ = 1 by
        rw [← m2 g hg g⁻¹ (inv_mem hg) ⟨_, _, hk⟩ ⟨_, _, hi⟩, mul_inv_cancel, r1'])
      calc (r' g).map (algebraMap (Qp p) (TT p)) * c
          = (r' g).map (algebraMap (Qp p) (TT p)) * c *
            ((r g⁻¹).map (algebraMap _ _) * (r g).map (algebraMap _ _)) := by rw [w1, mul_one]
        _ = (r' g).map (algebraMap (Qp p) (TT p)) * (c * (r g⁻¹).map (algebraMap _ _)) *
            (r g).map (algebraMap _ _) := by simp only [mul_assoc]
        _ = ((r' g).map (algebraMap (Qp p) (TT p)) * (r' g⁻¹).map (algebraMap _ _)) * c *
            (r g).map (algebraMap _ _) := by rw [e]; simp only [mul_assoc]
        _ = c * (r g).map (algebraMap _ _) := by rw [w2, one_mul]
    · have e := hr g hg 0 k hk
      rw [frob hk, z0] at e
      exact e.symm
  have : Infinite (Qp p) := Infinite.of_injective (Nat.cast : ℕ → Qp p) Nat.cast_injective
  obtain ⟨Z, hZ⟩ := MatrixDescent.descent (K := Qp p) (L := TT p) (ι := Option {g : Γ p // g ∈ H ∧ InWeilGroup g})
    (fun j => j.elim N' fun g => r' g.1) (fun j => j.elim N fun g => r g.1) c hc (fun j => by
      cases j with
      | none => exact hN
      | some g => exact key g.1 g.2.1 g.2.2)
  exact ⟨Z, hZ none, fun g hg hw => hZ (some ⟨g, hg, hw⟩)⟩

end
end SemistableCompatibility.WeilDeligneUniqueness
end
section

open PadicHodge

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weilDeligne_unique_up_to_conjugacy : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N r' N', IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ r' N' →
    ∃ Y : GL (Fin n) (Qp p), N' * Y.val = Y.val * N ∧ ∀ g ∈ H, InWeilGroup g → r' g * Y.val = Y.val * r g :=
  fun _ _ _ _ _ _ _ h h' => WeilDeligneUniqueness.weilDeligne_unique_up_to_conj h h'

theorem wd_conj : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N (Y : GL (Fin n) (Qp p)), IsWeilDeligneRepOf H ρ r N →
    IsWeilDeligneRepOf H ρ (fun g => Y⁻¹.val * r g * Y.val) (Y⁻¹.val * N * Y.val) :=
  fun _ _ _ _ _ Y h => WeilDeligneMatrixConjugation.wd_conj Y h

theorem wd_str : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N, IsWeilDeligneRepOf H ρ r N → IsNilpotent N ∧
    (∀ g ∈ H, InWeilGroup g → IsUnit (r g)) ∧ (∀ g ∈ H, ∀ h ∈ H, InWeilGroup g → InWeilGroup h → r (g * h) = r g * r h) ∧
    (∀ g ∈ H, ∀ a b, Deg g a b → (p : Qp p) ^ b • (r g * N) = (p : Qp p) ^ a • (N * r g)) ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → Deg g 0 0 → r g = 1 :=
  fun _ _ _ _ _ h => WeilDeligneStructure.wd_str h

theorem weilDeligne_semistable : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N, IsWeilDeligneRepOf H ρ r N →
    (∀ g ∈ H, Deg g 0 0 → r g = 1) → SSt H ρ :=
  fun _ _ _ _ _ h hr => SemistableOfTrivialInertia.weilDeligne_semistable h hr

end
end SemistableCompatibility
end
