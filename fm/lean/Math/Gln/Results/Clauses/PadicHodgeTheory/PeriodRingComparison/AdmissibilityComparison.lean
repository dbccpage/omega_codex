import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldStatement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.AdmissibilityInvariants

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring

namespace AdmissibilityComparison

open Admissible

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem pick_field {F : Type} [CommRing F] (field : IsField F) {s : Set (Fin n → F)} (h : Submodule.span F s = ⊤) :
    ∃ Y : Matrix (Fin n) (Fin n) F, IsUnit Y ∧ ∀ j, (fun l => Y l j) ∈ s := by
  let _ := field.toField
  obtain ⟨f, mem, -, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq F s
  have e : n = Module.finrank F (Submodule.span F s) := by rw [h]; simp
  exact ⟨.of fun l j => f (Fin.cast e j) l, linearIndependent_cols_iff_isUnit.1 (ind.comp _ (Fin.cast_injective e)), fun j => mem _⟩

def up (ρ : Γ p → GL (Fin n) ℚ_[p]) (g : Γ p) : GL (Fin n) (Qp p) := GeneralLinearGroup.map (algebraMap ℚ_[p] (Qp p)) (ρ g)

variable {K : PadicCoeffField p} {ρ : Γ p → GL (Fin n) ℚ_[p]} {B : Type} [CommRing B] [Algebra ℤ_[p] B] {σ : Γ p → B →ₐ[ℤ_[p]] B} (q : Z.PadicAlgebraStructure p B)

theorem alg_eq (r : ℚ_[p]) : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] B) (algebraMap ℚ_[p] _ r) = 1 ⊗ₜ q.q r := by
  change algebraMap _ (Qp p) r ⊗ₜ 1 = _
  rw [Algebra.algebraMap_eq_smul_one, Z.q_tmul q, mul_one]

variable (σ K ρ) in
def GaloisInvariantVectors : Set (Fin n → B) := {v | ∀ g ∈ K.fixingSubgroup, ((ρ g).val.map q.q *ᵥ fun l => σ g (v l)) = v}

theorem co_mem {d} (h : d ∈ D σ K (up ρ)) (l) : (fun i => Z.co q l (d i)) ∈ GaloisInvariantVectors K ρ σ q := fun g hg => funext fun i => by
  have e := congrArg (Z.co q l) (congrFun (mem_D.1 h g hg) i)
  refine Eq.trans ?_ e
  change ∑ m, q.q ((ρ g).val i m) * σ g (Z.co q l (d m)) =
    Z.co q l (∑ m, algebraMap (Qp p) _ (algebraMap ℚ_[p] _ ((ρ g).val i m)) * coeffTensorMap (Qp p) (σ g) (d m))
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [alg_eq q, mul_comm (_ ⊗ₜ _), Z.co_mul, Z.co_cmap_eq_map_co q q, mul_comm]

theorem tmul_mem {v} (h : v ∈ GaloisInvariantVectors K ρ σ q) : (fun i => (1 : Qp p) ⊗ₜ[ℤ_[p]] v i) ∈ D σ K (up ρ) := mem_D.2 fun g hg => funext fun i => by
  refine Eq.trans ?_ (congrArg (fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] z) (congrFun (h g hg) i))
  change ∑ m, algebraMap (Qp p) _ (algebraMap ℚ_[p] _ ((ρ g).val i m)) * (1 : Qp p) ⊗ₜ[ℤ_[p]] σ g (v m) =
    1 ⊗ₜ ∑ m, q.q ((ρ g).val i m) * σ g (v m)
  simp only [alg_eq q, tmul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem span_inv (h : HasBasis σ K (up ρ)) : Submodule.span B (GaloisInvariantVectors K ρ σ q) = ⊤ := by
  obtain ⟨Y, hY⟩ := basis_iff.1 h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := Qp p))
  have key (j) (c : Qp p ⊗[ℤ_[p]] B) : (fun i => Z.co q l (c * Y.val i j)) ∈ Submodule.span B (GaloisInvariantVectors K ρ σ q) := by
    induction c using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero]; exact zero_mem _
    | add x y a b => simp only [add_mul, map_add]; exact add_mem a b
    | tmul a x =>
      have e (w : Qp p ⊗[ℤ_[p]] B) : a ⊗ₜ x * w = (a • w) * 1 ⊗ₜ x := by
        rw [smul_mul_assoc, ← mul_smul_comm, smul_tmul', smul_eq_mul, mul_one, mul_comm]
      simp only [e, Z.co_mul, mul_comm _ x]
      exact Submodule.smul_mem _ x (Submodule.subset_span (co_mem q (Submodule.smul_mem _ a (hY j)) l))
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have e : y = ∑ j, fun i => Z.co q l ((Y⁻¹.val *ᵥ fun i => 1 ⊗ₜ y i) j * Y.val i j) := funext fun i => by
    have := congrArg (Z.co q l) (congrFun (expand Y fun i => 1 ⊗ₜ y i) i)
    rw [Z.co_tmul, hl, map_one, one_mul, Finset.sum_apply, map_sum] at this
    rw [Finset.sum_apply]
    exact this
  rw [e]
  exact sum_mem fun j _ => key j _

variable (b : Base p) {j : B →ₐ[ℤ_[p]] BdR p} (inj : Function.Injective j) (act : ∀ g x, j (σ g x) = σD g (j x)) [FiniteDimensional ℚ_[p] K]
include b inj act

theorem basis_descends : HasBasis σ K (up ρ) ↔ ∃ M : GL (Fin n) B, ∀ k, (fun l => M.val l k) ∈ GaloisInvariantVectors K ρ σ q := by
  let ι : B →ₐ[ℤ_[p]] Qp p ⊗[ℤ_[p]] B := Algebra.TensorProduct.includeRight
  refine ⟨fun h => ?_, fun ⟨M, h⟩ => basis_iff.2 ⟨Units.map ι.mapMatrix.toRingHom.toMonoidHom M, fun k => tmul_mem q (h k)⟩⟩
  obtain ⟨X, unitX, hX⟩ := pick_field (field b) (span_top (V' := (fun v l => j (v l)) '' GaloisInvariantVectors K ρ σ q) j.toRingHom
    (fun v hv => ⟨v, hv, rfl⟩) (span_inv q h))
  choose v hv e using hX
  obtain ⟨V, hV⟩ := basis_iff.1 h
  let Y : Matrix (Fin n) (Fin n) B := .of fun l k => v k l
  have eY : (coeffTensorMap (Qp p) j).mapMatrix (ι.mapMatrix Y) = (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p)).mapMatrix X :=
    Matrix.ext fun l k => congrArg (fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] z) (congrFun (e k) l)
  have unit : IsUnit (V⁻¹.val * ι.mapMatrix Y).det := by
    refine unit_of_integral (coeffTensorMap (Qp p) j) (W.coeffTensorMap_injective inj) (W.inv_int K.fixingSubgroup_isOpen _ fun g hg => ?_) ?_
    · rw [b.words.inducedMapEq]
      refine (square (F := j.toLinearMap) (act g) _).symm.trans (congrArg (coeffTensorMap (Qp p) j) ?_)
      rw [AlgHom.map_det]
      exact congrArg det (Matrix.ext fun i k => coord_fixed V hV (tmul_mem q (hv k)) i g hg)
    · rw [AlgHom.map_det, map_mul, eY, ← isUnit_iff_isUnit_det]
      exact (V⁻¹.isUnit.map _).mul (unitX.map _)
  rw [det_mul, ← AlgHom.map_det] at unit
  obtain ⟨z, e⟩ := (isUnit_of_mul_isUnit_right unit).exists_left_inv
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := Qp p))
  have e := (Z.co_mul q l z Y.det).symm.trans (congrArg (Z.co q l) e)
  rw [Algebra.TensorProduct.one_def, Z.co_tmul, hl, map_one, one_mul] at e
  obtain ⟨U, eU⟩ := (isUnit_iff_isUnit_det Y).2 (.of_mul_eq_one_right _ e)
  exact ⟨U, fun k => by rw [eU]; exact hv k⟩

include q in
theorem admissible_iff {v f i} (t : IsPeriodRingIdentification (ℓ := p) v f i) {S : Subring (FontaineMazurTheory.DeRhamPeriods p)} (hS : (Set.range fun x => f (j x)) = S)
    {ρ₀ : K.fixingSubgroup →* GL (Fin n) ℚ_[p]} (hρ : ∀ g : K.fixingSubgroup, ρ g = ρ₀ g) :
    PeriodRingTheory.Admissible p (PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]) S ⊤ ρ₀ ↔ HasBasis σ K (up ρ) := by
  obtain ⟨c, hc⟩ : ∃ c : B →+* FontaineMazurTheory.DeRhamPeriods p, ∀ x, f (j x) = c x := ⟨f.toRingHom.comp j.toRingHom, fun _ => rfl⟩
  have ic : Function.Injective c := fun x y e => inj (f.injective (by rw [hc, hc, e]))
  have im := Matrix.map_injective (m := Fin n) (n := Fin n) ic
  have rat : c.comp q.q = (PeriodRingTheory.toB p _).comp (PeriodRingTheory.qp p _) := IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun a => by
    refine (congrArg c (q.h a)).trans ((hc _).symm.trans ((congrArg f (j.commutes a)).trans ((t.base (zpW p _ a)).trans
      (congrArg _ (.trans ?_ (PeriodRingTheory.qp_coe_eq_zp a).symm)))))
    exact congrArg (PeriodRingTheory.iota p _) (wittVector_map_padicInt _ a))
  have key (M : Matrix (Fin n) (Fin n) B) (g : K.fixingSubgroup) (φ : FontaineMazurTheory.DeRhamPeriods p →+* FontaineMazurTheory.DeRhamPeriods p) (h : ∀ x, φ (f x) = f (σD g x)) :
      PeriodRingTheory.deRhamRepMatrix p _ ρ₀ g * (M.map c).map φ = ((ρ g).val.map q.q * M.map (σ g)).map c := by
    rw [Matrix.map_mul, PeriodRingTheory.deRhamRepMatrix, ← rat, hρ]
    refine congrArg₂ _ rfl (Matrix.ext fun k l => ?_)
    change φ (c _) = c (σ g _)
    rw [← hc, ← hc, h, act]
  simp only [hc] at hS
  rw [basis_descends q b inj act]
  constructor
  · rintro ⟨M, N, hM, hN, one, h⟩
    choose M' hM using fun k l => hS.ge (hM k l)
    choose N' hN using fun k l => hS.ge (hN k l)
    obtain rfl : (Matrix.of M').map c = M := Matrix.ext hM
    obtain rfl : (Matrix.of N').map c = N := Matrix.ext hN
    have one : Matrix.of M' * Matrix.of N' = 1 := im (by
      simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero c) (map_one c)] using one)
    refine ⟨⟨_, _, one, mul_eq_one_comm.1 one⟩, fun k g hg => funext fun l => ?_⟩
    have lift (x) : f.toRingHom.comp ((σD g).toRingHom.comp f.symm.toRingHom) (f x) = f (σD g x) :=
      congrArg (fun y => f (σD g y)) (f.symm_apply_apply x)
    exact congrFun₂ (im ((key _ ⟨g, hg⟩ _ lift).symm.trans (h ⟨g, hg⟩ trivial _ ((t.act g _).2 lift)))) l k
  · rintro ⟨M, h⟩
    refine ⟨M.val.map c, M⁻¹.val.map c, fun _ _ => hS.le ⟨_, rfl⟩, fun _ _ => hS.le ⟨_, rfl⟩, ?_, fun g _ φ lift => ?_⟩
    · rw [← Matrix.map_mul, M.mul_inv, Matrix.map_one _ (map_zero c) (map_one c)]
    · exact (key _ g φ ((t.act g φ).1 lift)).trans (Matrix.ext fun l k => congrArg c (congrFun (h k g g.2) l))

end AdmissibilityComparison

open AdmissibilityComparison Admissible in
theorem admissibleAgrees (B : ∀ (p : ℕ) [Fact p.Prime], Base p) (S : ∀ (p : ℕ) [Fact p.Prime], St_basis p) (T : PeriodRingsComparison) (Fn : Functors) :
    AdmissibleAgrees := fun p _ n K ρ₀ ρ fin cont hρ => by
  have b := B p
  have rep : IsRep K (up ρ) := ⟨fin, fun g hg h hh => by
      rw [up, up, up, hρ ⟨g, hg⟩, hρ ⟨h, hh⟩, ← map_mul, ← map_mul, ← hρ]; rfl,
    continuousOn_iff_continuous_restrict.2 (((Units.continuous_val.comp cont).matrix_map (continuous_algebraMap ℚ_[p] (Qp p))).congr
      fun g => congrArg (fun X : GL (Fin n) ℚ_[p] => X.val.map (algebraMap ℚ_[p] (Qp p))) (hρ g).symm)⟩
  obtain ⟨c, s, d⟩ := S p n K _ rep
  obtain ⟨c', s', d'⟩ := (Fn p n K _ rep).2.1 ℚ_[p] (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Qp p)) ρ fun _ _ => rfl
  obtain ⟨-, v, f, j, -, -, t, ⟨-, cris, st⟩, -⟩ := T p
  obtain ⟨qc⟩ := nonempty_algebra_of_isUnit_prime b.laws.away.2
  obtain ⟨qs, -⟩ := exists_QA_NS_mul_comm b
  exact ⟨(admissible_iff qc b b.cris.injective.2 (fun g x => by
      rw [← b.laws.toDeRham_cris.2, cris_act, b.laws.toDeRham_act, b.laws.toDeRham_cris.2]) t cris hρ).trans (c'.trans c).symm,
    (admissible_iff qs b b.inj b.laws.toDeRham_act t st hρ).trans (s'.trans s).symm,
    (admissible_iff (j := .id _ _) (σ := σD) (S := ⊤) Z.q2 b (fun _ _ => id) (fun _ _ => rfl) t f.surjective.range_eq hρ).trans (d'.trans d).symm⟩

end MainClauses.ArithmeticGeometry.Ring
