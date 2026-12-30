import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.AdmissibilityAlgebra

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring.Admissible

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K L : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)}

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
  {σ : Γ p → B →ₐ[ℤ_[p]] B} {σ' : Γ p → B' →ₐ[ℤ_[p]] B'}

theorem baseChangeMap_tmul (f : B →ₐ[ℤ_[p]] B') (a : Qp p) (x) : coeffTensorMap (Qp p) f (a ⊗ₜ x) = a ⊗ₜ f x := rfl

theorem onPeriods_alg (f : B →ₐ[ℤ_[p]] B') (d) : onPeriods (Qp p) n f.toLinearMap d = fun l => coeffTensorMap (Qp p) f (d l) := rfl

theorem onPeriods_inj {f : B →ₐ[ℤ_[p]] B'} (h : Function.Injective f) : Function.Injective (onPeriods (Qp p) n f.toLinearMap) :=
  fun _ _ e => funext fun l => W.coeffTensorMap_injective h (congrFun e l)

theorem mem_D' {d} : d ∈ D σ K ρ ↔ ∀ g ∈ K.fixingSubgroup, diagonalAction σ ρ g d = d := by
  simp only [D, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]

theorem mem_D {d} : d ∈ D σ K ρ ↔
    ∀ g ∈ K.fixingSubgroup, ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => coeffTensorMap (Qp p) (σ g) (d l)) = d := mem_D'

theorem D_mono (le : K ≤ L) : D σ K ρ ≤ D σ L ρ := fun _ h =>
  mem_D.2 fun g hg => mem_D.1 h g (IntermediateField.fixingSubgroup_le le hg)

theorem columns (Y : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] B)) :
    (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * Y.map (coeffTensorMap (Qp p) (σ g)) = Y) ↔ ∀ j, (fun l => Y l j) ∈ D σ K ρ :=
  ⟨fun h j => mem_D.2 fun g hg => funext fun l => congrFun₂ (h g hg) l j,
    fun h g hg => Matrix.ext fun l j => congrFun (mem_D.1 (h j) g hg) l⟩

theorem basis_iff : HasBasis σ K ρ ↔ ∃ Y : GL (Fin n) (Qp p ⊗[ℤ_[p]] B), ∀ j, (fun l => Y.val l j) ∈ D σ K ρ :=
  exists_congr fun _ => columns _

theorem span_of_basis (h : HasBasis σ K ρ) : Submodule.span (Qp p ⊗[ℤ_[p]] B) (D σ K ρ).carrier = ⊤ := by
  obtain ⟨Y, h⟩ := basis_iff.1 h
  refine Submodule.eq_top_iff'.2 fun y => ?_
  rw [expand Y y]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (h j))

theorem coord_fixed (Y : GL (Fin n) (Qp p ⊗[ℤ_[p]] B)) (h : ∀ j, (fun l => Y.val l j) ∈ D σ K ρ) {d} (hd : d ∈ D σ K ρ) (j) :
    ∀ g ∈ K.fixingSubgroup, coeffTensorMap (Qp p) (σ g) ((Y⁻¹.val *ᵥ d) j) = (Y⁻¹.val *ᵥ d) j := fun g hg =>
  coordinates (coeffTensorMap (Qp p) (σ g)).toRingHom Y ((columns _).2 h g hg) (mem_D.1 hd g hg) j

theorem smul_D {c} (hc : ∀ g ∈ K.fixingSubgroup, σ g c = c) {d} (hd : d ∈ D σ K ρ) : ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • d ∈ D σ K ρ :=
  mem_D.2 fun g hg => by
    conv_rhs => rw [← mem_D.1 hd g hg, ← mulVec_smul]
    congr 1
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, baseChangeMap_tmul, hc g hg]

theorem square {F : B →ₗ[ℤ_[p]] B'} {s : B →ₐ[ℤ_[p]] B} {s' : B' →ₐ[ℤ_[p]] B'} (h : ∀ x, F (s x) = s' (F x)) (x) :
    F.baseChange (Qp p) (coeffTensorMap (Qp p) s x) = coeffTensorMap (Qp p) s' (F.baseChange (Qp p) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => simp only [baseChangeMap_tmul, LinearMap.baseChange_tmul, h]
  | add x y a b => simp only [map_add, a, b]

theorem natural {F : B →ₗ[ℤ_[p]] B'} (h : ∀ g x, F (σ g x) = σ' g (F x)) (g d) :
    onPeriods (Qp p) n F (diagonalAction σ ρ g d) = diagonalAction σ' ρ g (onPeriods (Qp p) n F d) := by
  ext l
  change F.baseChange (Qp p) (∑ m, algebraMap _ _ ((ρ g).val l m) * coeffTensorMap (Qp p) (σ g) (d m)) =
    ∑ m, algebraMap _ _ ((ρ g).val l m) * coeffTensorMap (Qp p) (σ' g) (F.baseChange (Qp p) (d m))
  simp only [← Algebra.smul_def, map_sum, map_smul, square (h g)]

theorem map_D {F : B →ₗ[ℤ_[p]] B'} (h : ∀ g x, F (σ g x) = σ' g (F x)) {d} (hd : d ∈ D σ K ρ) : onPeriods (Qp p) n F d ∈ D σ' K ρ :=
  mem_D'.2 fun g hg => by rw [← natural h, mem_D'.1 hd g hg]

theorem basis_map (f : B →ₐ[ℤ_[p]] B') (h : ∀ g x, f (σ g x) = σ' g (f x)) (hb : HasBasis σ K ρ) : HasBasis σ' K ρ :=
  let ⟨Y, k⟩ := basis_iff.1 hb
  basis_iff.2 ⟨Units.map (coeffTensorMap (Qp p) f).mapMatrix.toRingHom.toMonoidHom Y, fun j => map_D (F := f.toLinearMap) h (k j)⟩

theorem of_coordinates (q : Z.PadicAlgebraStructure p B) (M : Submodule (Qp p) (Qp p ⊗[ℤ_[p]] B)) {x} (h : ∀ l, (1 : Qp p) ⊗ₜ Z.co q l x ∈ M) : x ∈ M := by
  obtain ⟨ι, s, b, l, e⟩ := Z.co_rep q x
  rw [e]
  refine sum_mem fun i _ => ?_
  simpa only [smul_tmul', smul_eq_mul, mul_one] using M.smul_mem (b i) (h (l i))

theorem co_fixed (q : Z.PadicAlgebraStructure p B) {x} (h : ∀ g ∈ K.fixingSubgroup, coeffTensorMap (Qp p) (σ g) x = x) (l) :
    ∀ g ∈ K.fixingSubgroup, σ g (Z.co q l x) = Z.co q l x := fun g hg => by rw [← Z.co_cmap_eq_map_co q q, h g hg]

theorem nonempty_algebra_of_isUnit_prime (h : IsUnit (p : B)) : Nonempty (Z.PadicAlgebraStructure p B) := by
  have unit (a : nonZeroDivisors ℤ_[p]) : IsUnit (algebraMap ℤ_[p] B a) := by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero a.2), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (h.pow _)
  exact ⟨IsLocalization.lift unit, fun a => IsLocalization.lift_eq unit a⟩

end

theorem IsRep.res (h : IsRep K ρ) (le : K ≤ L) (fin : FiniteDimensional ℚ_[p] L) : IsRep L ρ :=
  have k := IntermediateField.fixingSubgroup_le le
  ⟨fin, fun a ha c hc => h.mul a (k ha) c (k hc), h.continuous.mono k⟩

theorem NS_eq_neg_derivative (x : Bst p) : BstMonodromy x = -Polynomial.derivative x := rfl

theorem NS_pow_eq_iterate_derivative (x : Bst p) (m : ℕ) : (BstMonodromy ^ m : Module.End ℤ_[p] (Bst p)) x = (-1) ^ m * Polynomial.derivative^[m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m k =>
    rw [pow_succ, Module.End.mul_apply, NS_eq_neg_derivative, map_neg, k, Function.iterate_succ_apply]
    ring

theorem mono_pow (m : ℕ) (d l) : (mono p (Qp p) n ^ m) d l = (BstMonodromy.baseChange (Qp p) ^ m : Module.End (Qp p) _) (d l) := by
  induction m generalizing d with
  | zero => rfl
  | succ m k => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, k]; rfl

theorem mono_nil (d) : ∀ᶠ m in Filter.atTop, (mono p (Qp p) n ^ m) d = 0 := by
  have key (x : Qp p ⊗[ℤ_[p]] Bst p) : ∀ᶠ m : ℕ in Filter.atTop, (BstMonodromy.baseChange (Qp p) ^ m : Module.End (Qp p) _) x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, Filter.eventually_true]
    | tmul a x =>
      refine (Filter.eventually_gt_atTop x.natDegree).mono fun m hm => ?_
      rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, NS_pow_eq_iterate_derivative, Polynomial.iterate_derivative_eq_zero hm, mul_zero, tmul_zero]
    | add x y a c => exact (a.and c).mono fun m h => by rw [map_add, h.1, h.2, add_zero]
  exact (Filter.eventually_all.2 fun l => key (d l)).mono fun m h => funext fun l => (mono_pow m d l).trans (h l)

theorem cris_act (g : Γ p) (x) : crisToSt p (σB g x) = σS g (crisToSt p x) := (W.galois_bst_C g x).symm

variable (b : Base p)
include b

theorem exists_QA_NS_mul_comm : ∃ q : Z.PadicAlgebraStructure p (Bst p), ∀ r x, BstMonodromy (q.q r * x) = q.q r * BstMonodromy x := by
  obtain ⟨q⟩ := nonempty_algebra_of_isUnit_prime b.laws.away.2
  refine ⟨⟨Polynomial.C.comp q.q, fun a => by rw [RingHom.comp_apply, q.h, Polynomial.algebraMap_apply]⟩, fun r x => ?_⟩
  rw [NS_eq_neg_derivative, NS_eq_neg_derivative, mul_neg]
  exact congrArg Neg.neg (Polynomial.derivative_C_mul (q.q r) x)

theorem field : IsField (BdR p) :=
  have := b.laws.deRham.1
  have := b.laws.deRham.2.2.1
  (IsFractionRing.toField (BdRPlus p) (K := BdR p)).toIsField

theorem fZ_fixed {a} (ha : a ∈ K) : ∀ g ∈ K.fixingSubgroup, σD g (W.fZ p a) = W.fZ p a := fun g hg => by
  rw [b.laws.action_deRham.2.2, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a ha]

theorem ker_mono (x : Qp p ⊗[ℤ_[p]] Bst p) : BstMonodromy.baseChange (Qp p) x = 0 ↔ ∃ y, coeffTensorMap (Qp p) (crisToSt p) y = x := by
  obtain ⟨q, hq⟩ := exists_QA_NS_mul_comm b
  constructor
  · intro h
    have key (l x) : Z.co q l (BstMonodromy.baseChange (Qp p) x) = BstMonodromy (Z.co q l x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x => rw [LinearMap.baseChange_tmul, Z.co_tmul, Z.co_tmul, hq]
      | add x y a c => simp only [map_add, a, c]
    refine of_coordinates q (LinearMap.range (coeffTensorMap (Qp p) (crisToSt p)).toLinearMap) fun l => ?_
    obtain ⟨y, e⟩ := (b.laws.mono_exact.2.1 (Z.co q l x)).1 (by rw [← key, h, map_zero])
    exact ⟨1 ⊗ₜ y, congrArg (fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] z) e⟩
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x => rw [baseChangeMap_tmul, LinearMap.baseChange_tmul, (b.laws.mono_exact.2.1 (crisToSt p x)).2 ⟨x, rfl⟩, tmul_zero]
    | add x y a c => simp only [map_add, a, c, add_zero]

theorem fixed_cris [fin : FiniteDimensional ℚ_[p] K] {x} (h : ∀ g ∈ K.fixingSubgroup, coeffTensorMap (Qp p) (σS g) x = x) :
    ∃ y, coeffTensorMap (Qp p) (crisToSt p) y = x := by
  obtain ⟨q, -⟩ := exists_QA_NS_mul_comm b
  refine of_coordinates q (LinearMap.range (coeffTensorMap (Qp p) (crisToSt p)).toLinearMap) fun l => ?_
  obtain ⟨a, ha, e⟩ := ((b.const.semistable K fin).1 _).1 (co_fixed q h l)
  obtain ⟨y, e'⟩ := (b.const.semistable K fin).2 a ha
  exact ⟨1 ⊗ₜ y, congrArg (fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] z) (b.inj ((b.laws.toDeRham_cris.2 y).trans (e'.trans e.symm)))⟩

theorem cris_eq : (Dcris K ρ).map (onPeriods _ n (crisToSt p).toLinearMap) = FontaineDst K ρ ⊓ LinearMap.ker (mono p _ n) := by
  ext d
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨map_D cris_act hd, funext fun l => (ker_mono b _).2 ⟨d l, rfl⟩⟩
  · rintro ⟨hd, hN⟩
    choose y hy using fun l => (ker_mono b (d l)).1 (congrFun hN l)
    obtain rfl : onPeriods _ n (crisToSt p).toLinearMap y = d := funext hy
    refine ⟨y, mem_D'.2 fun g hg => onPeriods_inj b.laws.mono_exact.1 ?_, rfl⟩
    rw [natural (σ' := σS) cris_act, mem_D'.1 hd g hg]

theorem semistableToDeRham_mem_deRhamModule {d} (h : d ∈ FontaineDst K ρ) : semistableToDeRham p (Qp p) n d ∈ FontaineDdR K ρ := map_D b.laws.toDeRham_act h

theorem overK_le : scalarExtensionInDeRham K (FontaineDst K ρ) ≤ FontaineDdR K ρ := Submodule.span_le.2 <| by
  rintro _ ⟨a, ha, m, hm, rfl⟩
  exact smul_D (fZ_fixed b ha) (semistableToDeRham_mem_deRhamModule b hm)

theorem subobject : IsSubobject K ρ (FontaineDst K ρ) :=
  ⟨le_rfl, fun a ha c e _ h => smul_D (fun g hg => b.inj (by rw [b.laws.toDeRham_act, e, fZ_fixed b ha g hg])) h,
    fun _ h => map_D (fun g x => (b.laws.act_phi g x).symm) h, fun _ h => map_D (fun g x => (b.laws.act_mono g x).symm) h⟩

theorem mono_phi : mono p (Qp p) n * semistableFrobenius p _ n = (p : Qp p) • (semistableFrobenius p _ n * mono p _ n) := by
  refine LinearMap.ext fun d => funext fun l => ?_
  change BstMonodromy.baseChange (Qp p) (coeffTensorMap (Qp p) φS (d l)) = (p : Qp p) • coeffTensorMap (Qp p) φS (BstMonodromy.baseChange (Qp p) (d l))
  induction d l using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul a x =>
    rw [baseChangeMap_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, baseChangeMap_tmul, b.laws.mono_phi, Nat.cast_smul_eq_nsmul,
      ← nsmul_eq_mul, tmul_smul]
  | add x y a c => simp only [map_add, a, c, smul_add]

theorem finrank_scalarExtensionInDeRham [fin : FiniteDimensional ℚ_[p] K] {M : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] Bst p)} [FiniteDimensional (Qp p) M]
    (h : IsSubobject K ρ M) :
    Module.finrank (Qp p) (scalarExtensionInDeRham K M) * Module.finrank ℚ_[p] (unramifiedPart K) = Module.finrank (Qp p) M * Module.finrank ℚ_[p] K := by
  have le : unramifiedPart K ≤ K := inf_le_left
  obtain ⟨e, a, mem, ind, gen, dim⟩ := relative_basis le
  obtain ⟨q, -⟩ := exists_QA_NS_mul_comm b
  let Φ : (Fin e → M) →ₗ[Qp p] Fin n → Qp p ⊗[ℤ_[p]] BdR p :=
    { toFun m := ∑ i, ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p (a i)) • semistableToDeRham p _ n (m i)
      map_add' _ _ := by simp only [Pi.add_apply, Submodule.coe_add, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' c _ := by simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, smul_comm _ c, Finset.smul_sum, RingHom.id_apply] }
  have val (m) : Φ m = ∑ i, ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p (a i)) • semistableToDeRham p _ n (m i) := rfl
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun m hm => funext fun i => Subtype.ext <| funext fun l =>
    Z.co_ext q fun c => by
      have e : ∑ i, coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) ((m i).val l) * (1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p (a i) = 0 := by
        have e := congrFun hm l
        rw [val, Finset.sum_apply] at e
        exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) e
      have e := congrArg (Z.co Z.q2 c) e
      simp only [map_sum, Z.co_mul, Z.co_cmap_eq_map_co q, map_zero, mul_comm (semistableRingToDeRhamRing p _)] at e
      exact (congrFun (b.const.disjoint K _ a _ mem ind e) i).trans (map_zero _).symm
  have range : LinearMap.range Φ = scalarExtensionInDeRham K M := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨m, rfl⟩
      rw [val]
      exact sum_mem fun i _ => Submodule.subset_span ⟨a i, mem i, m i, (m i).2, rfl⟩
    · rintro _ ⟨x, hx, m, hm, rfl⟩
      obtain ⟨c, rfl⟩ := gen x hx
      choose y hy using fun i => (b.const.semistable K fin).2 _ (c i).2
      have hy (i) := (b.laws.toDeRham_cris.2 _).trans (hy i)
      refine ⟨fun i => ⟨_, h.smul _ (le (c i).2) _ (hy i) m hm⟩, ?_⟩
      rw [val, map_sum, tmul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => funext fun l => ?_
      change _ * coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) (_ * m l) = _ * coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) (m l)
      rw [map_mul, baseChangeMap_tmul, hy, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
  rw [← range, LinearMap.finrank_range_of_inj inj, Module.finrank_pi_fintype, ← dim]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem scalarExtensionInDeRham_eq_deRhamModule [fin : FiniteDimensional ℚ_[p] K] (h : HasBasis σS K ρ) : scalarExtensionInDeRham K (FontaineDst K ρ) = FontaineDdR K ρ := by
  refine le_antisymm (overK_le b) fun d hd => ?_
  obtain ⟨Y, h⟩ := basis_iff.1 h
  let Y' : GL (Fin n) _ := Units.map (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).mapMatrix.toRingHom.toMonoidHom Y
  rw [expand Y' d]
  refine sum_mem fun j _ => ?_
  refine of_coordinates Z.q2 ((scalarExtensionInDeRham K (FontaineDst K ρ)).comap ((LinearMap.toSpanSingleton _ _ fun l => Y'.val l j).restrictScalars (Qp p)))
    (x := (Y'⁻¹.val *ᵥ d) j) fun l => ?_
  obtain ⟨a, ha, e⟩ := (b.const.deRham K fin _).1 (co_fixed Z.q2 (coord_fixed Y' (fun j => semistableToDeRham_mem_deRhamModule b (h j)) hd j) l)
  rw [e]
  exact Submodule.subset_span ⟨a, ha, _, h j, rfl⟩

theorem exists_isUnit_matrix_of_span_deRham (V : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] BdR p)) (h : Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) V.carrier = ⊤) :
    ∃ Y : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] BdR p), IsUnit Y ∧ ∀ j, (fun l => Y l j) ∈ V := by
  have := (field b).nontrivial
  have : CharZero (BdR p) := charZero_of_injective_ringHom (W.fZ p).toRingHom.injective
  let _ : Algebra (BdR p) (Qp p ⊗[ℤ_[p]] BdR p) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  refine pick (field b) (fun t => ?_) (fun a => ?_) V h
  · induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a x =>
      have : a ⊗ₜ x = x • algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdR p) a := by
        change _ = (1 : Qp p) ⊗ₜ[ℤ_[p]] x * a ⊗ₜ 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | add x y a c => exact add_mem a c
  · refine (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map_of_comp_eq Z.q2.q _ (RingHom.ext fun r => ?_)
    change (1 : Qp p) ⊗ₜ[ℤ_[p]] Z.q2.q r = algebraMap _ (Qp p) r ⊗ₜ 1
    rw [Algebra.algebraMap_eq_smul_one, Z.q_tmul Z.q2, mul_one]

end MainClauses.ArithmeticGeometry.Ring.Admissible
