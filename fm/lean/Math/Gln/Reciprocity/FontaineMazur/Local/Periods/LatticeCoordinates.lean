import Gln.Reciprocity.FontaineMazur.Local.Monodromy.IntegralForm

noncomputable section

open Filter Topology NumberField Module FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Periods

variable {ℓ : ℕ} [Fact ℓ.Prime] (B : AdicBase ℓ)

theorem continuous_algebraMap_padicInt : Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) :=
  (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val

theorem algebraMap_mem_range (c : ℤ_[ℓ]) : algebraMap _ (PadicAlgCl ℓ) c ∈ B.toCl.range := by
  rw [B.range_eq]
  refine PadicInt.denseRange_natCast.induction_on c
    ((Subring.isClosed_topologicalClosure _).preimage continuous_algebraMap_padicInt) fun n => ?_
  rw [map_natCast]; exact natCast_mem ..

scoped instance algebraAdic : Algebra ℤ_[ℓ] B.Adic := RingHom.toAlgebra <|
  (RingEquiv.ofLeftInverse (Function.leftInverse_invFun B.toCl_injective)).symm.toRingHom.comp
    ((algebraMap _ _).codRestrict _ (algebraMap_mem_range B))

@[simp] theorem toCl_algebraMap (c : ℤ_[ℓ]) : B.toCl (algebraMap _ _ c) = algebraMap _ _ c :=
  Function.invFun_eq (algebraMap_mem_range B c)

@[simp] theorem toCl_smul (c : ℤ_[ℓ]) (x : B.Adic) : B.toCl (c • x) = c • B.toCl x := by
  simp [Algebra.smul_def]

scoped instance : FaithfulSMul ℤ_[ℓ] B.Adic := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b h => by
  have := congrArg B.toCl h
  rw [toCl_algebraMap, toCl_algebraMap] at this
  exact Subtype.ext ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective this)

scoped instance : Module.Finite ℤ_[ℓ] B.Adic := by
  let b := RingOfIntegers.basis B.E
  let f := Fintype.linearCombination ℤ_[ℓ] fun i => algebraMap _ B.Adic (b i)
  have cont : Continuous fun c => B.toCl (f c) := by
    have := continuous_algebraMap_padicInt (ℓ := ℓ)
    simp only [f, Fintype.linearCombination_apply, map_sum, Algebra.smul_def, map_mul, toCl_algebraMap]
    fun_prop
  refine .of_surjective f fun x => ?_
  obtain ⟨c, h⟩ : B.toCl x ∈ Set.range fun c => B.toCl (f c) := by
    refine closure_minimal ?_ (isCompact_range cont).isClosed (B.range_eq.le ⟨x, rfl⟩)
    rintro _ ⟨a, rfl⟩
    refine ⟨fun i => b.repr a i, (congrArg B.toCl ?_).trans (B.toCl_algebraMap a)⟩
    conv_rhs => rw [← b.sum_repr a]
    simp only [f, Fintype.linearCombination_apply, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  exact ⟨c, B.toCl_injective h⟩

scoped instance : Module.Free ℤ_[ℓ] B.Adic := Module.free_of_finite_type_torsion_free'

def powBase (e : ℕ) (pos : 0 < e) : AdicBase ℓ :=
  { B with
    ϖ := B.ϖ ^ e
    two_le w := (B.two_le w).trans <| by
      simpa using le_self_pow₀ (one_le_two.trans (B.two_le w)) pos.ne'
    dvd_of_dvd' n a := by simpa only [map_pow, ← pow_mul] using B.dvd_of_dvd' (e * n) a
    exists_dvd_sub' n x := by simpa only [map_pow, ← pow_mul] using B.exists_dvd_sub' (e * n) x
    isGenerator := ⟨pow_ne_zero _ B.isGenerator.ne_zero, Ideal.pow_mem_of_mem _ B.isGenerator.mem _ pos,
      fun b h => (B.isGenerator.isCoprime b h).pow_left⟩ }

structure HasStep (m : ℕ) : Prop where
  pos : 0 < m
  associated : Associated B.gen ((ℓ : B.Adic) ^ m)

theorem exists_hasStep : ∃ e pos m, HasStep (powBase B e pos) m := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B.Adic
  have key (x : B.Adic) (pos : 0 < ‖B.toCl x‖) (lt : ‖B.toCl x‖ < 1) : ∃ a > 0, Associated x (π ^ a) := by
    obtain ⟨a, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := x) (by rintro rfl; simp at pos) hπ
    refine ⟨a, Nat.pos_of_ne_zero ?_, h⟩
    rintro rfl
    exact lt.ne (B.isUnit_iff.1 (h.symm.isUnit (by simp)))
  obtain ⟨m, hm, h⟩ := key _ B.norm_gen_pos B.norm_gen_lt
  obtain ⟨e, he, k⟩ := key ℓ (by simpa using NeZero.ne ℓ) (by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']; exact Padic.norm_p_lt_one)
  refine ⟨e, he, m, hm, ?_⟩
  change Associated (algebraMap _ B.Adic (B.ϖ ^ e)) ((ℓ : B.Adic) ^ m)
  rw [map_pow]
  exact h.pow_pow.trans (by rw [pow_right_comm]; exact k.symm.pow_pow)

theorem frequently_hasStep (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ᶠ B in largeBases ℓ, (∃ m, HasStep B m) ∧ ∃ ι, B.embedding ι = σ.comp B.j := by
  rintro ⟨E, _, h⟩
  obtain ⟨B, ι, sub, emb, -⟩ := exists_adicBase E σ zero_lt_one
  obtain ⟨e, pos, step⟩ := exists_hasStep B
  exact h (powBase B e pos) sub ⟨step, ι, emb⟩

variable {B} {m : ℕ} (step : HasStep B m) {M : Type} [AddCommGroup M] [Module B.Adic M] [Module ℤ_[ℓ] M]
  [IsScalarTower ℤ_[ℓ] B.Adic M] {n : Type} [Fintype n] (b : Basis n ℤ_[ℓ] M)

namespace HasStep

include step in
theorem exists_smul_iff (k : ℕ) (x : M) : (∃ y, B.gen ^ k • y = x) ↔ ∀ a, (ℓ : ℤ_[ℓ]) ^ (m * k) ∣ b.repr x a := by
  obtain ⟨u, hu⟩ := step.associated.pow_pow (n := k)
  have e (y : M) : B.gen ^ k • u • y = (ℓ : ℤ_[ℓ]) ^ (m * k) • y := by
    rw [Units.smul_def, smul_smul, hu, ← pow_mul, ← algebraMap_smul B.Adic ((ℓ : ℤ_[ℓ]) ^ _), map_pow, map_natCast]
  rw [(MulAction.surjective u).exists]
  simp only [e]
  constructor
  · rintro ⟨y, rfl⟩ a; simp
  · intro h
    choose c hc using h
    exact ⟨b.equivFun.symm c, b.equivFun.injective <| by
      rw [map_smul, LinearEquiv.apply_symm_apply]; exact funext fun a => (hc a).symm⟩

def coords (k : ℕ) : B.Level M k ≃+ (n → ZMod (ℓ ^ (m * k))) :=
  let f : M →+ n → ZMod (ℓ ^ (m * k)) := .mk' (fun x a => (b.repr x a).toZModPow _) fun _ _ => by ext; simp
  have ker (x) : f x = 0 ↔ (Submodule.Quotient.mk x : B.Level M k) = 0 := by
    rw [B.mk_eq_zero, step.exists_smul_iff b, funext_iff]
    simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
  .ofBijective (show B.Level M k →+ _ from QuotientAddGroup.lift _ f fun x h => (ker x).2 ((Submodule.Quotient.mk_eq_zero _).2 h))
    ⟨(injective_iff_map_eq_zero _).2 (by rintro ⟨x⟩; exact (ker x).1), fun c =>
      ⟨Submodule.Quotient.mk (b.equivFun.symm fun a => (c a).val), funext fun a => by
        change PadicInt.toZModPow _ (b.equivFun (b.equivFun.symm _) a) = _
        rw [LinearEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]⟩⟩

@[simp] theorem coords_mk (k : ℕ) (x : M) (a : n) :
    step.coords b k (Submodule.Quotient.mk x) a = (b.repr x a).toZModPow _ := rfl

theorem coords_map [DecidableEq n] (k : ℕ) (f : M →ₗ[B.Adic] M) (x : B.Level M k) (a : n) :
    step.coords b k (QuotSMulTop.map _ f x) a =
      ∑ c, (LinearMap.toMatrix b b (f.restrictScalars ℤ_[ℓ]) a c).toZModPow _ * step.coords b k x c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [QuotSMulTop.map_apply_mk, coords_mk, ← map_mul, ← map_sum]
  exact congrArg _ (congrFun (LinearMap.toMatrix_mulVec_repr b b (f.restrictScalars ℤ_[ℓ]) x) a).symm

end HasStep

variable {Ω : Type} [Field Ω] [CharZero Ω] {r w : ℕ} {bad : Finset ℕ} [DecidableEq n]
  (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic) (b : Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic))

def leftRep : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ] := (Algebra.leftMulMatrix b).toMonoidHom.comp R

theorem leftRep_apply (g a c) : leftRep R b g a c = b.repr (R g * b c) a := Algebra.leftMulMatrix_eq_repr_mul ..

include step in
theorem continuous_leftRep (form : IsIntegralForm B bad w R) : Continuous (leftRep R b) := by
  refine continuous_of_continuousAt_one _ <| continuousAt_pi.2 fun a => continuousAt_pi.2 fun c => ?_
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt ℓ pos
  filter_upwards [form.eventually_dvd k] with g h
  choose X hX using h
  have e : B.gen ^ k • Matrix.of X = R g - 1 := Matrix.ext fun i j => (hX i j).symm
  have := (step.exists_smul_iff b k ((R g - 1) * b c)).1 ⟨.of X * b c, by rw [← e, smul_mul_assoc]⟩ a
  rw [dist_eq_norm, leftRep_apply, leftRep_apply, map_one, ← Finsupp.sub_apply, ← map_sub, ← sub_mul]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow ..).2 <| Ideal.mem_span_singleton.2 <|
    (pow_dvd_pow _ (Nat.le_mul_of_pos_left k step.pos)).trans this).trans_lt hk

variable (B r) in
theorem exists_nondegenerate : ∃ l : Matrix (Fin r) (Fin r) B.Adic →ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ Y, (∀ X, l (X * Y) = 0) → Y = 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℤ_[ℓ] (one_ne_zero (α := B.Adic))
  refine ⟨l ∘ₗ Matrix.traceLinearMap _ _ _, fun Y h => Matrix.ext fun i j => ?_⟩
  by_contra ne
  obtain ⟨c, hc, x, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[ℓ]) (Y i j)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  have : l (x * Y i j) = 0 := by simpa [Matrix.trace_single_mul] using h (.single j i x)
  rw [mul_comm, ← e, Algebra.algebraMap_eq_smul_one, map_smul] at this
  exact mul_ne_zero hc hl this

end FontaineMazurTheory.Local.Periods
