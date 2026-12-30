import Gln.GaussianModel.Varieties.Fibre.LargePlace.ResidueRings
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.TraceAtFinitePlaces
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.Main
import Gln.GaussianModel.Varieties.Transfer.Main
import Gln.GaussianModel.Varieties.WeilCohomology.ClosedFields
import Gln.GaussianModel.Varieties.Fibre.Generic.SpecialCycles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent GaussianFoundations.Integers Filter Setting Ground Integral Pascal MulOpposite GaussianCohomology RamanujanBound Finset
open RankTwoForms.Planes (Adm)

variable {D : ℕ} {A : Type} [CommRing A] [IsLocalization.Away (D : ℤ) A]

theorem eq_zero_of_norm {N : Type} [Ring N] [Norm N] [Neumann N] {x y : N} (h : ‖x‖ = 1) (z : x * y = 0) : y = 0 := Neumann.eq_zero <| le_antisymm
  (by simpa [mrank_unique, Matrix.mul_apply, h, z] using mrank_sylvester (.of fun _ _ : Unit => x) (.of fun _ _ : Unit => y)) (Neumann.nonneg y)

theorem exists_nat {m : ℕ} (pos : 0 < m) (co : D.Coprime m) (a : A) : ∃ n < m, (m : A) ∣ a - n := by
  obtain ⟨k, z, eq⟩ := IsLocalization.Away.surj (D : ℤ) a
  obtain ⟨u, v, one⟩ := (Nat.isCoprime_iff_coprime.2 co).pow_left (m := k)
  obtain ⟨n, rem⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (u * z) (b := m) (by omega))
  refine ⟨n, Int.ofNat_lt.1 (rem ▸ Int.emod_lt_of_pos _ (by omega)), v * a + (u * z / m : ℤ), ?_⟩
  rw [Int.emod_def] at rem
  apply_fun Int.cast (R := A) at one rem
  simp only [eq_intCast] at eq; push_cast at one rem eq
  linear_combination u * eq - a * one + rem

variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Transfer.Rational A]

variable (A) in
theorem eventually_residue (pos : 0 < D) : ∀ᶠ p : ℕ in atTop, ∀ _ : Fact p.Prime, ∃ _ : Algebra A (ZMod p), IsResidue (ZMod p) (p : A) :=
  (eventually_gt_atTop D).mono fun p l h => by
    have co := (Nat.coprime_of_lt_prime pos.ne' l h.out).symm
    let := (IsLocalization.Away.lift (S := A) (D : ℤ) (g := Int.castRingHom (ZMod p)) (by simpa using (ZMod.isUnit_iff_coprime ..).2 co)).toAlgebra
    refine ⟨this, { ne := fun z => h.out.ne_zero (by simpa using congr(algebraMap A Qbar $z)), onto := ZMod.ringHom_surjective _, zero := fun a => ⟨fun z => ?_, fun ⟨_, z⟩ => by simp [z]⟩ }⟩
    obtain ⟨n, l, b, eq⟩ := exists_nat h.out.pos co a
    exact ⟨b, by simpa [Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ..).1 (by simpa [z] using congr(algebraMap A (ZMod p) $eq))) l] using eq⟩

variable [Ground] {v : L.Place} (ρ : Root D v) (q : ℕ+) (σ : Qbar ≃+* Qbar) {z : τ → Qbar}

instance : (ρ.toLocal A).Has .one := ⟨(ρ.toLocal A).one_mem⟩

theorem sum_eq_num (h : Adm z) (m : asOp (num matrices z) ∈ integralOperators₂ v) {J : Type} [Fintype J] {ω : J → Qbar} {c : J → τ → A} (eq : ∀ i, ∑ k, c k i • ω k = z i) :
    ∑ k, ω k • (ρ.toLocal A).mat .one (c k · • 1) = Hat.of ⟨_, m⟩ := by
  obtain ⟨𝔉, chart⟩ := exists_letter (.N τ)
  have : (ρ.toLocal A).Has (ρ.frame (.letter (.N τ))) := ⟨_, rfl⟩
  refine .trans (sum_congr rfl fun k _ => congrArg (ω k • ·.1) (Primes.inside_frame (G := ρ.toLocal A) (ρ.frame (.letter (.N τ))) (c k)).symm) <|
    ρ.eq_of_pairs (A := A) 𝔉 chart (a := ⟨_, entries_smul h⟩) (y := op ⟨_, m⟩) (z := op _) (toMap.injective ?_) ?_
  · exact (RankTwoForms.Planes.Frame.scalar_eq _ 𝔉 h).trans (congrArg 𝔉.act (by simp))
  · convert! Transfer.sum_mem_pairs (G := ρ.toLocal A) (ρ.frame (.letter (.N τ))) ω (c · · • 1)
    ext; simp [← eq, Matrix.one_apply, apply_ite (algebraMap A Qbar), Algebra.smul_def (c _ _) (ω _), mul_comm, eq_comm]

theorem num_mem {O} (acts : ActsAt v O) (h : Adm z) (m : ∀ i, z i ∈ O) : asOp (num matrices z) ∈ integralOperators₂ v :=
  acts.mem _ (entries_smul h) (by simp [Matrix.one_apply, apply_ite (· ∈ O), m])

variable (A) in
theorem exists_residue : ∃ (κ : NeumannAlg Qbar) (res : (ρ.place A q σ).O →ₐ[Qbar] (κ : Type)ᵐᵒᵖ), res (Hat.of ρ.π) = 0 ∧ (RingHom.ker (Fibre.number res)).IsPrime ∧
    ∀ n : τ → ℕ, ∀ h : Adm (n · : τ → Qbar), Fibre.number res (n ·) = res (Hat.of ⟨_, num_mem ρ.acts h (by simp)⟩) ∧
      (tail (im (num matrices (n ·))) v 0 = 1 → Fibre.number res (n ·) = 0) := by
  obtain ⟨κ, res, kill, norm⟩ : ∃ (κ : NeumannAlg Qbar) (φ : ρ.O →ₐ[Qbar] (κ : Type)ᵐᵒᵖ), φ (Hat.of ρ.π) = 0 ∧ ∀ x, ‖φ (Hat.of x)‖ = 1 - tail (im (asMap x.1)) v 0 :=
    have ⟨N, φ, kill, norm⟩ := ρ.exists_residue; ⟨⟨(N : Type)ᵐᵒᵖ⟩, (AlgEquiv.opOp Qbar N).toAlgHom.comp φ, by simp [kill], norm⟩
  let ν := Fibre.number (v := ρ.place A q σ) res
  have val (n : τ → ℕ) (h : Adm (n · : τ → Qbar)) : ν (n ·) = res (Hat.of ⟨_, num_mem ρ.acts h (by simp)⟩) := by
    rw [number_apply, ← sum_eq_num (A := A) ρ h _ (J := Unit) (ω := 1) (c := fun _ i => n i) (by simp [Algebra.smul_def])]; simp
  have unit (c : τ → A) : ν c = 0 ∨ ‖ν c‖ = 1 := by
    choose n lt b eq using fun i => exists_nat (ρ.pos i) (ρ.coprime i) (c i)
    have adm : Adm (n · : τ → Qbar) := have ⟨C, h⟩ := ρ.le
      by simpa using Adm.int (n := (n ·)) (C := C) (h.mono fun i => le_trans (by simpa using (lt i).le))
    rw [show c = (fun i => (ρ.m i : A)) * b + (n · : τ → A) from funext (sub_eq_iff_eq_add.1 <| eq ·), ν.map_add, ν.map_mul, (val _ ρ.adm).trans kill, zero_mul, zero_add, val n adm]
    exact (tail_pure (v := v) (num_fixed adm) 0).symm.imp (fun z => Neumann.eq_zero (by rw [norm, z, sub_self])) fun z => by rw [norm, z, sub_zero]
  have := Neumann.nontrivial κ
  refine ⟨κ, res, kill, ⟨RingHom.ker_ne_top _, fun {a b} z => (unit a).imp_right (eq_zero_of_norm · ((ν.map_mul a b).symm.trans z))⟩, fun n h => ⟨val n h, fun z => ?_⟩⟩
  exact (val n h).trans (Neumann.eq_zero (by rw [norm, asMap_asOp, z, sub_self]))

variable (v) in
def toIntegers₂ : R →ₐ[Qbar] (integralOperators₂ v)ᵐᵒᵖ := (AlgEquiv.ofInjective _ up_injective).symm.toAlgHom.comp <| (toOps.alg.comp Setting.const.alg).codRestrict _ fun r =>
  ⟨op ⟨Mirror.of.symm (toOps (Setting.const r)), mem_of_neutral (by
  rw [← graph_toMap, graph_toOps, graphIn_const]; exact graphIn_mem (N := Integers.constants L) _)⟩, rfl⟩

theorem isLargePrimePlace_place {t} (h : Ground.IsLargePrimePlace v t) (lt : t < 1) (pos : 0 < D) (remote : Remote matrices v)
    (order : ∀ a b : ℚ, Between matrices v a b → tail (im (num matrices (primeIntervalProduct a b ·))) v 0 = 1) : Fibre.IsLargePrimePlace germs (ρ.place A 1 σ) := by
  obtain ⟨κ, res, kill, prime, val⟩ := exists_residue A ρ 1 σ
  refine isLargePrimePlace_of res rfl tendsto_scale kill ((ρ.coef A).comp (toIntegers₂ v)) prime (eventually_residue A pos) h.1 lt fun ε p => ?_
  obtain ⟨⟨a, la⟩, b, lb⟩ := exists_rat_btwn (show t - ε < t - ε / 2 by linarith), exists_rat_btwn (show t + ε / 2 < t + ε by linarith)
  have dvd {a b c d : ℝ} (x : c ≤ a) (y : b ≤ d) (i : τ) : primeIntervalProduct a b i ∣ primeIntervalProduct c d i := prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _ (Ioc_subset_Ioc (by gcongr) (by gcongr)))
  exact Ideal.mem_of_dvd (RingHom.ker (Fibre.number res)) (pi_dvd_iff.2 (Nat.cast_dvd_cast <| dvd la.1.le lb.2.le ·)) <| (val _ admissible_primeIntervalProduct).2 <| order a b <|
    remote.of_dvd (l := 1) ((vanishesAt_iff admissible_primeIntervalProduct).1 (h.2 _ (half_pos p))) admissible_primeIntervalProduct admissible_primeIntervalProduct (fun _ => prod_pos fun _ m => (mem_filter.1 m).2.pos)
      fun i => dvd_pow (dvd la.2.le lb.1.le i) one_ne_zero

theorem isFinite_place {p j : ℕ} [Fact p.Prime] (pos : j ≠ 0) (eq : q = p ^ j) (field : ∃ _ : Algebra A (ZMod p), IsResidue (ZMod p) (p : A))
    (order : tail (im (num matrices fun i => (p ^ τ.N i : ℕ))) v 0 = 1) {O s} (acts : ActsAt v O) (raise : ∀ a ∈ s, ∃ c ∈ O, σ a ^ p ^ j = a + p * c) :
    Fibre.IsFinite germs (ρ.place A q σ) p j s := by
  obtain ⟨κ, res, kill, prime, val⟩ := exists_residue A ρ q σ
  let Q := regular res.toRingHom
  have zero {x} (z : res x = 0) : Q.op x = 0 := (congrArg (RingEquiv.moduleEndSelf _) z).trans (map_zero _)
  refine ⟨pos, eq, tendsto_scale, field, κ, inferInstance, inferInstance, Q, zero kill, moduleDim_self, fun h l => ?_⟩
  have short : RankTwoForms.Planes.Short fun i : τ => ⌈h * τ.N i⌉₊ := ⟨⌈h⌉₊, .of_forall fun _ => Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil h)⟩
  have adm {n} (s : RankTwoForms.Planes.Short n) : Adm fun i : τ => ((p ^ n i : ℕ) : Qbar) := by simpa using Adm.pow p s
  have small := (val _ (adm short)).1.symm.trans <| prime.mem_of_pow_mem ⌈h⁻¹⌉₊ <| Ideal.mem_of_dvd _ (pi_dvd_iff.2 fun i => by
    simp only [Pi.pow_apply, Nat.cast_pow, ← pow_mul]
    refine pow_dvd_pow _ (Nat.cast_le (α := ℝ).1 ?_)
    push_cast; grw [← Nat.le_ceil, ← Nat.le_ceil]; exact le_of_eq (by field_simp)) ((val _ (adm ⟨1, by simp⟩)).2 order)
  have null {x c} (int : IsIntegral ℤ x) (m : c ∈ O) (z : x = p * c) : Null Q (x ^ ⌈h * τ.N ·⌉₊) := by
    obtain ⟨n, ω, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (int.tower_top (A := A)).fg_adjoin_singleton
    choose a sum using fun i => (Submodule.mem_span_range_iff_exists_fun A).1 (span.ge (pow_mem (Algebra.self_mem_adjoin_singleton A x) ⌈h * τ.N i⌉₊))
    have one := num_mem ρ.acts (adm short) (by simp [pow_mem]); have two := num_mem acts (.pow c short) fun _ => pow_mem m _
    have mul := congrArg asOp (num_mul (W := matrices) (adm short) (.pow c short))
    refine ⟨n, ω, flip a, sum, .trans (by simp only [map_sum, Algebra.smul_def (ω _), map_mul]; rfl) <| zero <| (congrArg res <|
      (sum_eq_num ρ ((adm short).mul (.pow c short)) (Set.mem_of_eq_of_mem mul ((integralOperators₂ v).mul_mem one two)) (c := flip a) (ω := ω) fun i => (sum i).trans (by simp [z, mul_pow])).trans
        (congrArg Hat.of (Subtype.ext mul : _ = ⟨_, one⟩ * ⟨_, two⟩))).trans (by rw [map_mul, map_mul, small, zero_mul])⟩
  exact ⟨null (isIntegral_natCast p) O.one_mem (mul_one _).symm, fun x m int => have ⟨c, m, z⟩ := raise x m
    null (((int.map σ.toRingHom.toIntAlgHom).pow _).sub int) m (sub_eq_of_eq_add' z)⟩

structure Scalars (P : Factor) (m : ℕ) where
  D : ℕ
  pos : 0 < D
  A : Type
  [ring : CommRing A]
  [algebra : Algebra A Qbar]
  [away : IsLocalization.Away (D : ℤ) A]
  [domain : IsDomain A]
  [principal : IsPrincipalIdealRing A]
  [faithful : FaithfulSMul A Qbar]
  [rational : Transfer.Rational A]
  base : Jets.Base ((P.power m).var A)
  curve : Jets.Base ((Weil.curve.blocks false).var A)
  general : General A ((P.power m).prod (P.power m))
  suits : Transfer.Suits A ((P.power m).prod (P.power m)) Weil.curve

attribute [instance] Scalars.ring Scalars.algebra Scalars.away Scalars.domain Scalars.principal Scalars.faithful Scalars.rational Scalars.base Scalars.curve

omit [Ground] in
theorem nonempty_scalars (P m) : Nonempty (Scalars P m) := by
  obtain ⟨⟨a, _, one⟩, ⟨b, _, two⟩, ⟨c, _, three⟩, d, _, four⟩ := Jets.exists_base (P.power m), Jets.exists_base (Weil.curve.blocks false),
    exists_general ((P.power m).prod (P.power m)), Transfer.exists_suits (S := (P.power m).prod (P.power m)) (C := Weil.curve)
  obtain ⟨D, pos, eq⟩ : ∃ D > 0, D = a * b * c * d := ⟨_, by positivity, rfl⟩
  obtain ⟨A, _, _⟩ : ∃ (A : Type) (_ : CommRing A), IsLocalization.Away (D : ℤ) A :=
    ⟨Localization.Away (D : ℤ), inferInstance, by convert! Localization.isLocalization (M := .powers (D : ℤ)) <;> exact Subsingleton.elim ..⟩
  let φ := IsLocalization.Away.lift (S := A) (D : ℤ) (g := Int.castRingHom ℚ) (by simpa using pos.ne')
  let := ((Rat.castHom Qbar).comp φ).toAlgebra
  have inj : Function.Injective (algebraMap A Qbar) := (IsLocalization.injective_iff_map_algebraMap_eq (.powers (D : ℤ)) _).2 fun _ _ => ⟨congrArg _, by simp +contextual⟩
  have := inj.isDomain; have := (algebraMap A Qbar).charZero; have := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  have : IsPrincipalIdealRing A := ⟨fun I => IsLocalization.map_under (.powers (D : ℤ)) A I ▸ Submodule.IsPrincipal.map_ringHom _ inferInstance⟩
  have : Transfer.Rational A := ⟨inj, (⟨φ ·, rfl⟩)⟩
  have u := IsLocalization.Away.algebraMap_isUnit (S := A) (D : ℤ)
  simp only [map_natCast, eq, Nat.cast_mul, map_mul, IsUnit.mul_iff] at u
  exact ⟨D, pos, A, one A u.1.1.1 _, two A u.1.1.2 _, three A u.1.2, four A u.2⟩

instance hard_F : IsHard (lin F) := .map Setting.const.toLin.toEmb

end GaussianVarieties.Fibre
