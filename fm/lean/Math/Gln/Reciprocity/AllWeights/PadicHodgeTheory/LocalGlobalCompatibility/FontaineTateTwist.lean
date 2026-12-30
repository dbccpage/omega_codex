import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.WeilGroup
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Operators
import Gln.Reciprocity.FontaineMazur.Character.Lattice.AdicCompletion

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem weilAction_apply {n : Type} [Fintype n] (M : PeriodRingTheory.GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)) (j g) (d : n → PeriodRing ℓ) (a : n) :
    weilAction M j g d a = ∑ b, M g a b • weil j g (d b) := LinearMap.sum_apply ..

theorem matrixOf_restrictScalars (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf R (g.restrictScalars ℚ) = (R g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

theorem IsTwist.matrixOf_eq (h : IsTwist m R R') (g : CharactersWithLocalConditions.G) : matrixOf R' g = (kappa ℓ g)⁻¹ ^ m • matrixOf R g := by
  by_cases k : ∃ a : Gal(CharactersWithLocalConditions.Qb/F), a.restrictScalars ℚ = g
  · obtain ⟨a, rfl⟩ := k
    rw [matrixOf_restrictScalars, matrixOf_restrictScalars, h]
  · rw [matrixOf, matrixOf, Function.extend_apply' _ _ _ k, Function.extend_apply' _ _ _ k, Pi.zero_apply, smul_zero]

theorem kappa_restrict (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) (g : PeriodRingTheory.GalK ℚ_[ℓ]) : kappa ℓ (Periods.restrict e g) = cyc g :=
  (congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u) (Periods.cyclo_restrict e g)).trans
    (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) _)

theorem exists_period (m : ℤ) : ∃ T T' : PeriodRing ℓ, T * T' = 1 ∧ (∀ j g, weil j g T = ((ℓ : PadicAlgCl ℓ) ^ j * cyc g) ^ m • T) ∧
    ∀ x, der ℓ (T * x) = T * der ℓ x := by
  obtain ⟨n, eq⟩ := m.eq_nat_or_neg
  obtain ⟨T', inv⟩ := ((isUnit_tt (ℓ := ℓ)).pow n).exists_right_inv
  have act (j g) : weil j g (tt ℓ ^ n) = ((ℓ : PadicAlgCl ℓ) ^ j * cyc g) ^ n • tt ℓ ^ n := by rw [map_pow, weil_tt, _root_.smul_pow]
  obtain rfl | rfl := eq
  · exact ⟨_, T', inv, fun j g => by rw [act, zpow_natCast], fun x => der_tt_mul x n⟩
  refine ⟨T', tt ℓ ^ n, by rw [mul_comm, inv], fun j g => ?_, fun x => ?_⟩
  · have ne : ((ℓ : PadicAlgCl ℓ) ^ j * cyc g) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (cyc_ne_zero g))
    have one := congrArg (fun y => weil j g y * T') inv
    simp only [map_mul, map_one, one_mul, act] at one
    rw [_root_.zpow_neg, zpow_natCast, eq_inv_smul_iff₀ ne]
    rw [mul_right_comm, smul_mul_assoc, inv, smul_mul_assoc, one_mul] at one
    exact one
  · have := der_tt_mul (T' * x) n
    rw [← mul_assoc, inv, one_mul] at this
    rw [this, ← mul_assoc, mul_comm T' (tt ℓ ^ n), inv, one_mul]

theorem smul_mem_weilDeligne {n : Type} [Fintype n] {M M' : PeriodRingTheory.GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {T : PeriodRing ℓ}
    (h : ∀ g d, weilAction M' 0 g (T • d) = T • weilAction M 0 g d) {H ι d} (mem : d ∈ weilDeligne M H ι) : T • d ∈ weilDeligne M' H ι := by
  induction mem using Submodule.span_induction with
  | mem d k => exact Submodule.subset_span ⟨fun g hg => by rw [h, k.1 g hg], fun c hc => by rw [smul_comm c, k.2 c hc, smul_comm]⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [smul_add]; exact add_mem a b
  | smul c _ _ a => rw [smul_comm]; exact Submodule.smul_mem _ c a

theorem IsTwist.isFontaine (h : IsTwist m R R') (k : IsTateTwistWeilDeligne m V V') (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) :
    IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R') V' := by
  obtain ⟨e, H, ι, b, hV⟩ := hV
  obtain ⟨T, T', inv, act, const⟩ := exists_period (ℓ := ℓ) m
  have key (j g) (d : Fin r → PeriodRing ℓ) : weilAction (fun g => matrixOf R' (Periods.restrict e g)) j g (T • d) =
      ((ℓ : PadicAlgCl ℓ) ^ j) ^ m • T • weilAction (fun g => matrixOf R (Periods.restrict e g)) j g d := funext fun a => by
    rw [Pi.smul_apply, Pi.smul_apply, weilAction_apply, weilAction_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h.matrixOf_eq, kappa_restrict, Pi.smul_apply, smul_eq_mul T, smul_eq_mul T, map_mul, act, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      Matrix.smul_apply, smul_eq_mul, mul_zpow, _root_.inv_zpow]
    have := zpow_ne_zero m (cyc_ne_zero g)
    congr 1
    field_simp
  have zero (g d) := key 0 g d
  simp only [pow_zero, _root_.one_zpow, one_smul] at zero
  have cancel (d : Fin r → PeriodRing ℓ) : T • T' • d = d := by rw [smul_smul, inv, one_smul]
  have cancel' (d : Fin r → PeriodRing ℓ) : T' • T • d = d := by rw [smul_comm, cancel]
  obtain ⟨b', hb⟩ : ∃ b' : (Fin r → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] Fin r → PeriodRing ℓ, ∀ y, b' y = T • b y :=
    ⟨T • b, fun _ => rfl⟩
  refine ⟨e, H, ι, b', hV.mem_iff, hV.le, fun x y eq => hV.injective ?_, le_antisymm ?_ fun d mem => ?_, fun y => ?_, fun φ g j res frob y => ?_⟩
  · rw [← cancel' (b x), ← hb, eq, hb, cancel']
  · rintro _ ⟨y, rfl⟩
    rw [hb]
    exact smul_mem_weilDeligne zero (hV.range_eq.le ⟨y, rfl⟩)
  · obtain ⟨y, hy⟩ := hV.range_eq.ge (smul_mem_weilDeligne (T := T') (fun g d => by rw [← cancel' (weilAction _ 0 g (T' • d)), ← zero, cancel]) mem)
    exact ⟨y, by rw [hb, hy, cancel]⟩
  · rw [hb, hb, k.1, ← hV.monodromy_eq]
    exact funext fun a => const _
  · have mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ (WeilDeligneTheory.ptV F v).P := (hV.mem_iff _).2 (by simpa using Character.Adic.norm_prime_lt ℓ)
    obtain ⟨J, iff, pow⟩ := WeilGroup.exists_degree (WeilDeligneTheory.ptV F v) mem
    obtain ⟨le, rfl⟩ := (iff j φ).1 frob
    rw [hb, key, hV.action_eq φ g _ res frob, k.2, smul_mulVec, map_smul, hb, ← Nat.cast_pow, pow, Nat.cast_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (neg_nonneg.2 le), _root_.zpow_neg]

end ReciprocityAllWeights.LocalGlobalCompatibility
