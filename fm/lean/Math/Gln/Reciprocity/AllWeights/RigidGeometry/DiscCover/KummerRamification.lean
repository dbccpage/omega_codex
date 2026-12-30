import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.DeckGroup
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.PrincipalUnitRoots
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.TotalRamification

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace KummerRamification

open Polynomial

theorem coordinate_ne (y : Tate p →ₐ[ℂ_[p]] ℂ_[p]) : algebraMap _ (TateFractionAlgebraicClosure p) (Tate.T p - algebraMap ℂ_[p] _ (y (Tate.T p))) ≠ 0 := by
  have one : ‖Tate.T p‖ = 1 := by simpa using Tate.norm_T_sub (p := p) (c := 0) (by simp)
  have := Tate.norm_T_sub ((Tate.norm_point y (Tate.T p)).trans one.le)
  rw [IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p), _root_.map_ne_zero, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h
  simp [h] at this

theorem isAlgebraic (z : TateFractionAlgebraicClosure p) : IsAlgebraic (Tate p) z :=
  (IsFractionRing.isAlgebraic_iff (Tate p) (Frac p) (TateFractionAlgebraicClosure p)).mpr (Algebra.IsAlgebraic.isAlgebraic z)

theorem exists_centre_at (x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]) : ∃ V : ValuationSubring (TateFractionAlgebraicClosure p),
    (∀ f : TateIntegralClosure₂ p, V.valuation (algebraMap _ _ f) ≤ 1) ∧ (∀ f : TateIntegralClosure₂ p, V.valuation (algebraMap _ _ f) < 1 ↔ x f = 0) ∧
    (∀ r : Tate p, V.valuation (algebraMap _ _ r) ≤ 1) ∧
    (∀ r : Tate p, V.valuation (algebraMap _ _ r) < 1 ↔ Tate.T p - algebraMap ℂ_[p] _ (x (algebraMap _ _ (Tate.T p))) ∣ r) ∧
    algebraMap _ (TateFractionAlgebraicClosure p) (Tate.T p - algebraMap ℂ_[p] _ (x (algebraMap _ _ (Tate.T p)))) ≠ 0 := by
  haveI := RingHom.ker_isPrime x
  obtain ⟨V, le, lt⟩ := exists_centre (IsIntegralClosure.algebraMap_injective (TateIntegralClosure₂ p) (Tate p) (TateFractionAlgebraicClosure p)) (RingHom.ker x)
  exact ⟨V, le, lt, fun r => le (algebraMap _ _ r),
    fun r => (lt (algebraMap _ _ r)).trans (Tate.point_eq_zero (x.comp (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p)))),
    coordinate_ne (x.comp (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p)))⟩

theorem exists_point {c : ℂ_[p]} (le : ‖c‖ ≤ 1) : ∃ x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p], x (algebraMap _ _ (Tate.T p)) = c := by
  obtain ⟨y, hy⟩ := Tate.exists_point le
  have inj : Function.Injective (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p)) := fun r s h =>
    IsFractionRing.injective (Tate p) (Frac p) ((algebraMap (Frac p) (TateFractionAlgebraicClosure p)).injective (congrArg (algebraMap (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p)) h))
  obtain ⟨x, hx⟩ := Deck.exists_extension (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p)).range (fun r => ⟨r, rfl⟩)
    (y.comp (AlgEquiv.ofInjective _ inj).symm)
  refine ⟨x, (hx (AlgEquiv.ofInjective _ inj (Tate.T p))).trans ?_⟩
  rw [← hy]
  exact congrArg y ((AlgEquiv.ofInjective _ inj).symm_apply_apply _)

theorem exists_aeval {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {w z : Ω} {a : K} {n : ℕ} (pos : 0 < n)
    (root : w ^ n = algebraMap K Ω a) (mem : z ∈ IntermediateField.adjoin K {w}) : ∃ P : K[X], P.natDegree < n ∧ aeval w P = z := by
  have monic := monic_X_pow_sub_C a pos.ne'
  have zero : aeval w (X ^ n - C a : K[X]) = 0 := by simp [root]
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, monic.ne_zero, zero⟩,
    Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨Q, rfl⟩ := mem
  refine ⟨Q %ₘ (X ^ n - C a), ?_, aeval_modByMonic_eq_self_of_root zero⟩
  have := natDegree_modByMonic_lt Q monic fun h => pos.ne' (by simpa only [natDegree_X_pow_sub_C, natDegree_one] using congrArg natDegree h)
  rwa [natDegree_X_pow_sub_C] at this

end KummerRamification

theorem exists_inertia {w : TateIntegralClosure₂ p} {u : Tate p} {c : ℂ_[p]} {e : ℕ} (le : ‖c‖ ≤ 1) (prime : ¬ Tate.T p - algebraMap ℂ_[p] _ c ∣ u)
    (order : ¬ p ∣ e) (root : w ^ p = algebraMap _ _ ((Tate.T p - algebraMap ℂ_[p] _ c) ^ e * u)) :
    ∃ (h : Deck p) (x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]), h.1.2 = 1 ∧ x (algebraMap _ _ (Tate.T p)) = c ∧ (∀ f, x (h • f) = x f) ∧ h • w ≠ w := by
  have pr : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := KummerRamification.exists_point le
  obtain ⟨V, int, centre, int', centre', ne⟩ := KummerRamification.exists_centre_at x
  set t := Tate.T p - algebraMap ℂ_[p] _ (x (algebraMap _ _ (Tate.T p)))
  have root' : algebraMap _ (TateFractionAlgebraicClosure p) w ^ p = algebraMap (Frac p) _ (algebraMap _ _ (t ^ e * u)) := by
    rw [← map_pow, root, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have unit : V.valuation (algebraMap _ _ u) = 1 := (int' u).antisymm (not_lt.mp fun h => prime ((centre' u).mp h))
  have val : V.valuation (algebraMap _ (TateFractionAlgebraicClosure p) w) ^ p = V.valuation (algebraMap _ (TateFractionAlgebraicClosure p) t) ^ e := by
    rw [← map_pow, root', ← IsScalarTower.algebraMap_apply, map_mul, map_mul, unit, mul_one, map_pow, map_pow]
  have key := fun (a : Frac p) (i : ℕ) => KummerRamification.val_ne_one V.valuation int' centre' ne pr order val a (i := i)
  obtain ⟨σ, moves⟩ : ∃ σ : Gal(TateFractionAlgebraicClosure p/Frac p), σ (algebraMap _ _ w) ≠ algebraMap _ _ w := by
    by_contra fixed
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Frac p) (algebraMap _ (TateFractionAlgebraicClosure p) w)).mpr
      fun σ => not_not.mp fun h => fixed ⟨σ, h⟩
    have w0 : algebraMap _ (TateFractionAlgebraicClosure p) w ≠ 0 := fun h => by
      rw [h, map_zero, zero_pow pr.ne_zero] at val
      exact pow_ne_zero e ((Valuation.ne_zero_iff _).mpr ne) val.symm
    refine key a⁻¹ 1 one_pos pr.one_lt ?_
    rw [map_inv₀, ha, pow_one, inv_mul_cancel₀ w0, map_one]
  have same : V.valuation (σ (algebraMap _ _ w)) = V.valuation (algebraMap _ _ w) := by
    refine (pow_left_inj₀ zero_le zero_le pr.ne_zero).mp ?_
    rw [← map_pow, ← map_pow σ, ← map_pow V.valuation, root', AlgEquiv.commutes]
  obtain ⟨g, one, hg⟩ := Deck.exists_of_gal σ
  let x' : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p] :=
    { (x : TateIntegralClosure₂ p →+* ℂ_[p]).comp (MulSemiringAction.toRingHom _ _ g) with
      commutes' := fun a => by
        change x (g • algebraMap (Tate p) (TateIntegralClosure₂ p) (algebraMap _ _ a)) = _
        rw [Deck.smul_algebraMap, one, one_smul]
        exact x.commutes a }
  obtain ⟨h, one', fix, conj⟩ := Deck.exists_conj_over (IntermediateField.adjoin (Frac p) {algebraMap _ (TateFractionAlgebraicClosure p) w}) (x := x) (x' := x')
    fun f mem => by
      obtain ⟨P, deg, hP⟩ := KummerRamification.exists_aeval pr.pos root' mem
      have := KummerRamification.val_sub_lt V.valuation same key deg (hP ▸ int f)
      rw [Polynomial.aeval_algHom_apply σ, hP, ← hg, ← Deck.algebraMap_smul, ← map_sub, centre, map_sub, sub_eq_zero] at this
      exact this.symm
  refine ⟨g * h, x, ?_, rfl, fun f => by rw [mul_smul]; exact conj f, fun eq => moves ?_⟩
  · change g.1.2 * h.1.2 = 1
    rw [one, one', one_mul]
  · have := congrArg (algebraMap _ (TateFractionAlgebraicClosure p)) eq
    rwa [mul_smul, Deck.algebraMap_smul, Deck.algebraMap_smul, fix _ (IntermediateField.mem_adjoin_simple_self _ _), hg] at this

theorem exists_valuationSubring (x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]) : ∃ (V : ValuationSubring (TateFractionAlgebraicClosure p)) (v : V →+* ℂ_[p]),
    (V ≠ ⊤ ∧ ∀ π : TateFractionAlgebraicClosure p, π ≠ 0 → V.valuation π < 1 → ∀ z : TateFractionAlgebraicClosure p, ∃ n : ℕ, π ^ n * z ∈ V) ∧
    (∀ z, z ∈ V ↔ ∃ a s : TateIntegralClosure₂ p, x s ≠ 0 ∧ algebraMap _ (TateFractionAlgebraicClosure p) s * z = algebraMap _ (TateFractionAlgebraicClosure p) a) ∧
    (∀ (f : TateIntegralClosure₂ p) (z : V), (z : TateFractionAlgebraicClosure p) = algebraMap _ (TateFractionAlgebraicClosure p) f → v z = x f) ∧ RingHom.ker v = IsLocalRing.maximalIdeal V := by
  obtain ⟨V, int, centre, int', centre', ne⟩ := KummerRamification.exists_centre_at x
  set t := Tate.T p - algebraMap ℂ_[p] _ (x (algebraMap _ _ (Tate.T p)))
  have unit : ∀ s : TateIntegralClosure₂ p, x s ≠ 0 → V.valuation (algebraMap _ _ s) = 1 := fun s hs =>
    (int s).antisymm (not_lt.mp fun h => hs ((centre s).mp h))
  have mem : ∀ z, z ∈ V ↔ ∃ a s : TateIntegralClosure₂ p, x s ≠ 0 ∧ algebraMap _ (TateFractionAlgebraicClosure p) s * z = algebraMap _ (TateFractionAlgebraicClosure p) a := fun z => by
    rw [← V.valuation_le_one_iff]
    constructor
    · intro hz
      obtain ⟨P, root, i, hi⟩ := KummerRamification.exists_primitive ne (KummerRamification.not_isUnit V.valuation centre') (KummerRamification.isAlgebraic z)
      haveI := IsIntegralClosure.isIntegral_algebra (Tate p) (A := TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p)
      obtain ⟨a, s, hs, h⟩ := KummerRamification.exists_denominator V.valuation (A := TateIntegralClosure₂ p)
        (fun z hz => (IsIntegralClosure.isIntegral_iff (R := Tate p)).mp (isIntegral_trans z hz)) hz _ (P.map (algebraMap _ _)) le_rfl
        (by rwa [Polynomial.aeval_map_algebraMap])
        ⟨i, by rwa [Polynomial.coeff_map, ← IsScalarTower.algebraMap_apply, centre']⟩
      exact ⟨a, s, fun h => hs ((centre s).mpr h), h⟩
    · rintro ⟨a, s, hs, h⟩
      have := int a
      rwa [← h, map_mul, unit s hs, one_mul] at this
  haveI := RingHom.ker_isPrime x
  letI : Algebra (TateIntegralClosure₂ p) V := ((algebraMap (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p)).codRestrict V fun f => (V.valuation_le_one_iff _).mp (int f)).toAlgebra
  haveI : IsLocalization (RingHom.ker x).primeCompl V :=
    { map_units := fun s => (V.valuation_eq_one_iff _).mpr (unit s s.2)
      surj := fun z => by
        obtain ⟨a, s, hs, h⟩ := (mem z).mp z.2
        exact ⟨⟨a, s, hs⟩, Subtype.ext ((mul_comm _ _).trans h)⟩
      exists_of_eq := fun h =>
        ⟨1, congrArg _ (IsIntegralClosure.algebraMap_injective (TateIntegralClosure₂ p) (Tate p) (TateFractionAlgebraicClosure p) (congrArg (fun z : V => (z : TateFractionAlgebraicClosure p)) h))⟩ }
  have inv : ∀ s : (RingHom.ker x).primeCompl, IsUnit ((x : TateIntegralClosure₂ p →+* ℂ_[p]) s) := fun s => IsUnit.mk0 _ s.2
  refine ⟨V, IsLocalization.lift inv, ⟨fun top => ?_, fun π _ small z => ?_⟩, mem, fun f z h => ?_, ?_⟩
  · have le := (V.valuation_le_one_iff (algebraMap _ (TateFractionAlgebraicClosure p) t)⁻¹).mpr (top ▸ ValuationSubring.mem_top _)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ne))] at le
    exact le.not_gt ((centre' t).mpr dvd_rfl)
  · obtain ⟨n, hn⟩ := KummerRamification.exists_pow_le V.valuation int' centre' ne (KummerRamification.isAlgebraic π) small
    obtain ⟨r, f, r0, h⟩ := TateIntegralClosure₂.exists_denominator z
    obtain ⟨m, hm⟩ := KummerRamification.exists_eq_pow V.valuation int' centre' r0
    refine ⟨n * m, (V.valuation_le_one_iff _).mp (le_trans ?_ (int f))⟩
    rw [← h, map_mul, map_mul, hm, map_pow, pow_mul]
    gcongr
  · obtain rfl : z = algebraMap (TateIntegralClosure₂ p) V f := Subtype.ext h
    exact IsLocalization.lift_eq inv f
  · exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun a =>
      ⟨algebraMap (TateIntegralClosure₂ p) V (algebraMap _ _ a), (IsLocalization.lift_eq inv _).trans (x.commutes a)⟩)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
