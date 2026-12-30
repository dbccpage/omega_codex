import Gln.GaussianModel.SteinbergForms.Statement.Rational
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Twists
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

noncomputable section
namespace SteinbergForms.Analysis
open NumberField Filter SteinbergForms.Statement RamanujanBound.Statement Matrix
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.Statement (Hecke)
open SteinbergRankThree.Statement (charAt)
open SteinbergRankThree.Analysis (charAt_eq exists_primitive exists_charAt)
open SteinbergRankThree.Full (place_rat)
open Complex (I exp)

theorem exists_dirichlet (ψ : Hecke ℚ) : ∃ m ≠ 0, ∃ (χ : DirichletCharacter ℂ m) (τ : ℝ),
    ∀ v : Place ℚ, ψ.χ v.asIdeal ≠ 0 → ψ.χ v.asIdeal = χ (pnorm v) * exp (τ * Real.log (pnorm v) * I) := by
  obtain ⟨m, e⟩ : ∃ m : ℕ, ψ.𝔪 = .span {(m : 𝓞 ℚ)} := ⟨(ψ.𝔪.map Rat.ringOfIntegersEquiv).absNorm, by
    simpa [Ideal.map_span, Ideal.comap_map_of_bijective _ (RingEquiv.bijective _), -Int.ideal_span_absNorm_eq_self] using
      congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm) (Int.ideal_span_absNorm_eq_self (ψ.𝔪.comap Rat.ringOfIntegersEquiv.symm)).symm⟩
  have ne : m ≠ 0 := by simpa [e] using ψ.ne_bot
  have : NeZero m := ⟨ne⟩
  let f (n : ℕ) := ψ.χ (.span {(n : 𝓞 ℚ)}) / exp (ψ.t Rat.infinitePlace * Real.log n * I)
  have mul {a b} (p : a ≠ 0) (q : b ≠ 0) : f (a * b) = f a * f b := by
    simp only [f]
    rw [Nat.cast_mul, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, _root_.map_mul, Real.log_mul (mod_cast p) (mod_cast q),
      Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, mul_div_mul_comm]
  have one {n : ℕ} (p : n ≠ 0) (k : (n : ZMod m) = 1) : f n = 1 := by
    obtain ⟨c, k⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 n m).1 (by simp [k])
    refine (div_eq_one_iff_eq (Complex.exp_ne_zero _)).2 ?_
    rw [ψ.principal _ (mod_cast p) (e ▸ Ideal.mem_span_singleton.2 ⟨c, by simpa using congrArg (Int.cast (R := 𝓞 ℚ)) k⟩), Fintype.prod_subsingleton _ Rat.infinitePlace]
    simp [p, Complex.cpow_def]; ring_nf
  have ok (u : (ZMod m)ˣ) : u.1.val + m ≠ 0 := by omega
  have same {n : ℕ} (p : n ≠ 0) (u : (ZMod m)ˣ) (e : u.1 = n) : f n = f (u.1.val + m) :=
    left_inv_eq_right_inv (a := f (u⁻¹.1.val + m)) ((mul p (ok _)).symm.trans (one (mul_ne_zero p (ok _)) (by simp [← e])))
      ((mul (ok _) (ok _)).symm.trans (one (mul_ne_zero (ok _) (ok _)) (by simp)))
  refine ⟨m, ne, .ofUnitHom (MonoidHom.toHomUnits ⟨⟨fun u => f (u.1.val + m), one (ok _) (by simp)⟩,
    fun u v => (same (mul_ne_zero (ok u) (ok v)) _ (by simp)).symm.trans (mul (ok _) (ok _))⟩), ψ.t Rat.infinitePlace, fun v n => ?_⟩
  have c := not_imp_comm.1 (ψ.eq_zero _) n
  rw [(place_rat v).2, e, Ideal.isCoprime_span_singleton_iff] at c
  replace c : (pnorm v).Coprime m := Nat.isCoprime_iff_coprime.1 (by simpa only [map_natCast] using c.map Rat.ringOfIntegersEquiv.toRingHom)
  rw [← ZMod.coe_unitOfCoprime _ c, MulChar.ofUnitHom_coe, congrArg ψ.χ (place_rat v).2]
  exact (div_eq_iff (Complex.exp_ne_zero _)).1 (same (place_rat v).1.ne_zero _ rfl)

theorem exists_hecke {m : ℕ} (ne : m ≠ 0) (η : DirichletCharacter ℂ m) (τ : ℝ) :
    ∃ ψ : Hecke ℚ, ∀ v : Place ℚ, ψ.χ v.asIdeal = η (pnorm v) ^ 2 * exp (τ * Real.log (pnorm v) * I) := by
  have int (a : 𝓞 ℚ) : ∃ k : ℤ, k = a := ⟨Rat.ringOfIntegersEquiv a, Rat.ringOfIntegersEquiv.injective (by simp)⟩
  have norm (k : ℤ) : (Ideal.span {(k : 𝓞 ℚ)}).absNorm = k.natAbs := by
    rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  have coprime (𝔞 : Ideal (𝓞 ℚ)) : IsCoprime 𝔞 (.span {(m : 𝓞 ℚ)}) ↔ IsUnit (𝔞.absNorm : ZMod m) := by
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective).principal 𝔞
    obtain ⟨k, rfl⟩ := int a
    rw [Ideal.submodule_span_eq, norm, Ideal.isCoprime_span_singleton_iff, ZMod.isUnit_iff_coprime]
    exact .trans ⟨fun c => by simpa using c.map Rat.ringOfIntegersEquiv.toRingHom, fun c => by simpa using c.intCast (R := 𝓞 ℚ)⟩ (Int.isCoprime_iff_nat_coprime (b := m))
  refine ⟨⟨⟨⟨fun 𝔞 => if 𝔞 = ⊥ then 0 else η 𝔞.absNorm ^ 2 * exp (τ * Real.log 𝔞.absNorm * I), by simp⟩, by simp, fun 𝔞 𝔟 => ?_⟩, .span {(m : 𝓞 ℚ)}, by simpa,
    fun 𝔞 n c => ?_, fun 𝔞 c => by simp [η.map_nonunit (mt (coprime 𝔞).2 c)], fun _ => τ, 0, fun a n h => ?_⟩, fun v => ite_eq_right v.ne_bot⟩
  · by_cases a : 𝔞 = ⊥ <;> by_cases b : 𝔟 = ⊥ <;> simp [a, b, Real.log_mul, Ideal.absNorm_eq_zero_iff, mul_add, add_mul, Complex.exp_add]; ring
  · have := η.unit_norm_eq_one ((coprime 𝔞).1 c).unit
    simp_all [Complex.norm_exp, -Complex.natCast_log]
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 h
  obtain ⟨⟨k, rfl⟩, c, rfl⟩ := And.intro (int a) (int c)
  replace e : k = m * c + 1 := eq_add_of_sub_eq (mod_cast e)
  have : η k.natAbs ^ 2 = 1 := by rw [← map_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, e]; simp
  replace n : k ≠ 0 := mod_cast n
  refine (ite_eq_right (by simpa)).trans ?_
  rw [norm, this, Fintype.prod_subsingleton _ Rat.infinitePlace, Complex.cpow_def_of_ne_zero (by simpa), ← Complex.ofReal_log (by simp)]
  simp [Int.norm_eq_abs]; ring_nf

theorem exists_value {ℓ k : ℕ} {z : ℂ} (l : 1 < ℓ) (ne : k ≠ 0) (h : z ^ k = 1) : ∃ m ≠ 0, ∃ η : DirichletCharacter ℂ m, η ℓ = z := by
  have big := Nat.one_lt_pow ne l
  have : NeZero (ℓ ^ k - 1) := ⟨by omega⟩
  have iff (j) : (ℓ : ZMod (ℓ ^ k - 1)) ^ j = 1 ↔ ℓ ^ k - 1 ∣ ℓ ^ j - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ l.le), sub_eq_zero]; simp
  let u := Units.ofPowEqOne _ _ ((iff k).2 dvd_rfl) ne
  have dvd : k ∣ orderOf u := by
    have := Nat.gcd_eq_left ((iff (orderOf u)).1 congr(($(pow_orderOf_eq_one u)).1))
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at this
    exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective l (by dsimp; omega))
  have gen (x : Subgroup.zpowers u) : x ∈ Subgroup.zpowers ⟨u, Subgroup.mem_zpowers u⟩ := x.2.imp fun _ e => Subtype.ext e
  replace dvd : orderOf (Units.ofPowEqOne _ _ h ne) ∣ orderOf (⟨u, Subgroup.mem_zpowers u⟩ : Subgroup.zpowers u) :=
    (orderOf_dvd_of_pow_eq_one (Units.pow_ofPowEqOne ..)).trans (by simpa)
  obtain ⟨χ, e⟩ := MonoidHom.domRestrict_surjective ℂ _ (monoidHomOfForallMemZpowers gen dvd)
  exact ⟨_, this.out, .ofUnitHom χ, (MulChar.ofUnitHom_coe χ u).trans
    (congrArg Units.val ((DFunLike.congr_fun e ⟨u, _⟩).trans (monoidHomOfForallMemZpowers_apply_gen gen dvd)))⟩

variable {n : ℕ} (f : CuspForm n) {v : Place ℚ}

theorem matrixAt_scalar (z) : matrixAt v (.scalar (Fin n) z) = .scalar _ (IdeleGroup.ofAdicCompletion _ _ v z) := by
  have : 1 + adeleAt v (z - 1) = (IdeleGroup.ofAdicCompletion _ _ v z).1 := Prod.ext (add_zero _) <| RestrictedProduct.ext _ _ fun w => by
    classical
    show 1 + Pi.single (M := fun w : Place ℚ => w.adicCompletion ℚ) v (z - 1) w = Pi.mulSingle (M := fun w : Place ℚ => w.adicCompletion ℚ) v z w
    obtain rfl | h := eq_or_ne w v <;> simp [*]
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (1 : Matrix ..) i j + adeleAt v (diagonal (fun _ => z.1) i j - (1 : Matrix ..) i j) = diagonal (fun _ => (IdeleGroup.ofAdicCompletion _ _ v z).1) i j
  obtain rfl | h := eq_or_ne i j
  · simpa only [one_apply_eq, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h]; simp [h]

theorem central_at (z g) : f.φ (g * matrixAt v (.scalar (Fin n) z)) = f.ω (IdeleClassGroup.ofAdicCompletion _ _ v z) * f.φ g := by
  rw [matrixAt_scalar, ← GeneralLinearGroup.scalar_commute, f.central]; rfl

theorem charAt_central (pos : 0 < n) (h : HasSatake v f.φ (f.α v)) : charAt v f.ω = ∏ i, f.α v i := charAt_eq fun ϖ u => by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 f.cusp.ne_zero
  have e := h.hecke ϖ u n pos le_rfl g
  obtain ⟨k, out⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n v) (.scalar _ ϖ)
  have top : (Finset.univ : Finset (Fin n)).powersetCard n = {.univ} := by simpa using (Finset.univ : Finset (Fin n)).powersetCard_self
  rw [show heckeMatrix ϖ n = .scalar (Fin n) ϖ from Units.ext (by simp [heckeMatrix, funext_iff]), Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩,
    finsum_mem_singleton, out, _root_.map_mul, ← mul_assoc, h.unramified _ k.2, central_at, top] at e
  · exact mul_right_cancel₀ ne (e.trans (by simp))
  rintro _ ⟨k, rfl⟩
  exact (congrArg QuotientGroup.mk (GeneralLinearGroup.scalar_commute ..).symm).trans (QuotientGroup.mk_mul_of_mem _ k.2)

theorem exists_twist (pos : 0 < n) (h : f.Steinberg v) : ∃ χ, ∃ N ≠ 0, ∃ ω : DirichletCharacter ℂ N, ω (pnorm v) = 1 ∧
    ∀ᶠ w in cofinite, ∏ i, charAt w χ * f.α w i = ω (pnorm w) := by
  obtain ⟨χ, h⟩ := h
  have pow (k : ℕ) (z) : ((χ ^ k * f.ω) z : ℂ) = χ z ^ k * f.ω z := by simp
  have unit (u : (v.adicCompletion ℚ)ˣ) (one : Valued.v u.1 = 1) : (χ ^ n * f.ω) (IdeleClassGroup.ofAdicCompletion _ _ v u) = 1 := by
    obtain ⟨g, ne⟩ := Function.ne_iff.1 f.cusp.ne_zero
    have := (h g).1 (.scalar _ u) <| Subgroup.subset_closure ⟨⟨.scalar _ ⟨⟨u, one.le⟩, ⟨u⁻¹.1, show Valued.v u⁻¹.1 ≤ 1 by simp [one]⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩,
      Units.ext (diagonal_map (map_zero _))⟩, fun i j l => by simp [l.ne']⟩
    dsimp only at this
    rw [central_at, GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow, map_pow, ← mul_assoc, Circle.coe_pow, ← pow] at this
    exact Circle.ext ((mul_eq_right₀ ne).1 this)
  obtain ⟨ψ, -, e⟩ := exists_primitive (χ ^ n * f.ω)
  have ne : ψ.χ v.asIdeal ≠ 0 := by
    obtain ⟨ϖ, u⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
    refine ((e v).symm.trans (charAt_eq fun x k => congrArg Subtype.val ?_)).trans_ne (Circle.coe_ne_zero ((χ ^ n * f.ω) (IdeleClassGroup.ofAdicCompletion _ _ v ϖ)))
    simpa only [map_div, div_eq_one] using! unit (x / ϖ) (by simp [u, k])
  obtain ⟨m, zero, ω, τ, val⟩ := exists_dirichlet ψ
  have : NeZero m := ⟨zero⟩
  obtain ⟨u, eq⟩ : IsUnit (pnorm v : ZMod m) := not_imp_comm.1 ω.map_nonunit (left_ne_zero_of_mul (val v ne ▸ ne))
  obtain ⟨z, root⟩ := IsAlgClosed.exists_pow_nat_eq (ω u⁻¹.1) (mul_pos two_pos pos)
  obtain ⟨k, zero', η, rfl⟩ := exists_value (z := z) (k := 2 * n * orderOf u⁻¹) (place_rat v).1.one_lt (mul_ne_zero (by omega) (orderOf_pos _).ne')
    (by rw [pow_mul, root, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; simp)
  obtain ⟨θ, same⟩ := exists_hecke zero' η (-τ / n)
  obtain ⟨φ, -, old⟩ := exists_primitive χ
  obtain ⟨χ', new⟩ := exists_charAt (φ * θ)
  have level {m N : ℕ} (ω : DirichletCharacter ℂ m) (d : m ∣ N) {p : ℕ} (c : p.Coprime N) : ω.changeLevel d p = ω p := by
    simpa using ω.changeLevel_eq_cast_of_dvd' d (Nat.isCoprime_iff_coprime.2 c)
  obtain ⟨Ω, big⟩ : ∃ Ω : DirichletCharacter ℂ (k * m), ∀ p : ℕ, p.Coprime (k * m) → Ω p = η p ^ (2 * n) * ω p :=
    ⟨η.changeLevel (dvd_mul_right ..) ^ (2 * n) * ω.changeLevel (dvd_mul_left ..), fun p c => by rw [MulChar.mul_apply, MulChar.pow_apply' _ (by omega), level _ _ c, level _ _ c]⟩
  have one : η (pnorm v) ^ (2 * n) * ω (pnorm v) = 1 := by rw [root, ← eq, ← _root_.map_mul]; simp
  refine ⟨χ', _, mul_ne_zero zero' zero, Ω, (big _ (.mul_right ((ZMod.isUnit_iff_coprime ..).1 (not_imp_comm.1 η.map_nonunit fun z => by simp [z, pos.ne'] at one))
    ((ZMod.isUnit_iff_coprime ..).1 ⟨u, eq⟩))).trans one, ?_⟩
  have spec (χ) : ∀ᶠ w : Place ℚ in cofinite, charAt w χ ≠ 0 ∧ ∀ ϖ : (w.adicCompletion ℚ)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
      χ (IdeleClassGroup.ofAdicCompletion _ _ w ϖ) = charAt w χ := by
    obtain ⟨ψ, -, e⟩ := exists_primitive χ
    filter_upwards [(Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem] with w h
    replace h := (e w).trans_ne (norm_ne_zero_iff.1 (ne_zero_of_eq_one (ψ.norm_eq _ w.ne_bot (GaussianFoundations.HeckeCharacters₂.coprime_iff.2 h))))
    refine ⟨h, ?_⟩
    unfold charAt at h ⊢; split_ifs at h ⊢ with k
    exacts [k.choose_spec, (h rfl).elim]
  filter_upwards [new, f.eigen, spec χ, spec f.ω, SteinbergRankThree.Full.injective_pnorm_rat.tendsto_cofinite.eventually
    (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (k * m))] with w new s a b l
  have mul : ψ.χ w.asIdeal = charAt w χ ^ n * charAt w f.ω := (e w).symm.trans (charAt_eq fun ϖ u => (pow ..).trans congr($(a.2 ϖ u) ^ n * $(b.2 ϖ u)))
  rw [Finset.prod_mul_distrib, Fin.prod_const, ← charAt_central f pos s, new, show (φ * θ).χ w.asIdeal = θ.χ _ * φ.χ _ from mul_comm .., ← old, mul_pow, mul_assoc, ← mul,
    val w (by simp [mul, a.1, b.1]), same, big _ (Nat.coprime_of_lt_prime (mul_ne_zero zero' zero) l (place_rat w).1), mul_pow, mul_mul_mul_comm, ← Complex.exp_nat_mul,
    ← Complex.exp_add, pow_mul]
  simp [← mul_assoc, mul_div_cancel₀, pos.ne']

end SteinbergForms.Analysis
