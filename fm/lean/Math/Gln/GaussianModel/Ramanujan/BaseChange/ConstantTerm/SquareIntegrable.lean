import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.LeviEmbedding
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.TruncationProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open IsLocalRing
variable {n a b : ℕ}

section
variable {O K : Type} [CommRing O] [IsLocalRing O] [Field K] (ι : O →+* K)

theorem isUnit_of_residue {X : Matrix (Fin n) (Fin n) O} (h : (X.map (residue O)).det ≠ 0) : IsUnit X := by
  rwa [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]

theorem coe_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin n) R) : (GeneralLinearGroup.map f g).1 = g.1.map f := rfl

theorem map_smul_matrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (X : Matrix (Fin a) (Fin b) R) : (r • X).map f = f r • X.map f :=
  Matrix.ext fun _ _ => map_mul f ..

theorem exists_pushed {t : Kˣ} {π} (e : t * ι π = 1) {j : GL (Fin (a + b)) O} {x} (h : j.1.map (residue O) = blocks 1 x 0 1) :
    ∃ y, ∃ k : GL _ O, k.1.map (residue O) = 1 ∧ levi (.scalar _ t, 1) * .map ι j = radical y * .map ι k * levi (.scalar _ t, 1) := by
  obtain ⟨A, B, C, D, q⟩ := exists_blocks j.1
  rw [q, map_blocks, blocks_inj] at h
  obtain ⟨D, rfl⟩ := isUnit_of_residue (X := D) (by simp [h])
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (Fin a) (Fin b) O, Y * D.1 = B := ⟨B * D⁻¹.1, by simp [Matrix.mul_assoc, -coe_units_inv]⟩
  have : (blocks (A - Y * C) 0 (π • C) D.1).map (residue O) = 1 := by simp [map_blocks, Matrix.map_sub, map_smul_matrix, h, blocks_one]
  obtain ⟨k, r⟩ := isUnit_of_residue (this ▸ det_one.trans_ne one_ne_zero)
  refine ⟨flat (t.1 • Y.map ι), k, r ▸ this, Units.ext ?_⟩
  simp [coe_map, q, r, map_blocks, Matrix.map_sub, map_smul_matrix, ← smul_eq_diagonal_mul, ← smul_eq_mul_diagonal, smul_smul, e, mul_comm (ι π)]

theorem exists_moved {y : Fin a × Fin b → K} {π} {Y : Matrix (Fin a) (Fin b) O} (z : residue O π = 0) (e : Y.map ι = ι π • of y.curry) {i j} (one : Y i j = 1)
    {c} (ne : c ≠ 0) : ∃ (k k' : GL (Fin (a + b)) O) (A D : _), k.1.map (residue O) = blocks 1 0 0 D ∧ k'.1.map (residue O) = blocks A 0 0 1 ∧ A.det = c ∧
      .map ι k' * radical y = radical y * .map ι k := by
  obtain ⟨c, rfl⟩ := residue_surjective c
  obtain ⟨Z, d⟩ : ∃ Z : Matrix (Fin b) (Fin a) O, (1 + Y * Z).det = c := ⟨vecMulVec (Pi.single j 1) (Pi.single i (c - 1)), by
    rw [mul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [one]⟩
  rw [residue_ne_zero_iff_isUnit] at ne
  obtain ⟨k, p⟩ : IsUnit (blocks 1 0 (π • Z) (1 + Z * Y)) := by rwa [isUnit_iff_isUnit_det, det_blocks, det_one_add_mul_comm, d, det_one, one_mul]
  obtain ⟨k', q⟩ : IsUnit (blocks (1 + Y * Z) 0 (π • Z) 1) := by rwa [isUnit_iff_isUnit_det, det_blocks, d, det_one, mul_one]
  have : (π • Z).map (residue O) = 0 := by simp [map_smul_matrix, z]
  refine ⟨k, k', (1 + Y * Z).map (residue O), (1 + Z * Y).map (residue O), by simp [p, map_blocks, this], by simp [q, map_blocks, this],
    d ▸ ((residue O).map_det _).symm, Units.ext ?_⟩
  simp [coe_map, p, q, map_blocks, Matrix.map_add, map_smul_matrix, e, -smul_of, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_comm]

end

theorem pythagoras_sum_of_orthogonal {α ι : Type} [MeasurableSpace α] [Fintype ι] {μ : Measure α} {f : ι → α → ℂ} (m : ∀ i, MemLp (f i) 2 μ)
    (z : ∀ i j, j ≠ i → ∫ x, f j x * conj (f i x) ∂μ = 0) : ∫⁻ x, ‖∑ i, f i x‖ₑ ^ 2 ∂μ = ∑ i, ∫⁻ x, ‖f i x‖ₑ ^ 2 ∂μ := by
  have key {f : α → ℂ} (m : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = .ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    simp [ofReal_integral_eq_lintegral_ofReal (m.integrable_norm_pow two_ne_zero) (.of_forall fun _ => sq_nonneg _)]
  have int (i j) : Integrable (fun x => f j x * conj (f i x)) μ := (m j).integrable_mul (m i).star
  simp only [key (m _), key (memLp_finsetSum _ fun i _ => m i)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine congrArg _ (Complex.ofReal_injective ?_)
  simp only [Complex.ofReal_sum, ← integral_complex_ofReal, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => int i j).trans (Fintype.sum_eq_single i (z i))

variable {E : Type} [Field E] [NumberField E] {u : Place E} {τ : ResidueField (LocalIntegers₂ u) → ℂ} {φ : GA (a + b) E → ℂ}

abbrev whole : GL (Fin n) (LocalIntegers₂ u) →* GL (Fin n) (Loc u) := GeneralLinearGroup.map (algebraMap _ _)

structure HasType (τ : ResidueField (LocalIntegers₂ u) → ℂ) (φ : GA (a + b) E → ℂ) : Prop where
  one : τ 1 = 1
  neg : ∃ c ≠ 0, τ c = -1
  left (γ g) : φ (global γ * g) = φ g
  right (k : GL _ (LocalIntegers₂ u)) (A D) : k.1.map (residue _) = blocks A 0 0 D → ∀ g, φ (g * matrixAt u (whole k)) = τ A.det * φ g

def Near (u : Place E) (g : GA n E) : Prop := ∃ k : GL _ (LocalIntegers₂ u), k.1.map (residue _) = 1 ∧ whole k = comp u g

theorem centre₁_at (t : (Loc u)ˣ) : (centre₁ (atFin u t) : Levi a b E) = leviAt u (.scalar _ t, 1) := by
  refine Prod.ext (GA.ext ?_ fun w => ?_) (map_one (matrixAt u)).symm <;> refine (GeneralLinearGroup.map_scalar ..).trans ?_ <;> rw [leviAt_apply]
  · rw [compArch_matrixAt, ← map_one (GeneralLinearGroup.scalar _)]; exact congrArg _ (Units.ext (map_one arch))
  obtain rfl | ne := eq_or_ne w u
  · rw [comp_matrixAt]; exact congrArg _ (Units.ext (ev_atFin_self t))
  · rw [comp_matrixAt_ne ne, ← map_one (GeneralLinearGroup.scalar _)]; exact congrArg _ (Units.ext (ev_atFin_other ne t))

theorem const_translate (φ : GA (a + b) E → ℂ) (g h) : const (fun x => φ (x * g)) h = const φ (h * g) := by simp only [const, mul_assoc]

theorem HasType.orthogonal (h : HasType τ φ) {y : Fin a × Fin b → Loc u} {i} (l : 1 < ‖y i‖) :
    ∫ g, φ (g * matrixAt u (radical y)) * conj (φ g) ∂vol _ E = 0 := by
  have : Nonempty _ := ⟨i⟩
  obtain ⟨j, max⟩ := Finite.exists_max (‖y ·‖)
  replace l := l.trans_le (max i)
  have lt : ‖(y j)⁻¹‖ < 1 := norm_inv (y j) ▸ inv_lt_one_of_one_lt₀ l
  obtain ⟨c, ne, neg⟩ := h.neg
  obtain ⟨k, k', A, D, p, q, d, e⟩ := exists_moved (algebraMap (LocalIntegers₂ u) (Loc u)) (y := y) (π := ⟨_, mem_integers.2 lt.le⟩) (i := j.1) (j := j.2)
    (Y := of fun r s => ⟨(y j)⁻¹ * y (r, s), mem_integers.2 (by simpa using inv_mul_le_one_of_le₀ (max _) (norm_nonneg _))⟩)
    ((residue_eq_zero_iff _).2 ((Cusp.isUnit_iff_norm u).2 lt)) rfl (Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans l)))) ne
  refine self_eq_neg.1 ((integral_vol_mul (fun γ g => by simp only [mul_assoc, h.left]) (matrixAt u (whole k'))).symm.trans ?_)
  rw [← integral_neg]
  congr! 2 with g
  rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, h.right _ _ _ p, h.right _ _ _ q]
  simp [h.one, d, neg]

theorem HasType.const_push (h : HasType τ φ) {t : (Loc u)ˣ} (l : 1 ≤ ‖t.1‖) {g} (near : Near u g) (m x) :
    const φ (levi (leviAt u (.scalar _ t, 1) * m) * g * matrixAt u (whole (radical x) * (levi (.scalar _ t, 1))⁻¹)) = const φ (levi m * g) := by
  obtain ⟨j, p, q⟩ := near
  obtain ⟨y, k, r, e⟩ := exists_pushed (algebraMap (LocalIntegers₂ u) (Loc u)) (t := t) (π := ⟨t⁻¹.1, mem_integers.2 (by simpa using inv_le_one_of_one_le₀ l)⟩) t.mul_inv
    (j := j * radical x) (by rw [Units.val_mul, Matrix.map_mul, p, one_mul, ← coe_map, map_radical]; rfl)
  have inv {k : GL _ (LocalIntegers₂ u)} (r : k.1.map (residue _) = 1) (g) : const φ (g * matrixAt u (whole k)) = const φ g := by
    simp [const, ← mul_assoc, h.right k 1 1 (r.trans blocks_one.symm), h.one]
  have c : Commute (leviAt u (.scalar _ t, 1)) m := by rw [← centre₁_at]; exact centre₁_comm ..
  have : levi (leviAt u (.scalar _ t, 1)) * g * matrixAt u (whole (radical x) * (levi (.scalar _ t, 1))⁻¹) = matrixAt u (radical y) * away u g * matrixAt u (whole k) := by
    rw [levi_at]
    refine GA.ext (by simp [away]) fun w => ?_
    obtain rfl | ne := eq_or_ne w u
    · simpa [← q, ← mul_assoc, mul_inv_eq_iff_eq_mul] using e
    · simp [away, ne]
  rw [c.eq, map_mul levi, mul_assoc (levi m), mul_assoc (levi m), this, ← mul_assoc, inv r, ← mul_assoc, radical_at, levi_radical, mul_assoc, const_radical h.left,
    ← inv p, q, mul_assoc, away_mul]

variable (u) in
theorem exists_residues (B : ℝ) : ∃ (R : Type) (_ : Fintype R) (r : R → LocalIntegers₂ u) (t : (Loc u)ˣ), Fintype.card R = ‖t.1‖ ∧ B < ‖t.1‖ ∧
    ∀ i j, i ≠ j → 1 < ‖t.1‖ * ‖(r i).1 - r j‖ := by
  have q := one_lt_pnorm' u
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt B q
  have e : ‖(algebraMap E (Loc u) (uniformiser u))⁻¹ ^ k‖ = pnorm u ^ k := by rw [norm_pow, norm_inv, norm_uniformiser, inv_inv]
  have := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k u.ne_bot)
  refine ⟨𝓞 E ⧸ u.asIdeal ^ k, .ofFinite _, fun x => algebraMap (𝓞 E) _ x.out, .mk0 _ (norm_pos_iff.1 (e ▸ by positivity)), .trans ?_ e.symm, l.trans_eq e.symm,
    fun i j ne => ?_⟩
  · rw [Fintype.card_eq_nat_card]; exact_mod_cast map_pow Ideal.absNorm u.asIdeal k
  rw [Units.val_mk0, e, ← inv_lt_iff_one_lt_mul₀' (by positivity), ← inv_pow]
  have := mt (norm_le_pow_iff (v := u) (i.out - j.out) k).1 (by simpa [← Ideal.Quotient.eq])
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub] at this
  exact not_le.1 this

theorem measurable_pair (m : Measurable φ) : Measurable fun q : GA (a + b) E × Levi a b E => res (const fun x => φ (x * q.1)) q.2 := by
  have := measurable_const' m
  simp only [res, const_translate]; fun_prop

def radicalMulLeviInv (t : (Loc u)ˣ) (x : Fin a × Fin b → LocalIntegers₂ u) : GA (a + b) E := matrixAt u (whole (radical x) * (levi (.scalar _ t, 1))⁻¹)

theorem HasType.orthogonal_push (h : HasType τ φ) {t : (Loc u)ˣ} {x y : Fin a × Fin b → LocalIntegers₂ u} {i} (l : 1 < ‖t.1‖ * ‖(y i).1 - x i‖) :
    ∫ g, φ (g * radicalMulLeviInv t y) * conj (φ (g * radicalMulLeviInv t x)) ∂vol _ E = 0 := by
  let m : GL (Fin a) (Loc u) × GL (Fin b) (Loc u) := (.scalar _ t, 1)
  let z : Fin a × Fin b → Loc u := -(fun i => (x i).1) + fun i => (y i).1
  have : radicalMulLeviInv t y = radicalMulLeviInv t x * matrixAt u (radical (m • z)) := by
    rw [← mul_inv_eq_of_eq_mul (levi_radical m z), radical_add, radical_neg, radicalMulLeviInv, radicalMulLeviInv, ← map_mul (matrixAt u)]
    refine congrArg _ ?_
    simp [map_radical, mul_assoc, m]
  rw [← h.orthogonal (y := m • z) (i := i), ← integral_vol_mul (φ := fun g => φ (g * matrixAt u _) * conj (φ g)) (fun γ g => by simp only [mul_assoc, h.left]) (radicalMulLeviInv t x)]
  · simp only [this, mul_assoc]
  · simpa [smul_eq_flat, flat, z, m, neg_add_eq_sub, -smul_add] using l

theorem HasType.res_push (h : HasType τ φ) (mφ : Measurable φ) {A : ℝ≥0} (bdd : ∀ g, ‖φ g‖ₑ ≤ A) {R : Type} [Fintype R] (r : R → LocalIntegers₂ u) {t : (Loc u)ˣ}
    (card : Fintype.card R = ‖t.1‖) (l : 1 < ‖t.1‖) {g} (near : Near u g) (m) :
    ‖res (const fun z => ∑ x, φ (z * g * radicalMulLeviInv t (r ∘ x))) (centre₁ (atFin u t) * m)‖ₑ ^ 2 =
      Fintype.card (Fin a × Fin b → R) * ‖res (const fun x => φ (x * g)) m‖ₑ ^ 2 := by
  have q : (Fintype.card (Fin a × Fin b → R) : ℝ) = (2 * rho (centre₁ (atFin u t) : Levi a b E)).exp := by
    rw [Fintype.card_fun, Nat.cast_pow, card, ← Real.exp_log (one_pos.trans l), ← Real.exp_nat_mul, centre₁_at]
    simp only [rho, leviAt_apply, detPos_at]
    simp; ring
  have : const (fun z => ∑ x, φ (z * g * radicalMulLeviInv t (r ∘ x))) (levi (centre₁ (atFin u t) * m)) = ∑ _ : Fin a × Fin b → R, const φ (levi m * g) := by
    rw [const, integral_finsetSum _ fun x _ => .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) A (.of_forall fun _ => enorm_le_coe.1 (bdd _))]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.const_push l.le near m (r ∘ x), centre₁_at]; simp only [const, mul_assoc, radicalMulLeviInv]
  rw [enorm_res, enorm_res, this, const_translate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, enorm_mul, mul_pow, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast, Complex.norm_natCast, q, sq]
  simp only [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, rho_mul]; ring_nf

theorem lintegral_translate (h : HasType τ φ) (mφ : Measurable φ) (x) : ∫⁻ g, ‖φ (g * x)‖ₑ ^ 2 ∂vol _ E = eLpNorm φ 2 (vol _ E) ^ 2 :=
  (lintegral_vol_mul (f := (‖φ ·‖ₑ ^ 2)) (by simp [h.left]) x).trans (eLpNorm_sq mφ).symm

theorem HasType.lintegral_push (h : HasType τ φ) (mφ : Measurable φ) (sq : MemLp φ 2 (vol _ E)) {R : Type} [Fintype R] {r : R → LocalIntegers₂ u} {t : (Loc u)ˣ}
    (far : ∀ i j, i ≠ j → 1 < ‖t.1‖ * ‖(r i).1 - r j‖) :
    ∫⁻ g, ‖∑ x, φ (g * radicalMulLeviInv t (r ∘ x))‖ₑ ^ 2 ∂vol _ E = Fintype.card (Fin a × Fin b → R) * eLpNorm φ 2 (vol _ E) ^ 2 := by
  have mem (x) : MemLp (fun g => φ (g * x)) 2 (vol _ E) := sq.eLpNorm_lt_top.trans_le'
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((eLpNorm_sq (by fun_prop)).trans (lintegral_translate h mφ x)).le)
  rw [pythagoras_sum_of_orthogonal (fun x => mem (radicalMulLeviInv t (r ∘ x))) fun x y ne => ?_]
  · simp only [lintegral_translate h mφ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  exact h.orthogonal_push (x := r ∘ x) (y := r ∘ y) (i := i) (far (y i) (x i) ne)

theorem HasType.lt_top (h : HasType τ φ) (mφ : Measurable φ) (sq : MemLp φ 2 (vol _ E)) {A : ℝ≥0} (bdd : ∀ g, ‖φ g‖ₑ ≤ A) {V} (v : IsCompact V)
    (near : ∀ g ∈ V, Near u g) : ∫⁻ g in V, ∫⁻ m, ‖res (const fun x => φ (x * g)) m‖ₑ ^ 2 ∂vol₂ a b E ∂.haar < ⊤ := by
  obtain ⟨C, fin, H⟩ := exists_cusp v
  have mp := (measurable_pair mφ).enorm.pow_const 2
  rw [lintegral_lintegral_swap (by exact mp.aemeasurable), ← setLIntegral_univ, ← iUnion_compactCovering,
    setLIntegral_iUnion_of_directed _ (Monotone.directed_le (compactCovering_subset _))]
  refine (ENNReal.mul_lt_top fin (ENNReal.pow_lt_top (n := 2) sq.eLpNorm_lt_top)).trans_le' (iSup_le fun k => ?_)
  obtain ⟨B, H⟩ := H _ (isCompact_compactCovering _ k)
  obtain ⟨R, _, r, t, card, lt, far⟩ := exists_residues u (max B 1)
  rw [max_lt_iff] at lt
  specialize H (atFin u t) (inorm_atFin t ▸ lt.1) (fun g => ∑ x, φ (g * radicalMulLeviInv t (r ∘ x))) (by fun_prop) (by simp only [mul_assoc, h.left, implies_true])
  have : Nonempty R := Fintype.card_pos_iff.1 (mod_cast (one_pos.trans lt.2).trans_eq card.symm)
  rw [h.lintegral_push mφ sq far, setLIntegral_congr_fun v.measurableSet fun g hg => lintegral_congr (h.res_push mφ bdd r card lt.2 (near g hg))] at H
  simp only [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), mul_left_comm C] at H
  rw [← lintegral_lintegral_swap (by exact mp.aemeasurable)]
  exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)).1 H

end RamanujanBound.Change.Constant
