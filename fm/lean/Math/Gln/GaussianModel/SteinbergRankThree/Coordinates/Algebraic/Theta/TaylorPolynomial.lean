import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.FibrePolynomial
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology Maass Half Lam
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {f f' : AffineLeaf → Cl} {z : Hs} {n r R : ℕ} {ρ τ B : ℝ≥0}

def boxCoeff (z : Hs) (f : AffineLeaf → Cl) (d : Fin 2 →₀ ℕ) (e : Fin 3 →₀ ℕ) : Cl := MvPowerSeries.coeff d (taylor z (fibreCoeff e f))

def exponents (r : ℕ) : Finset (Fin 3 →₀ ℕ) := (Finsupp.finite_of_degree_lt r).toFinset

@[simp] theorem mem_exponents {e} : e ∈ exponents r ↔ e.degree < r := Set.Finite.mem_toFinset _

def upIdx : (Fin 3 →₀ ℕ) ≃ (Var (Fin 3 → Cl) →₀ ℕ) := Finsupp.equivCongrLeft (Equiv.sigmaPUnit _).symm

@[simp] theorem upIdx_apply (e v) : upIdx e v = e v.1 := rfl

@[simp] theorem degree_upIdx (e) : (upIdx e).degree = e.degree := by simp [Finsupp.degree_eq_sum, Fintype.sum_sigma]

theorem monomialAt_upIdx (e) (ζ : Fin 3 → Cl) : monomialAt 0 (upIdx e) ζ = ∏ j, ζ j ^ e j := by simp [monomialAt, Fintype.prod_sigma]

theorem coeff_eq_boxCoeff (h : IsFn 𝕜 f) (z d e) : MvPowerSeries.coeff (d.sumElim (upIdx e)) (taylor ((z, 0) : AffineLeaf) f) = boxCoeff z f d e := by
  obtain ⟨F, g, k, rfl⟩ := exists_expansion h
  have m := isFn_monomialAt (𝕜 := 𝕜) (z := (0 : Fin 3 → Cl)) fun _ => zero_mem 𝕜
  rw [boxCoeff, fibreCoeff_sum]; simp only [← monomialAt_upIdx]
  rw [IsFn.taylor_sum fun e _ => ((k e).comp isFn_fst).mul ((m _).comp isFn_snd), map_sum]
  simp only [(k _).coeff_taylor_prod (m _)]
  split_ifs <;> simp [MvPowerSeries.coeff_monomial, *]

theorem boxPoly_apply (h : IsFn 𝕜 f) (n r z y) : boxPoly n r z f y = ∑ e ∈ exponents r, taylorPoly n z (fibreCoeff e f) y.1 * ∏ j, y.2 j ^ e j := by
  have := Fintype.sum_equiv (ι := exponents r) (κ := Jet (Fin 3 → Cl) r) (upIdx.subtypeEquiv (by simp)) (M := Cl)
  rw [boxPoly, Finset.sum_comm, ← Finset.sum_coe_sort (exponents r)]
  refine (this _ _ fun e => ?_).symm
  rw [taylorPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  change _ = MvPowerSeries.coeff (d.1.sumElim (upIdx e)) _ * monomialAt ((z, 0) : AffineLeaf) (d.1.sumElim (upIdx e)) y
  rw [coeff_eq_boxCoeff h, mul_assoc, ← monomialAt_upIdx]
  exact congrArg _ (Fintype.prod_sum_type fun v => (coord y v - coord ((z, 0) : AffineLeaf) v) ^ d.1.sumElim (upIdx e) v).symm

theorem boxPoly_eq (h : IsFn 𝕜 f) (n r z) : boxPoly n r z f = fun y => ∑ e ∈ exponents r, taylorPoly n z (fibreCoeff e f) y.1 * ∏ j, y.2 j ^ e j :=
  funext (boxPoly_apply h n r z)

theorem fibreCoeff_boxPoly (h : IsFn 𝕜 f) (n r z e) :
    fibreCoeff e (boxPoly n r z f) = if e.degree < r then taylorPoly n z (fibreCoeff e f) else 0 := by
  rw [boxPoly_eq h, fibreCoeff_sum _ fun e => taylorPoly n z (fibreCoeff e f)]; simp

theorem boxCoeff_boxPoly (h : IsFn 𝕜 f) (n r z d e) :
    boxCoeff z (boxPoly n r z f) d e = if d.degree < n ∧ e.degree < r then boxCoeff z f d e else 0 := by
  by_cases l : e.degree < r <;> simp [boxCoeff, fibreCoeff_boxPoly h, l]
  exact coeff_taylorPoly n z _ d

theorem boxPoly_eq_iff (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') :
    boxPoly n r z f = boxPoly n r z f' ↔ ∀ d e, d.degree < n → e.degree < r → boxCoeff z f d e = boxCoeff z f' d e := by
  refine ⟨fun q d e a b => by simpa [boxCoeff_boxPoly h, boxCoeff_boxPoly k, a, b] using congr(boxCoeff z $q d e), fun q => funext fun y => ?_⟩
  rw [boxPoly_apply h, boxPoly_apply k]
  exact Finset.sum_congr rfl fun e m => by rw [(taylorPoly_eq_iff (f' := fibreCoeff e f')).2 (funext fun d => q d.1 e d.2 (mem_exponents.1 m))]

@[simp] theorem fibreCoeff_zero (e) : fibreCoeff e 0 = 0 := fibreCoeff_sum ∅ 0 e

theorem boxPoly_eq_zero (h : IsFn 𝕜 f) : boxPoly n r z f = 0 ↔ ∀ e, e.degree < r → taylorPoly n z (fibreCoeff e f) = 0 :=
  ⟨fun q e l => by simpa [q, l] using (fibreCoeff_boxPoly h n r z e).symm, fun q => funext fun y =>
    (boxPoly_apply h ..).trans (Finset.sum_eq_zero fun e m => by simp [q e (mem_exponents.1 m)])⟩

@[simp] theorem boxPoly_zero_left (r z f) : boxPoly 0 r z f = 0 := funext fun _ => Finset.sum_eq_zero fun d => nomatch d.2

@[simp] theorem boxPoly_zero_right (n z f) : boxPoly n 0 z f = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun d => nomatch d.2

theorem isLinear_boxPoly (h : 𝕜.Has z) (n r) : IsLinear 𝕜 (boxPoly n r z) :=
  ⟨fun a => have k : 𝕜.Has ((z, 0) : AffineLeaf) := by rintro (i | i); exacts [h i, zero_mem 𝕜]
    .sum fun _ _ => .sum fun _ _ => (isFn_const (a.coeff_mem k _)).mul (isFn_monomialAt k _),
  fun a b => by ext; simp [boxPoly, a.taylor_add b, add_mul, Finset.sum_add_distrib],
  fun _ a => by ext; simp [boxPoly, a.taylor_smul, mul_assoc, Finset.mul_sum]⟩

theorem exists_ge_has (𝕜 : Coef) (z : Hs) : ∃ 𝕜' ≥ 𝕜, 𝕜'.Has z := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).exists

theorem boxPoly_boxPoly (h : IsFn 𝕜 f) (n r n' r' z) : boxPoly n r z (boxPoly n' r' z f) = boxPoly (n ⊓ n') (r ⊓ r') z f := by
  obtain ⟨𝕜', l, k⟩ := exists_ge_has 𝕜 z
  ext y
  rw [boxPoly_apply ((isLinear_boxPoly k ..).isFn (h.mono l)), boxPoly_apply h, show exponents (r ⊓ r') = {e ∈ exponents r | e.degree < r'} by ext; simp,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [fibreCoeff_boxPoly h]; split_ifs <;> simp [(isLinear_taylorPoly k n).zero]

theorem boxPoly_mul_eq_zero (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (e : boxPoly n r z f' = 0) : boxPoly n r z (f * f') = 0 := by
  obtain ⟨𝕜', l, m⟩ := exists_ge_has 𝕜 z
  refine (boxPoly_eq_zero (f := f * f') (h.mul k)).2 fun d p => ?_
  have : fibreCoeff d (f * f') = ∑ c ∈ Finset.HasAntidiagonal.antidiagonal d, fibreCoeff c.1 f * fibreCoeff c.2 f' := by
    ext; simp [fibreCoeff, fibrePol_mul h k, MvPolynomial.coeff_mul]
  rw [this, (isLinear_taylorPoly m n).sum fun _ _ => by exact ((isFn_fibreCoeff h _).mul (isFn_fibreCoeff k _)).mono l]
  refine Finset.sum_eq_zero fun c q => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 q, map_add] at p
  rw [← taylorPoly_mul (isFn_fibreCoeff h _) (isFn_fibreCoeff k _), (boxPoly_eq_zero k).1 e _ (by omega), mul_zero, (isLinear_taylorPoly m n).zero]

theorem boxPoly_sub_boxPoly (h : IsFn 𝕜 f) (n r z) : boxPoly n r z (f - boxPoly n r z f) = 0 := by
  obtain ⟨𝕜', l, m⟩ := exists_ge_has 𝕜 z
  have a := isLinear_boxPoly m n r
  simp [a.sub (h.mono l) (a.isFn (h.mono l)), boxPoly_boxPoly h]

theorem boxPoly_mul (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (n r z) : boxPoly n r z (f * boxPoly n r z f') = boxPoly n r z (f * f') := by
  obtain ⟨𝕜', l, m⟩ := exists_ge_has 𝕜 z
  have ⟨a, h, k⟩ := And.intro (isLinear_boxPoly m n r) (And.intro (h.mono l) (k.mono l))
  have := boxPoly_mul_eq_zero (f' := f' - _) h (k.sub (a.isFn k)) (boxPoly_sub_boxPoly k n r z)
  rwa [mul_sub, a.sub (by exact h.mul k) (by exact h.mul (a.isFn k)), sub_eq_zero, eq_comm] at this

theorem boxPoly_ofLin_eq_zero (h : IsFn 𝕜 f) {γ : Γ} (e : boxPoly n r (γ • z) f = 0) : (boxPoly n r z fun y => f (Aff.ofLin γ • y)) = 0 := by
  refine (boxPoly_eq_zero (h.comp ((LeafAction.isFn (P := AffineLeaf) (Aff.ofLin γ)).mono bot_le))).2 fun d p => ?_
  have : (fibreCoeff d fun y => f (Aff.ofLin γ • y)) = (fun y => (Hs.factor (unitMat γ.1) y)⁻¹ ^ d.degree) * fibreCoeff d f ∘ (γ • ·) := by
    obtain ⟨F, g, -, rfl⟩ := exists_expansion h
    convert fibreCoeff_sum F (fun d y => (Hs.factor (unitMat γ.1) y)⁻¹ ^ d.degree * g d (γ • y)) d using 1
    · congr! 3
      simp only [ofLin_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]; ring
    · rw [fibreCoeff_sum]; split_ifs; exacts [rfl, mul_zero _]
  have k : IsFn 𝕜 fun y : Hs => γ • y := Hs.isFn_sl_smul isFn_id _
  have o : taylorPoly n z 0 = 0 := taylorPoly_eq_zero.2 (by simp)
  rw [this, ← taylorPoly_mul (𝕜 := 𝕜) (by is_fn) (by exact (isFn_fibreCoeff h d).comp k), ← taylorPoly_comp (isFn_fibreCoeff h d) k,
    (boxPoly_eq_zero h).1 e d p, Pi.zero_comp, o, mul_zero, o]

theorem boxCoeff_le_iff (h : IsFn 𝕜 f) (l : ρ * height z < 1) :
    (∀ d e, ‖boxCoeff z f d e‖₊ * ρ ^ d.degree * τ ^ e.degree ≤ B) ↔ ∀ y ∈ disc z ρ, ∀ ζ, ‖ζ‖₊ ≤ τ → ‖f (y, ζ)‖₊ ≤ B := by
  have (e : Fin 3 →₀ ℕ) : (∀ d : Fin 2 →₀ ℕ, ‖boxCoeff z f d e‖₊ * ρ ^ d.degree * τ ^ e.degree ≤ B) ↔ ∀ y ∈ disc z ρ, ‖fibreCoeff e f y‖₊ * τ ^ e.degree ≤ B := by
    obtain p | p := eq_zero_or_pos (τ ^ e.degree)
    · simp only [p, mul_zero, zero_le, implies_true]
    · simp only [← le_div_iff₀ p]; exact ((isFn_fibreCoeff h e).cauchy l).symm
  rw [forall_comm]; simp only [this, ← fibreCoeff_le_iff h]; exact ⟨fun h y m e => h e y m, fun h e y m => h y m e⟩

theorem boxPoly_le_of_terms (h : IsFn 𝕜 f) {y : AffineLeaf}
    (l : ∀ d e, d.degree < n → e.degree < r → ‖boxCoeff z f d e‖₊ * ‖coord y.1 - coord z‖₊ ^ d.degree * ‖y.2‖₊ ^ e.degree ≤ B) : ‖boxPoly n r z f y‖₊ ≤ B := by
  simp only [boxPoly_apply h, taylorPoly, Finset.sum_mul]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun e m => IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  grw [nnnorm_monomial_le (nnnorm_le_pi_nnnorm y.2), ← l d.1 e d.2 (mem_exponents.1 m)]
  gcongr; exact nnnorm_monomial_le (nnnorm_le_pi_nnnorm (coord y.1 - coord z)) ..

theorem boxPoly_le_of_coeff (h : IsFn 𝕜 f) (l : ∀ d e, d.degree < n → e.degree < r → ‖boxCoeff z f d e‖₊ ≤ B) (y : AffineLeaf) :
    ‖boxPoly n r z f y‖₊ ≤ B * (height z ⊔ height y.1) ^ n * (1 ⊔ ‖y.2‖₊) ^ r := by
  have : ‖coord y.1 - coord z‖₊ ≤ height z ⊔ height y.1 :=
    pi_nnnorm_le_iff.2 fun i => nnnorm_sub_le_of_le (le_sup_of_le_right (coord_le_height ..)) (le_sup_of_le_left (coord_le_height ..))
  refine boxPoly_le_of_terms h fun d e a b => ?_
  exact mul_le_mul' (mul_le_mul' (l d e a b) (pow_le_pow this (by simp) a.le)) (pow_le_pow le_sup_right le_sup_left b.le)

theorem boxPoly_le_of_disc (h : IsFn 𝕜 f) (p : 0 < ρ) (l : ρ * height z < 1) (q : 0 < τ) (b : ∀ y ∈ disc z ρ, ∀ ζ, ‖ζ‖₊ ≤ τ → ‖f (y, ζ)‖₊ ≤ B) (y : AffineLeaf) :
    ‖boxPoly n r z f y‖₊ ≤ B * (1 ⊔ ‖coord y.1 - coord z‖₊ / ρ) ^ n * (1 ⊔ ‖y.2‖₊ / τ) ^ r := by
  have k {ρ x : ℝ≥0} {m n : ℕ} (p : 0 < ρ) (l : m < n) : x ^ m ≤ ρ ^ m * (1 ⊔ x / ρ) ^ n := by
    grw [← pow_le_pow_right₀ le_sup_left l.le, ← le_sup_right, ← mul_pow, mul_div_cancel₀ _ p.ne']
  refine boxPoly_le_of_terms h fun d e u v => (mul_le_mul' (mul_le_mul' le_rfl (k p u)) (k q v)).trans ?_
  grw [← (boxCoeff_le_iff h l).2 b d e]; exact le_of_eq (by ring)

theorem boxPoly_le (m : f ∈ Sec 𝕜 (region AffineLeaf R) fun _ => B) (a : z ∈ region Hs R) {R' y} (l : R ≤ R') (b : y ∈ region AffineLeaf R') :
    ‖boxPoly n r z f y‖₊ ≤ B * ((ℓ : ℝ≥0) ^ (2 * R' + 1)) ^ (n + r) := by
  have o (k : ℕ) : (1 : ℝ≥0) ≤ ℓ ^ k := one_le_pow₀ one_lt_ell.le
  have ⟨b, c⟩ := mem_region_aff.1 b
  have : ‖coord y.1 - coord z‖₊ ≤ ℓ ^ R' := pi_nnnorm_le_iff.2 fun i => nnnorm_sub_le_of_le (b.1 i) ((region_mono l a).1 i)
  refine (boxPoly_le_of_disc m.1 (inv_pos.2 (pow_pos ell_pos _)) (Jet.radius_lt a) one_pos
    (fun y u ζ v => m.2 _ (mem_region_aff.2 ⟨disc_subset_of_region a u, v.trans (o _)⟩)) y).trans ?_
  rw [pow_add _ n, mul_assoc]; gcongr <;> refine sup_le (o _) ?_
  · grw [div_inv_eq_mul, this, ← pow_add]; exact pow_le_pow_right₀ one_lt_ell.le (by omega)
  · grw [div_one, c]; exact pow_le_pow_right₀ one_lt_ell.le (by omega)

theorem exists_boxPoly_le (a : z ∈ region Hs R) (η r₀ : ℝ) (R') : ∃ t, ∀ r ≤ r₀, ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜 B, ∀ f ∈ Sec 𝕜 (region AffineLeaf R) fun _ => B,
    ∀ y ∈ region AffineLeaf R', ‖boxPoly (expo η i) (expo r i) z f y‖₊ ≤ B * Lam.size t i := by
  refine (((IsCount.expo (σ := σ) η).add (.expo r₀)).pow_le_size (ℓ ^ (2 * (R ⊔ R') + 1))).imp fun t h r l => ?_
  filter_upwards [h, scaledExponent_mono l] with i h l 𝕜 B f m y b
  grw [boxPoly_le m a le_sup_left (region_mono le_sup_right b), ← h]; gcongr; exact one_le_pow₀ one_lt_ell.le

theorem boxPoly_uniform (η r : ℝ) (z) : ∃ R, ∀ R', ∃ t, ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region AffineLeaf R) 1,
    ∀ y ∈ region AffineLeaf R', ‖boxPoly (expo η i) (expo r i) z f y‖₊ ≤ Lam.size t i :=
  (exists_region z).imp fun _ a R' => (exists_boxPoly_le a η r R').imp fun _ h => (h r le_rfl).mono fun _ h 𝕜 f m y b => (h 𝕜 1 f m y b).trans (one_mul _).le

theorem isOper_boxPoly (η r : ℝ) (z) : IsOper fun i : σ => boxPoly (expo η i) (expo r i) z :=
  ⟨(eventually_atTop.1 (Coef.eventually_has z)).imp fun _ h => .of_forall fun _ 𝕜 l => isLinear_boxPoly (h 𝕜 l) ..,
    fun R => (boxPoly_uniform η r z).imp fun _ h => h R⟩

theorem isProjection_boxPoly {η r : ℝ} (p : 0 ≤ η) (q : 0 ≤ r) (z) : IsProjection (fun i : σ => boxPoly (expo η i) (expo r i) z) (η ^ 2 / 2 * (r ^ 3 / 6)) := by
  classical
  obtain rfl | p' := p.eq_or_lt
  · convert IsProjection.zero (σ := σ) (P := AffineLeaf) using 1; exacts [by ext; simp, by simp]
  obtain rfl | q' := q.eq_or_lt
  · convert IsProjection.zero (σ := σ) (P := AffineLeaf) using 1; exacts [by ext; simp, by simp]
  obtain ⟨𝕜, k⟩ := Jet.exists_has ((z, 0) : AffineLeaf)
  have j {n r} (c d : Jet Hs n × Jet (Fin 3 → Cl) r) : c.1.1.sumElim c.2.1 = d.1.1.sumElim d.2.1 ↔ c = d :=
    ⟨fun h => Prod.ext (Subtype.ext (Finsupp.ext fun v => congr($h (.inl v)))) (Subtype.ext (Finsupp.ext fun v => congr($h (.inr v)))), fun h => h ▸ rfl⟩
  have e (n r f) : boxPoly n r z f = ∑ d : Jet Hs n × Jet (Fin 3 → Cl) r,
      MvPowerSeries.coeff (d.1.1.sumElim d.2.1) (taylor ((z, 0) : AffineLeaf) f) • monomialAt ((z, 0) : AffineLeaf) (d.1.1.sumElim d.2.1) := by
    ext1; simp [boxPoly, Fintype.sum_prod_type]
  refine ⟨isOper_boxPoly .., boxPoly_uniform .., 𝕜, fun i => Jet Hs (expo η i) × Jet (Fin 3 → Cl) (expo r i), inferInstance,
    fun _ d => monomialAt ((z, 0) : AffineLeaf) (d.1.1.sumElim d.2.1), ?_, .of_forall fun i => ⟨Fintype.linearIndependent_iff.2 fun v h d => ?_,
    fun d => ⟨isFn_monomialAt k _, ?_⟩, fun _ f _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (e ..).symm⟩⟩⟩
  · convert (Lam.tendsto_card_jet (σ := σ) (P := Hs) (tendsto_exponent_div p) p').mul (Lam.tendsto_card_jet (P := Fin 3 → Cl) (tendsto_exponent_div q) q') using 2
    · rw [show Fintype.card (Var AffineLeaf) = _ from Fintype.card_sum, Fintype.card_prod, Nat.cast_mul, pow_add, mul_div_mul_comm]
    · rfl
  · have := (HasTaylor.sum (s := .univ) fun d _ => ((isFn_monomialAt k (d.1.1.sumElim d.2.1)).hasTaylor (z, 0)).smul (v d)).eq
    simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa [h, MvPowerSeries.coeff_monomial, j] using congr(MvPowerSeries.coeff (d.1.1.sumElim d.2.1) $this.symm)
  · simp [e, MvPowerSeries.coeff_monomial, j]

theorem isOper_slide (a) : IsOper fun (_ : σ) (f : AffineLeaf → Cl) y => f (slide a y) := (isFn_slide (𝕜 := ⊥) a).isOper

def boxPolyAt (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (n r : ℕ) (z : Hs) (f : AffineLeaf → Cl) (y : AffineLeaf) : Cl := boxPoly n r z (fun y => f (slide a y)) (slide (-a) y)

theorem isOper_boxPolyAt (a) (η r : ℝ) (z) : IsOper fun i : σ => boxPolyAt a (expo η i) (expo r i) z :=
  ((isOper_boxPoly η r z).comp (isOper_slide a)).subst (isFn_slide (𝕜 := ⊥) _)

theorem boxPolyAt_mul (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (a n r z) : boxPolyAt a n r z (f * boxPolyAt a n r z f') = boxPolyAt a n r z (f * f') := by
  ext1 y
  simpa [boxPolyAt, Pi.mul_def] using congrFun (boxPoly_mul (h.comp (isFn_slide a)) (k.comp (isFn_slide a)) n r z) (slide (-a) y)

theorem isProjection_boxPolyAt (a) {η r : ℝ} (p : 0 ≤ η) (q : 0 ≤ r) (z) :
    IsProjection (fun i : σ => boxPolyAt a (expo η i) (expo r i) z) (η ^ 2 / 2 * (r ^ 3 / 6)) := by
  obtain ⟨-, ⟨R, l⟩, 𝕜, B, _, b, t, h⟩ := isProjection_boxPoly (σ := σ) p q z
  refine ⟨isOper_boxPolyAt .., (exists_mapsTo_region (isFn_slide (𝕜 := ⊥) a) R).imp fun R' u S => ?_, 𝕜, B, _, fun i u y => b i u (slide (-a) y), t,
    h.mono fun i ⟨u, v, w⟩ => ⟨?_, fun d => ⟨(v d).1.comp (isFn_slide _), funext fun y => by simp [boxPolyAt, (v d).2]⟩, fun 𝕜 f k => ?_⟩⟩
  · obtain ⟨S', v⟩ := exists_mapsTo_region (isFn_slide (𝕜 := ⊥) (-a)) S
    exact (l S').imp fun t h => h.mono fun i h 𝕜 f m y k => h 𝕜 _ ⟨m.1.comp (isFn_slide a), fun y k => m.2 _ (u y k)⟩ _ (v y k)
  · exact u.map' (LinearMap.funLeft Cl Cl (slide (-a))) (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ fun y => ⟨slide a y, by simp⟩))
  · rw [Set.range_comp' fun (f : AffineLeaf → Cl) y => f (slide (-a) y)]
    exact Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft Cl Cl (slide (-a))) (w 𝕜 _ (k.comp (isFn_slide a)))

end SteinbergRankThree.Coordinates.Theta
