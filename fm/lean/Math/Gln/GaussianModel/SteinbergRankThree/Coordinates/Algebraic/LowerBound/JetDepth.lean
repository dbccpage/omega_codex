import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.Approximation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.Cutoff.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.TaylorPolynomial
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.BinomialJets

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology GaussianFoundations Maass Half Lam Real Theta Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {f g : AffineLeaf → Cl} {z : Hs} {r r' δ : ℝ≥0} {m n : ℕ} {J : Type} {A : J → Addr → ℝ} {η w : ℝ}

theorem coeff_le_of_mul {V : Type} [Fintype V] {U F : MvPowerSeries V Cl} (l : r ≤ 1) {α}
    (u : ∀ α, ‖U.coeff α‖₊ * r ^ α.degree ≤ ‖U.constantCoeff‖₊) (h : ∀ β ≤ α, ‖(U * F).coeff β‖₊ ≤ δ) :
    ‖U.constantCoeff‖₊ * (‖F.coeff α‖₊ * r ^ α.degree) ≤ δ := by
  classical
  by_cases n : U.constantCoeff = 0; simp [n]
  rw [← le_inv_mul_iff₀ (nnnorm_pos.2 n), ← one_mul F, ← U.inv_mul_cancel n, mul_assoc, MvPowerSeries.coeff_mul]
  grw [Finset.nnnorm_sum_le_sup_nnnorm]
  simp only [NNReal.finset_sup_mul, Finset.sup_le_iff, Finset.HasAntidiagonal.mem_antidiagonal]
  rintro p rfl
  grw [nnnorm_mul, h _ le_add_self, map_add, pow_add, pow_le_one₀ (n := p.2.degree) zero_le l, mul_one, mul_right_comm, coeff_inv_le u]

theorem boxCoeff_le_of_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (l : r * height ((z, 0) : AffineLeaf) < 1) (u : ∀ y ∈ disc ((z, 0) : AffineLeaf) r, ‖f y‖ = ‖f (z, 0)‖) {d e}
    (h : ∀ d' ≤ d, ∀ e' ≤ e, ‖boxCoeff z (fun y => f y * g y) d' e'‖₊ ≤ δ) : ‖f (z, 0)‖₊ * (‖boxCoeff z g d e‖₊ * r ^ (d.degree + e.degree)) ≤ δ := by
  have deg : (d.sumElim (upIdx e)).degree = d.degree + e.degree := by simp [← degree_upIdx e, -degree_upIdx, Finsupp.degree_eq_sum]
  rw [← a.constantCoeff_taylor, ← coeff_eq_boxCoeff b, ← deg]
  refine coeff_le_of_mul (radius_lt_one l).le ((a.cauchy l).1 fun y m => by rw [a.constantCoeff_taylor]; exact (u y m).le) fun β k => ?_
  obtain ⟨⟨d', e'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective β
  obtain ⟨e', rfl⟩ := upIdx.surjective e'
  have := h d' (fun v => k (.inl v)) e' fun v => by simpa using k (.inr ⟨v, ()⟩)
  rwa [← coeff_eq_boxCoeff (a.mul b), a.taylor_fun_mul b] at this

theorem boxCoeff_le_of_disc (a : IsFn 𝕜 f) (p : 0 < r) (l : r * height z < 1) (h : ∀ y ∈ disc z r, ∀ ζ, ‖ζ‖₊ ≤ 1 → ‖f (y, ζ)‖₊ ≤ δ * r ^ n) {d}
    (k : Finsupp.degree d < n) (e) : ‖boxCoeff z f d e‖₊ ≤ δ := by
  refine le_of_mul_le_mul_right ?_ (pow_pos p n)
  grw [← (boxCoeff_le_iff a l).2 h d e, one_pow, mul_one, pow_le_pow_of_le_one zero_le (radius_lt_one l).le k.le]

def basic (z : Hs) (m : ℕ) {k : ℕ} (u : Jet Hs n × (Fin 3 → Fin k)) (y : AffineLeaf) : Cl := monomialAt z u.1.1 y.1 * binomFn m (fun j => u.2 j) y

theorem isFn_basic (h : 𝕜.Has z) (m) {k} (u : Jet Hs n × (Fin 3 → Fin k)) : IsFn 𝕜 (basic z m u) :=
  ((isFn_monomialAt h _).comp isFn_fst).mul (isFn_binomFn _ _ _)

theorem thinJetTests_mulVec {a} {i : σ} {j e} (h : (j, e) ∈ jetsOf m (σ.N i) (A a)) (x d) :
    (thinJetTests σ z η m w A a i *ᵥ x) (d, j, e) = boxCoeff z (∑ u, x u • fun y => basic z m u (slide (matL j) y)) d.1 e := by
  obtain ⟨𝕜, k, mem⟩ := ((Coef.eventually_has z).and (eventually_all.2 fun u => Coef.eventually_mem (x u))).exists
  have fn (u : Jet Hs (expo η i) × Idx (fun _ => m) w i) : IsFn 𝕜 fun y => basic z m u (slide (matL j) y) := (isFn_basic k m u).comp (isFn_slide _)
  rw [← coeff_eq_boxCoeff (isFn_comb mem fn), Finset.sum_fn]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [IsFn.taylor_sum (𝕜 := 𝕜) fun u _ => (isFn_const (mem u)).mul (fn u), map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [(fn u).taylor_const_mul, map_smul, coeff_eq_boxCoeff (fn u), smul_eq_mul, mul_comm]
  simp only [thinJetTests, actOn, jetMul, jetOf, of_apply, boxCoeff]
  congr 3; ext y
  rw [fibreCoeff, fibrePol_slide (isFn_basic k m u), fibrePol_eq (p := monomialAt z u.1.1 y • binom₃ y.vec m fun j => u.2 j) (by simp [basic, binomFn])]
  simp [Many.point_apply, h, mul_comm]

theorem thinJetTests_eq_zero {a} {i : σ} {j e} (h : (j, e) ∉ jetsOf m (σ.N i) (A a)) (x d) : (thinJetTests σ z η m w A a i *ᵥ x) (d, j, e) = 0 := by
  simp [mulVec, dotProduct, thinJetTests, actOn, Many.point_apply, h, jetMul, jetOf, ← Pi.zero_def]

theorem controls {U : σ → AffineLeaf → Cl} {τ : σ → AffineLeaf → ℝ≥0} {C H M : ℝ} {S : Finset D} {t : J → D → ℝ} (fn : ∀ i, IsFn 𝕜 (U i)) (pη : 0 < η)
    (p : 0 < r) (l : r * height ((z, 0) : AffineLeaf) < 1) (p' : 0 < r') (l' : r' * height z < 1)
    (unit : ∀ᶠ i in σ.𝒰, ∀ a ∈ matricesWithRowsInSubgroup m, exp (-C * σ.N i) ≤ ‖U i (slide a (z, 0))‖ ∧
      ∀ y ∈ disc ((z, 0) : AffineLeaf) r, ‖U i (slide a y)‖ = ‖U i (slide a (z, 0))‖)
    (small : ∀ᶠ i in σ.𝒰, ∀ a ∈ matricesWithRowsInSubgroup m, ∀ y ∈ disc z r', ∀ ζ, ‖ζ‖₊ ≤ 1 →
      τ i (slide a (y, ζ)) ≤ exp (((2 * η + H) * log r - M - C) * σ.N i) * r' ^ expo η i)
    (sites : ∀ a j, matL j ∈ matricesWithRowsInSubgroup m → 0 < A a (addr j) → j ∈ S ∧ A a (addr j) ≤ H ∧ A a (addr j) < t a j) :
    Controls (fun i u y => U i y * basic z m u y) τ (fun a (j : S) i f => boxPoly (expo η i) (expo (t a j) i) z fun y => f (slide (matL j.1) y))
      (thinJetTests σ z η m w A) M := fun a => by
  filter_upwards [eventually_ge_atTop 𝕜, Coef.eventually_has z] with 𝕜' le has x f mem bd null
  obtain ⟨R, reg⟩ := exists_region z
  replace reg (y) (d : y ∈ disc z r') (ζ) (k : ‖ζ‖₊ ≤ 1) : (y, ζ) ∈ region AffineLeaf R :=
    mem_region_aff.2 ⟨disc_subset_region reg l' d, k.trans (one_le_pow₀ (mod_cast one_lt_ell.le))⟩
  choose R' move using fun j : S => exists_region_smul AffineLeaf (Aff.ofShift j) R
  obtain ⟨c, pow⟩ := (IsCount.expo (σ := σ) η).size_le_pow p'
  simp only [ofShift_smul] at move
  simp only [← size_div_log] at small
  filter_upwards [unit, small, pow, eventually_all.2 fun j => bd (R' j), eventually_exponent_lt_mul (by linarith) (lt_two_mul_self pη),
    eventually_all.2 fun j => null j R (((2 * η + H) * log r - M - C) / log ℓ + c),
    eventually_all.2 fun j : S => eventually_imp_distrib_left.2 (eventually_mul_lt_exponent (s := A a (addr j.1)) (t := t a j))]
    with i unit small pow bd thin null thick ⟨d, j, e⟩
  by_cases h : (j, e) ∈ jetsOf m (σ.N i) (A a); swap; simp [thinJetTests_eq_zero h, exp_nonneg]
  obtain ⟨s, high, lt⟩ := sites a j h.1 (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt h.2) (Nat.cast_nonneg _))
  have fU : IsFn 𝕜' fun y => U i (slide (matL j) y) := ((fn i).mono le).comp (isFn_slide _)
  have fG : IsFn 𝕜' (∑ u, x i u • fun y => basic z m u (slide (matL j) y)) := isFn_comb (mem i) fun u => (isFn_basic has m u).comp (isFn_slide _)
  have ff : IsFn 𝕜' fun y => f i (slide (matL j) y) := (bd ⟨j, s⟩).1.comp (isFn_slide _)
  have key := boxCoeff_le_of_mul (δ := Lam.size (((2 * η + H) * log r - M - C) / log ℓ) i) (d := d.1) (e := e) fU fG l (unit _ h.1).2 fun d' k e' k' => by
    replace k := (Finsupp.degree_mono k).trans_lt d.2
    replace k' := (Finsupp.degree_mono k').trans_lt (Nat.cast_lt.1 (h.2.trans (thick ⟨j, s⟩ lt)))
    have total := (fU.mul fG).add ff
    have b := boxCoeff_le_of_disc ff p' l' (fun y d ζ n => ((bd ⟨j, s⟩).2 _ (move _ _ (reg y d ζ n))).trans (small _ h.1 y d ζ n)) k e'
    have b' := boxCoeff_le_of_disc ((isLinear_boxPoly has (expo η i) (expo (t a j) i)).isFn total) p' l' (fun y d ζ n =>
      le_trans (by convert null ⟨j, s⟩ _ (reg y d ζ n) using 3; ext; simp [Finset.mul_sum, mul_left_comm])
        ((Lam.size_add ..).trans_le (mul_le_mul_right pow _))) k e'
    rw [boxCoeff_boxPoly total, ite_eq_left ⟨k, k'⟩, ← coeff_eq_boxCoeff total, (fU.mul fG).taylor_fun_add ff, map_add, coeff_eq_boxCoeff ff,
      coeff_eq_boxCoeff (fU.mul fG)] at b'
    simpa using (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le b' ((nnnorm_neg _).trans_le b))
  rw [← NNReal.coe_le_coe, size_div_log] at key
  push_cast at key
  have low : exp ((2 * η + H) * log r * σ.N i) ≤ r ^ (d.1.degree + e.degree) := by
    rw [← rpow_natCast, rpow_def_of_pos (x := r) p, exp_le_exp, mul_comm _ (log r), mul_assoc]
    refine mul_le_mul_of_nonpos_left ?_ (log_nonpos r.2 (radius_lt_one l).le)
    grw [Nat.cast_add, d.2, thin, h.2, high, add_mul]
  grw [← low, ← (unit _ h.1).1] at key
  rw [mul_left_comm, ← exp_add, ← le_div_iff₀ (exp_pos _), ← exp_sub] at key
  rw [thinJetTests_mulVec h]; exact key.trans_eq (by ring_nf)

end SteinbergRankThree.Coordinates.Lower
