import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Kernel
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic
import Gln.GaussianModel.SteinbergRankThree.Separation.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes Matrix SteinbergRankThree.Gauss.Count
open scoped MatrixGroups Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {X : 𝓜.Fn.Sub Unit} {ε : ℝ}

namespace Place
variable (x : Place W σ)

def Φ : x.pairs := x.shift (G.toGt (x.s.sl (Separation.slope x.p)⁻¹)) * x.frobPair ^ 3

theorem fst_Φ : x.Φ.1.1 = x.θ ^ 3 := one_mul _

theorem central_Φ : x.Φ.1.2 ∈ central.range := by
  let f : Scal := 1 + x.s.idem * trd (x.s.single (Matrix.single 0 0 (x.p - 1)))
  have k : algebraMap _ Addr f = 1 + x.s.single ((x.p : ℚ_[x.p]) • 1 - 1) := by
    rw [map_add, map_one, map_mul, ← Algebra.smul_def, ← x.s.single_mat, x.s.mat_algebraMap, ← x.s.trace_mat, x.s.mat_single]
    simp [Algebra.algebraMap_eq_smul_one, sub_smul]
  have e : x.Φ.1.2.1 = algebraMap _ _ f := by
    change (x.s.gl (Separation.slope x.p)⁻¹.toGL * x.s.gl (firstGL x.ϖ) ^ 3).1 = _
    rw [k, ← map_pow, ← map_mul, x.s.val_gl]; congr 3
    rw [map_inv, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, SpecialLinearGroup.coe_GL_coe_matrix]
    have : (x.p : ℚ_[x.p]) ≠ 0 := mod_cast x.prime.out.ne_zero
    ext i j; fin_cases i <;> fin_cases j <;> simp [Separation.slope, firstGL, diagonal_pow, x.ϖ_eq, this]; ring
  have u : IsUnit (f ^ 3) := by simpa [unitReducedNorm₂, e] using (unitReducedNorm₂ x.Φ.1.2).isUnit
  exact ⟨((isUnit_pow_iff three_ne_zero).1 u).unit, Units.ext e.symm⟩

def frobenius : centre W := ⟨⟨x.Φ.1, x.Φ.2.1⟩, x.central_Φ⟩

theorem exp_frobenius (n : ℕ) : Z.exp (x.frobenius ^ n).1.1.1 = (x.p : ℝ) ^ (3 * n) := by
  have k (m : ℕ) : Z.exp (x.θ ^ m) = (x.p : ℝ) ^ m := by induction m <;> simp [*, pow_succ, x.exp_θ]
  rw [← k, pow_mul, ← fst_Φ]; rfl

theorem tendsto_degree : Tendsto (fun n : ℕ => (x.p : ℝ) ^ (3 * n)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (mod_cast x.prime.out.one_lt)).comp (tendsto_id.const_mul_atTop' three_pos)

variable {x} in
theorem moves_Φ {y : CMPoint} (o : y.Ordinary x.𝒟.emb x.s) (n : ℕ) : W.Moves (x.Φ ^ n).1 (G.toGt (x.s.sl (Separation.slope x.p)⁻¹) ^ n • y) y := by
  induction n generalizing y with
  | zero => simpa using x.moves o 0
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_smul]
    refine (ih (o.smul ?_)).mul ((W.moves_one _ _).mul (zpow_natCast x.frobPair 3 ▸ x.moves o _))
    change Commute (x.s.mat (x.s.gl (Separation.slope x.p)⁻¹.toGL)) _
    rw [x.s.mat_gl, map_inv, ← diagonal_single]; exact .units_inv_left (commute_diagonal ..)

theorem eventually_sl {U : Set Gt} (u : U ∈ 𝓝 1) : ∀ᶠ x in sound W σ, ∀ m : SL(3, ℚ_[x.p]), (∀ i j, ‖m.1 i j‖ ≤ 1) → G.toGt (x.s.sl m) ∈ U := by
  obtain ⟨N, n, l⟩ := G.exists_level_subset (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) u)
  exact (tendsto_p.eventually_gt_atTop N).mono fun x big m i => l (x.integral.sl_mem_level i
    (Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime n big x.prime.out)))

end Place

variable {x : Place W σ} (𝓢 : Setting 𝓜 x)

theorem Setting.act_Φ (j : ℤ) (X : 𝓜.Fn.Sub Unit) : 𝓢.act (x.Φ ^ j) (𝓢.old X) = 𝓢.old (𝓜.act (x.frobenius ^ j).1 X) := 𝓢.act_original ..

theorem Setting.ρ_tr (g) (X : 𝓜.Fn.Sub Unit) : 𝓢.ρ.toAction g (𝓢.old X) = 𝓢.old (tr 𝓜 g X) := 𝓢.act_original ..

theorem Setting.cm_tr (r : X ∈ 𝓜.v.regular) (g : Gt) (y) : (𝓢.cm y).x (𝓢.old (tr 𝓜 g X)) = (𝓢.cm (g • y)).x (𝓢.old X) :=
  𝓢.ρ_tr g X ▸ 𝓢.cm_moves (φ := x.shift g) r (W.moves_one g y)

namespace Count

theorem Periodic.cm_frobenius {n γ y} (p : Periodic x.𝒟.emb x.s n γ y) (r : X ∈ 𝓜.v.regular) :
    (𝓢.cm y).x (𝓢.old (𝓜.act (x.frobenius ^ n).1 X)) = (𝓢.cm y).x (𝓢.old (tr 𝓜 (G.toGt γ) X)) := by
  have k := 𝓢.cm_moves r (x.moves_Φ p.ordinary n)
  have eq : G.toGt (x.s.sl (Separation.slope x.p)⁻¹) ^ n • y = G.toGt γ • y := by
    conv_lhs => rw [← p.fixed]
    simp only [map_mul, map_pow, map_inv, inv_pow, mul_smul, inv_smul_smul]
  rwa [eq, ← 𝓢.cm_tr r, 𝓢.act_original] at k

def integral : Set Gt := G.toGt '' {g | g.1.1 - 1 ∈ Addr.multiples 1}

theorem integral_mem : integral ∈ 𝓝 1 := by
  simpa [integral, Set.preimage] using G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds (x := 1)
    (((Addr.isOpen_multiples one_ne_zero).preimage (f := fun g : G => g.1.1 - 1) (by fun_prop)).mem_nhds (by simp))

theorem eventually_ordinary {U : Set Gt} (u : U ∈ 𝓝 1) :
    ∀ᶠ x in sound W σ, ∀ y : CMPoint, y.Ordinary x.𝒟.emb x.s → ∀ g ∈ integral, ∃ k ∈ U, (k • g • y).Ordinary x.𝒟.emb x.s := by
  filter_upwards [Place.eventually_sl (inv_mem_nhds_one _ u)]
  rintro x h y o _ ⟨g, i, rfl⟩
  refine ⟨_, h (x.s.slAt g) fun a b => ?_, mul_smul _ (G.toGt g) y ▸ o.smul ?_⟩
  · have l := x.integral.norm_mat_le i a b
    rw [map_sub, map_one, Nat.cast_one, norm_one, Matrix.sub_apply] at l
    simpa using (IsUltrametricDist.norm_add_le_max _ ((1 : M3 ℚ_[x.p]) a b)).trans (max_le l (by rw [Matrix.one_apply]; split <;> simp))
  · change Commute (x.s.slAt ((x.s.sl (x.s.slAt g))⁻¹ * g)).1 _
    rw [map_mul, map_inv, x.s.slAt_sl, inv_mul_cancel]; exact .one_left _

theorem exists_separating (R : 𝓜.S.Laws) (sep : 𝓜.Separated) {U : Set Gt} (u : U ∈ 𝓝 1) : ∃ k : Kernel R, k.O ⊆ U ∧ ∀ᶠ x in sound W σ,
    ∀ (𝓢 : Setting 𝓜 x) {y y' : CMPoint}, y.Ordinary x.𝒟.emb x.s → y'.Ordinary x.𝒟.emb x.s → ∀ u ∈ integral, ∀ u' ∈ integral,
      exc ((𝓢.cm (u • y)).x (𝓢.old k.B)) ((𝓢.cm (u' • y')).x (𝓢.old k.B)) ≤ 2 / 5 * k.a → ∃ g ∈ U, g • u • y = u' • y' := by
  obtain ⟨V, v, sep⟩ := sep
  choose! w sep using sep
  obtain ⟨A, a, mul⟩ := exists_nhds_one_split4 u
  obtain ⟨k, supp, fine, wide, -⟩ := exists_kernel R (inter_mem (inter_mem v u) (interior_mem_nhds.2 a)) w
  obtain ⟨t, ε, e, sep⟩ := sep k.ψ k.ne_zero (fun _ m => (supp m).1.1) k.T (𝓜.v.subset k.mem) wide A
    (subset_interior_iff_mem_nhdsSet.1 fun _ m => (fine m).2)
  have pos := k.pos
  have keeps (X Y : K.Sub Unit) : ∀ᶠ x : Place W σ in sound W σ, rk (X ⊔ Y) ≤ rk (red (x.old X) ⊔ red (x.old Y)) + ε :=
    mem_inf_of_right <| mem_iInf_of_mem X <| mem_iInf_of_mem Y <| mem_iInf_of_mem ε <| mem_iInf_of_mem e fun x h => by
      have := h 1
      simp only [σ.one_apply, exc, red.rk_eq, x.old.rk_eq] at this
      rw [Set.mem_ofPred]; linarith
  refine ⟨k, fun _ m => (fine m).1.2, ?_⟩
  filter_upwards [Place.tendsto_p.eventually sep, (eventually_all_finset t).2 fun X _ => (eventually_all_finset t).2 fun Y _ => keeps X Y,
    eventually_ordinary (inter_mem (inter_mem a (inv_mem_nhds_one _ a)) (eventually_dist_tr (ε := k.a / 30) k.B (by positivity)))]
    with x sep keeps ord 𝓢 y y' o o' u i u' i' near
  obtain ⟨g, ⟨m, d⟩, o⟩ := ord y o u i
  obtain ⟨g', ⟨m', d'⟩, o'⟩ := ord y' o' u' i'
  generalize u • y = y at near o ⊢; generalize u' • y' = y' at near o' ⊢
  let f (y) := (𝓢.cm y).x (𝓢.old k.B)
  have val (y) : ∃ X, 𝓜.const X = k.T.K (𝓜.cm y) k.ψ ∧ f y = 𝓢.scales.res (red (x.old X)) := by
    obtain ⟨X, -, e⟩ := 𝓜.const_eq.le (𝓜.rational y _ k.mem k.ψ)
    have := 𝓢.val_K y 1 (k.fits.fits k.mem)
    rw [one_smul, one_smul, ← e, 𝓢.const_compatibility, 𝓢.val_const] at this
    exact ⟨X, e, (congrArg (fun X => red X) this).trans (𝓢.scales.res_red _).symm⟩
  have move (g : Gt) (y) : dist (f (g • y)) (f y) ≤ dist (tr 𝓜 g k.B) k.B := by
    simpa only [f, ← 𝓢.cm_tr (mem_regular_of_mem_slim k.isSlim)] using ((𝓢.cm y).x.dist_le ..).trans_eq (𝓢.old.dist_eq ..)
  obtain ⟨X, c, e⟩ := val (g • y); obtain ⟨X', c', e'⟩ := val (g' • y')
  have lt : exc (f (g • y)) (f (g' • y')) < k.a / 2 := by
    grw [excess_triangle₄ _ (f y), excess_triangle₄ (f y) (f y'), near, excess_le_dist₂, excess_le_dist₂, dist_comm (f y'), move, move, d.out, d'.out]; linarith
  rw [e, e', 𝓢.scales.res.excess_hom_eq] at lt
  obtain ⟨h, mem, eq⟩ := sep ⟨x.L, x.old⟩ x.𝒟 x.s x.v x.isAt x.integral keeps (fun _ m => x.red_H m) _ _ X X' o o' c c' lt
  exact ⟨_, mul m'.2 mem m.1 (mem_of_mem_nhds a), by simp only [mul_one, mul_smul, eq, inv_smul_smul]⟩

end Count

end SteinbergRankThree.Gauss
