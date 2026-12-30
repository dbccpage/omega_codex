import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.WhittakerModel
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic.Whittaker
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} (M : Model f) (g : GA F)

def Model.w (y : Idele F) : ℂ := M.W (diagonalGL y 1 * g)

theorem Model.continuous_w : Continuous (M.w g) := by
  have : Continuous fun y : Idele F => diagonalGL y 1 := continuous_diagonalGL (a := fun y => y) (d := fun _ => 1) continuous_id continuous_const
  unfold w; exact M.continuous.comp' (this.mul_const g)

theorem Model.exists_level : ∃ N ≠ 0, ∀ u ∈ level F N, ∀ y, M.w g (y * u) = M.w g y := by
  obtain ⟨N, n, l⟩ := exists_nat_mul_le (fun p : Fin 2 × Fin 2 => g⁻¹.1 p.1 0 * g.1 0 p.2) f.level_ne_bot
  have key (u) (m : u ∈ level F N) (i j) : InCompletion f.level (((g⁻¹ * diagonalGL u 1 * g).1 - 1) i j) := by
    have : ((g⁻¹ * diagonalGL u 1 * g).1 - 1) i j = (u.1 - 1) * (g⁻¹.1 i 0 * g.1 0 j) := by
      rw [← g.inv_mul]; generalize g⁻¹ = h; simp [Matrix.mul_apply]; ring
    rw [mem_level] at m
    rw [this, inCompletion_iff f.level_ne_bot]
    exact ⟨by simp [m.1], fun v => by grw [map_mul, norm_mul, map_sub, map_one, (m.2 v).2]; exact l (i, j) v⟩
  refine ⟨N, n, fun u m y => Eq.trans ?_ (M.right _ ((mem_congruence_iff f.level_ne_bot).2 fun i j => ⟨key u m i j, ?_⟩))⟩
  · simp [w, ← mul_assoc, diagonalGL_mul]
  · simpa only [mul_inv_rev, inv_inv, diagonalGL_inv, inv_one, mul_assoc] using key _ (inv_mem m) i j

theorem Model.step : ∀ᶠ v in .cofinite, ∀ y : Idele F, ‖ev v y.1‖ = 1 → ∀ k,
    √(pnorm v : ℝ) ^ k * M.w g (y * primeIdele v ^ k) = sym (f.α v) (f.β v) k * M.w g y := by
  filter_upwards [M.unramified, eventually_localLevel g f.level, eventually_absAt f.level] with v un m one y u
  have out := (absAt_eq_one_iff f.level_ne_bot).1 one
  obtain ⟨h, triv, e⟩ : ∃ h : GA F, map (ev v) h = 1 ∧ M.w g = M.w h := ⟨g * (localGL v (map (ev v) g))⁻¹, by simp,
    funext fun y => by rw [w, w, ← mul_assoc, M.right _ (inv_mem (localGL_mem m))]⟩
  obtain ⟨ϖ, val, p⟩ : ∃ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) ∧ atFin v ϖ = primeIdele v :=
    ⟨.mk0 _ _, ((valued_algebraMap v _).trans (v.valuation_of_algebraMap _)).trans (intValuation_uniformiser v), rfl⟩
  have upper (y : Idele F) (x) : diagonalGL y 1 * h * upperRightHom (adeleAt v x) = upperRightHom (adeleAt v (ev v y.1 * x)) * (diagonalGL y 1 * h) := by
    rw [mul_assoc, ← localGL_upper, ← localGL_comm triv, localGL_upper, ← mul_assoc, diagonalGL_mul_upper, inv_one, mul_one, mul_adeleAt, mul_assoc]
  have torus (y : Idele F) (a d) : diagonalGL y 1 * h * diagonalGL (atFin v a) (atFin v d) = diagonalGL (y * atFin v a) (atFin v d) * h := by
    rw [mul_assoc, ← localGL_diagonal, ← localGL_comm triv, localGL_diagonal, ← mul_assoc, diagonalGL_mul, one_mul]
  have hecke (y : Idele F) (l : ‖ev v y.1‖ ≤ 1) : √(pnorm v : ℝ) ^ 2 * M.w h (y * primeIdele v) + f.α v * f.β v * M.w h (y / primeIdele v) =
      √(pnorm v : ℝ) * (f.α v + f.β v) * M.w h y := by
    refine Eq.trans (congrArg₂ _ ?_ ?_) (M.hecke v ϖ out val _)
    · have a (b : 𝓞 F) (g) : M.W (upperRightHom (adeleAt v (ev v y.1 * algebraMap (𝓞 F) _ b)) * g) = M.W g := by
        rw [← M.left _ g, un.1 _ ((norm_mul_le_of_le l (norm_int_le v b)).trans_eq (mul_one 1))]; exact (mul_one _).symm
      have b := torus y ϖ 1
      have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
      rw [map_one] at b
      simp only [upper, mul_assoc (upperRightHom _), a, b]
      simp [finsum_eq_sum_of_fintype, w, p, ← Complex.ofReal_pow, pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    · have b := torus y 1 ϖ
      rw [map_one] at b
      rw [b, f.det v ϖ out val, w, ← M.central, ← mul_assoc, diagonalGL_mul, ← p, mul_one, mul_one, mul_div_cancel]
  have zero : M.w h (y / primeIdele v) = 0 := by
    by_contra n
    refine un.2 fun x l => Circle.ext (mul_left_cancel₀ n ?_)
    have z : ‖ev v (y / primeIdele v).1‖ = pnorm v := by simp [div_eq_mul_inv, u]
    have := M.right (diagonalGL (y / primeIdele v) 1 * h) (localGL_mem (upper_mem_localLevel (x := x / ev v (y / primeIdele v).1)
      (by rwa [one, norm_div, z, div_le_one (pnorm_pos v)])))
    rw [localGL_upper, upper, mul_div_cancel₀ _ (norm_pos_iff.1 (norm_ev_pos ..))] at this
    simpa only [this, w, Circle.coe_one, mul_one] using M.left (adeleAt v x) (diagonalGL (y / primeIdele v) 1 * h)
  rw [e]
  refine Nat.twoStepInduction (by simp) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne') ?_) fun k a b => ?_
  · simp only [pow_one, sym_one]; linear_combination hecke y u.le - f.α v * f.β v * zero
  have := hecke (y * primeIdele v ^ (k + 1)) (by
    simpa only [Units.val_mul, map_mul, norm_mul, u, one_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele, pow_zero] using
      (strictAnti_inv_pnorm v).antitone (k + 1).zero_le)
  rw [mul_assoc y, ← pow_succ, mul_div_assoc, pow_succ _ k, mul_div_cancel_right, ← pow_succ] at this
  rw [sym_add_two]
  linear_combination (√(pnorm v : ℝ) : ℂ) ^ k * this + (f.α v + f.β v) * b - f.α v * f.β v * a

theorem Model.factor : ∃ N : ℕ, N ≠ 0 ∧ ∀ᶠ S in .atTop, ∀ 𝔪 ≠ ⊥, ∀ (x : (mixedSpace F)ˣ) (y : Idele F), arch y.1 = x.1 → (∀ v, ‖ev v y.1‖ = absAt v 𝔪) →
    (∀ v ∈ S, ¬v.asIdeal ∣ 𝔪 ∧ ‖ev v y.1 - 1‖ ≤ ‖(N : v.adicCompletion F)‖) → √(𝔪.absNorm : ℝ) * M.w g y = coeff f S 𝔪 * M.w g (archIdele x) := by
  obtain ⟨N, n, inv⟩ := M.exists_level g
  refine ⟨N, n, (Filter.eventually_ge_atTop (Set.Finite.toFinset ((M.step g).and (eventually_norm_nat F n)))).mono fun S sub 𝔪 ne x => ?_⟩
  have good (v) (n : v ∉ S) := Set.notMem_compl_iff.1 fun m => n (sub ((Set.Finite.mem_toFinset _).2 m))
  have one := without_zero (S := S) (c := fun v => sym (f.α v) (f.β v)) fun _ => sym_zero
  rw [show coeff f S = euler (without S fun v => sym (f.α v) (f.β v)) from rfl]
  refine ideal_induction ne (fun y a b c => ?_) fun v k 𝔪 out ih y a b c => ?_
  · rw [← inv ((archIdele x)⁻¹ * y) (mem_level.2 ⟨by simp [← map_inv, a], fun v => ?_⟩) (archIdele x)]
    · simp [euler_top one]
    simp only [Units.val_mul, map_mul, ev_inv, ev_archIdele, inv_one, one_mul, b, absAt_top, true_and]
    exact (em (v ∈ S)).elim (c v · |>.2) fun n => (norm_sub_le_max ..).trans (by simp [b, (good v n).2])
  obtain rfl | pos := eq_or_ne k 0
  · rw [pow_zero, one_mul] at *; exact ih y a b c
  have n : v ∉ S := fun m => (c v m).1 ((dvd_pow_self _ pos).mul_right _)
  obtain ⟨y, rfl⟩ := mul_right_surjective (primeIdele v ^ k) y
  replace b (w : Place F) : ‖ev w y.1‖ = absAt w 𝔪 := mul_right_cancel₀ (norm_ev_pos w (primeIdele v ^ k)).ne' <| by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, b, absAt_mul (pow_ne_zero _ v.ne_bot) (ne_bot_of_not_dvd out), mul_comm]
    obtain rfl | n := eq_or_ne w v
    · simp [absAt]
    · simp [absAt, ev_primeIdele_ne n, mult_eq_zero (mt (eq_of_dvd_pow (k := k)) n)]
  rw [euler_pow_mul one out, mul_assoc, ← ih y (by simpa using a) b fun w m => ⟨mt (·.mul_left _) (c w m).1,
    by simpa [ev_primeIdele_ne (ne_of_mem_of_not_mem m n)] using (c w m).2⟩, without_of_notMem n, mul_left_comm,
    ← (good v n).1 y ((b v).trans (absAt_eq_one out)), ← mul_assoc]
  congr 1; norm_cast
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by simp [mul_pow, pow_right_comm _ k, mul_comm])

def atElement (b : Ideal (𝓞 F) → ℂ) (𝔞 : Ideal (𝓞 F)) (μ : 𝓞 F) : ℂ := ∑ᶠ (𝔪) (_ : 𝔞 * 𝔪 = .span {μ}), b 𝔪 / √(𝔪.absNorm : ℝ)

theorem finsum_quotient {𝔞 𝔪 𝔫 : Ideal (𝓞 F)} (n : 𝔞 ≠ ⊥) (e : 𝔫 = 𝔞 * 𝔪) (c : Ideal (𝓞 F) → ℂ) : ∑ᶠ (𝔯) (_ : 𝔞 * 𝔯 = 𝔫), c 𝔯 = c 𝔪 := by
  simp only [e, mul_right_inj' n, finsum_cond_eq_left]

theorem Model.good : ∀ᶠ S in .atTop, ∀ 𝔞 ≠ ⊥, Good (atElement (coeff f S) 𝔞) ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)).toAddMonoidHom
    (Function.extend Units.val (M.w g ∘ archIdele) 0) := by
  obtain ⟨N, n, factor⟩ := M.factor g
  obtain ⟨C, bdd⟩ := M.bdd
  refine factor.mono fun S factor 𝔞 ne => ?_
  obtain ⟨L, l, small⟩ := exists_nat_small S fun v => mul_pos (absAt_pos v 𝔞) (norm_pos_iff.2 (Nat.cast_ne_zero (R := v.adicCompletion F).2 n))
  let 𝔮 := 𝔞 * .span {(L : 𝓞 F)}
  have := 𝔮.finiteQuotientOfFreeOfNeBot (by simp [𝔮, ne, l])
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔮)
  refine ⟨_, fun x => .classes (Ideal.Quotient.mk 𝔮) (bdd 1).choose_spec.1.nonneg fun i j h => ?_⟩
  obtain ⟨𝔪₀, e₀⟩ : ∃ 𝔪, 𝔞 * 𝔪 = .span {i - j} := by by_contra! z; simp [atElement, z] at h
  replace h := left_ne_zero_of_mul h
  rw [atElement, finsum_quotient ne e₀.symm] at h
  have n₀ : 𝔪₀ ≠ ⊥ := by rintro rfl; simp at h
  have norm {μ : 𝓞 F} {𝔪} (n : 𝔪 ≠ ⊥) (e : 𝔞 * 𝔪 = .span {μ}) (v : Place F) : ‖algebraMap F (v.adicCompletion F) μ‖ = absAt v 𝔞 * absAt v 𝔪 := by
    rw [← absAt_mul ne n, e, absAt_span]; rintro rfl; simp [ne, n] at e
  have (v : Place F) : ∃ z : v.adicCompletion F, ‖z‖ = absAt v 𝔞 ∧ (v ∈ S → z = algebraMap F _ (i - j : 𝓞 F)) := by
    by_cases m : v ∈ S
    · refine ⟨_, ?_, fun _ => rfl⟩
      rw [norm n₀ e₀, absAt_eq_one (𝔫 := 𝔪₀) fun d => left_ne_zero_of_mul h
        ((euler_without (fun _ => sym_zero) n₀).trans (ite_eq_right_iff.2 fun h => (h v m d).elim)), mul_one]
    · exact (exists_norm_eq_absAt v ne).elim fun _ h => ⟨_, h.2, m.elim⟩
  choose z size near using this
  have nz (v) : z v ≠ 0 := norm_pos_iff.1 (size v ▸ absAt_pos ..)
  obtain ⟨t, one, comp⟩ := exists_idele (fun v => (z v)⁻¹) (by simpa) ((eventually_absAt 𝔞).mono fun v h => by rw [norm_inv, size, h, inv_one])
  obtain ⟨c, b, zero, val⟩ := bdd (diagonalGL (t * archIdele x) 1 * g)
  refine ⟨c, b, fun i' j' p q => ?_⟩
  have m : i' - j' - (i - j) ∈ 𝔮 := Ideal.Quotient.eq.1 (by simp only [map_sub, p, q])
  generalize i' - j' = μ at m ⊢
  obtain rfl | nμ := eq_or_ne μ 0
  · simp [zero, Function.extend_apply']
  obtain ⟨𝔪, e⟩ := Ideal.dvd_span_singleton.2 ((𝔞.sub_mem_iff_left (Ideal.dvd_span_singleton.1 (Dvd.intro _ e₀))).1 (Ideal.le_of_dvd (dvd_mul_right ..) m))
  have n : 𝔪 ≠ ⊥ := by rintro rfl; simp [nμ] at e
  let a : Fˣ := .mk0 μ (by simpa)
  let y := diag a * (t * archIdele x)
  have ey (v : Place F) : ev v y.1 = algebraMap F _ μ / z v := by simp only [y, Units.val_mul, map_mul, comp, ev_archIdele, mul_one]; rfl
  have ny (v : Place F) : ‖ev v y.1‖ = absAt v 𝔪 := by rw [ey, norm_div, size, norm n e.symm, mul_div_cancel_left₀ _ (absAt_pos ..).ne']
  have := factor 𝔪 n (x * a.map (mixedEmbedding F).toMonoidHom) y (by simp [y, one, mul_comm]) ny fun v s => by
    have lt : ‖ev v y.1 - 1‖ < ‖(N : v.adicCompletion F)‖ := by
      have := norm_le_absAt (v := v) (Ideal.le_of_dvd (dvd_mul_left ..) m)
      rw [absAt_span (by simpa)] at this
      rw [ey, div_sub_one (nz v), norm_div, size, div_lt_iff₀' (absAt_pos ..), near v s]
      exact lt_of_le_of_lt (by simpa only [map_sub, map_natCast] using this) (small v s)
    refine ⟨(absAt_eq_one_iff n).1 ?_, lt.le⟩
    rw [← ny, ← norm_one (α := v.adicCompletion F), ← norm_neg 1]
    exact IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right (by simpa only [sub_eq_add_neg, norm_neg, norm_one] using lt.trans_le (norm_nat_le ..)))
  rw [atElement, finsum_quotient ne e, div_mul_eq_mul_div, div_eq_iff (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (absNorm_pos n)).ne'),
    val μ a rfl, ← mul_assoc, diagonalGL_mul, mul_one, mul_comm (M.W _)]
  exact (congrArg _ (Units.val_injective.extend_apply _ _ (x * a.map (mixedEmbedding F).toMonoidHom))).trans this.symm

instance : HasWiltonBound where
  out {F} _ _ f := by
    obtain ⟨M⟩ := nonempty_model f
    obtain ⟨g, n⟩ := M.ne
    refine (M.good g).mono fun S good 𝔞 ne W s c u => ?_
    have unit (z) (m : z ∈ tsupport W) : IsUnit z := by
      have := mixedEmbedding.norm_ne_zero_iff.1 (u z m)
      simp only [Prod.isUnit_iff, Pi.isUnit_iff, isUnit_iff_ne_zero]
      exact ⟨fun w => by simpa [mixedEmbedding.normAtPlace_apply_of_isReal w.2] using this w,
        fun w => by simpa [mixedEmbedding.normAtPlace_apply_of_isComplex w.2] using this w⟩
    have : Continuous (archIdele (K := F)) := .units_map _ (continuous_withArch continuous_id continuous_const)
    obtain ⟨C, b⟩ := (good 𝔞 ne).all (by simp only [Units.val_injective.extend_apply]; exact M.continuous_w g |>.comp this)
      (fun z n => Function.extend_apply' _ _ _ n) (by rw [← Units.val_one, Units.val_injective.extend_apply]; simpa [Model.w]) s c unit
    refine ⟨3 * C, fun y l θ => le_of_eq_of_le (congrArg _ (finsum_congr fun μ => ?_))
      ((b ((Units.mk0 y⁻¹ (by positivity)).map (algebraMap ℝ _).toMonoidHom)).finsum θ)⟩
    simp only [atElement, finsum_eq_if, finsum_mul, ite_mul, zero_mul, Algebra.smul_def]; rfl

end Automorphic.Whittaker
