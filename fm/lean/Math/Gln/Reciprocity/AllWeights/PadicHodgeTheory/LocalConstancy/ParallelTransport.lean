import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.TransportSeries

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable {d : ℕ} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]}

namespace Cover

variable {𝒞} {η δ : ℝ} {n : ℕ} {x y : A →ₐ[ℂ_[p]] ℂ_[p]} {s : ExtendedRobbaField p} {U U' V : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsB p))}
  {L L' : ℕ → Matrix (Fin d) (Fin d) (ExtendedRobbaField p)}

variable (𝒞 δ x y s) in
structure IsNear : Prop where
  base : ∀ n, x (𝒞.T n) = 1
  small : p * ‖res p (tI p)‖ * δ < 1
  flat : nrm (𝒞.evT y 𝒞.TiltCoordinate - 1) ≤ 𝐪
  near : ‖ainfToRobbaField p ⟦𝒞.evT y 𝒞.TiltCoordinate⟧ₜ - 1‖ ≤ 𝐪 ^ 2
  eq : s * res p (tI p) = res p (lg (𝒞.evT y 𝒞.TiltCoordinate))
  le : ‖s‖ ≤ δ

namespace TransportAux

scoped instance complete : @CompleteSpace (Matrix (Fin d) (Fin d) (ExtendedRobbaField p)) PseudoMetricSpace.toUniformSpace := matComplete

theorem isOverconvergentPowerSeries_of_isSeries (h : IsSeries ρ x U L δ) : IsOverconvergentPowerSeries δ fun z : ExtendedRobbaField p => ∑' n, z ^ n • L n := by
  obtain ⟨M, C, pos, lt, le⟩ := h.bound
  exact isOverconvergentPowerSeries_tsum pos lt le

theorem series_eq (h : IsSeries ρ x U L δ) {σ : G} (one : 𝒞.gal σ = 1) (le : ‖𝒞.kummerCocycle₅ σ‖ ≤ δ) :
    ∑' n, algebraMap ℚ_[p] (ExtendedRobbaField p) (𝒞.kummerCocycle₅ σ) ^ n • L n = (star ρ σ U).map ((𝒞.eval (periodsB p)).ev x) := by
  rw [← (h.sum σ one le).tsum_eq]
  simp only [← map_pow, algebraMap_smul]

theorem isOverconvergentPowerSeries_transpose {f : ExtendedRobbaField p → Matrix (Fin d) (Fin d) (ExtendedRobbaField p)} (h : IsOverconvergentPowerSeries δ f) : IsOverconvergentPowerSeries δ fun z => (f z)ᵀ := by
  obtain ⟨c, M, C, pos, lt, le, sum⟩ := h
  refine ⟨fun n => (c n)ᵀ, M, C, pos, lt, fun n => le_trans ?_ (le n), fun z hz => (sum z hz).matrix_transpose⟩
  exact (mat_norm_le_iff (norm_nonneg _)).2 fun i j => mat_norm_entry_le (c n) j i

theorem norm_map_smul (g : PadicAbsoluteGaloisGroup₃ p) (M : Matrix (Fin d) (Fin d) (ExtendedRobbaField p)) : ‖M.map (g • ·)‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (norm_robbaMap (.gal g) (M i j)).trans_le (mat_norm_entry_le M i j)

theorem map_smul_mul {H R : Type} [Monoid H] [Semiring R] [MulSemiringAction H R] (g : H) (M M' : Matrix (Fin d) (Fin d) R) :
    (M * M').map (g • ·) = M.map (g • ·) * M'.map (g • ·) :=
  Matrix.map_mul (f := MulSemiringAction.toRingHom H R g)

theorem map_smul_one {H R : Type} [Monoid H] [Semiring R] [MulSemiringAction H R] (g : H) :
    (1 : Matrix (Fin d) (Fin d) R).map (g • ·) = 1 :=
  Matrix.map_one _ (smul_zero g) (smul_one g)

theorem exists_conj {f : ExtendedRobbaField p → Matrix (Fin d) (Fin d) (ExtendedRobbaField p)} (h : IsOverconvergentPowerSeries δ f) (g : PadicAbsoluteGaloisGroup₃ p) :
    ∃ f' : ExtendedRobbaField p → Matrix (Fin d) (Fin d) (ExtendedRobbaField p), IsOverconvergentPowerSeries δ f' ∧ ∀ z, ‖z‖ ≤ δ → f' (g • z) = (f z).map (g • ·) := by
  obtain ⟨c, M, C, pos, lt, le, sum⟩ := h
  refine ⟨_, isOverconvergentPowerSeries_tsum pos lt fun n => (norm_map_smul g (c n)).trans (le n), fun z hz => HasSum.tsum_eq ?_⟩
  let φ : Matrix (Fin d) (Fin d) (ExtendedRobbaField p) →+ Matrix (Fin d) (Fin d) (ExtendedRobbaField p) :=
    (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaField p) g).mapMatrix.toAddMonoidHom
  have cont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun m => by
    rw [one_mul]
    exact norm_map_smul g m
  have e : (fun n => (g • z) ^ n • (c n).map (g • ·)) = φ ∘ fun n => z ^ n • c n := by
    funext n
    ext i j
    change (g • z) ^ n * g • c n i j = g • (z ^ n * c n i j)
    rw [smul_mul', smul_pow']
  rw [e]
  exact (sum z hz).map φ cont

theorem nrm_epsPow (κ : ℤ_[p]) : nrm (epsPow κ - 1) ≤ 𝐪 := by
  simpa using nrm_epsPow_sub_one (κ := κ) (n := 0) (by simpa using κ.norm_le_one)

theorem lg_epsPow_eq_mul_res_tI (κ : ℤ_[p]) : (periodsB p).lg (epsPow κ) = algebraMap ℚ_[p] (ExtendedRobbaField p) κ * res p (tI p) := by
  have e : DeRhamLocal.lg (epsPow κ) = (κ : ℚ_[p]) • tI p := periodLog_epsPow κ
  rw [periodLog_eq_res_log (nrm_epsPow κ), e, map_smul, Algebra.smul_def]

theorem map_ev_rat (M : Matrix (Fin d) (Fin d) ℚ_[p]) :
    (M.map (algebraMap ℚ_[p] (𝒞.Lam (periodsB p)))).map ((𝒞.eval (periodsB p)).ev x) = M.map (algebraMap ℚ_[p] (ExtendedRobbaField p)) :=
  Matrix.ext fun i j => ((𝒞.eval (periodsB p)).ev x).commutes (algebraMap ℚ_[p] (ExtendedRobbaField p) (M i j))

theorem map_ev_act {g : G} (m : 𝒞.Moves g y x) (M : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsB p))) :
    (M.map (g • ·)).map ((𝒞.eval (periodsB p)).ev x) = (M.map ((𝒞.eval (periodsB p)).ev y)).map (𝒞.gal g • ·) :=
  Matrix.ext fun i j => ev_act m (M i j)

theorem exists_taylor (N : 𝒞.IsNear δ x y s) {M : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsB p))}
    (mem : ∀ i j, M i j ∈ 𝒞.Lzero (periodsB p)) :
    ∃ (F : ExtendedRobbaField p → Matrix (Fin d) (Fin d) (ExtendedRobbaField p)) (ε : ℝ), IsOverconvergentPowerSeries δ F ∧ 0 < ε ∧ F s = M.map ((𝒞.eval (periodsB p)).ev y) ∧
      ∀ σ y', 𝒞.gal σ = 1 → 𝒞.Moves σ y' x → ‖𝒞.kummerCocycle₅ σ‖ ≤ ε →
        F (algebraMap ℚ_[p] (ExtendedRobbaField p) (𝒞.kummerCocycle₅ σ)) = M.map ((𝒞.eval (periodsB p)).ev y') := by
  obtain ⟨D, le, sum⟩ := exists_taylor_matrix mem
  have q := PeriodAux.q_pos (p := p)
  have r : 0 ≤ (periodsB p).r := q.le.trans (periodsB p).le_r
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos q 2) (periodsB p).r_lt
  have val : ∀ (z : ExtendedRobbaField p) y', ‖(periodsB p).j ⟦𝒞.evT y' 𝒞.TiltCoordinate⟧ₜ - 1‖ ≤ 𝐪 ^ 2 →
      (periodsB p).lg (𝒞.evT y' 𝒞.TiltCoordinate) = z * res p (tI p) →
      ∑' n, z ^ n • res p (tI p) ^ n • D n = M.map ((𝒞.eval (periodsB p)).ev y') := fun z y' near e => by
    rw [← (sum y' near).tsum_eq, e]
    simp only [mul_pow, mul_smul]
  have bound : ∀ n, ‖res p (tI p) ^ n • D n‖ ≤ ‖M‖ * (p * ‖res p (tI p)‖) ^ n := fun n => by
    rw [_root_.norm_smul, _root_.norm_pow, mul_pow, ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (le n) (by positivity)
  refine ⟨fun z => ∑' n, z ^ n • res p (tI p) ^ n • D n, 𝐪 ^ k,
    isOverconvergentPowerSeries_tsum (mul_pos PeriodAux.p_pos (norm_pos_iff.2 res_period_ne_zero)) N.small bound, pow_pos q k,
    val s y N.near ((periodLog_eq_res_log N.flat).trans N.eq.symm), fun σ y' one m small => val _ y' ?_ ?_⟩
  · rw [tiltEval_coordFlat_of_moves one N.base m]
    exact (((periodsB p).norm_sub_one_le (nrm_epsPow_sub_one small)).trans
      (pow_le_pow_of_le_one r (periodsB p).r_lt.le k.le_succ)).trans hk.le
  · rw [tiltEval_coordFlat_of_moves one N.base m, lg_epsPow_eq_mul_res_tI]

theorem smul_eq (N : 𝒞.IsNear δ x y s) {g : G} (fix : 𝒞.Moves g y y) :
    algebraMap ℚ_[p] (ExtendedRobbaField p) (chi p (𝒞.gal g) : ℤ_[p]) * 𝒞.gal g • s = s + algebraMap ℚ_[p] (ExtendedRobbaField p) (𝒞.kummerCocycle₅ g) := by
  have e₁ : 𝒞.gal g • 𝒞.evT y 𝒞.TiltCoordinate = epsPow (𝒞.kummerCocycle₅ g) * 𝒞.evT y 𝒞.TiltCoordinate := by
    rw [← 𝒞.tiltEval_tiltAction fix, tiltAction_coordFlat, map_mul, tiltEval_tiltConst]
  have e₂ : (periodsB p).lg (𝒞.evT y 𝒞.TiltCoordinate) = s * res p (tI p) := (periodLog_eq_res_log N.flat).trans N.eq.symm
  have e₃ : 𝒞.gal g • res p (tI p) = algebraMap ℚ_[p] (ExtendedRobbaField p) (chi p (𝒞.gal g) : ℤ_[p]) * res p (tI p) := by
    rw [← isHom_res.smul, smul_period, map_smul, cyclotomicCharSubOne, add_sub_cancel, Algebra.smul_def]
  have e₄ := (periodsB p).smul_periodLog (𝒞.gal g) N.flat
  rw [e₁, (periodsB p).periodLog_mul (nrm_epsPow _) N.flat, lg_epsPow_eq_mul_res_tI, e₂, smul_mul', e₃] at e₄
  refine mul_right_cancel₀ res_period_ne_zero ?_
  linear_combination e₄

theorem norm_rat (c : ℤ_[p]) : ‖algebraMap ℚ_[p] (ExtendedRobbaField p) c‖ = ‖c‖ := norm_algebraMap' _ _

theorem norm_kummerCocycle_le_of_fixes (N : 𝒞.IsNear δ x y s) {g : G} (fix : 𝒞.Moves g y y) : ‖𝒞.kummerCocycle₅ g‖ ≤ δ := by
  rw [← norm_rat, ← sub_eq_iff_eq_add'.2 (smul_eq N fix), sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_neg s).trans_le N.le))
  rw [norm_mul, norm_rat, (periodsB p).norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans N.le

end TransportAux

open TransportAux

variable (N : 𝒞.IsNear δ x y s) (h : IsSeries ρ x U L δ)
include N h

theorem IsNear.change {M} (mem : ∀ i j, M i j ∈ 𝒞.Lzero (periodsB p)) (h' : IsSeries ρ x (U * M) L' δ) :
    ∑' n, s ^ n • L' n = (∑' n, s ^ n • L n) * M.map ((𝒞.eval (periodsB p)).ev y) := by
  obtain ⟨F, ε, an, pos, val, near⟩ := TransportAux.exists_taylor N mem
  rw [← val]
  refine IsOverconvergentPowerSeries.eq (p := p) (isOverconvergentPowerSeries_of_isSeries h') ((isOverconvergentPowerSeries_of_isSeries h).mul an) pos (fun c small le => ?_) N.le
  obtain ⟨σ, one, rfl⟩ := 𝒞.exists_gal_eq_one_and_kummerCocycle_eq c
  obtain ⟨y', m⟩ := 𝒞.exists_moves σ x
  beta_reduce
  rw [series_eq h' one le, series_eq h one le, near σ y' one m small, Cover.star_mul, Matrix.map_mul, map_ev_act m, one]
  simp only [one_smul, Matrix.map_id']

theorem IsNear.dual (sys : 𝒞.IsSystem Γ n ρ) (inv : U * U' = 1) (h' : IsSeries (fun g => (ρ g⁻¹)ᵀ) x U'ᵀ L' δ) :
    (∑' n, s ^ n • L n) * (∑' n, s ^ n • L' n)ᵀ = 1 := by
  refine IsOverconvergentPowerSeries.eq (p := p) ((isOverconvergentPowerSeries_of_isSeries h).mul (isOverconvergentPowerSeries_transpose (isOverconvergentPowerSeries_of_isSeries h'))) (isOverconvergentPowerSeries_const h.pos 1) h.pos (fun c le _ => ?_) N.le
  obtain ⟨σ, one, rfl⟩ := 𝒞.exists_gal_eq_one_and_kummerCocycle_eq c
  have mem : 𝒞.gal σ ∈ Γ := one ▸ Γ.one_mem
  have mem' : 𝒞.gal σ⁻¹ ∈ Γ := map_inv 𝒞.gal σ ▸ Γ.inv_mem mem
  have e : star ρ σ U * (star (fun g => (ρ g⁻¹)ᵀ) σ U'ᵀ)ᵀ = 1 := by
    rw [star, star, transpose_mul, transpose_map, transpose_map, transpose_transpose, transpose_transpose, mul_assoc,
      ← mul_assoc (U.map _), ← map_smul_mul, inv, map_smul_one, one_mul, ← Matrix.map_mul, ← sys.mul _ _ mem mem',
      mul_inv_cancel, sys.one, Matrix.map_one _ (map_zero _) (map_one _)]
  beta_reduce
  rw [series_eq h' one le, series_eq h one le, ← transpose_map, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]

theorem IsNear.equivariant (sys : 𝒞.IsSystem Γ n ρ) (b : IsBasis Γ ρ η U U') {g g' : G} (mem : 𝒞.gal g ∈ Γ) (same : 𝒞.gal g' = 𝒞.gal g)
    (fix : 𝒞.Moves g x x) (fix' : 𝒞.Moves g' y y) :
    (ρ g).map (algebraMap ℚ_[p] _) * ((∑' n, s ^ n • L n) * U'.map ((𝒞.eval (periodsB p)).ev y)).map (𝒞.gal g • ·) =
      (∑' n, s ^ n • L n) * U'.map ((𝒞.eval (periodsB p)).ev y) * (ρ g').map (algebraMap ℚ_[p] _) := by
  rw [← same] at mem ⊢
  obtain ⟨F, ε, an, pos, val, near⟩ := TransportAux.exists_taylor N (b.mem g' mem)
  obtain ⟨E, an', conj⟩ := exists_conj (isOverconvergentPowerSeries_of_isSeries h) (𝒞.gal g')
  have κ := norm_kummerCocycle_le_of_fixes N fix'
  set u : ℤ_[p] := (chi p (𝒞.gal g')⁻¹).val with hu
  have es : algebraMap ℚ_[p] (ExtendedRobbaField p) u * (s + algebraMap ℚ_[p] (ExtendedRobbaField p) (𝒞.kummerCocycle₅ g')) = 𝒞.gal g' • s := by
    rw [← smul_eq N fix', ← mul_assoc, ← map_mul, ← PadicInt.coe_mul, hu, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, PadicInt.coe_one, map_one, one_mul]
  have key : (∑' n, s ^ n • L n) * F s = (ρ g).map (algebraMap ℚ_[p] _) *
      E (algebraMap ℚ_[p] (ExtendedRobbaField p) u * (s + algebraMap ℚ_[p] (ExtendedRobbaField p) (𝒞.kummerCocycle₅ g'))) := by
    refine IsOverconvergentPowerSeries.eq (p := p) ((isOverconvergentPowerSeries_of_isSeries h).mul an) ((isOverconvergentPowerSeries_const h.pos _).mul (an'.affine ((norm_rat _).trans_le κ)
      ((norm_rat u).trans_le u.norm_le_one))) pos (fun c small le => ?_) N.le
    obtain ⟨σ, one, rfl⟩ := 𝒞.exists_gal_eq_one_and_kummerCocycle_eq c
    obtain ⟨y', m⟩ := 𝒞.exists_moves σ x
    have one' : 𝒞.gal (g⁻¹ * σ * g') = 1 := by rw [map_mul, map_mul, one, mul_one, map_inv, same, inv_mul_cancel]
    have ek : 𝒞.kummerCocycle₅ (g⁻¹ * σ * g') = u * (𝒞.kummerCocycle₅ σ + 𝒞.kummerCocycle₅ g') := by
      rw [mul_assoc, kummerCocycle_mul₇, kummerCocycle_mul₇, 𝒞.kummerCocycle_eq_zero N.base fix.inv, one, map_one, Units.val_one, one_mul, zero_add,
        map_inv, ← same]
    have le' : ‖𝒞.kummerCocycle₅ (g⁻¹ * σ * g')‖ ≤ δ := by
      rw [ek, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.norm_le_one).trans
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le κ))
    beta_reduce
    rw [series_eq h one le, near σ y' one m small, b.star_eq sys mem same.symm fix one m, ← series_eq h one' le',
      ← conj _ ((norm_rat _).trans_le le'), (periodsB p).smul_const, ek, PadicInt.coe_mul, PadicInt.coe_add, map_mul, map_add]
  rw [es, conj s N.le, val, star, Matrix.map_mul, Matrix.map_mul, map_ev_rat, map_ev_act fix'] at key
  rw [map_smul_mul, ← mul_assoc, ← key]
  simp only [mul_assoc]
  rw [← map_smul_mul, ← Matrix.map_mul, b.inv, Matrix.map_one _ (map_zero _) (map_one _), map_smul_one, mul_one]

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
