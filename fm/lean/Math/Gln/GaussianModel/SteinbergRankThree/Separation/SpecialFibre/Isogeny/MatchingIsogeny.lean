import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.IsogenyExistence
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.WeilNumbers
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.CollapsingPrime
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist

noncomputable section
namespace SteinbergRankThree.Separation.Isogeny
open GaussianFoundations GaussianFoundations.Motives Filter Topology

variable [Datum] {y y' : CMPoint} {r R ε : ℝ} {μ ν : Addr} {K : Lin} [Tensor K] {𝒞 : Coords K} {P : Val K} {good : Val K → CMPoint → Prop}

theorem re_mul_congr (e : realMat μ = realMat ν) (u) : re u * μ = re u * ν := by
  rw [← sub_eq_zero, ← mul_sub, re_mul_finite _ (realMat_eq_zero.1 (by rw [map_sub, e, sub_self]))]

theorem fits_congr {a} (f : 𝒞.Fits P R ε a y y' μ) (e : realMat ν = realMat μ) : 𝒞.Fits P R ε a y y' ν := fun u => by rw [re_mul_congr e]; exact f u

theorem fits_symm {a} {h : Gt} (f : 𝒞.Fits P R ε a y y' h.1.1) : 𝒞.Fits P R ε a y' y h⁻¹.1.1 := fun u => by
  rw [𝒞.meanGap_comm]; simpa using f (reRight h⁻¹.1.1 u)

def Spaced (r : ℝ) (y y' : CMPoint) (μ : Addr) : Prop := ∀ (a b : Gt) (m), a • y = y → b • y' = y → IsLevelPreservingDegreeLeDouble a → IsLevelPreservingDegreeLeDouble b →
  realMat (m * μ) = realMat b.1.1 → size (m - a.1.1) < r → realMat m = realMat a.1.1

theorem exists_spaced (𝒯 : 𝒞.NoTinyMaps good) : ∃ δ > 0, ∃ r > 0, ∀ᶠ R in atTop, ∀ P y y' μ, good P y → 𝒞.Fits P R δ 𝒞.ruler y y' μ → Spaced r y y' μ :=
  have ⟨δ, d, r, p, h⟩ := 𝒯.plain
  ⟨δ, d, r, p, h.mono fun R h P y y' μ g f a b m x z c k e => h P y g a b m x c k fun u => by
    simpa only [← z, inv_smul_smul, re_reRight, mul_assoc, re_mul_congr e] using f (reRight m u)⟩

variable {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p}

theorem Spaced.rational {μ : Addrˣ} (S : Spaced r y y' μ.1) (q : 0 < r) (o : y.Ordinary ι s) (o' : y'.Ordinary ι s) {t ω ω' γ γ'}
    (w : 𝒞.IsWeil P y (corner s) t ω γ) (w' : 𝒞.IsWeil P y' (corner s) t ω' γ') (c : ∀ᶠ n in atTop, realMat ((ω n).1 * μ.1) = realMat (μ.1 * (ω' n).1)) :
    ∃ h : Gt, h • y' = y ∧ realMat h.1.1 = realMat μ.1 ∧ Commute h.1.1 (corner s) := by
  replace c : ∀ᶠ n in atTop, realMat ((γ n).1.1 * μ.1) = realMat (μ.1 * (γ' n).1.1) := by simpa only [map_mul, w.real, w'.real] using c
  obtain ⟨h, x, e⟩ : ∃ h : Gt, h • y' = y ∧ realMat h.1.1 = realMat μ.1 := by
    have l := ((s.continuous_mat.tendsto _).comp w.limit).prodMk_nhds ((s.continuous_mat.tendsto _).comp w'.limit)
    rw [map_sub, map_one, corner, s.mat_single] at l
    have k (f : M3 ℚ_[p] × M3 ℚ_[p] → ℚ_[p]) (c : Continuous f) (z : f _ ≠ 0) := ((c.tendsto _).comp l).eventually_ne z
    obtain ⟨n, c, z, d⟩ := (c.and <| (k (fun m => m.1 0 0 - m.1 1 1) (by fun_prop) (by simp)).and <|
      k (fun m => ((m.2 0 0 • 1 - m.1).submatrix Fin.succ Fin.succ).det) (by fun_prop) (by simp [Matrix.det_fin_two])).exists
    replace z (c) : (γ n).1.1 ≠ algebraMap Scal _ c := fun e => z (by simp [e, Matrix.algebraMap_matrix_apply])
    obtain ⟨h, x, e⟩ := exists_isogeny o o' (w.fixed n) (w'.fixed n) z c d
    obtain ⟨N, N0, b⟩ := exists_isLevelPreservingDegreeLeDouble h
    obtain ⟨m, m0, a, f, u, l⟩ := dirichlet (w.fixed n) z (ξ := N • (h.1 * μ⁻¹).1) (by
      rw [map_nsmul]
      refine .smul_left ((μ.isUnit.map realMat).mul_right_cancel ?_) _
      rw [mul_assoc, ← map_mul, c]; simp only [← map_mul]; simp [mul_assoc, e])
      (by rw [nsmul_mem_finite_iff N0, ← realMat_eq_zero]; exact ((Units.isUnit _).map realMat).ne_zero) q
    obtain ⟨b, f', e, v⟩ := b m m0
    have k : m • N • (h.1 * μ⁻¹).1 * μ.1 = b.1.1 := by simp only [smul_mul_assoc, Units.val_mul, Units.inv_mul_cancel_right, e]
    refine ⟨a⁻¹ * b, by rw [mul_smul, f', x, inv_smul_eq_iff, f], ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, ← k, map_mul, map_mul, S a b _ f (by rw [f', x]) u v (by rw [k]) l, ← map_mul, ← map_mul]; simp
  refine ⟨h, x, e, ?_⟩
  have : h.1.1 * (1 - corner s) = (1 - corner s) * h.1.1 := tendsto_nhds_unique_of_eventuallyEq (w'.limit.const_mul _) (w.limit.mul_const _) <|
    c.mono fun n c => by
      simpa using congrArg (·.1.1) (eq_of_realMat (a := h * γ' n) (b := γ n * h) (y := y') (by simp only [mul_smul, w'.fixed, x, w.fixed]) (by simpa [e] using c.symm))
  rwa [mul_one_sub, one_sub_mul, sub_right_inj] at this

theorem exists_first {h : Addrˣ} (c : Commute h.1 (corner s)) : ∃ (k : Addrˣ) (t : ℚ_[p]ˣ), h = k * s.gl (firstGL t) ∧ h⁻¹ = k⁻¹ * s.gl (firstGL t⁻¹) ∧
    k.1 - 1 = (h.1 - 1) * (1 - corner s) ∧ k⁻¹.1 - 1 = (h⁻¹.1 - 1) * (1 - corner s) := by
  have m {h} (c : Commute h (corner s)) : Commute (s.mat h) (.single 0 0 1) := by simpa [corner] using c.map s.mat
  have k {h} (c : Commute h (corner s)) (t) : h * s.single (.single 0 0 t) = s.single (.single 0 0 (t * s.mat h 0 0)) := by
    rw [s.mul_single]; simpa [← Matrix.mul_smul] using congrArg (s.single <| t • ·) (Special.mul_single_eq (m c))
  have e {h : Addrˣ} (c : Commute h.1 (corner s)) (t : ℚ_[p]ˣ) (e : s.mat h.1 0 0 = t) : (h * s.gl (firstGL t⁻¹)).1 - 1 = (h.1 - 1) * (1 - corner s) := by
    have : s.single (.single 0 0 ((t⁻¹.1 - 1) * t)) = corner s - h.1 * corner s := by
      rw [corner, k c, eq_sub_iff_add_eq, ← map_add, ← Matrix.single_add, e]; simp [sub_mul]
    rw [Units.val_mul, val_gl_first, mul_add, k c, e, this]; noncomm_ring
  let t : ℚ_[p]ˣ := .mkOfMulEqOne (s.mat h.1 0 0) (s.mat h⁻¹.1 0 0) (by rw [← Special.mul_corner (m c), ← map_mul]; simp)
  have o : Commute h (s.gl (firstGL t)) := Commute.units_val_iff.1 <| by
    rw [val_gl_first]; refine (Commute.one_right _).add_right ?_
    rw [commute_iff_eq, s.mul_single, s.single_mul]; simpa using congrArg s.single ((m c).smul_right (t.1 - 1)).eq
  have i : (h * s.gl (firstGL t⁻¹))⁻¹ = h⁻¹ * s.gl (firstGL t⁻¹⁻¹) := by simpa using o.inv_left.eq.symm
  exact ⟨h * s.gl (firstGL t⁻¹), t, by simp, by rw [i]; simp, e c t rfl, i ▸ e c.units_inv_left t⁻¹ rfl⟩

theorem eventually_integral (q : 0 < r) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (s : Split ℚ_[p]) (v), s.IsAt v → s.Integral → ∀ (y y') (h : Gt) (k t),
    h • y' = y → Spaced r y y' h.1.1 → h.1 = k * s.gl (firstGL t) → k.1 - 1 ∈ Addr.multiples 1 → 2⁻¹ ≤ modulus k → ‖t.1‖ ≤ 1 := by
  obtain ⟨j, l⟩ := (eventually_dilRe_le 1 (half_pos (lt_min q one_pos))).exists
  let c := beta ^ j
  have c_eq : scalar c = dil ^ j := map_zpow ..
  replace l : size (scalar c).1.1 < min r 1 := by
    rw [c_eq, size_eq, ← one_mul (dil ^ j).1.1, realPart₂_mul_dil]; exact (l _ size_one_le).trans_lt (half_lt_self (lt_min q one_pos))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖embL c.1‖ ^ 3), eventually_ge_atTop 1] with p big p1 _ s v at' i y y' h k t x S e m d
  by_contra! t1
  have tp : p ≤ ‖t.1‖ := by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one t.1 0).not.1 t1.not_ge
  have L {u} (m : u ∈ Addr.lattice 1) : u * algebraMap Scal _ (algebraMap E _ c.1) ∈ Addr.lattice 1 := by rwa [← val_scalar, c_eq, mul_dil_mem_lattice]
  have c1 : ‖s.val (algebraMap E _ c.1)‖ ≤ 1 := by
    simpa [Matrix.algebraMap_matrix_apply] using i.norm_mat_le (AddSubgroup.mem_inf.1 (L (single_mem_lattice i norm_one.le))).2 0 0
  obtain ⟨z, z_eq⟩ : ∃ z : ℤ_[p], z = s.val (algebraMap E _ c.1) := ⟨⟨_, c1⟩, rfl⟩
  obtain ⟨n, near⟩ := PadicInt.denseRange_natCast.exists_mem_open (s := {n : ℤ_[p] | ‖(n + 1 + z : ℤ_[p]) * (t.1 - 1)‖ < 1})
    (isOpen_lt ((continuous_subtype_val.comp (by fun_prop : Continuous fun n : ℤ_[p] => n + 1 + z)).mul continuous_const).norm continuous_const) ⟨-z - 1, by simp⟩
  let a : Eˣ := .mk0 (n + 1 : ℕ) (Nat.cast_ne_zero.2 n.succ_ne_zero)
  have A {u} (m : u ∈ Addr.lattice 1) : u * algebraMap Scal _ (algebraMap E _ a.1) ∈ Addr.lattice 1 := by
    simpa only [a, Units.val_mk0, map_natCast, nsmul_eq_mul'] using nsmul_mem m (n + 1)
  have a1 : ‖embL a.1‖ ≤ 1 := by simpa only [a, Units.val_mk0, map_natCast] using IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] _
  let b : Eˣ := .mk0 (a + c) fun z => by
    have := (size_le_iff.1 le_rfl (Classical.arbitrary _) 0 0).trans_lt (lt_min_iff.1 l).2
    simp only [val_scalar, eq_neg_of_add_eq_zero_right z, a, Units.val_mk0, map_neg, map_natCast, Pi.neg_apply, Pi.natCast_apply, Matrix.neg_apply,
      Matrix.natCast_apply, ite_true, abs_neg, Nat.abs_cast, Nat.cast_lt_one, n.succ_ne_zero] at this
  have b1 : ‖embL b.1‖ ^ 3 ≤ p := by
    rcases le_max_iff.1 (map_add embL a.1 c.1 ▸ IsUltrametricDist.norm_add_le_max (embL a.1) (embL c.1)) with h | h
    exacts [(pow_le_one₀ (norm_nonneg _) (h.trans a1)).trans (mod_cast p1), (pow_le_pow_left₀ (norm_nonneg _) h 3).trans big]
  have sub : (scalar b).1.1 - (scalar a).1.1 = (scalar c).1.1 := by simp only [val_scalar, b, Units.val_mk0, map_add, add_sub_cancel_left]
  have pos (c : Eˣ) : 0 < ‖embL c.1‖ ^ 3 := pow_pos (by simp) 3
  have := S (scalar a) (h * scalar b) (scalar b).1.1 (by simp) (by simp [mul_smul, x]) ⟨fun _ m => by rw [val_scalar]; exact A m, ?_⟩ ⟨fun u w => ?_, ?_⟩
    (by rw [Subgroup.coe_mul, Units.val_mul, val_scalar, Algebra.commutes]) (sub ▸ (lt_min_iff.1 l).1)
  · exact ((scalar c).1.isUnit.map realMat).ne_zero (by rw [← sub, map_sub, this, sub_self])
  · rw [modulus_scalar]; exact inv_anti₀ (pos a) ((pow_le_one₀ (norm_nonneg _) a1).trans one_le_two)
  · have w : u * k.1 ∈ Addr.lattice 1 := by simpa only [mul_sub_one, sub_add_cancel] using add_mem (lattice_mul_integral w m) w
    convert add_mem (add_mem (A w) (L w)) (Addr.mul_mem_lattice w (single_mem_lattice i near.le)) using 1
    simp only [Subgroup.coe_mul, e, Units.val_mul, val_gl_first, val_scalar, mul_assoc, ← mul_add]
    rw [add_mul, one_mul, ← Algebra.commutes _ (s.single _), ← Algebra.smul_def, s.smul_single]; simp [b, a, z_eq]
  · have : modulus (s.gl (firstGL t)) = ‖t.1‖ := by rw [Forms.modulus_gl at']; simp [firstGL]
    rw [Subgroup.coe_mul, map_mul, e, map_mul, this, modulus_scalar, mul_assoc]
    exact d.trans (le_mul_of_one_le_right (modulus_pos _).le ((one_le_div (pos b)).2 (b1.trans tp)))

end SteinbergRankThree.Separation.Isogeny
