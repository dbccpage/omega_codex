import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.QuasiIsogenyAction

noncomputable section
namespace RamanujanBound.Tube.Setup
open RamanujanBound.Witt Matrix
open scoped MatrixGroups
variable (𝔖 : Setup)

abbrev std : 𝔖.F.WLat 𝔖.k (𝔖.m + 1) := .std ..

def d : GL 𝔖.N 𝔖.L := Lat.torus fun i => if i = 0 then .mk0 _ 𝔖.ϖL_ne_zero else 1

def toL : GL 𝔖.N (𝔖.W₀ 𝔖.k) →* GL 𝔖.N 𝔖.L := GeneralLinearGroup.map (𝔖.val (.id _ _)).toRingHom
def twist : GL 𝔖.N (𝔖.W₁ 𝔖.k) →* GL 𝔖.N (𝔖.W₀ 𝔖.k) := GeneralLinearGroup.map (𝔖.step₁ _).φ.toRingHom
abbrev σGL : GL 𝔖.N 𝔖.L →* GL 𝔖.N 𝔖.L := GeneralLinearGroup.map 𝔖.σL

variable {𝔖} {g g' : GL 𝔖.N 𝔖.L}

theorem val_id (w : 𝔖.W₀ 𝔖.k) : 𝔖.val (.id _ _) w = algebraMap (𝔖.F.W 𝔖.k) _ ⟨w.coeff⟩ := rfl

theorem val_id_injective : Function.Injective (𝔖.val (.id _ _)) :=
  fun _ _ e => Witt.ext congr($(IsFractionRing.injective (𝔖.F.W 𝔖.k) 𝔖.L e).coeff)

theorem val_id_range {t : 𝔖.L} : t ∈ (algebraMap (𝔖.F.W 𝔖.k) 𝔖.L).range ↔ ∃ w, 𝔖.val (.id _ _) w = t :=
  ⟨fun ⟨w, e⟩ => ⟨⟨w.coeff⟩, e⟩, fun ⟨w, e⟩ => ⟨⟨w.coeff⟩, e⟩⟩

theorem coe_toL (A) : (𝔖.toL A).1 = A.1.map (𝔖.val (.id _ _)) := rfl
theorem coe_twist (A) : (𝔖.twist A).1 = A.1.map (𝔖.step₁ _).φ := rfl
theorem toL_injective : Function.Injective 𝔖.toL := fun _ _ e => Units.ext (Matrix.map_injective val_id_injective congr(($e).1))

theorem gl_bijective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (b : Function.Bijective f) :
    Function.Bijective (GeneralLinearGroup.map (n := 𝔖.N) f) :=
  (Units.mapEquiv ((RingEquiv.ofBijective f b).mapMatrix (m := 𝔖.N)).toMulEquiv).bijective

theorem twist_bijective : Function.Bijective 𝔖.twist :=
  have b := bijective_iterateFrobenius 𝔖.k 𝔖.F.p (𝔖.F.f - 2 + 1)
  gl_bijective ⟨Witt.map_injective (𝔖.step₁ 𝔖.k) b.1, Witt.map_surjective (𝔖.step₁ 𝔖.k) b.2⟩

theorem σ_toL (A) : 𝔖.σGL (𝔖.toL A) = 𝔖.toL (.map σ.toRingHom A) := by ext; exact (val_σ ..).symm

theorem exists_pole (M : Matrix 𝔖.N 𝔖.N 𝔖.L) : ∃ (n : ℕ) (G : Matrix 𝔖.N 𝔖.N _), G.map (𝔖.val (.id _ _)) = 𝔖.ϖL ^ n • M := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝔖.F.W 𝔖.k)) fun i : 𝔖.N × 𝔖.N => M i.1 i.2
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero b) irreducible_ϖ
  choose G k using fun i j => val_id_range.1 (mul_mem (RingHom.mem_range_self _ u.1) (h (i, j)))
  refine ⟨n, .of G, ?_⟩
  ext i j
  rw [show 𝔖.ϖL = algebraMap (𝔖.F.W 𝔖.k) _ (ϖ _) from rfl, ← map_pow, ← e]
  simp [k, Algebra.smul_def b.1]; ring

theorem coe_d : 𝔖.d.1 = (wt _ 𝔖.first).map (𝔖.val (.id _ _)) := by
  simp [d, Lat.torus_val, wt, apply_ite Units.val, apply_ite (𝔖.val _)]

theorem map_wt_compl : (wt _ 𝔖.firstᶜ).map (𝔖.val (.id _ _)) = 𝔖.ϖL • 𝔖.d⁻¹.1 := by
  rw [← Units.mul_left_inj 𝔖.d, smul_mul_assoc, Units.inv_mul, coe_d, ← Matrix.map_mul, wt_compl_mul]; simp [smul_one_eq_diagonal]

theorem smul_std_eq : g • 𝔖.std = g' • 𝔖.std ↔ ∃ A, g = g' * 𝔖.toL A := by
  simp only [← inv_smul_eq_iff, ← mul_smul, Lat.smul_std_eq, ← inv_mul_eq_iff_eq_mul]
  exact ⟨fun ⟨A, e⟩ => ⟨A.map (Witt.map (κ := 𝔖.ι₀ 𝔖.k) (.id _) fun _ => rfl).toRingHom, e.symm⟩,
    fun ⟨A, e⟩ => ⟨A.map (𝔖.point (.id _ _)).toRingHom, e.symm⟩⟩

@[simp] theorem toL_smul_std (A) : 𝔖.toL A • 𝔖.std = 𝔖.std := (smul_std_eq.2 ⟨A, (one_mul _).symm⟩).trans (one_smul ..)

theorem d_smul_std : 𝔖.d • 𝔖.std = .diag _ _ (Pi.single 0 1) := by
  obtain ⟨u, e⟩ := IsDiscreteValuationRing.associated_of_irreducible _ (irreducible_unif (𝔖.F.W 𝔖.k)) irreducible_ϖ
  rw [← Lat.torus_unit_smul (μ := Pi.single 0 1) fun i => if i = 0 then u else 1, Lat.diag, ← mul_smul, ← map_mul, d]
  congr 2; ext i; by_cases z : i = 0 <;> simp [z, unifUnit]
  rw [mul_comm, ← map_mul, e]; rfl

theorem d_le : (g * 𝔖.d) • 𝔖.std ≤ g • 𝔖.std := by
  rw [mul_smul, Lat.smul_le_smul, Lat.smul_std_le, coe_d]; exact fun _ _ => val_id_range.2 ⟨_, rfl⟩

theorem level_d : ((g * 𝔖.d) • 𝔖.std).level = (g • 𝔖.std).level - 1 := by rw [mul_smul, Lat.level_smul, d_smul_std]; simp [sub_eq_add_neg]

theorem level_eq_zero : (g • 𝔖.std).level = 0 ↔ ∃ u : 𝔖.F.W 𝔖.k, IsUnit u ∧ g.1.det = algebraMap _ _ u := by
  obtain ⟨u, e⟩ := Lat.exists_det (𝔖.F.W 𝔖.k) g
  refine ⟨fun h => ⟨u, u.isUnit, by simpa [h] using congr(($e).1)⟩, ?_⟩
  rintro ⟨_, ⟨v, rfl⟩, k⟩
  rw [show g.det = v.map (algebraMap _ 𝔖.L).toMonoidHom from Units.ext k, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at e
  have a := Lat.zpow_mem_range.1 ⟨_, congr(($e).1)⟩
  rw [← _root_.inv_inj, ← _root_.zpow_neg] at e
  rw [← map_inv] at e
  have b := Lat.zpow_mem_range.1 ⟨_, congr(($e).1)⟩
  exact le_antisymm (neg_nonneg.1 a) (by rwa [neg_neg] at b)

theorem exists_top {A B : 𝔖.F.WLat 𝔖.k (𝔖.m + 1)} (l : A ≤ B) (e : B.level = A.level + 1) : ∃ g, g • 𝔖.std = B ∧ (g * 𝔖.d) • 𝔖.std = A := by
  obtain ⟨g, μ, rfl, rfl⟩ := B.exists_adapted A
  rw [Lat.smul_le_smul, ← Lat.diag_zero, Lat.diag_le_diag] at l
  rw [Lat.level_smul g (.diag ..), Lat.level_diag] at e
  obtain ⟨i, -, p⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ) (f := μ) (by omega)
  have k := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := Pi.single i 1) (g := μ) fun j _ => by
    have : 0 ≤ μ j := l j
    grind).1 (by simp; omega)
  obtain ⟨w, h⟩ := Lat.exists_perm (𝔖.F.W 𝔖.k) 𝔖.L (Equiv.swap 0 i)
  refine ⟨g * w, by simpa [mul_smul] using h 0, ?_⟩
  rw [mul_smul, mul_smul, d_smul_std, ← h μ]; congr 3; ext j
  simp [← k, Pi.single_apply, Equiv.swap_apply_eq_iff]

theorem col_mem (g : GL 𝔖.N 𝔖.L) (i) : g.1.col i ∈ (g • 𝔖.std).sub := Lat.sub_smul_std.ge (Submodule.subset_span ⟨i, rfl⟩)

theorem mulVec_mem (w : 𝔖.N → 𝔖.W₀ 𝔖.k) : g.1 *ᵥ (fun i => 𝔖.val (.id _ _) (w i)) ∈ ((g * 𝔖.d) • 𝔖.std).sub ↔ res (w 0) = 0 := by
  rw [mul_smul, Lat.mem_smul, ← Lat.gl_smul, inv_smul_smul, Lat.mem_smul, Lat.mem_std, d, ← map_inv]
  simp only [val_id_range, Lat.torus_smul, Fin.forall_fin_succ, ← Witt.dvd_iff, dvd_def, ← val_id_injective.eq_iff]
  simp [eq_inv_mul_iff_mul_eq₀ 𝔖.ϖL_ne_zero, eq_comm]

theorem col_sub_mem (A) (u : 𝔖.F.W 𝔖.k) : (g * 𝔖.toL A).1.col 0 - u • g.1.col 0 ∈ ((g * 𝔖.d) • 𝔖.std).sub ↔ res (A 0 0) = res u := by
  convert mulVec_mem (g := g) fun i => A i 0 - if i = 0 then ⟨u.coeff⟩ else 0 using 1
  · congr! 1; ext i
    simp [mulVec, dotProduct, mul_sub, mul_apply, coe_toL, apply_ite (𝔖.val _), Algebra.smul_def u, mul_comm]; left; rfl
  · simp [sub_eq_zero]; rfl

theorem col_notMem (g : GL 𝔖.N 𝔖.L) : g.1.col 0 ∉ ((g * 𝔖.d) • 𝔖.std).sub := by simpa using col_sub_mem (g := g) 1 0

theorem slope_eq_iff {U V} : 𝔖.ϖL • g.1.map 𝔖.σL = g.1 * (slope U.1 V.1).map (𝔖.val (.id _ _)) ↔
    𝔖.σGL g = g * 𝔖.toL V * 𝔖.d⁻¹ * 𝔖.toL (𝔖.twist U) * 𝔖.d := by
  simp only [slope, Matrix.map_mul, map_wt_compl, ← coe_d, mul_smul_comm, smul_mul_assoc, smul_right_inj ϖL_ne_zero, Units.ext_iff, ← mul_assoc]; rfl

namespace Gauge
variable (h : 𝔖.Gauge 𝔖.k)

theorem toL_Φ₁ : 𝔖.toL (Φ₁ h) = 𝔖.d⁻¹ * 𝔖.toL (𝔖.twist (lin₁ h)) * 𝔖.d := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]; ext1
  simp only [Units.val_mul, coe_d, coe_toL, ← Matrix.map_mul]; exact congr($((𝔖.step₁ _).wt_mul_Φ h.2.1).map _)

end Gauge

namespace Display
open Gauge
variable (x : 𝔖.Display 𝔖.k) (h : 𝔖.Gauge 𝔖.k) (γ : SL(𝔖.m + 1, 𝔖.F.K))

def basis : GL 𝔖.N 𝔖.L := .mk'' (x.g (.id _ _)) (let ⟨_, u, e⟩ := x.det_g (.id _ _); e ▸ u.map _)

def top : GL 𝔖.N 𝔖.L := x.basis * 𝔖.toL x.V * 𝔖.d⁻¹

@[simp] theorem coe_basis : x.basis.1 = x.g (.id _ _) := rfl
theorem σ_basis : 𝔖.σGL x.basis = x.top * 𝔖.toL (𝔖.twist x.U) * 𝔖.d := slope_eq_iff.1 (x.eq _)
theorem top_d : (x.top * 𝔖.d) • 𝔖.std = x.basis • 𝔖.std := by simp [top, mul_smul]
theorem frob_basis : (x.basis • 𝔖.std).frob = (x.top * 𝔖.toL (𝔖.twist x.U) * 𝔖.d) • 𝔖.std := x.σ_basis ▸ Lat.map_smul_std ..

theorem basis_smul : (h • x).basis = x.basis * 𝔖.toL (lin₀ h⁻¹) := Units.ext rfl
theorem top_smul : (h • x).top = x.top * 𝔖.toL (𝔖.twist (lin₁ h⁻¹)) := by simp [top, basis_smul, smul_V, toL_Φ₁, mul_assoc]
theorem basis_sl : (γ • x).basis = 𝔖.F.extendGL 𝔖.k γ.toGL * x.basis := Units.ext rfl
theorem top_sl : (γ • x).top = 𝔖.F.extendGL 𝔖.k γ.toGL * x.top := by simp only [top, basis_sl, sl_V, mul_assoc]

variable {x} in
theorem ext_top {y : 𝔖.Display 𝔖.k} (b : x.basis = y.basis) (t : x.top = y.top) : x = y := by
  have e := x.σ_basis
  rw [b, y.σ_basis, t] at e
  exact Display.ext (twist_bijective.1 (toL_injective (by simpa using e.symm))) (toL_injective (by simpa [top, b] using t))
    (funext fun s => Subsingleton.elim (.id _ _) s ▸ congr(($b).1))

@[simps] def pair : Pair 𝔖.F 𝔖.k (𝔖.m + 1) where
  lower := x.basis • 𝔖.std
  upper := x.top • 𝔖.std
  le := x.top_d ▸ d_le
  frob_le := x.frob_basis.trans_le (d_le.trans (by simp [mul_smul]))
  level_lower := level_eq_zero.2 (x.det_g _)
  level_upper := by have := level_d (g := x.top); rw [top_d, level_eq_zero.2 (x.det_g _)] at this; omega

@[simp] theorem pair_smul : (h • x).pair = x.pair := by ext1 <;> simp only [pair, basis_smul, top_smul, mul_smul, toL_smul_std]
@[simp] theorem pair_sl : (γ • x).pair = γ • x.pair := by ext1 <;> simp only [pair, basis_sl, top_sl, mul_smul, Pair.lower_smul, Pair.upper_smul]

variable {x} in
theorem pair_eq_iff {y : 𝔖.Display 𝔖.k} : x.pair = y.pair ↔ ∃ h : 𝔖.Gauge 𝔖.k, y = h • x := by
  refine ⟨fun e => ?_, by rintro ⟨h, rfl⟩; simp⟩
  obtain ⟨A, a⟩ := smul_std_eq.1 congr(($e).lower)
  obtain ⟨B, b⟩ := twist_bijective.2.exists.1 (smul_std_eq.1 congr(($e).upper))
  have key {A B} (e : 𝔖.toL A * 𝔖.d = 𝔖.d * 𝔖.toL B) (i : 𝔖.N) (n : i ≠ 0) : res (A 0 i) = 0 ∧ res (B i 0) = 0 := by
    simp only [Units.ext_iff, Units.val_mul, coe_d, coe_toL, ← Matrix.map_mul] at e
    replace e := Matrix.map_injective val_id_injective e
    exact ⟨by simpa [wt, n] using congr(res ($e 0 i)), by simpa [wt, n] using congr(res ($e.symm i 0))⟩
  have m : A.1 ∈ ParahoricSubring _ 𝔖.firstᶜ := by
    have e : 𝔖.toL (.map σ.toRingHom A) = (𝔖.σGL y.basis)⁻¹ * 𝔖.σGL x.basis := by
      rw [a, map_mul, inv_mul_cancel_left]; ext; exact val_σ ..
    simpa [mem_parahoricSubring, 𝔖.F.q_eq] using fun i n => (key (A := 𝔖.twist (y.U⁻¹ * B * x.U)) (B := .map σ.toRingHom A)
      (by rw [e]; simp [σ_basis, b, mul_assoc]) i n).2
  have m' : B.1 ∈ ParahoricSubring _ 𝔖.first := by
    simpa [mem_parahoricSubring, coe_twist] using fun i n => (key (A := 𝔖.twist B) (B := y.V⁻¹ * A * x.V)
      (by rw [← inv_mul_eq_iff_eq_mul.2 b]; simp [top, a, mul_assoc]) i n).1
  let h : 𝔖.Gauge 𝔖.k := (((ParahoricSubring.isUnit_iff (h := ⟨_, m⟩)).2 A.isUnit).unit, ((ParahoricSubring.isUnit_iff (h := ⟨_, m'⟩)).2 B.isUnit).unit)
  exact ⟨h, ext_top (by simp [basis_smul, a, show lin₀ h = A from Units.ext rfl]) (by simp [top_smul, b, show lin₁ h = B from Units.ext rfl])⟩

theorem exists_basis {g U V} (e : 𝔖.σGL g = g * 𝔖.toL V * 𝔖.d⁻¹ * 𝔖.toL (𝔖.twist U) * 𝔖.d) (l : (g • 𝔖.std).level = 0) :
    ∃ x : 𝔖.Display 𝔖.k, x.basis = g ∧ x.V = V :=
  ⟨⟨U, V, fun _ => g.1, fun s => Subsingleton.elim (.id _ _) s ▸ slope_eq_iff.2 e, fun _ => level_eq_zero.1 l,
    let ⟨n, G, e⟩ := exists_pole g.1; ⟨n, G, fun s => Subsingleton.elim (.id _ _) s ▸ e⟩⟩, Units.ext (coe_basis _), rfl⟩

theorem pair_surjective : Function.Surjective (pair (𝔖 := 𝔖)) := fun z => by
  obtain ⟨t, u, l⟩ := exists_top z.le (by simp)
  obtain ⟨t', u', l'⟩ := exists_top z.frob_le (by simp)
  obtain ⟨U, rfl⟩ := twist_bijective.2.exists.1 (smul_std_eq.1 (u'.trans u.symm))
  rw [← l, Lat.frob, Lat.map_smul_std] at l'
  obtain ⟨A, a⟩ := smul_std_eq.1 l'
  obtain ⟨A, rfl⟩ := (gl_bijective (f := (σ (ι := 𝔖.ι₀ 𝔖.k)).toRingHom) σ_bijective).2 A
  replace a : 𝔖.σGL (t * 𝔖.d * 𝔖.toL A) = t * 𝔖.toL (𝔖.twist U) * 𝔖.d := by rw [a, map_mul, σ_toL, Local.frobMap_frac, ← σL_eq]
  replace l : (t * 𝔖.d * 𝔖.toL A) • 𝔖.std = z.lower := by rwa [mul_smul, toL_smul_std]
  obtain ⟨x, b, v⟩ := exists_basis (U := U) (V := A⁻¹) (a.trans (by simp)) (l ▸ z.level_lower)
  exact ⟨x, Pair.ext (by simp [b, l]) (by simpa [top, b, v] using u)⟩

@[simps pair] def mark : Marked 𝔖.F 𝔖.k (𝔖.m + 1) where
  pair := x.pair
  x := x.top.1.col 0
  y := (x.top * 𝔖.toL (𝔖.twist x.U)).1.col 0
  marks := ⟨col_mem .., by simpa only [pair_upper, mul_smul, toL_smul_std] using col_mem (x.top * 𝔖.toL (𝔖.twist x.U)) 0,
    by rw [pair_lower, ← top_d]; exact col_notMem _, by rw [pair_lower, frob_basis]; exact col_notMem _⟩

theorem mark_sl : (γ • x).mark = γ • x.mark := by
  ext1
  · simp
  all_goals simp only [mark, top_sl, sl_U, mul_assoc]; rfl

end Display
end RamanujanBound.Tube.Setup
