import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Base
import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.Invariants
import Gln.GaussianModel.Ramanujan.Lattice.Forms

noncomputable section
namespace RamanujanBound.Tube.Setup.Display
open RamanujanBound.Witt Matrix Gauge Hasse
variable {𝔖 : Setup} (x : 𝔖.Display 𝔖.k) (h : 𝔖.Gauge 𝔖.k) {j : ℕ} {f : Marked 𝔖.F 𝔖.k (𝔖.m + 1) → 𝔖.k}

@[irreducible] def volume : 𝔖.k := res (x.det_g (.id _ _)).choose

theorem volume_eq {u : 𝔖.F.W 𝔖.k} (e : (x.g (.id _ _)).det = algebraMap _ _ u) : x.volume = res u := by
  rw [volume, IsFractionRing.injective _ 𝔖.L ((x.det_g _).choose_spec.2.symm.trans e)]

theorem volume_ne_zero : x.volume ≠ 0 := let ⟨_, u, e⟩ := x.det_g (.id _ _); x.volume_eq e ▸ (u.map res).ne_zero

theorem det_bar {ι : 𝔖.F.𝔽 →+* 𝔖.k} (A : GL 𝔖.N (Witt ι)) : (bar A).det = res A.1.det := (RingHom.map_det ..).symm

theorem det_bar_ne {ι : 𝔖.F.𝔽 →+* 𝔖.k} (A : GL 𝔖.N (Witt ι)) : (bar A).det ≠ 0 := det_bar A ▸ ((isUnits_det_units A).map res).ne_zero

theorem volume_smul : (h • x).volume = x.volume * (bar (lin₀ h⁻¹)).det := by
  obtain ⟨u, -, e⟩ := x.det_g (.id _ _)
  rw [x.volume_eq e, det_bar, volume_eq (u := u * 𝔖.point (.id _ _) (lin₀ h⁻¹).1.det), map_mul, res_point, AlgHom.id_apply]
  rw [smul_g, det_mul, e, map_mul, ← val_apply, AlgHom.map_det, AlgHom.mapMatrix_apply]

def factor : 𝔖.k := x.volume ^ 𝔖.F.q / (x.volume * (bar x.V).det) ^ 𝔖.F.p

theorem pow_pow_q (c : 𝔖.k) : (c ^ 𝔖.F.p ^ (𝔖.F.f - 2 + 1)) ^ 𝔖.F.p = c ^ 𝔖.F.q := by
  rw [← pow_mul, ← pow_succ, 𝔖.F.q_eq, add_assoc, Nat.sub_add_cancel 𝔖.two_le]

theorem factor_smul : (h • x).factor = ((bar (lin₁ h)).det * (bar (lin₀ h⁻¹)).det) ^ 𝔖.F.q * x.factor := by
  have inv {ι : 𝔖.F.𝔽 →+* 𝔖.k} (A : GL 𝔖.N (Witt ι)) : (bar A⁻¹).det = (bar A).det⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← det_mul])
  have a : (Φ₁ h).1.det = (𝔖.step₁ _).φ (lin₁ h).1.det := by
    simpa [wt, mul_comm, isRegular_ϖ.ne_zero, AlgHom.map_det] using! congrArg det ((𝔖.step₁ _).wt_mul_Φ h.2.1)
  have b : (bar (Φ₁ h)).det ^ 𝔖.F.p = (bar (lin₁ h)).det ^ 𝔖.F.q := by rw [det_bar, a, Step.res_φ, pow_pow_q, det_bar]
  have := det_bar_ne (lin₀ h)
  simp only [factor, volume_smul, smul_V, map_mul, det_mul, map_inv, inv, mul_pow, inv_pow, b]; field_simp

theorem exists_cone : ∃ m u, x.mark.Scales m u 1 ∧ u ^ ((𝔖.m + 1) * 𝔖.F.p) = x.factor :=
  x.mark.exists_rescale (by simp [factor, volume_ne_zero, det_bar_ne]) (Nat.mul_pos 𝔖.m.succ_pos 𝔖.F.p_pos)

@[irreducible] def cone : Marked 𝔖.F 𝔖.k (𝔖.m + 1) := x.exists_cone.choose

@[simp] theorem cone_pair : x.cone.pair = x.pair := by rw [cone]; exact x.exists_cone.choose_spec.choose_spec.1.pair

variable (w : Pair.HasWeight .univ (j * (𝔖.m + 1)) (j * ((𝔖.m + 1) * 𝔖.F.p)) f)
include w

theorem apply_cone : f x.cone = x.factor ^ j * f x.mark := by
  obtain ⟨u, s, e⟩ := x.exists_cone.choose_spec
  rw [cone, s.eq w trivial, pow_mul', e, one_pow, div_one]

theorem apply_cone_smul : f (h • x).cone = (char h).1 ^ (j * 𝔖.F.q) * f x.cone := by
  have e : (h • x).top * 𝔖.toL (𝔖.twist (h • x).U) = x.top * 𝔖.toL (𝔖.twist x.U) * 𝔖.toL (𝔖.twist (Φ₀ h⁻¹)) := by
    simp [top_smul, smul_U, mul_assoc]
  have := w x.mark (h • x).mark (teich _ (res (𝔖.twist (lin₁ h⁻¹) 0 0))) (teich _ (res (𝔖.twist (Φ₀ h⁻¹) 0 0))) trivial (by simp)
    (by rw [mark_pair, pair_lower, ← top_d]; simp only [mark, top_smul]; exact (col_sub_mem ..).2 rfl)
    (by rw [mark_pair, pair_lower, frob_basis]; simp only [mark, e]; exact (col_sub_mem ..).2 rfl)
  have a : res (𝔖.twist (Φ₀ h⁻¹) 0 0) = (bar (lin₀ h) 0 0)⁻¹ ^ 𝔖.F.q := by
    rw [← eq_inv_of_mul_eq_one_left (corner₀ h)]; simp [-map_inv, coe_twist, coe_Φ₀, Step.conj_apply, φ_φ, bar_apply]
  have b : res (𝔖.twist (lin₁ h⁻¹) 0 0) ^ 𝔖.F.p = bar (lin₁ h⁻¹) 0 0 ^ 𝔖.F.q := pow_pow_q _
  rw [apply_cone _ w, apply_cone _ w, this, factor_smul, char_eq, res_teich, res_teich, ← mul_assoc j, pow_mul' _ _ 𝔖.F.p, a, b]
  simp only [inv_pow, div_inv_eq_mul]; ring

theorem apply_cone_sl {γ : Matrix.SpecialLinearGroup 𝔖.N 𝔖.F.K} (i : ∀ m, f (γ • m) = f m) : f (γ • x).cone = f x.cone := by
  obtain ⟨u, -, e⟩ := x.det_g (.id _ _)
  rw [apply_cone _ w, apply_cone _ w, mark_sl, i, factor, factor, sl_V, x.volume_eq e, volume_eq (u := u)]
  rwa [sl_g, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, γ.2, map_one, one_mul]

omit w in
theorem cone_mem {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (x : 𝔖.Display S)
    (w : Pair.IsForm .univ (j * (𝔖.m + 1)) (j * ((𝔖.m + 1) * 𝔖.F.p)) f) : (fun s => f (x.map s).cone) ∈ (Affine.spec 𝔖.k 𝔖.F.p S).ring := by
  obtain ⟨n, G, e⟩ := x.regular
  obtain ⟨v, -, m, k⟩ := (Affine.reg_det (A := .spec 𝔖.k 𝔖.F.p S) (G := x.g) fun i j =>
    ⟨n, fun s => 𝔖.point s (G i j), fun l => Affine.mem_spec.2 ⟨0, (G i j).coeff l, by simp⟩, fun s _ => congr($(e s) i j)⟩).exists_part
  replace m := Affine.congr (g := fun s => (x.map s).volume) _ m fun s _ => by
    obtain ⟨u, -, e⟩ := x.det_g s
    rw [k s trivial u e.symm, volume_eq _ (by simpa using e)]
  have d : (fun s => (bar (x.map s).V).det) ∈ (Affine.spec 𝔖.k 𝔖.F.p S).ring := Affine.mem_spec.2 ⟨0, res x.V.1.det, fun s => by
    rw [det_bar, pow_zero, pow_one, ← res_map₀, AlgHom.map_det]; rfl⟩
  exact Affine.congr _ (mul_mem (pow_mem (mul_mem (pow_mem m 𝔖.F.q) (Affine.inv_mem (pow_mem (mul_mem m d) 𝔖.F.p) (by simp [volume_ne_zero, det_bar_ne]))) j)
    (w.regular x.family (by simp))) fun s _ => by simp [apply_cone _ w.weight, factor, div_eq_mul_inv]

end RamanujanBound.Tube.Setup.Display
