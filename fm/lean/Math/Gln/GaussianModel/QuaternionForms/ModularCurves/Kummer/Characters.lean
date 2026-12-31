import Gln.GaussianModel.QuaternionForms.ModularCurves.ModularFunctions.Level
import Gln.GaussianModel.QuaternionForms.ModularCurves.ModularFunctions.QExpansionPrinciple
import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.Convergence

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries MulAction CongruenceSubgroup
open scoped MatrixGroups

variable {N m : ℕ} {χ ψ χ' ψ' : Gamma0 N → ℂ} {w w' f : Fn} {σ τ : ℂ →+* ℂ}

structure Has (χ : Gamma0 N → ℂ) (w : Fn) : Prop where
  ne : w ≠ 0
  eq (γ : Gamma0 N) : γ.1⁻¹ • w = χ γ • w

theorem has_one : Has (1 : Gamma0 N → ℂ) w ↔ w ≠ 0 ∧ ∀ γ ∈ Gamma0 N, γ • w = w :=
  ⟨fun h => ⟨h.ne, fun γ m => by simpa using h.eq ⟨γ, m⟩⁻¹⟩, fun h => ⟨h.1, fun γ => by simpa using h.2 _ γ⁻¹.2⟩⟩

namespace Has

theorem one : Has (1 : Gamma0 N → ℂ) 1 := ⟨one_ne_zero, by simp⟩

theorem mul (h : Has χ w) (k : Has ψ f) : Has (χ * ψ) (w * f) :=
  ⟨mul_ne_zero h.ne k.ne, fun γ => by rw [smul_mul', h.eq, k.eq, smul_mul_smul_comm, Pi.mul_apply]⟩

theorem pow (h : Has χ w) : ∀ n : ℕ, Has (χ ^ n) (w ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

theorem smul (h : Has χ w) {c : ℂ} (n : c ≠ 0) : Has χ (c • w) := ⟨smul_ne_zero n h.ne, fun γ => by rw [smul_comm, h.eq, smul_comm]⟩

theorem eq_iff (h : Has χ w) {γ : Gamma0 N} {c : ℂ} : γ.1⁻¹ • w = c • w ↔ χ γ = c := by rw [h.eq, (smul_left_injective ℂ h.ne).eq_iff]

theorem unique (h : Has χ w) (k : Has ψ w) : χ = ψ := funext fun γ => h.eq_iff.1 (k.eq γ)

def hom (h : Has χ w) : Gamma0 N →* ℂ where
  toFun := χ
  map_one' := h.eq_iff.1 (by simp)
  map_mul' γ δ := h.eq_iff.1 (by rw [Subgroup.coe_mul, mul_inv_rev, mul_smul, h.eq, smul_comm, h.eq, mul_smul])

theorem exists_order (h : Has χ w) : ∃ m ≠ 0, χ ^ m = 1 :=
  ⟨(stabilizer SL(2, ℤ) w).normalCore.index, Subgroup.FiniteIndex.index_ne_zero, funext fun γ => (map_pow h.hom γ _).symm.trans <| h.eq_iff.1 <| by
    rw [Pi.one_apply, one_smul]; exact (stabilizer _ w).inv_mem (Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ _))⟩

theorem fixed (h : Has χ w) (e : χ ^ m = 1) : ∀ γ ∈ Gamma0 N, γ • w ^ m = w ^ m := (has_one.1 (e ▸ h.pow m)).2

end Has

variable [NeZero N]

variable (N) in
theorem exists_level_denominator : ∃ d ≠ 0, ∀ f : Fn, (∀ γ ∈ Gamma0 N, γ • f = f) → d * f ∈ Algebra.adjoin ℂ {jFn, jLevel N} := by
  simpa only [Set.mem_singleton_iff, forall_eq, smul_jLevel] using exists_denominator (Set.finite_singleton (jLevel N))

theorem exAt_mem {R : Subring Ser} (hR : ∀ a, C a ∈ R) {s : Set Fn} (m : f ∈ Algebra.adjoin ℂ s) {γ} (h : ∀ g ∈ s, exAt γ g ∈ R) : exAt γ f ∈ R :=
  Algebra.adjoin_le (S := { R.comap (exAt γ) with algebraMap_mem' c := show exAt γ _ ∈ R from exAt_algebraMap γ c ▸ hR c }) h m

theorem Has.exists_common (h : Has χ w) : ∃ c ≠ 0, ∀ γ (R : Subring Ser), (∀ a, C a ∈ R) → (∀ F ∈ R, der F ∈ R) →
    exAt γ (jLevel N) ∈ R → exAt γ weberGammaTwo ∈ R → exAt γ weberGammaThree ∈ R → ∀ n, exAt γ c * der^[n] (exAt γ w) ∈ R := by
  obtain ⟨m, nm, e⟩ := h.exists_order
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nm
  obtain ⟨d, nd, hd⟩ := exists_denominator (Set.toFinite {jLevel N, weberGammaTwo, weberGammaThree})
  refine ⟨d * w ^ m, mul_ne_zero nd (h.pow m).ne, fun γ R hR dR hθ hx hy n => ?_⟩
  suffices ∀ f, (∀ δ : Gamma0 N, δ.1⁻¹ • weberGammaTwo = weberGammaTwo → δ.1⁻¹ • weberGammaThree = weberGammaThree → δ.1⁻¹ • f = χ δ • f) → ∀ r ∈ R,
      exAt γ (d * w ^ m) * der^[n] (r * exAt γ f) ∈ R by simpa only [one_mul] using this w (fun δ _ _ => h.eq δ) 1 R.one_mem
  induction n with intro f hf r hr
  | zero =>
    rw [Function.iterate_zero_apply, mul_left_comm, ← map_mul, mul_assoc]
    refine mul_mem hr (exAt_mem hR (hd _ fun δ k => ?_) (by simp [hθ, hx, hy, exAt_x_cube γ ▸ pow_mem hx 3]))
    simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, smul_jLevel] at k
    obtain ⟨δ, rfl⟩ : ∃ ε : Gamma0 N, ε.1⁻¹ = δ := ⟨⟨δ, k.1⟩⁻¹, inv_inv δ⟩
    rw [smul_mul', (h.pow m).eq, hf δ k.2.1 k.2.2, smul_mul_smul_comm, ← Pi.mul_apply, ← pow_succ, e, Pi.one_apply, one_smul]
  | succ n ih =>
    obtain ⟨g, hg⟩ := f.exists_der
    have : der (exAt γ f) = C 1728⁻¹ * (2 * exAt γ weberGammaTwo * der (exAt γ weberGammaThree) - 3 * exAt γ weberGammaThree * der (exAt γ weberGammaTwo)) * exAt γ g := by
      have a := der_x γ; have b := der_y γ; have c := hg γ; have d := exAt_x_cube γ; have e := exAt_y_square γ
      rw [map_inv₀, map_ofNat]
      exact mul_left_cancel₀ der_j_ne_zero (by clear * - a b c d e; grind)
    rw [Function.iterate_succ_apply, der_mul, iterate_map_add, mul_add, this, ← mul_assoc r]
    refine add_mem (ih f hf _ (dR _ hr)) (ih g (fun δ a b => ex_injective (mul_left_cancel₀ der_j_ne_zero ?_)) _ (mul_mem hr (mul_mem (hR _)
      (sub_mem (mul_mem (mul_mem (ofNat_mem _ 2) hx) (dR _ hy)) (mul_mem (mul_mem (ofNat_mem _ 3) hy) (dR _ hx))))))
    have p := hg δ.1⁻¹; have q := hg 1
    simp only [exAt_apply, one_smul, a, b, hf δ a b, ex_smul, der_mul, der_C] at p q ⊢
    linear_combination p - C (χ δ) * q

theorem cis_rat_pow_den (b : ℚ) : cis b ^ b.den = 1 := by rw [cis_pow]; exact cis_eq_one.2 ⟨b.num, mod_cast b.den_mul_eq_num⟩

theorem Has.tame (h : Has χ w) (e : χ ^ m = 1) {P : Place} (u : 6 * (m * N) ∣ P.h) : w ∈ P.tame := fun γ => by
  have u6 := dvd_of_mul_right_dvd u
  replace u := dvd_of_mul_left_dvd u
  have vm := P.unit_of_dvd (dvd_of_mul_right_dvd u)
  have gr {f : Fn} (h : ∀ γ ∈ Gamma0 N, γ • f = f) : exAt γ f ∈ grid N := ex_mem_grid.2 <| by
    have := (Gamma_normal N).conj_mem' _ (by simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl : ModularGroup.T ^ N ∈ Gamma N) γ
    simpa only [mul_smul, inv_smul_eq_iff] using! h _ (Gamma0_mem.2 (Gamma_mem.1 this).2.2.1)
  have hθ : exAt γ (jLevel N) ∈ P.bdd := ⟨1, grid_mono (gr fun _ => smul_jLevel.2) (dvd_of_mul_left_dvd u), fun α => by
    obtain ⟨a, p, b, e, -⟩ := exAt_jLevel (N := N) γ
    rw [e, coeff_scale, coeff_rot, map_mul, ← Rat.cast_mul, val_of_pow _ (Rat.den_ne_zero _) (cis_rat_pow_den _), one_mul]
    exact (P.le_j u6).le _⟩
  obtain ⟨d, nd, hd⟩ := exists_level_denominator N
  have bd (f h) : exAt γ (d * f) ∈ P.bdd := exAt_mem P.C_mem (hd f h) (by simpa using ⟨⟨1, P.le_j u6⟩, hθ⟩)
  obtain ⟨c, nc, hc⟩ := h.exists_common
  exact P.mem_bdd_of_pow (b := exAt γ d) (grid_mono (grid_of_pow (by rintro rfl; simp at vm) (map_pow (exAt γ) w m ▸ gr (h.fixed e))) u) vm
    (by simpa using bd 1 (by simp)) (by simpa) (by simpa using bd _ (h.fixed e)) (by simpa) <| hc γ _ P.C_mem (fun _ ⟨r, l⟩ => ⟨r, l.der⟩) hθ
    ⟨1, P.le_root u6 (e := 3) (c := 0) (by decide) (by simp [exAt_x_cube])⟩ ⟨1, P.le_root u6 (c := 1728) (by decide) (exAt_y_square γ)⟩

theorem map_jLevel (σ : ℂ →+* ℂ) : mapCoeff σ (ex (jLevel N)) = ex (jLevel N) := by
  ext; rw [ex_jLevel, coeff_mapCoeff, coeff_scale, ← coeff_mapCoeff, map_j]

theorem exists_conj_of_adjoin (σ : ℂ →+* ℂ) (m : f ∈ Algebra.adjoin ℂ {jFn, jLevel N}) :
    ∃ g, ex g = mapCoeff σ (ex f) ∧ ∀ γ ∈ Gamma0 N, γ • g = g := by
  induction m using Algebra.adjoin_induction with
  | mem f m => obtain rfl | rfl := m; exacts [⟨jFn, (map_j σ).symm, fun γ _ => smul_j γ⟩, ⟨_, (map_jLevel σ).symm, fun _ => smul_jLevel.2⟩]
  | algebraMap c => exact ⟨algebraMap ℂ Fn (σ c), by rw [ex_algebraMap, ex_algebraMap, mapCoeff_C], fun _ _ => rfl⟩
  | add _ _ _ _ h k => obtain ⟨f, a, b⟩ := h; obtain ⟨g, c, d⟩ := k; exact ⟨f + g, by simp [a, c], fun γ m => by rw [smul_add, b γ m, d γ m]⟩
  | mul _ _ _ _ h k => obtain ⟨f, a, b⟩ := h; obtain ⟨g, c, d⟩ := k; exact ⟨f * g, by simp [a, c], fun γ m => by rw [smul_mul', b γ m, d γ m]⟩

theorem fixed_of_conj (h : ∀ γ ∈ Gamma0 N, γ • w = w) (e : ex w' = mapCoeff σ (ex w)) : ∀ γ ∈ Gamma0 N, γ • w' = w' := fun γ m => by
  obtain ⟨d, nd, hd⟩ := exists_level_denominator N
  obtain ⟨a, ea, ha⟩ := exists_conj_of_adjoin σ (hd w h)
  obtain ⟨b, eb, hb⟩ := exists_conj_of_adjoin σ (hd 1 (by simp))
  obtain rfl : a = b * w' := ex_injective (by simp [ea, eb, e])
  exact mul_left_cancel₀ (mt (ex_eq_zero (f := b)).2 (by simpa [eb])) (by rw [← ha γ m, smul_mul', hb γ m])

theorem Has.exists_conj (h : Has χ w) (σ : ℂ →+* ℂ) : ∃ (χ' : Gamma0 N → ℂ) (w' : Fn), Has χ' w' ∧ ex w' = mapCoeff σ (ex w) := by
  obtain ⟨c, nc, hc⟩ := h.exists_common
  have root {z : Fn} {e} (n : e ≠ 0) (h : mapCoeff σ (exAt 1 z ^ e) = exAt 1 z ^ e) : mapCoeff σ (exAt 1 z) ∈ convergent := by
    obtain ⟨ζ, -, e⟩ := exists_of_pow_eq C n ((map_pow _ _ _).symm.trans h)
    exact e ▸ mul_mem ⟨_, expands_C ζ⟩ ⟨_, Fn.expands _⟩
  have := hc 1 (convergent.comap (mapCoeff σ)) (fun a => ⟨_, (mapCoeff_C (Γ := ℚ) σ (a := a)).symm ▸ expands_C (σ a)⟩)
    (fun F ⟨f, h⟩ => ⟨_, (by ext; simp : der (mapCoeff σ F) = mapCoeff σ (der F)) ▸ h.holomorphic.2⟩)
    ⟨jLevel N, by simpa [map_jLevel] using Fn.expands _⟩ (root three_ne_zero (by rw [exAt_x_cube, map_j]))
    (root two_ne_zero (by rw [exAt_y_square, map_sub, map_j, map_ofNat]))
  have gr (f : Fn) : ∃ h > 0, mapCoeff σ (ex f) ∈ grid h := f.exists_period.imp fun h k =>
    ⟨k.1, grid_of_support (ex_mem_grid.2 (k.2 1)) (by simp)⟩
  obtain ⟨i, pi, gi⟩ := gr w; obtain ⟨j, pj, gj⟩ := gr c
  obtain ⟨g, hg⟩ := convergent_of_der (mul_pos pi pj).ne' (grid_mono gi (by simp)) (grid_mono gj (by simp)) (by simpa) fun n => by
    rw [show der^[n] (mapCoeff σ (ex w)) = mapCoeff σ (der^[n] (ex w)) by ext; simp [coeff_iterate_der]]
    simpa using this n
  obtain ⟨m, nm, e⟩ := h.exists_order
  obtain ⟨d, nd, hd⟩ := exists_level_denominator N
  obtain ⟨a, ea, -⟩ := exists_conj_of_adjoin σ (hd _ (h.fixed e))
  obtain ⟨b, eb, -⟩ := exists_conj_of_adjoin σ (hd 1 (by simp))
  obtain ⟨w', k⟩ : ∃ w', ex w' = mapCoeff σ (ex w) := ⟨.mk g (isModular_of_eq hg.holomorphic.1 (mt (ex_eq_zero (f := b)).2 (by simpa [eb])) nm (a := a)
    (congrFun ((b.expands.mul (hg.pow m)).eq (by simpa [ea, eb] using a.expands)))), (Fn.expands _).unique hg⟩
  choose χ' _ q using fun γ : Gamma0 N => exists_of_pow_eq (algebraMap ℂ Fn) nm
    ((smul_pow' _ w' m).symm.trans (fixed_of_conj (σ := σ) (h.fixed e) (by simp [k]) _ γ⁻¹.2))
  exact ⟨χ', w', ⟨mt ex_eq_zero.2 (by simpa [k] using h.ne), fun γ => (q γ).trans (Algebra.smul_def _ _).symm⟩, k⟩

def Conj (σ : ℂ →+* ℂ) (χ χ' : Gamma0 N → ℂ) : Prop := ∃ w w', Has χ w ∧ Has χ' w' ∧ ex w' = mapCoeff σ (ex w)

namespace Conj

omit [NeZero N] in
theorem mul (h : Conj σ χ χ') (k : Conj σ ψ ψ') : Conj σ (χ * ψ) (χ' * ψ') :=
  let ⟨_, _, a, b, c⟩ := h; let ⟨_, _, d, e, f⟩ := k; ⟨_, _, a.mul d, b.mul e, by simp [c, f]⟩

omit [NeZero N] in
theorem pow (h : Conj σ χ χ') (n : ℕ) : Conj σ (χ ^ n) (χ' ^ n) := let ⟨_, _, a, b, c⟩ := h; ⟨_, _, a.pow n, b.pow n, by simp [c]⟩

theorem eq_one (h : Conj σ χ χ') (e : χ = 1) : χ' = 1 :=
  let ⟨_, _, a, b, c⟩ := h; b.unique (has_one.2 ⟨b.ne, fixed_of_conj (has_one.1 (e ▸ a)).2 c⟩)

theorem unique (h : Conj σ χ χ') (k : Conj σ χ ψ') : χ' = ψ' := by
  have ⟨_, _, a, _⟩ := h
  obtain ⟨m, nm, e⟩ := a.exists_order
  rw [← pow_sub_one_mul nm] at e
  exact inv_unique (((h.pow _).mul h).eq_one e) (((h.pow _).mul k).eq_one e)

theorem exists_has (h : Conj σ χ χ') (k : Has χ w) : ∃ w', Has χ' w' ∧ ex w' = mapCoeff σ (ex w) :=
  let ⟨_, w', a, e⟩ := k.exists_conj σ; ⟨w', h.unique ⟨_, _, k, a, e⟩ ▸ a, e⟩

theorem trans (h : Conj σ χ χ') (k : Conj τ χ' ψ) : Conj (τ.comp σ) χ ψ :=
  let ⟨_, _, a, b, c⟩ := h; let ⟨_, d, e⟩ := k.exists_has b; ⟨_, _, a, d, by rw [e, c]; rfl⟩

end Conj
end QuaternionForms.Modular
