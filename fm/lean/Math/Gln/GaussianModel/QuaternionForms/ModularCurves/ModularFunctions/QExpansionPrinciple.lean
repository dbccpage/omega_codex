import Gln.GaussianModel.QuaternionForms.ModularCurves.ModularFunctions.LevelOne
import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.DividedDerivatives

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries MulAction Finset Filter
open scoped MatrixGroups NNReal Nat

def Fn.translates (f : Fn) : Finset Fn := f.finite_orbit.toFinset

theorem Fn.mem_translates {f g : Fn} : g ∈ f.translates ↔ ∃ γ : SL(2, ℤ), γ • f = g := Set.Finite.mem_toFinset _

@[to_additive] theorem Fn.prod_translates {M : Type*} [CommMonoid M] (f : Fn) (u : Fn → M) (γ : SL(2, ℤ)) :
    ∏ g ∈ f.translates, u (γ • g) = ∏ g ∈ f.translates, u g :=
  prod_equiv (toPerm γ) (fun g => by simp only [Fn.translates, Set.Finite.mem_toFinset, toPerm_apply, ← orbit_eq_iff, orbit_smul]) fun _ _ => rfl

theorem exAt_x_cube (γ) : exAt γ weberGammaTwo ^ 3 = jSer := by rw [← map_pow, x_cube, exAt_j]

theorem exAt_y_square (γ) : exAt γ weberGammaThree ^ 2 = jSer - 1728 := by rw [← map_pow, y_square, map_sub, exAt_j, map_ofNat]

theorem der_of_pow {z : Ser} {e c : ℕ} (h : z ^ e = jSer - c) : der jSer = e * z ^ (e - 1) * der z := by
  simpa [h, Polynomial.derivative_X_pow] using der_eval (.X ^ e + c) z

theorem der_x (γ) : der jSer = 3 * exAt γ weberGammaTwo ^ 2 * der (exAt γ weberGammaTwo) := der_of_pow (e := 3) (c := 0) (by simp [exAt_x_cube])

theorem der_y (γ) : der jSer = 2 * exAt γ weberGammaThree * der (exAt γ weberGammaThree) := by simpa using der_of_pow (c := 1728) (exAt_y_square γ)

namespace Place
variable (P : Place) {F : Ser} {f : Fn} {r : ℝ≥0}

def tame : Subalgebra ℂ Fn where
  carrier := {f | ∀ γ, exAt γ f ∈ P.bdd}
  mul_mem' h k γ := by rw [map_mul]; exact mul_mem (h γ) (k γ)
  add_mem' h k γ := by rw [map_add]; exact add_mem (h γ) (k γ)
  algebraMap_mem' c γ := by rw [exAt_algebraMap]; exact P.C_mem c

variable {P}

theorem exists_cofactor (h : f ∈ P.tame) (n : f ≠ 0) : ∃ g ∈ P.tame, g ≠ 0 ∧ ∃ Q : Polynomial ℂ, ∀ γ, exAt γ f * exAt γ g = Q.eval₂ C jSer := by
  classical
  obtain ⟨Q, e⟩ := Fn.exists_polynomial (f := ∏ g ∈ f.translates, g) fun γ => by rw [smul_prod']; exact f.prod_translates id γ
  refine ⟨∏ g ∈ f.translates.erase f, g, prod_mem fun g m => ?_, prod_ne_zero_iff.2 fun g m => ?_, Q, fun γ => ?_⟩
  · obtain ⟨δ, rfl⟩ := Fn.mem_translates.1 (mem_of_mem_erase m)
    exact fun γ => by rw [exAt_apply, ← mul_smul]; exact h _
  · obtain ⟨δ, rfl⟩ := Fn.mem_translates.1 (mem_of_mem_erase m)
    exact (smul_ne_zero_iff_ne δ).2 n
  · rw [← map_mul, mul_prod_erase _ (fun g => g) (Fn.mem_translates.2 ⟨1, one_smul _ _⟩), e, exAt_aeval, exAt_j]

theorem eq_zero_of_le (l : r < 1) (h : ∀ n : ℕ, P.GaussNormLe₂ (r ^ (n + 1)) F) : F = 0 := by
  ext α
  simpa using ge_of_tendsto' ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l).comp (tendsto_add_atTop_nat 1)) fun n => (h n).le α

variable (u : 6 ∣ P.h)
include u

theorem exists_monic (Q : Polynomial ℂ) : ∃ (a : ℂ) (M : Polynomial ℂ), M.Monic ∧ P.GaussNormLe₂ 1 (M.eval₂ C jSer) ∧
    ∃ r < 1, P.GaussNormLe₂ (P.v a * r) (Q.eval₂ C jSer - C a * M.eval₂ C jSer) ∧ M.natDegree ≤ Q.natDegree := by
  rw [Q.eval₂_eq_sum_range]
  induction Q.natDegree with
  | zero => exact ⟨Q.coeff 0, 1, by simp, by simpa using P.le_one, 0, one_pos, by simpa [-C_apply] using P.le_zero⟩
  | succ n ih =>
    obtain ⟨a, M, m, i, r, l, h, d⟩ := ih
    have j : P.GaussNormLe₂ 1 (jSer ^ (n + 1)) := P.int.pow_mem (P.le_j u) _
    rw [sum_range_succ]
    generalize Q.coeff (n + 1) = b
    obtain k | k := lt_or_ge (P.v b) (P.v a)
    · refine ⟨a, M, m, i, r ⊔ P.v b / P.v a, max_lt l ((div_lt_one k.pos).2 k), ?_, by omega⟩
      rw [add_sub_right_comm, mul_max, mul_div_cancel₀ _ k.pos.ne']
      exact (h.mono le_sup_left).add (((P.le_C b).mul j).mono ((mul_one _).trans_le le_sup_right))
    have d' := (Polynomial.natDegree_C_mul_le (a / b) M).trans d
    refine ⟨b, .X ^ (n + 1) + .C (a / b) * M, Polynomial.monic_X_pow_add (n := n + 1) (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le d'))),
      ?_, r, l, ?_, Polynomial.natDegree_add_le_of_degree_le (by simp) (by omega)⟩ <;>
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    · exact j.add (.smul ((P.le_C _).mono (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le)) i)
    · rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel_of_imp' (by rintro rfl; simpa using k)]
      convert h.mono (mul_le_mul_left k r) using 1; ring

theorem polynomial_attained (Q : Polynomial ℂ) : ∃ n : ℕ, P.GaussNormLe₂ (P.v ((Q.eval₂ C jSer).coeff (-n))) (Q.eval₂ C jSer) := by
  obtain ⟨a, M, m, i, r, l, h, -⟩ := exists_monic u Q
  have k := (h.mono (mul_le_mul_right l.le _)).add ((P.le_C a).mul i)
  rw [sub_add_cancel, mul_one] at k
  refine ⟨M.natDegree, k.mono (le_of_not_gt fun n => ?_)⟩
  have := h.le (-M.natDegree)
  rw [coeff_sub, coeff_C_mul, (lead_eval M).eq, m.leadingCoeff, mul_one, P.v.map_sub_eq_of_lt_right n] at this
  exact this.not_gt (mul_lt_of_lt_one_right n.pos l)

theorem attained (h : f ∈ P.tame) (γ) : ∃ α, P.GaussNormLe₂ (P.v ((exAt γ f).coeff α)) (exAt γ f) := by
  obtain rfl | n := eq_or_ne f 0; · exact ⟨0, by simpa using P.le_zero⟩
  obtain ⟨g, k, m, Q, e⟩ := exists_cofactor h n
  obtain ⟨i, a⟩ := polynomial_attained u Q
  exact attained_of_mul (h γ) (k γ) (by simp [n, m]) (e γ ▸ a)

theorem polynomial_closed (l : r < 1) (h : ∀ n : ℕ, ∃ Q : Polynomial ℂ, P.GaussNormLe₂ (r ^ (n + 1)) (Q.eval₂ C jSer - F)) :
    ∃ Q : Polynomial ℂ, F = Q.eval₂ C jSer := (exists_polar F).imp fun Q e => sub_eq_zero.1 <| eq_zero_of_le (P := P) l fun n => by
  obtain ⟨R, h⟩ := h n
  obtain ⟨i, a⟩ := polynomial_attained u (R - Q)
  simp only [Polynomial.eval₂_sub, coeff_sub, sub_eq_zero] at a e
  simpa using (a.mono (by rw [← e, ← coeff_sub]; exact h.le _)).sub h

theorem connected (l : r < 1) (h : ∀ γ, P.GaussNormLe₂ r (exAt γ f - 1) ∨ P.GaussNormLe₂ r (exAt γ f)) {δ} (k : P.GaussNormLe₂ r (exAt δ f - 1)) (γ) : P.GaussNormLe₂ r (exAt γ f - 1) := by
  classical
  let c (g : Fn) : ℕ := if P.GaussNormLe₂ r (ex g - 1) then 1 else 0
  let N (g : Fn) := 3 * g ^ 2 - 2 * g ^ 3
  have sN (γ : SL(2, ℤ)) (n g) : γ • N^[n] g = N^[n] (γ • g) :=
    Function.Commute.iterate_right (f := MulSemiringAction.toRingHom _ Fn γ) (g := N) (fun g => by simp only [N, map_sub, map_mul, map_pow, map_ofNat]) n g
  have int {n g} (h : P.GaussNormLe₂ (r ^ (n + 1)) (ex (N^[n] g) - c g)) : ex (N^[n] g) ∈ P.int :=
    sub_add_cancel (ex _) _ ▸ P.int.add_mem (h.mono (pow_le_one' l.le _)) (natCast_mem _ (c g))
  have near (n) {g} (m : g ∈ f.translates) : P.GaussNormLe₂ (r ^ (n + 1)) (ex (N^[n] g) - c g) := by
    induction n with
    | zero =>
      obtain ⟨γ, rfl⟩ := Fn.mem_translates.1 m
      simp only [c]; split
      exacts [by simpa, by simpa [exAt_apply] using (h γ).resolve_left ‹_›]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      convert GaussNormLe₂.smul (P.int.sub_mem (sub_mem (ofNat_mem _ 3) (mul_mem (ofNat_mem _ 2) (int ih))) (natCast_mem _ (4 * c g)))
        (ih.mul (ih.mono (pow_le_of_le_one zero_le l.le n.succ_ne_zero))) using 1
      generalize N^[n] g = a
      simp only [N, c, map_sub, map_mul, map_pow, map_ofNat]; split <;> push_cast <;> ring
  have fixed (k) (γ : SL(2, ℤ)) : ∑ g ∈ f.translates, c g * ex (N^[k] (γ • g)) = ∑ g ∈ f.translates, c g * ex (N^[k] g) := by
    obtain ⟨Q, e⟩ := polynomial_closed u (F := ex (∑ g ∈ f.translates, c g • N^[k] g)) l fun n => by
      refine (Fn.exists_polynomial (f := ∑ g ∈ f.translates, N^[k] g * N^[n] g) fun γ => ?_).imp fun Q e => ?_
      · simp only [smul_sum, smul_mul', sN]; exact f.sum_translates (fun g => N^[k] g * N^[n] g) γ
      rw [jSer, ← ex_aeval, ← e, map_sum, map_sum, ← sum_sub_distrib]
      exact .sum fun g m => by convert GaussNormLe₂.smul (int (near k m)) (near n m) using 1; simp; ring
    rw [jSer, ← ex_aeval] at e
    have := smul_aeval γ jFn Q
    rw [smul_j, ← ex_injective e] at this
    simp only [smul_sum, smul_comm γ, sN] at this
    simpa using congrArg ex this
  have := eq_zero_of_le (P := P) (F := ∑ g ∈ f.translates, c g * c ((γ * δ⁻¹) • g) - ∑ g ∈ f.translates, c g * c g) l fun n => by
    convert GaussNormLe₂.sum (t := f.translates) fun g m => GaussNormLe₂.smul (natCast_mem P.int (c g)) ((near n m).sub (near n (g := (γ * δ⁻¹) • g) (by
      obtain ⟨ε, rfl⟩ := Fn.mem_translates.1 m; exact Fn.mem_translates.2 ⟨_, mul_smul _ _ _⟩))) using 1
    simp only [mul_sub, sum_sub_distrib, fixed]; push_cast; ring
  have := (sum_eq_sum_iff_of_le fun g _ => by simp only [c]; split_ifs <;> simp).1 (Nat.cast_injective (sub_eq_zero.1 this)) (δ • f)
    (Fn.mem_translates.2 ⟨_, rfl⟩)
  rw [exAt_apply] at k ⊢
  simpa [c, k, mul_smul] using this

theorem le_root {e c : ℕ} (he : e ∣ 6) (h : F ^ e = jSer - c) : P.GaussNormLe₂ 1 F := by
  have ne : e ≠ 0 := by rintro rfl; simp at he
  have l : Lead (F ^ e) (-1) 1 := by simpa [h] using lead_j.sub ((lead_C (c : ℂ)).mono (by norm_num))
  have v := val_of_pow P.v ne (((lead_order F).pow e).unique l (pow_ne_zero _ (leadingCoeff_ne_zero.2 (ne_zero_pow ne (l.ne_zero one_ne_zero)))) one_ne_zero).2
  exact le_of_pow (grid_mono (grid_of_pow (h := 1) ne (h ▸ sub_mem (ex_mem_grid.2 (smul_j _)) (natCast_mem _ c))) (by simpa using he.trans u))
    (lead_order F) (lead_C 1) v (map_one _) (P.unit_of_dvd (he.trans u)) P.le_one (P.le_one.smul (h ▸ (P.le_j u).sub (natCast_mem P.int c)))

theorem exists_derivative {z s : Fn} {e c : ℕ} (he : e ∣ 6) (hz : z ^ e = jFn - c)
    (hs : ∀ f, ∃ g, ∀ γ, der (exAt γ z) * exAt γ g = exAt γ s * der (exAt γ f)) {M : Polynomial ℂ} (m : M.Monic) {a : SL(2, ℤ) → ℂ}
    (h : ∀ γ, P.GaussNormLe₂ r (exAt γ f - C (a γ) * M.eval₂ C jSer)) :
    ∃ (n : ℕ) (g : Fn), ∀ γ, P.GaussNormLe₂ 1 (exAt γ z) ∧ ∃ E, P.GaussNormLe₂ r E ∧ exAt γ g = exAt γ s ^ n * (E + C (a γ)) := by
  have ne : e ≠ 0 := by rintro rfl; simp at he
  replace hz (γ) : exAt γ z ^ e = jSer - c := by rw [← map_pow, hz]; simp
  have nz (γ) : der (exAt γ z) ≠ 0 := right_ne_zero_of_mul (der_of_pow (hz γ) ▸ der_j_ne_zero)
  have it (n : ℕ) : ∃ (k : ℕ) (g : Fn), ∀ γ, exAt γ g = exAt γ s ^ (k + 1) * (derBy (exAt γ z))^[n] (exAt γ f) := by
    induction n with
    | zero => exact ⟨0, s * f, by simp⟩
    | succ n ih =>
      obtain ⟨k, g, e⟩ := ih
      obtain ⟨g', a⟩ := hs g; obtain ⟨s', b⟩ := hs s
      refine ⟨k + 2, s * g' - (k + 1) * g * s', fun γ => ?_⟩
      have d := der_eval (.X ^ (k + 1)) (exAt γ s)
      simp [Polynomial.derivative_X_pow] at d
      specialize a γ
      rw [e, der_mul, d] at a
      rw [Function.iterate_succ_apply', derBy, ← mul_div_assoc, eq_div_iff (nz γ)]
      simp only [map_sub, map_mul, map_add, map_natCast, map_one, e]
      linear_combination exAt γ s * a - (k + 1) * exAt γ s ^ (k + 1) * (derBy (exAt γ z))^[n] (exAt γ f) * b γ
  obtain ⟨R, mR, eR⟩ : ∃ R : Polynomial ℂ, R.Monic ∧ ∀ γ, R.eval₂ C (exAt γ z) = M.eval₂ C jSer :=
    ⟨_, m.comp (Polynomial.monic_X_pow_add_C (c : ℂ) ne) (by rwa [Polynomial.natDegree_X_pow_add_C]), fun γ => by simp [Polynomial.eval₂_comp, hz]⟩
  obtain ⟨k, g, eg⟩ := it R.natDegree
  refine ⟨k + 1, (R.natDegree ! : ℂ)⁻¹ • g, fun γ => ?_⟩
  specialize hz γ; specialize nz γ; specialize eR γ; specialize eg γ
  generalize exAt γ z = Z at *
  have lZ := le_root u he hz
  have iZ : P.GaussNormLe₂ 1 (der Z)⁻¹ := by
    convert GaussNormLe₂.smul (P.int.mul_mem (natCast_mem _ e) (P.int.pow_mem lZ (e - 1))) ((P.le_j u).der.inv (lead_j.tw _) (by simp)) using 1
    rw [eq_mul_inv_iff_mul_eq₀ der_j_ne_zero, der_of_pow hz]; field_simp
  refine ⟨lZ, _, GaussNormLe₂.derBy lZ nz iZ (h γ) R.natDegree, ?_⟩
  have sub (n F G) : (derBy Z)^[n] (F - C (a γ) * G) = (derBy Z)^[n] F - C (a γ) * (derBy Z)^[n] G :=
    Function.Semiconj₂.iterate (op := fun F G => F - C (a γ) * G) (fun F G => by simp only [derBy, map_sub, der_mul, der_C]; ring) n F G
  have top : Polynomial.derivative^[R.natDegree] R = .C (R.natDegree ! : ℂ) := by
    rw [Polynomial.eq_C_of_natDegree_le_zero ((R.natDegree_iterate_derivative R.natDegree).trans (by simp))]
    simp [Polynomial.coeff_iterate_derivative, Nat.descFactorial_self, mR.leadingCoeff]
  have : (R.natDegree ! : Ser) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [sub, ← eR, derBy_eval nz, top, Polynomial.eval₂_C, exAt_smul, eg, map_inv₀, map_natCast]
  field_simp; ring

theorem exists_near {M : Polynomial ℂ} (m : M.Monic) {a : SL(2, ℤ) → ℂ} (h : ∀ γ, P.GaussNormLe₂ r (exAt γ f - C (a γ) * M.eval₂ C jSer)) :
    ∃ g : Fn, ∀ γ, P.GaussNormLe₂ r (exAt γ g - C (a γ)) := by
  obtain ⟨n, g, hg⟩ := exists_derivative u (z := weberGammaTwo) (s := weberGammaThree) (e := 3) (c := 0) (by decide) (by simp [x_cube]) (fun f =>
    let ⟨g, e⟩ := f.exists_der; ⟨3 * g, fun γ => by
      have := der_j_ne_zero; have := der_x γ; have := e γ; rw [map_mul, map_ofNat]; clear h; grind⟩) m h
  obtain ⟨n', g', hg'⟩ := exists_derivative u (z := weberGammaThree) (s := weberGammaTwo ^ 2) (e := 2) (c := 1728) (by decide) y_square (fun f =>
    let ⟨g, e⟩ := f.exists_der; ⟨2 * g, fun γ => by
      have := der_j_ne_zero; have := der_y γ; have := e γ; rw [map_mul, map_ofNat, map_pow]; clear h hg; grind⟩) m h
  let S := ⨅ γ, P.int.comap (exAt γ)
  let x : S := ⟨weberGammaTwo, Subring.mem_iInf.2 fun γ => (hg γ).1⟩
  let y : S := ⟨weberGammaThree, Subring.mem_iInf.2 fun γ => (hg' γ).1⟩
  let c : S := ⟨algebraMap ℂ Fn 6⁻¹, Subring.mem_iInf.2 fun γ => Subring.mem_comap.2 <| by
    rw [exAt_algebraMap]; exact (P.le_C _).mono (by simp [show P.v 6 = 1 from P.unit_of_dvd u])⟩
  have hc : c * 6 = 1 := Subtype.ext (Fn.ext fun _ => show (6⁻¹ * 6 : ℂ) = 1 by simp)
  have hy : y ^ 2 = x ^ 3 - 1728 := Subtype.ext (x_cube ▸ y_square :)
  obtain ⟨b, b', e⟩ := IsCoprime.pow (x := y) (y := x ^ 2) (m := n) (n := n')
    ⟨-27 * c ^ 6 * y, 27 * c ^ 6 * x, by linear_combination -27 * c ^ 6 * hy + congr($hc ^ 6)⟩
  refine ⟨b * g + b' * g', fun γ => ?_⟩
  obtain ⟨-, E, l, k⟩ := hg γ; obtain ⟨-, E', l', k'⟩ := hg' γ
  convert (GaussNormLe₂.smul (Subring.mem_iInf.1 (b * y ^ n).2 γ) l).add (GaussNormLe₂.smul (Subring.mem_iInf.1 (b' * (x ^ 2) ^ n').2 γ) l') using 1
  replace e := congrArg (exAt γ ·.1) e
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_one, map_add, map_mul, map_pow, map_one, k, k', x, y] at e ⊢
  linear_combination C (a γ) * e

theorem not_separated (h : f ∈ P.tame) (l : r < 1) (k : ∀ γ, P.norm (exAt γ f) ≤ r ∨ r * P.norm (exAt γ f) = 1) {δ}
    (small : P.norm (exAt δ f) ≤ r) (γ) : P.norm (exAt γ f) ≤ r := by
  classical
  have one {γ} (k : P.norm (exAt γ f) ≤ r) : P.norm (exAt γ (1 + f)) = 1 := by
    rw [map_add, map_one]; exact P.val.map_one_add_of_lt (x := ⟨_, h γ⟩) (k.trans_lt l)
  have h' := add_mem (one_mem _) h
  have n : 1 + f ≠ 0 := fun e => by simpa [e, norm] using one small
  obtain ⟨g, hg, ng, Q, e⟩ := exists_cofactor h' n
  obtain ⟨a, M, m, i, s, ls, d, -⟩ := exists_monic u Q
  have na : a ≠ 0 := by
    rintro rfl
    have : Q.eval₂ C jSer = 0 := eq_zero_of_le (P := P) one_pos fun _ => by simpa using d
    simp [← e δ, n, ng, -map_add] at this
  replace d (γ) : P.GaussNormLe₂ s (exAt γ (1 + f) * exAt γ (a⁻¹ • g) - M.eval₂ C jSer) := by
    convert (P.le_C a⁻¹).mul d using 1
    · simp [na]
    · rw [exAt_smul, mul_left_comm, e, mul_sub, map_inv₀, inv_mul_cancel_left₀ (C_ne_zero na)]
  replace hg := P.tame.smul_mem hg a⁻¹
  generalize a⁻¹ • g = g at d hg
  have le (γ) : P.norm (exAt γ (1 + f)) * P.norm (exAt γ g) ≤ 1 := by
    rw [← norm_mul (h' γ) (hg γ)]; simpa only [sub_add_cancel] using (((d γ).mono ls.le).add i).norm_le
  obtain ⟨b, hb⟩ := exists_near u (f := g) (r := r ⊔ s) m (a := fun γ => if P.norm (exAt γ f) ≤ r then 1 else 0) fun γ => by
    specialize le γ
    split_ifs with c
    · rw [one c, one_mul] at le
      convert ((d γ).mono le_sup_right).sub (((le_norm (hg γ)).mono le).smul ((le_norm (h γ)).mono (c.trans le_sup_left))) using 1
      simp only [map_add, map_one]; ring
    · have k := (k γ).resolve_left c
      rw [map_add, map_one, show P.norm (1 + exAt γ f) = P.norm (exAt γ f) from P.val.map_add_eq_of_lt_right (x := 1) (y := ⟨_, h γ⟩) <| by
        rw [map_one]; exact lt_of_not_ge fun n => k.not_lt (mul_lt_one_of_lt_of_le l n)] at le
      simpa using (le_norm (hg γ)).mono (le_sup_of_le_left (b := s) (by simpa [← mul_assoc, k] using mul_le_mul_right le r))
  by_contra c
  have := (hb γ).sub (connected u (f := b) (max_lt l ls) (fun γ => by specialize hb γ; split_ifs at hb <;> simp at hb <;> simp [hb]) (δ := δ)
    (by simpa [small] using hb δ) γ)
  exact (max_lt l ls).not_ge (by simpa [c] using this.le 0)

theorem norm_exAt_le (h : f ∈ P.tame) (γ δ) : P.norm (exAt γ f) ≤ P.norm (exAt δ f) := by
  have fin (p : SL(2, ℤ) → Prop) (k : p δ) : ∃ γ, p γ ∧ ∀ ε, p ε → P.norm (exAt ε f) ≤ P.norm (exAt γ f) := by
    obtain ⟨_, ⟨γ, a, rfl⟩, m⟩ := Set.exists_max_image ((· • f) '' {γ | p γ}) (P.norm <| ex ·) (f.finite_orbit.subset (Set.image_subset_range _ _)) ⟨_, δ, k, rfl⟩
    exact ⟨γ, a, fun ε k => m _ ⟨ε, k, rfl⟩⟩
  have value (γ) : ∃ c, P.norm (exAt γ f) = P.v c := let ⟨α, a⟩ := attained u h γ; ⟨_, a.norm_le.antisymm ((le_norm (h γ)).le α)⟩
  by_contra! l
  obtain ⟨a, -, ma⟩ := fin (fun _ => True) trivial
  obtain ⟨b, lb, mb⟩ := fin (fun ε => P.norm (exAt ε f) < P.norm (exAt a f)) (l.trans_le (ma _ trivial))
  have pb := norm_pos (h b) (mt exAt_eq_zero.1 (by rintro rfl; simp at l))
  obtain ⟨x, hx⟩ := value a; obtain ⟨y, hy⟩ := value b
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (x * y)⁻¹ two_pos
  have e : P.v c * P.norm (exAt b f) * (P.v c * P.norm (exAt a f)) = 1 := by
    have := pb.trans lb
    rw [mul_mul_mul_comm, ← sq, ← map_pow, hc, map_inv₀, map_mul, ← hx, ← hy]; field_simp
  have lt := mul_lt_mul_of_pos_left lb (show 0 < P.v c from pos_of_ne_zero fun z => by simp [z] at e)
  have s (γ) : P.norm (exAt γ (c • f)) = P.v c * P.norm (exAt γ f) := by rw [exAt_smul, norm_mul (P.C_mem c) (h γ), norm_C]
  refine lt.not_ge (s a ▸ not_separated u (P.tame.smul_mem h c) (lt_of_not_ge fun n => e.not_gt (one_lt_mul n (n.trans_lt lt))) (fun ε => ?_) (s b).le a)
  rw [s]
  exact (ma ε trivial).lt_or_eq.imp (fun k => mul_le_mul_right (mb ε k) _) fun k => by rwa [k]

end Place
end QuaternionForms.Modular
