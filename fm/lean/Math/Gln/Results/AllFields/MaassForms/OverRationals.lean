import Gln.Results.AllFields.MaassForms.HolomorphicCuspForms
import Gln.Results.AllFields.MaassForms.RationalFractionalIdeals

set_option autoImplicit false

open NumberField Filter Complex Function CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Classical MatrixGroups Topology ContDiff nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Half
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (InfiniteAdeleSpace)
open FlathDecomposition (RealPlace)
open FractionalIdeal (absNorm spanSingleton)
open GeneralLinearForms.MainStatements₂.Classical2 (nm)

variable {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {f : ℍ → ℂ}

theorem family_one : family f 1 = fam f 1 := by rw [family_eq, norm_one]

theorem forth [NeZero N] (h : IsMaassForm k χ μ f) : IsForm (Ideal.span {(N : 𝓞 ℚ)}) (onIdeals χ) (fun _ => k) (fun _ => μ) (family f) := by
  have m := modular_iff.1 h.modular
  refine ⟨⟨mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (NeZero.ne N)), fun v d => ?_⟩, fun 𝔞 => ?_, law m⟩
  · have d := map_dvd Ideal.absNorm d
    rw [norm_nat] at d
    exact χ.map_nonunit (a := (Ideal.absNorm v.asIdeal : ℕ)) fun u => v.isPrime.ne_top
      (Ideal.absNorm_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd ((ZMod.isUnit_iff_coprime _ N).1 u) d))
  have l := level m 𝔞
  have pos := norm_pos 𝔞
  obtain ⟨C, n, b⟩ := bound h
  rw [family_eq] at l ⊢
  refine ⟨fun p u => ite_eq_right u, (smooth_iff pos).2 h.smooth, fun w p u => ?_, fun w => (no_complex w).elim, l, ⟨_, n, fam_growth pos b⟩, cusp h pos⟩
  obtain rfl := eq_w₀ w
  obtain ⟨z, e⟩ := exists_point pos u
  rw [(fam_apply pos e).2.1, ← h.laplace z]
  exact laplace_eq pos h.smooth e

theorem bounded (H : Hyperbolic ℚ) (h : IsMaass (fun _ => k) (fun _ => μ) (fam f 1)) : ∃ C, ∀ z, ‖f z‖ ≤ C :=
  (H.bounded _ _ _ h).imp fun _ b z => (fam_apply (f := f) one_pos (point_one z)).2.1 ▸ b _

theorem back [NeZero N] (H : Hyperbolic ℚ) (h : IsForm (Ideal.span {(N : 𝓞 ℚ)}) (onIdeals χ) (fun _ => k) (fun _ => μ) (family f)) : IsMaassForm k χ μ f := by
  have a := h.maass 1
  have l := fun 𝔠 => h.law 𝔠 1 1
  rw [family_one] at a l
  have m := modular_back l
  have s := (smooth_iff one_pos).1 a.smooth
  obtain ⟨C, b⟩ := bounded H a
  refine ⟨s, fun z => ?_, modular_iff.2 m, fun γ => ⟨0, .of_bound C (.of_forall fun z => by simpa using b _)⟩, cusp_back m (cont s) a.cusp⟩
  obtain ⟨u, v, -⟩ := fam_apply (f := f) one_pos (point_one z)
  rw [← v]
  exact (laplace_eq one_pos s (point_one z)).symm.trans (a.real w₀ _ u)

theorem family_zero : family f = 0 ↔ f = 0 :=
  ⟨fun h => funext fun z => (fam_apply one_pos (point_one z)).2.1.symm.trans (congrFun (family_one.symm.trans (congrFun h 1)) _),
    fun h => funext fun 𝔞 => funext fun p => by simp [family, h]⟩

theorem operators (h : Modular k χ f) (v : Pl ℚ) : hecke (onIdeals χ) (family f) v = family (GeneralLinearForms.MainStatements₂.Classical2.hecke (.maass 0) χ f (nm v)) := by
  funext 𝔞 p
  have pos := norm_pos 𝔞
  have n0 : 0 < nm v := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  have np : absNorm (prime v).val = nm v := FractionalIdeal.coeIdeal_absNorm _
  have mul : absNorm (𝔞 * prime v).val = absNorm 𝔞.val * nm v := by rw [Units.val_mul, map_mul, np]
  have div : absNorm (𝔞 / prime v).val = absNorm 𝔞.val / nm v := by rw [Units.val_div_eq_div_val, map_div₀, np]
  have rel (x y : 𝔞.val.coeToSubmodule) : (Submodule.Quotient.mk x : _ ⧸ (𝔞 * prime v).val.coeToSubmodule.submoduleOf 𝔞.val.coeToSubmodule) = Submodule.Quotient.mk y ↔
      ∃ m : ℤ, x.1 - y.1 = m * (absNorm 𝔞.val * nm v) := (Submodule.Quotient.eq _).trans (mul ▸ mem_iff (𝔞 * prime v).val (x.1 - y.1))
  have mem := mem_iff 𝔞.val
  rw [hecke, family_eq, family_eq, family_eq, mul, div, show onIdeals χ v.asIdeal = χ (nm v) from rfl, show RamanujanSelberg.q v = nm v from rfl]
  generalize nm v = n, absNorm 𝔞.val = t at n0 pos rel mem ⊢
  by_cases u : p ∈ upper
  swap
  · simp [fam, add_upper, u]
  obtain ⟨z, e⟩ := exists_point pos u
  have t1 : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 pos.ne'
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
  have n2 : (0 : ℤ) < n := Nat.cast_pos.2 n0
  rw [(fam_apply pos e).2.1, hecke_zero n0, Finset.sum_range, ← finsum_eq_sum_of_fintype]
  congr 2
  · refine (finsum_eq_of_bijective (fun j : Fin n => Submodule.Quotient.mk ⟨((j : ℕ) : ℤ) * t, (mem _).2 ⟨_, rfl⟩⟩) ⟨fun i j ij => ?_, fun β => ?_⟩ fun j => ?_).symm
    · obtain ⟨m, hm⟩ := (rel _ _).1 ij
      have a : ((((i : ℕ) : ℤ) : ℚ) - ((j : ℕ) : ℤ)) = n * m := mul_right_cancel₀ pos.ne' (by linear_combination hm)
      have b : ((i : ℕ) : ℤ) - (j : ℕ) = n * m := by exact_mod_cast a
      have := Int.eq_zero_of_abs_lt_dvd ⟨m, b⟩ (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ β
      obtain ⟨a, ha⟩ := (mem x.1).1 x.2
      have b := Int.emod_nonneg a n2.ne'
      have c := Int.emod_lt_of_pos a n2
      refine ⟨⟨(a % n).toNat, by omega⟩, (rel _ _).2 ⟨-(a / n), ?_⟩⟩
      have d : ((a % n : ℤ) : ℚ) = a - n * (a / n : ℤ) := by exact_mod_cast Int.emod_def a n
      rw [ha, Int.cast_neg]
      change (((a % n).toNat : ℤ) : ℚ) * t - _ = _
      rw [Int.toNat_of_nonneg b, d]
      ring
    · obtain ⟨m, hm⟩ := (rel _ ⟨((j : ℕ) : ℤ) * t, (mem _).2 ⟨_, rfl⟩⟩).1 (Quotient.out_eq _)
      rw [fam, ite_eq_left (add_upper.2 u), L_add, ρ_rat, eq_add_of_sub_eq hm]
      refine (periodic_comp_ofComplex (h.shift m) _).symm.trans (congrArg (f ∘ ofComplex) ?_)
      rw [← e]
      push_cast
      field_simp
      ring
  · rw [fam, ite_eq_left u, ← e]
    congr 3
    push_cast
    field_simp

theorem onto [NeZero N] {ψ} {κ : RealPlace ℚ → ℤ} {ν g} (h : IsForm (Ideal.span {(N : 𝓞 ℚ)}) ψ κ ν g) (ne : g ≠ 0) :
    ∃ (χ : DirichletCharacter ℂ N) (f : _), g = family f ∧ ∀ 𝔠 ≠ ⊥, ψ 𝔠 = onIdeals χ 𝔠 := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = fun _ => k := ⟨κ w₀, funext fun w => congrArg κ (eq_w₀ w)⟩
  obtain ⟨f, one⟩ : ∃ f, g 1 = fam f 1 := ⟨fun z => g 1 (L.symm z), funext fun p => by
    by_cases u : p ∈ upper
    · obtain ⟨z, e⟩ := exists_point one_pos u
      rw [(fam_apply one_pos e).2.1, ← e]
      simp
    · rw [(h.maass 1).zero p u, fam, ite_eq_right u]⟩
  have all : g = family f := funext fun 𝔟 => by
    have i0 := inv_pos.2 (norm_pos 𝔟)
    have d : (absNorm 𝔟.val)⁻¹ * 1 - 0 * 0 = (absNorm 𝔟.val)⁻¹ := by ring
    have := h.law 1 1 𝔟 (mat _ _ _ _ (d.trans_ne i0.ne')) ((links_iff (map_one _) norm_one rfl).2
      ⟨⟨1, show (absNorm 𝔟.val)⁻¹ = _ by simp⟩, ⟨0, show (0 : ℚ) = _ by simp⟩, ⟨0, show (0 : ℚ) = _ by simp⟩, ⟨1, show (1 : ℚ) = _ by simp⟩,
        ⟨0, show (1 - 1 : ℚ) = _ by simp⟩, by rw [mat_det, d, abs_of_pos i0]; simp, by rwa [mat_det, d]⟩)
    rw [← this, map_one, one_smul, one, family_eq]
    funext p
    rw [slash_fam _ 1 (e := 0) one_pos i0 one_pos (show (absNorm 𝔟.val)⁻¹ = _ by simp) (show (0 : ℚ) = _ by simp) (show (1 * 0 : ℚ) = _ by simp)
      (show (1 * 1 : ℚ) = _ by simp), S_one, fam]
    simp [inv_mul_eq_div]
  obtain ⟨z, hz⟩ := ne_iff.1 (mt family_zero.2 (all ▸ ne))
  have l := fun 𝔠 => h.law 𝔠 1 1
  rw [one] at l
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℂ, ∀ c, φ c = ψ (Ideal.span {(c : 𝓞 ℚ)}) := ⟨_, fun _ => rfl⟩
  have mul (a b) : φ (a * b) = φ a * φ b := by rw [hφ, hφ, hφ, ← map_mul, Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
  have unit (c : ℕ) (pos : 0 < c) (e : (c : ZMod N) = 1) : φ c = 1 := by
    have := law_back l (one_mem _) pos (by simpa using e) z
    rw [S_one, ← hφ] at this
    exact (mul_eq_right₀ hz).1 this
  have non (c : ℕ) (n : ¬IsUnit (c : ZMod N)) : φ c = 0 := by
    obtain ⟨J, max, le⟩ := Ideal.exists_le_maximal (Ideal.span {((c.gcd N : ℕ) : 𝓞 ℚ)}) fun e =>
      n ((ZMod.isUnit_iff_coprime c N).2 ((norm_nat _).symm.trans (Ideal.absNorm_eq_one_iff.2 e)))
    have dvd {a : ℕ} (d : c.gcd N ∣ a) : J ∣ Ideal.span {(a : 𝓞 ℚ)} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast d)).trans le)
    have z := h.level.2 ⟨J, max.isPrime, ne_zero_of_dvd_ne_zero h.level.1 (dvd (Nat.gcd_dvd_right c N))⟩ (dvd (Nat.gcd_dvd_right c N))
    exact (hφ c).trans (zero_dvd_iff.1 (z ▸ map_dvd ψ (dvd (Nat.gcd_dvd_left c N))))
  have pos (x : ZMod N) : 0 < x.val + N := Nat.add_pos_right _ (NeZero.pos N)
  have cast (x : ZMod N) : ((x.val + N : ℕ) : ZMod N) = x := by rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  have same (a b : ℕ) (a0 : 0 < a) (b0 : 0 < b) (e : (a : ZMod N) = b) : φ a = φ b := by
    by_cases u : IsUnit (a : ZMod N)
    · obtain ⟨y, hy⟩ := u.exists_right_inv
      have s := unit _ (mul_pos a0 (pos y)) (by rw [Nat.cast_mul, cast, hy])
      have t := unit _ (mul_pos b0 (pos y)) (by rw [Nat.cast_mul, cast, ← e, hy])
      rw [mul] at s t
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one s) (s.trans t.symm)
    · rw [non a u, non b (e ▸ u)]
  refine ⟨⟨⟨⟨fun x => φ (x.val + N), unit _ (pos 1) (cast 1)⟩, fun x y => (same _ _ (pos _) (mul_pos (pos x) (pos y)) (by rw [Nat.cast_mul, cast, cast, cast])).trans (mul _ _)⟩,
    fun x n => non _ ((cast x).symm ▸ n)⟩, f, all, fun 𝔠 c0 => ?_⟩
  exact ((hφ _).trans (congrArg ψ (span_norm 𝔠))).symm.trans (same _ _ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 c0)) (pos _) (cast _).symm)

theorem holomorphic [NeZero N] (H : Hyperbolic ℚ) (pos : 0 < k) {g : ℍ → ℂ} (h : IsMaassForm k χ (k / 2 * (1 - k / 2)) (U k g)) : ∃ G : CuspForm (Gamma1 N) k, ⇑G = g := by
  have a := (forth h).maass 1
  rw [family_one] at a
  refine to_cusp pos (modular_iff.1 h.modular) (((H.real _ _ _ w₀ a).2 rfl 0).congr fun z hz => ?_) (bounded H a)
  have e : L ((update (0 : Pt ℚ).1.1 w₀ z.re, (0 : Pt ℚ).1.2), update (0 : Pt ℚ).2 v₀ z.im) / (1 : ℚ) = (⟨z, hz⟩ : ℍ) := by
    rw [Rat.cast_one, div_one]
    have x : update (0 : Pt ℚ).1.1 w₀ z.re w₀ = z.re := update_self ..
    have y : update (0 : Pt ℚ).2 v₀ z.im v₀ = z.im := update_self ..
    exact Complex.ext x y
  rw [(fam_apply one_pos e).2.1, comp_ofComplex_of_im_pos g z hz]
  exact (mul_div_cancel_left₀ _ (zpow_ne_zero k (sqrt_ne ⟨z, hz⟩))).symm

end Half
open Half

theorem s_rational (_m : St_mean) (h : St_hyperbolic) : St_rational := fun N pos => by
  have := NeZero.of_pos pos
  have H := h ℚ
  refine ⟨fun χ μ f => ⟨fun a => ⟨a.1, fun z => by simpa using a.2 z, fun γ m z => by simpa using a.3 γ m z, a.4, fun γ z => by simpa using a.5 γ z⟩,
      fun a => ⟨a.1, fun z => by simpa using a.2 z, fun γ m z => by simpa using a.3 γ m z, a.4, fun γ z => by simpa using a.5 γ z⟩⟩,
    fun k χ μ f => ⟨⟨forth, back H⟩, family_zero, fun a => operators (modular_iff.1 a.modular)⟩, fun ψ k μ g => onto, fun w χ g => ⟨?_, fun p hp => hecke_unitary w hp⟩⟩
  have pw (u : ℂ) : u ^ ((w : ℤ) + 1) = u ^ (w + 1) := zpow_natCast u (w + 1)
  have e : (fun z : ℍ => ((√z.im : ℝ) : ℂ) ^ (w + 1) * g z) = U (w + 1) g := funext fun z => by rw [U, pw]
  have v : ((1 - w ^ 2) / 4 : ℂ) = ((w + 1 : ℤ) : ℂ) / 2 * (1 - ((w + 1 : ℤ) : ℂ) / 2) := by
    push_cast
    ring
  rw [e, v]
  refine ⟨fun a => ⟨holomorphic H (by omega) a, fun γ m z => pw _ ▸ modular_U.1 (modular_iff.1 a.modular) γ m z⟩, ?_⟩
  rintro ⟨⟨G, rfl⟩, m⟩
  exact of_cusp G (modular_U.2 fun γ c z => (pw _).symm ▸ m γ c z)

end MainClauses.ArithmeticGeometry.Congruence
