import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.HighlyRamifiedCharacter
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.Casimir
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.DifferenceEquationFactor
import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs

noncomputable section
namespace Automorphic.Standard
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Vectors Tate ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open Complex (I)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {φ : Fn F} {x : Adele F} {t : Idele F} {s : ℂ} {μ : (F →+* ℂ) → ℂ}

theorem central_eq_one (h : ∀ g, f.φ (diagonalGL t t * g) = f.φ g) : f.ω t = 1 :=
  let ⟨g, n⟩ := Function.ne_iff.1 f.ne_zero; Circle.ext ((mul_eq_right₀ n).1 ((f.central t g).symm.trans (h g)))

def central (f : Eigenform F) : Class F →ₜ* Circle := ⟨QuotientGroup.lift _ f.ω.toMonoidHom (by
  rintro _ ⟨a, rfl⟩; exact central_eq_one (map_diagonalGL a a (algebraMap F (Adele F)) ▸ f.left (diagonalGL a a) :)), continuous_quot_lift _ f.ω.continuous⟩

@[simp] theorem central_mk (y : Idele F) : central f y = f.ω y := rfl

theorem Base.reflect (b : Base R φ) (z : GaussianFoundations.Ideles.arch x = 0) (a : GaussianFoundations.Ideles.arch t.1 = 1)
    (h : ∀ v, ev v t.1 = 1 ∧ ev v x = 0 ∧ absAt v f.level = 1 ∨ ev v x = ev v t.1 ∧ ‖ev v t.1‖⁻¹ ≤ absAt v f.level) (y) :
    φ (diagonalGL y 1 * upperRightHom x) = f.ω (y * t) * φ (diagonalGL (y * t ^ 2)⁻¹ 1 * upperRightHom (-x) * archGL weylGL) := by
  have m : (archGL weylGL)⁻¹ * upperRightHom x * diagonalGL t t⁻¹ * weylGL * upperRightHom x ∈ congruence f.level := by
    simp only [mem_congruence, map_mul, map_inv, arch_archGL, ev_archGL, map_upper, map_weylGL, map_diagonalGL, z, AddChar.map_zero_eq_one,
      show Units.map (GaussianFoundations.Ideles.arch (K := F) : Adele F →* mixedEmbedding.mixedSpace F) t = 1 from Units.ext a, inv_one, diagonalGL_one, mul_one, one_mul, inv_mul_cancel, true_and]
    intro v
    obtain ⟨p, q, r⟩ | ⟨p, q⟩ := h v
    · rw [show Units.map (ev v : Adele F →* v.adicCompletion F) t = 1 from Units.ext p, q, AddChar.map_zero_eq_one, localLevel_eq_top r]; simp [mem_localLevel_top, weylGL]
    have n := norm_pos_iff.1 (norm_ev_pos v t)
    convert show lowerGL (ev v t.1)⁻¹ ∈ localLevel v f.level by simp [mem_localLevel, lowerGL, q, (absAt_pos ..).le] using 1
    ext : 1; simp [p, n]
  rw [weyl_eq b.has.1, ← b.right (_ * archGL _) m, ← b.has.central, ← b.has.central]
  simp only [← mul_assoc, mul_inv_cancel_right, AddChar.map_neg_eq_inv, inv_mul_cancel_right, diagonalGL_mul]
  congr 4 <;> simp [sq, mul_assoc]

namespace Twist
variable (X : Twist f)

def dual : Twist f := { X with
  χ := (X.χ * central f)⁻¹
  kills := fun {u} h => by
    have n : Near f.level u := ⟨h.1, fun v => (h.2 v).imp_right (X.le v).trans'⟩
    exact inv_eq_one.2 (show X.χ u * f.ω u = 1 by rw [X.kills h, central_eq_one fun g => by rw [diagonalGL_comm, f.invariant g (n.mem n)], mul_one]) }

theorem dual_apply (y : Idele F) : X.dual.χ y = (X.χ y * f.ω y)⁻¹ := rfl
@[simp] theorem dual_S : X.dual.S = X.S := rfl

theorem Deep.dual {X : Twist f} (d : X.Deep) : X.dual.Deep := fun v m => (d v m).imp_right <| .imp fun u ⟨e, l, n⟩ => ⟨e, l, by
  have k := near_atFin e (l.trans ((d v m).1.trans sq_level_le))
  rwa [dual_apply, central_eq_one fun g => by rw [diagonalGL_comm, f.invariant g (k.mem k)], mul_one, inv_ne_one]⟩

def value (v : Place F) : ℂ := if v ∈ X.S then 0 else X.χ (primeIdele v)

def roots (v : Place F) := sym (f.α v * X.value v) (f.β v * X.value v)

theorem coeff_euler {𝔫} (n : 𝔫 ≠ ⊥) : X.coeff 𝔫 = euler X.roots 𝔫 := by
  rw [coeff, coeff_eq, euler_eq (without_zero fun _ => sym_zero) n, euler_eq (c := X.roots) (fun _ => sym_zero) n, ideleOf, QuotientGroup.mk_prod, map_prod]
  refine (congrArg _ (map_prod Circle.coeHom ..)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun v _ => ?_))
  by_cases m : v ∈ X.S <;> simp [roots, value, m, sym_mul, ← mul_pow, show ∀ z, Circle.coeHom z = z from fun _ => rfl]

theorem hasSum_roots (l : 3 / 2 < s.re) : HasSum (fun 𝔫 => euler X.roots 𝔫 / (𝔫.absNorm : ℂ) ^ s) (X.L s) := (X.hasSum l).congr_fun fun 𝔫 =>
  if n : 𝔫 = ⊥ then by simp [n, Complex.ne_zero_of_re_pos (s := s) (by linarith)] else by rw [X.coeff_euler n]

theorem mirror_eq [HasUnitarity] (s) : mirror X.L s = X.dual.L (1 - s) := by
  have e : (fun v k => conj (X.roots v k)) = X.dual.roots := funext₂ fun v k => by
    by_cases m : v ∈ X.S; simp [roots, value, m, conj_sym]
    have u := HasUnitarity.out f v (X.out v m)
    have d : _ = (f.ω (primeIdele v) : ℂ) := f.det v (.mk0 _ _) (X.out v m) (((valued_algebraMap v _).trans (v.valuation_of_algebraMap _)).trans (intValuation_uniformiser v))
    have c := Complex.inv_eq_conj (Circle.norm_coe (f.ω (primeIdele v)))
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (d.trans_ne (Circle.coe_ne_zero _))
    simp only [roots, value, dual_S, m, ite_false, conj_sym, dual_apply, Circle.coe_inv, Circle.coe_mul, map_mul, ← Complex.inv_eq_conj (Circle.norm_coe (X.χ _)), ← d] at c ⊢
    refine congrFun (sym_congr ?_ ?_) k
    · rw [← add_mul, ← map_add, u]; field
    · rw [mul_mul_mul_comm, ← c]; field
  have := X.dual.entire; have := differentiable_mirror X.entire
  simpa using eq_of_far (L := fun s => mirror X.L (1 - s)) (by fun_prop) X.dual.entire _ (fun s l => HasSum.unique (by
    simpa [mirror, conj_euler, e, Complex.cpow_conj _ _ (Complex.natCast_arg.trans_ne Real.pi_ne_zero.symm)] using
      Complex.hasSum_conj'.2 (X.hasSum_roots (s := conj s) l)) (X.dual.hasSum_roots l)) (1 - s)

theorem reflect (l : Local X.S x) (h : ∀ v ∈ X.S, 1 ≤ ‖ev v x‖ * absAt v f.level) : ∃ t : Idele F, arch t.1 = 1 ∧ (∀ v, ‖ev v t.1‖ = if v ∈ X.S then ‖ev v x‖ else 1) ∧
    ∀ {φ}, Base R φ → ∀ s, X.period (rightBy (upperRightHom x) φ) s =
      f.ω t * X.dual.quasi (1 - s) t ^ 2 * X.dual.period (rightBy (upperRightHom (-x)) (rightBy (archGL weylGL) φ)) (1 - s) := by
  have p (v m) := pos_of_mul_pos_left (one_pos.trans_le (h v m)) (absAt_pos ..).le
  obtain ⟨t, a, e⟩ := exists_idele (fun v => if v ∈ X.S then ev v x else 1) (fun v => by split_ifs with m; exacts [norm_pos_iff.1 (p v m), one_ne_zero])
    (X.S.eventually_cofinite_notMem.mono (by simp +contextual))
  refine ⟨t, a, by simp [e, apply_ite norm], fun {φ} b s => ?_⟩
  rw [period, period, ← MeasureTheory.integral_const_mul]; symm
  rw [← MeasureTheory.integral_inv_eq_self, ← MeasureTheory.integral_mul_right_eq_self _ ((t ^ 2 : Idele F) : Class F)]
  refine MeasureTheory.integral_congr_ae (.of_forall (QuotientGroup.mk_surjective.forall.2 fun y => ?_))
  simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
  rw [torus_rep (b.upper l).1, torus_rep ((b.arch _).upper (S := X.S) (by simpa [Local] using l)).1, rightBy_apply, rightBy_apply, rightBy_apply,
    b.reflect l.1 a fun v => if m : v ∈ X.S then .inr (by simpa [e, m, inv_le_iff_one_le_mul₀' (p v m)] using h v m)
      else .inl ⟨by simp [e, m], l.2 v m, absAt_eq_one (X.out v m)⟩]
  generalize φ _ = z
  simp only [quasi, dual_apply, map_inv, map_mul, map_pow]
  simp only [QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_pow, map_inv, map_mul, map_pow, pos_inv, pos_mul, pos_pow]
  rw [show (1 / 2 - s) * pos (y : Class F) = (2 : ℕ) * ((1 / 2 - (1 - s)) * pos (t : Class F)) + (1 / 2 - (1 - s)) * (-(pos (y : Class F) + (2 : ℕ) * pos (t : Class F)) : ℝ) by
    push_cast; ring, Complex.exp_add, Complex.exp_nat_mul]
  have := (X.χ t).coe_ne_zero; have := (f.ω t).coe_ne_zero
  simp only [Circle.coe_mul, Circle.coe_inv, Circle.coe_pow]; field_simp

variable {X} [HasUnitarity] (d : X.Deep)
include d

theorem Deep.divides (r : s.re < 1 / 2) : ∃ Z, AnalyticAt ℂ Z s ∧ X.L =ᶠ[𝓝 s] Z * mirror X.L := by
  obtain ⟨R, _, m, e, y, n⟩ := exists_space f
  obtain ⟨φ, m, n, k, -⟩ := X.exists_good ⟨m, e.right⟩ n s 0
  choose ℓ e using X.exists_linear R
  obtain ⟨Z, a, eq⟩ : ∃ Z, AnalyticAt ℂ Z s ∧ ∀ z : ℂ, z.re < 1 / 2 → ℓ z φ = Z z * mirror X.L z := by
    refine Submodule.span_induction ?_ ⟨0, analyticAt_const, by simp⟩ (fun _ _ _ _ ⟨_, a, p⟩ ⟨_, b, q⟩ => ⟨_, a.add b, fun z l => by simp [p z l, q z l, add_mul]⟩)
      (fun c _ _ ⟨_, a, p⟩ => ⟨_, a.const_smul (c := c), fun z l => by simp [p z l, mul_assoc]⟩) m
    rintro _ ⟨x, φ, l, b, rfl⟩
    simp only [e _ (b.upper l)]
    by_cases! h : ∃ v ∈ X.S, ‖ev v x‖ * absAt v f.level < 1
    · exact h.elim fun v h => ⟨0, analyticAt_const, fun z _ => (d.period_zero b l h.1 h.2 z).trans (zero_mul _).symm⟩
    obtain ⟨t, -, -, eq⟩ := X.reflect (R := R) l h
    have m := ((b.arch weylGL).upper (S := X.dual.S) (x := -x) (by simpa [Local] using l)).1
    refine ⟨fun z => f.ω t * X.dual.quasi (1 - z) t ^ 2 * X.dual.zeta _ (1 - z), .mul (by unfold quasi; fun_prop) (((X.dual.differentiable_zeta m).analyticAt
      ((Complex.continuous_re.tendsto (1 - s)).eventually_const_lt (by simp; linarith))).comp (by fun_prop)), fun z r => ?_⟩
    rw [eq b, X.dual.period_eq m (by simp; linarith), mirror_eq]; ring
  refine ⟨Z / X.zeta φ, a.div (k.analyticAt s) n, ?_⟩
  filter_upwards [(k s).continuousAt.eventually_ne n, (Complex.continuous_re.tendsto s).eventually_lt_const r] with z n r
  replace m := has_of_mem m
  rw [Pi.mul_apply, Pi.div_apply, div_mul_eq_mul_div, ← eq z r, e z m, eq_of_far (X.differentiable_period m.1) (X.entire.mul k) _ (fun _ => X.period_eq m.1)]; simp [n]

theorem Deep.step (b : Base R φ) (n : W φ (diagonalGL t 1) ≠ 0) (type : HasType X.dual.χ μ) (s) :
    ((∏ _ : F →+* ℂ, 2 * Real.pi * I) * inorm (different F * ideleOf X.𝔠)) ^ 4 * (X.L (s - 2) * mirror X.L s) =
      (∏ σ, quadratic R σ (2 * (1 / 2 - (1 - s) - μ σ) - R.centre σ - 2) * quadratic R σ (2 * (1 / 2 - (1 - s) - μ σ) - R.centre σ)) * X.L s * mirror X.L (s - 2) := by
  have := X.entire; have := differentiable_mirror X.entire
  by_cases! z : ∀ s, X.L s = 0; simp [z]
  rw [← sub_eq_zero]; revert s
  refine forall_imp (fun _ h => h (Set.mem_univ _)) ((AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun s _ => Differentiable.analyticAt (by unfold quadratic; fun_prop) s)
    (fun s _ => X.entire.analyticAt s) (fun s _ => ?_) isPreconnected_univ).resolve_right (by simpa))
  refine (em (X.L s = 0)).elim (mul_eq_zero_of_right _) fun ne => mul_eq_zero_of_left (sub_eq_zero.2 ?_) _
  obtain ⟨x, φ, l, b, ne⟩ : ∃ x φ, Local X.S x ∧ Base R φ ∧ X.period (rightBy (upperRightHom x) φ) s ≠ 0 := by
    by_contra! h
    obtain ⟨φ, m, n, k, -⟩ := X.exists_good b n s 0
    obtain ⟨ℓ, e⟩ := X.exists_linear R s
    have z : ℓ φ = 0 := (Submodule.span_le (p := ℓ.ker)).2 (by rintro _ ⟨x, φ, l, b, rfl⟩; exact (e (b.upper l)).trans (h x φ l b)) m
    replace m := has_of_mem m
    rw [e m, eq_of_far (X.differentiable_period m.1) (X.entire.mul k) _ (fun _ => X.period_eq m.1)] at z
    exact mul_ne_zero ne n z
  obtain ⟨t, a, norms, eq⟩ := X.reflect (R := R) l fun v m => not_lt.1 fun h => ne (d.period_zero b l m h s)
  have l' : Local X.dual.S (-x) := by simpa [Local] using l
  obtain ⟨ℓ, e, w⟩ := X.dual.exists_weight type R l' (1 - s)
  let L := (Finset.univ (α := F →+* ℂ)).toList
  have b' := (b.arch weylGL).twice !![0, 0; 1, 0] L.reverse
  have one := d.shift b (b.twice _ _) l a norms (b.W_twice L.reverse_perm) (s - 2)
  have two := d.dual.shift b' (b'.twice _ L) l' a (by simpa using norms) (b'.W_twice .rfl) (1 - s)
  rw [← e (b'.twice _ L), weight_twice (Finset.nodup_toList _) (fun σ _ => w σ) (b.arch _).has, e (b.arch _), Finset.prod_map_toList, show X.dual.𝔠 = X.𝔠 from rfl] at two
  rw [sub_add_cancel, eq b, eq (b.twice ..), b.weyl_twice, ← sub_add, quasi_add, show Complex.exp (-2 * pos (t : Class F)) = inorm t ^ 2 by
    simp [inorm_eq_exp, ← Complex.exp_nat_mul]] at one
  rw [eq b] at ne
  rw [mirror_eq, mirror_eq, ← sub_add 1 s]
  refine mul_left_cancel₀ (mul_ne_zero ne (pow_ne_zero 4 (Complex.ofReal_ne_zero.2 (inorm_pos t).ne'))) ?_
  linear_combination -((∏ _ : F →+* ℂ, 2 * Real.pi * I) * inorm (different F * ideleOf X.𝔠) * inorm t) ^ 2 * X.dual.L (1 - s) * one -
    f.ω t * X.dual.quasi (1 - s) t ^ 2 * inorm t ^ 4 * X.L s * two

end Twist

theorem exists_shifts [HasUnitarity] (f : Eigenform F) : ∃ c ≠ 0, ∃ ρ : (F →+* ℂ) × Fin 2 × Fin 2 → ℂ, ∀ (X : Twist f) μ, X.Deep → HasType X.dual.χ μ →
    Shifts X.L (c * X.𝔠.absNorm ^ 4) fun i => ρ i + μ i.1 := by
  obtain ⟨R, _, m, e, y, n⟩ := exists_space f
  choose r sq using fun σ => IsAlgClosed.exists_pow_nat_eq (R.casimir σ + 1) two_pos
  obtain ⟨c, eq⟩ := exists_eq' (a' := ∏ _ : F →+* ℂ, 2 * Real.pi * I)
  have ne : c ≠ 0 := by simp [← eq]
  have δ := Complex.ofReal_ne_zero.2 (inorm_pos (different F)).ne'
  refine ⟨((c * inorm (different F)) ^ 4)⁻¹, by simp [ne, δ], fun i => 1 + R.centre i.1 / 2 + i.2.1.1 + (i.2.2.1 - 1 / 2) * r i.1,
    fun X μ d type => ⟨X.entire, X.tame, d.divides, fun s => ?_⟩⟩
  have h := d.step ⟨m, e.right⟩ n type s
  have : (X.𝔠.absNorm : ℂ) ≠ 0 := mod_cast (absNorm_pos X.ne).ne'
  rw [eq, map_mul, inorm_ideleOf X.ne, mul_assoc _ (X.L s)] at h
  rw [Fintype.prod_prod_type, mul_assoc _ (X.L s), mul_assoc (_ * _ ^ 4)]
  convert congrArg (((c * inorm (different F)) ^ 4)⁻¹ * X.𝔠.absNorm ^ 4 * ·) h using 1
  · push_cast; field_simp
  congr 3 with σ
  simp [Fintype.prod_prod_type, quadratic, ← sub_eq_of_eq_add (sq σ)]; ring

end Automorphic.Standard
