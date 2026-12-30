import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Orders
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Theta
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Hodge (height divisor term IsTheta)
open Grand.Variety (late Consts)
open _root_.FormsAsCovers.Blur.True (thetas approx)
open scoped Blur.True

variable {n a N : ℕ}

variable (n a N) in
noncomputable def weight : ℝ := ∑ j ∈ Finset.range (N + 1), term n a j 0

variable (n a N) in
noncomputable def gamma : Grand.Test (Fin n) ℝ := (weight n a N)⁻¹ • ∑ j ∈ Finset.range (N + 1), term n a j

theorem term_nonneg (z : a ≠ 0) (j x) : 0 ≤ term n a j x := (Hodge.isTheta_term ..).nonneg x

theorem weight_pos (z : a ≠ 0) : 0 < weight n a N := Finset.sum_pos (fun j _ => by
  have := Hodge.factor_pos (n := n) z
  simp [term, Hodge.integral_spread]; positivity) (by simp)

theorem tendsto_weight (z : a ≠ 0) : Tendsto (weight n a) atTop (𝓝 1) := (Hodge.hasSum_term_zero z).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

@[simp] theorem mirror_gamma : Test.mirror (gamma n a N) = gamma n a N := by simp [gamma, Hodge.mirror_term]
theorem gamma_zero (z : a ≠ 0) : gamma n a N 0 = 1 := by simpa [gamma] using! inv_mul_cancel₀ (weight_pos z).ne'

theorem mem_thetas {φ : Grand.Test (Fin n) ℝ} (e : Test.mirror φ = φ) (p : ∀ x, 0 ≤ φ x) (z : φ 0 = 1) : φ ∈ thetas n :=
  ⟨⟨fun x => by rw [← e]; simp, p, e.symm ▸ p⟩, z, by rw [← Test.mirror_apply_zero, e, z]⟩

theorem gamma_mem (z : a ≠ 0) : gamma n a N ∈ thetas n := mem_thetas mirror_gamma
  (fun x => by simpa [gamma] using mul_nonneg (inv_pos.2 (weight_pos z)).le (Finset.sum_nonneg fun j _ => term_nonneg z j x)) (gamma_zero z)

theorem eventually_tail (z : a ≠ 0) (k : ℕ) : ∀ᶠ N in atTop, ∀ i ≥ N, (k + 1) • gamma n a i - k • gamma n a N ∈ thetas n := by
  filter_upwards [((tendsto_weight (n := n) z).const_mul (k + 1 : ℝ)).eventually_const_le (u := (k : ℝ)) (by linarith)] with N big i l
  refine mem_thetas (by rw [map_sub, map_nsmul, map_nsmul, mirror_gamma, mirror_gamma]) (fun x => ?_) (by rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]; simp [gamma_zero z])
  have one : 1 ≤ (weight n a i)⁻¹ := (one_le_inv₀ (weight_pos z)).2 (sum_le_hasSum _ (fun j _ => term_nonneg z j 0) (Hodge.hasSum_term_zero z))
  simpa [← Nat.cast_smul_eq_nsmul ℝ, gamma, mul_assoc] using mul_le_mul (((mul_inv_le_iff₀ (weight_pos z)).2 big).trans (le_mul_of_one_le_right (by positivity) one))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ l)) fun j _ _ => term_nonneg z j x) (Finset.sum_nonneg fun j _ => term_nonneg z j x) (by positivity)

theorem tendsto_divisor [HasField n] {c : Chain n} (g : Hodge.IsGeneric c) (z : a ≠ 0) : Tendsto (fun N => divisor c (gamma n a N)) atTop (𝓝 (height a c)) := by
  have k := ((tendsto_weight (n := n) z).inv₀ one_ne_zero).mul ((g.hasSum_height z).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [inv_one, one_mul] at k
  exact k.congr fun N => by rw [gamma, g.proper.divisor_smul]; exact congrArg _ (map_sum g.proper.divisorMap ..).symm

section
variable [HasField n] {φ₀ : Grand.Test (Fin n) ℝ} (z : a ≠ 0) (m : φ₀ ∈ thetas n)

variable (a φ₀ N) in
noncomputable def mixed : Grand.Test (Fin n) ℝ := (2⁻¹ : ℚ) • φ₀ + (2⁻¹ : ℚ) • gamma n a N

noncomputable def Size.mixed : Size n where
  exp := a
  ne_zero := z
  toFun c := 2⁻¹ * divisor c φ₀ + 2⁻¹ * height a c
  nonneg c := by linarith [m.1.divisor_nonneg c, Hodge.height_nonneg a c]
  lower {c} _ := by linarith [m.1.divisor_nonneg c]
  upper := by
    obtain ⟨C, l⟩ : ∃ C, ∀ c, Hodge.IsGeneric c → divisor c φ₀ ≤ C * height a c := ⟨_, fun c g => (le_abs_self _).trans (g.abs_divisor_le z φ₀)⟩
    exact ⟨max C 1, le_sup_right, fun c g => by nlinarith [l c g, Hodge.height_nonneg a c, le_max_left C 1, le_max_right C 1]⟩

theorem tendsto_mixed {c : Chain n} (g : Hodge.IsGeneric c) : Tendsto (fun N => divisor c (mixed a N φ₀)) atTop (𝓝 (Size.mixed z m c)) :=
  (((tendsto_divisor g z).const_mul 2⁻¹).const_add _).congr fun N => by
    rw [mixed, g.proper.divisor_add, ← g.proper.divisor_smul, ← g.proper.divisor_smul, show (2⁻¹ : ℝ) = algebraMap ℚ ℝ 2⁻¹ by simp]; rfl

omit [HasField n]
include z m

theorem mixed_mem : mixed a N φ₀ ∈ thetas n := True.convex_thetas m (gamma_mem z) (by simp) (by simp) (by norm_num)

theorem mixed_tail (k : ℕ) : ∀ᶠ N in atTop, ∀ i ≥ N, (k + 1) • mixed a i φ₀ - k • mixed a N φ₀ ∈ thetas n := (eventually_tail (n := n) z k).mono fun N h i l => by
  convert True.convex_thetas m (h i l) (a := 2⁻¹) (b := 2⁻¹) (by simp) (by simp) (by norm_num) using 1
  simp only [mixed, smul_sub, smul_add, smul_comm (2⁻¹ : ℚ) (_ : ℕ), succ_nsmul]; abel

end

variable {L : Lin} [World L] [Arith L] [HasField n] {a : Size n} [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {X : AddChar V S.F₁} {γ φ : ℕ → V} {j : S.F₁ →ₒ S.F} {t : ℝ} {P : Places S 𝓖} {c : P.Index → Chain n}

variable (X φ) in
noncomputable def power : AddChar ℝ S.R₁ where
  toFun t := .mk late fun i => X (approx (fun _ : Unit => t) i () • φ i)
  map_zero_eq_one' := by simp [approx, ← Pi.one_def]
  map_add_eq_mul' _ _ := by rw [← map_mul]; simp only [approx, map_add, Pi.add_apply, add_smul, X.map_add_eq_mul]; rfl

theorem power_rat (q : ℚ) : power X φ q = .mk late fun i => X (q • φ i) :=
  congrArg (UltraPower.mk late) (funext fun i => congrArg (X <| · () • φ i) (True.approx_rat (fun _ : Unit => q) i))

theorem power_one : power X φ 1 = .mk late fun i => X (φ i) := by simpa using power_rat (X := X) (φ := φ) 1

variable (X φ j) in
noncomputable def ratio : AddChar ℝ S.R where
  toFun t := UltraPower.map late j (S.Θ (-t) * power X φ t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' s t := by rw [← map_mul, neg_add, S.Θ.map_add_eq_mul, AddChar.map_add_eq_mul, (Apart.of_fixed (S.Θ_scalar · (-t))).commute.mul_mul_mul_comm]

variable (a 𝓖 X γ) in
structure IsModular : Prop where
  scalar (g : 𝔖) (φ : V) : g • X φ = X φ
  mem_thetas (N : ℕ) : (γ N).1 ∈ thetas n
  tail (k : ℕ) : ∀ᶠ N in atTop, ∀ i ≥ N, (k + 1) • (γ i).1 - k • (γ N).1 ∈ thetas n
  tendsto {c : Chain n} : Hodge.IsGeneric c → Tendsto (fun N => divisor c (γ N)) atTop (𝓝 (a c))
  theta : S.Θ = power X γ
  mem {φ : ℕ → V} : (∀ i, (φ i).1 ∈ thetas n) → ∀ t ≥ 0, power X φ t ∈ S.sec₁ t
  unit {ψ : Exponent n} (m : ψ.val ∈ V) : ψ ≠ 0 → ∃ u : ℕ → Op _, (∀ i, Place.mapOf (u i) = (𝓖.u ψ i).rep.1) ∧
    (UltraPower.mk late fun i => X (-⟨_, m⟩) * S.fixed (u i)) ∈ S.sec₁ 0

namespace IsModular
variable (M : IsModular a 𝓖 X γ) (h : Facts S 𝓖 K) (side : j ∈ [S.y, S.x])
include M

theorem fixed (g : 𝔖) (φ t) : g • power X φ t = power X φ t := by simp only [power, AddChar.coe_mk, UltraPower.smul_mk, Pi.smul_def, M.scalar]

include side

theorem scalar_ratio (m : ∀ i, (φ i).1 ∈ thetas n) (p : 0 ≤ t) : Scalar S (ratio X φ j t) ∧ Deg S (t, t) (ratio X φ j t) :=
  have d := deg_factor side p (M.mem m t p)
  ⟨⟨fun g => by simp only [ratio, AddChar.coe_mk, ← map_smul, smul_mul', M.fixed, S.Θ_scalar], AddChar.val_isUnit .., d.isFunction⟩, d⟩

include h

theorem ae_unit (chain : IsChainAt P j c) {ψ : Exponent n} (m : ψ.val ∈ V) :
    Scalar S (UltraPower.diag late (j (X ⟨_, m⟩))) ∧ ∀ᵐ x ∂P.μ, ord P (UltraPower.diag late (j (X ⟨_, m⟩))) x = (c x).val ψ := by
  obtain rfl | z := eq_or_ne ψ 0
  · rw [show (⟨_, m⟩ : V) = 0 from rfl, X.map_zero_eq_one, map_one, map_one]
    exact ⟨⟨by simp, isUnit_one, (Deg.of_sec S.one_mem).isFunction⟩, .of_forall fun x => by rw [ord, P.one, mean_one, map_zero]⟩
  obtain ⟨u, e, mem⟩ := M.unit m z
  obtain ⟨_, -, val⟩ := P.marginal _ (h.isFactor j side)
  have f : IsFunction S (.mk late fun i => j (S.fixed (u i))) := (val u (by
    simpa only [IsTight, ← Place.graph_mapOf, e, Maass.ultralimit_graph] using! IsBoundedSelfAgreeing.bounded (a := fun i => (𝓖.u ψ i).rep) (by simpa using 𝓖.scalarlike ψ))).1
  have unit : IsUnit (UltraPower.mk late fun i => j (S.fixed (u i))) := .map _ <| Pi.isUnit_iff.2 fun i => .map _ <| .map _ <|
    (isUnit_map_iff (RingEquiv.ofBijective _ ⟨Place.mapOf_injective, Place.mapOf_surjective⟩) _).1 ((congrArg IsUnit (e i)).mpr (Units.isUnit _))
  have order := chain ψ u e
  have d : Deg S (0, 0) (UltraPower.diag late (j (X (-⟨_, m⟩))) * .mk late fun i => j (S.fixed (u i))) := by
    convert deg_factor side le_rfl mem
    rw [neg_zero, AddChar.map_zero_eq_one, one_mul, UltraPower.map_mk]; simp only [map_mul j]; exact (map_mul (UltraPower.mk late) ..).symm
  generalize (UltraPower.mk late fun i => j (S.fixed (u i))) = u at f unit order d
  generalize (⟨_, m⟩ : V) = w at d
  have inv (w : V) : UltraPower.diag late (j (X w)) * UltraPower.diag late (j (X (-w))) = 1 := by rw [← map_mul, ← map_mul, ← X.map_add_eq_mul]; simp
  have units (w : V) : IsUnit (UltraPower.diag late (j (X w))) := ((X.val_isUnit w).map _).map _
  have s : Scalar S (UltraPower.diag late (j (X w))) := ⟨fun g => by simp only [← map_smul, M.scalar], units w, by
    convert isFunction_mul h f (isFunction_inverse h d.isFunction)
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((units _).mul unit), ← mul_assoc, inv, one_mul]⟩
  obtain ⟨C, -, mod⟩ := exists_bound P
  obtain ⟨int, zero⟩ := mod 0 le_rfl _ d
  refine ⟨s, ?_⟩
  filter_upwards [order, int, (lintegral_eq_zero_iff (P.measurable _).len).1 (bot_unique ((zero ((units _).mul unit)).trans (by simp))), s.ae_within h P, P.mul s.3 d.isFunction]
    with x order int (zero : QuaternionForms.len _ = 0) pure mul
  rw [← mul_assoc, inv, one_mul] at mul
  rw [order, mul, mean_mul pure.hasMean ⟨by simp [zero], Valued.LengthLaw.pole_ne_top int⟩, mean_eq_len (a := P.val x (_ * u)) (by simpa using int), zero]; exact (add_zero _).symm

theorem ae_limit (P : Places S 𝓖) (m : ∀ i, (φ i).1 ∈ thetas n) (tail : ∀ k : ℕ, ∀ᶠ N in atTop, ∀ i ≥ N, (k + 1) • (φ i).1 - k • (φ N).1 ∈ thetas n) :
    ∀ᵐ x ∂P.μ, ∀ l, Tendsto (fun N => ord P (ratio X (fun _ => φ N) j 1) x) atTop (𝓝 l) → ord P (ratio X φ j 1) x = l :=
  (M.scalar_ratio side m zero_le_one).1.ae_limit h P (fun N => (M.scalar_ratio side (fun _ => m N) zero_le_one).1) fun k => (tail k).mono fun N mem => by
    have r := M.scalar_ratio side (φ := fun i => (k + 1) • φ (max i N) - k • φ N) (fun i => mem _ le_sup_right) zero_le_one
    have e (φ) : ratio X φ j 1 = UltraPower.map late j (.mk late fun i => X (-γ i + φ i)) := by
      rw [ratio, AddChar.coe_mk, M.theta, power_one, show (-1 : ℝ) = (-1 : ℚ) by simp, power_rat, ← map_mul (UltraPower.mk late)]; simp only [neg_one_smul, X.map_add_eq_mul]; rfl
    refine ⟨_, r.1, (r.2 : Deg S (1, 1) _), ?_⟩
    simp only [e, ← map_pow, ← map_mul]
    exact congrArg _ (True.mk_congr (Nat.hyperfilter_le_atTop ((eventually_ge_atTop N).mono fun i l => by
      simp only [Pi.mul_apply, Pi.pow_apply, ← X.map_nsmul_eq_pow, ← X.map_add_eq_mul, max_eq_left l]; congr 1; module)))

variable (chain : IsChainAt P j c) (gen : ∀ᵐ x ∂P.μ, Hodge.IsGeneric (c x))
include chain gen

theorem ae_theta {φ : V} (m : φ.1 ∈ thetas n) (p : 0 ≤ t) : ∀ᵐ x ∂P.μ, ord P (ratio X (fun _ => φ) j t) x = t * (divisor (c x) φ - a (c x)) := by
  have step (N) : ∀ᵐ x ∂P.μ, ord P (ratio X (fun _ => γ N) j 1) x = ord P (ratio X (fun _ => φ) j 1) x + (divisor (c x) (γ N) - divisor (c x) φ) := by
    have k := M.mem_thetas N
    obtain ⟨s, e⟩ := M.ae_unit h side chain (ψ := ⟨(γ N).1 - φ.1, by simp [k.2.1, m.2.1], by simp [integral_sub (γ N).1.integrable φ.1.integrable, k.2.2, m.2.2]⟩) (γ N - φ).2
    filter_upwards [(M.scalar_ratio side (fun _ => m) zero_le_one).1.ae_mul h P s, e, gen] with x mul e g
    rw [e, g.val_eq, g.proper.divisor_sub] at mul
    rw [← mul, ← UltraPower.map_diag]
    simp only [ratio, AddChar.coe_mk, power_one, ← map_mul, mul_assoc]
    congr 3
    exact ((map_mul (UltraPower.diag late) ..).symm.trans (congrArg _ ((X.map_add_eq_mul ..).symm.trans (congrArg X (add_sub_cancel φ (γ N)))))).symm
  filter_upwards [ae_all_iff.2 step, gen, M.ae_limit h side P M.mem_thetas M.tail,
    Scalar.ae_linear h P (fun _ p => (M.scalar_ratio side (fun _ => m) p).1) (fun _ p => (M.scalar_ratio side (fun _ => m) p).2) p] with x step g lim lin
  have k := lim _ ((((M.tendsto g).sub_const _).const_add _).congr fun N => (step N).symm)
  rw [show ratio X γ j 1 = 1 by rw [ratio, AddChar.coe_mk, ← M.theta, ← AddChar.map_add_eq_mul]; simp, ord, P.one, mean_one] at k
  linear_combination lin - t * k

theorem ae_translate (g : Label n) (e : ∀ i, (φ i).1 = g.1 • (γ i).1) (p : 0 ≤ t) :
    (∀ i, (φ i).1 ∈ thetas n) ∧ ∀ᵐ x ∂P.μ, ord P (ratio X φ j t) x = t * (a (g.1⁻¹ • c x) - a (c x)) := by
  have act {ψ} (m : ψ ∈ thetas n) : g.1 • ψ ∈ thetas n := ⟨m.1.act g.1, by simpa using m.2.1, by rw [Test.integral_act, g.2.2, one_smul, m.2.2]⟩
  have m (i) : (φ i).1 ∈ thetas n := e i ▸ act (M.mem_thetas i)
  refine ⟨m, ?_⟩
  filter_upwards [ae_all_iff.2 fun N => M.ae_theta h side chain gen (m N) zero_le_one, gen, M.ae_limit h side P m fun k => (M.tail k).mono
      fun N m i l => by simpa only [e, smul_sub, smul_comm g.1] using act (m i l),
    Scalar.ae_linear h P (fun _ p => (M.scalar_ratio side m p).1) (fun _ p => (M.scalar_ratio side m p).2) p] with x step gen lim lin
  rw [lin, lim _ (((M.tendsto (gen.smul (inv_mem g.2.1))).sub_const (a (c x))).congr fun N => by
    rw [step, one_mul, e, ← Hodge.divisor_act _ g.1, smul_inv_smul])]

end IsModular
end FormsAsCovers.Blur.Equation
