import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic
import Gln.GaussianModel.RankTwo.Automorphic.Reflection.GroupAlgebra
import Gln.GaussianModel.RankTwo.Automorphic.Reflection.LargeHeightRatios

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset ComplexConjugate Filter Topology
open Complex (I)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {a b : Ideal (𝓞 F) → ℂ} {B T x Z : ℝ} {𝔫 𝔯 : Ideal (𝓞 F)} {ψ : Hecke F} {S P : Finset (Place F)}

@[fun_prop] theorem continuous_bump : Continuous bump := (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)

theorem abs_bump (x) : |bump x| ≤ 1 := by
  rw [bump, abs_of_nonneg (expNegInvGlue.nonneg _), expNegInvGlue]; split_ifs with h
  exacts [zero_le_one, Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_pos.2 (not_le.1 h)).le)]

theorem bump_eq_zero (h : 1 ≤ |x|) : bump x = 0 := expNegInvGlue.zero_of_nonpos (by simpa)

@[fun_prop] theorem continuous_term : Continuous fun x => term a B T x 𝔫 := by unfold term; fun_prop

theorem norm_term : ‖term a B T x 𝔫‖ ≤ ‖a 𝔫‖ * √(wt 𝔫) := by
  grw [term, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_bump]
  simp [wt, div_eq_mul_inv, abs_of_nonneg]

theorem term_ne_zero (l : 1 ≤ B) (h : term a B T x 𝔫 ≠ 0) : a 𝔫 ≠ 0 ∧ 𝔫 ≠ ⊥ ∧ |x - lg 𝔫| ≤ B⁻¹ := by
  have p := one_pos.trans_le l
  refine ⟨fun z => h (by simp [term, z]), fun z => h (by simp [term, z]), le_of_not_ge fun k => h ?_⟩
  rw [term, bump_eq_zero (by rwa [abs_mul, abs_of_pos p, ← inv_le_iff_one_le_mul₀' p])]; simp

theorem sum_term (l : 1 ≤ B) (le : (x + 1).exp ≤ Z) (g : _ → ℂ) :
    ∑ 𝔫 ∈ ideals F (x + 1).exp, term a B T x 𝔫 * g 𝔫 = ∑ 𝔫 ∈ ideals F Z, term a B T x 𝔫 * g 𝔫 :=
  sum_subset (fun _ => by simp only [mem_ideals]; grind) fun _ _ n => mul_eq_zero_of_left (not_not.1 fun h =>
    have ⟨_, h, k⟩ := term_ne_zero l h; n (mem_exp.2 ⟨h, by linarith [abs_le.1 k, inv_le_one_of_one_le₀ l]⟩)) _

theorem continuous_sum (l : 1 ≤ B) {g : ℝ → _ → ℂ} (c : ∀ 𝔫, Continuous (g · 𝔫)) :
    Continuous fun x : ℝ => ∑ 𝔫 ∈ ideals F (x + 1).exp, term a B T x 𝔫 * g x 𝔫 := continuous_iff_continuousAt.2 fun x =>
  (continuous_finsetSum (ideals F (x + 1 + 1).exp) fun 𝔫 _ => continuous_term.mul (c 𝔫)).continuousAt.congr
    ((eventually_le_nhds (lt_add_one x)).mono fun _ h => (sum_term l (by gcongr (?_ + 1 : ℝ).exp) _).symm)

theorem continuous_twistedIdealSum (l : 1 ≤ B) : Continuous (twistedIdealSum a B T ψ) := continuous_sum l fun _ => continuous_const

def twist (ψ : Hecke F) (T : ℝ) : Ideal (𝓞 F) →* ℂ where
  toFun 𝔫 := ψ.χ 𝔫 * Complex.exp ((-T * lg 𝔫 : ℝ) * I)
  map_one' := by rw [map_one]; simp [lg]
  map_mul' 𝔫 𝔪 := by
    obtain rfl | n := eq_or_ne 𝔫 0
    · simp only [zero_mul, map_zero]
    obtain rfl | m := eq_or_ne 𝔪 0
    · simp only [zero_mul, mul_zero, map_zero]
    rw [map_mul, mul_mul_mul_comm (ψ.χ 𝔫) (Complex.exp _), ← Complex.exp_add, logAbsNorm_mul n m]; push_cast; ring_nf

theorem characterSum_dilate_eq_shift (n : 𝔯 ≠ ⊥) : twistedIdealSum (dilate 𝔯 a) B T ψ x = √(wt 𝔯) * twist ψ T 𝔯 * twistedIdealSum a B T ψ (x - lg 𝔯) := by
  have e (a x 𝔫) : term a B T x 𝔫 * ψ.χ 𝔫 = a 𝔫 * (√(wt 𝔫) * twist ψ T 𝔫 * bump (B * (x - lg 𝔫))) := by
    simp only [term, twist, MonoidHom.coe_mk, OneHom.coe_mk, wt, lg, Real.sqrt_inv, Complex.ofReal_inv]; ring
  simp only [twistedIdealSum, e, sum_dilate n, mul_sum]
  refine sum_congr (by rw [sub_add_eq_add_sub, Real.exp_sub, exp_logAbsNorm n]) fun 𝔪 m => ?_
  rw [wt_mul, Real.sqrt_mul (wt_nonneg _), map_mul, logAbsNorm_mul n (mem_exp.1 m).1, sub_sub]; push_cast; ring

variable (S) in
structure Setup where
  (t T u h κ κ' : ℝ) (𝔮 : Place F) (X : Family 𝔮 (t ^ 50)) (ε ε' : X.ι → ℂ)
  one : 1 ≤ t
  mem : h ∈ Set.Icc 0 1
  notMem : 𝔮 ∉ S
  le (i) : ‖ε i‖ ≤ 1
  le' (i) : ‖ε' i‖ ≤ 1

def form {R} [CommRing R] (S : Finset (Place F)) (f : Place F → R) : (Place F → ℤ) →+ R :=
  .mk' (fun k => ∑ w ∈ S, k w * f w) fun _ _ => by simp [add_mul, sum_add_distrib]

theorem form_single {R} [CommRing R] {f : Place F → R} {w} (m : w ∈ S) : form S f (Pi.single w 1) = f w := by simp [form, Pi.single_apply, m]

abbrev shift (S : Finset (Place F)) := form S (lg ·.asIdeal)

namespace Setup
variable (o : Setup S)

theorem big : 1 ≤ o.t ^ 50 := one_le_pow₀ o.one

def z (i : o.X.ι) (k : Place F → ℤ) : ℂ := ∏ w ∈ S, twist (o.X.ψ i) o.T w.asIdeal ^ k w

theorem norm_twist (i) {w} (m : w ∈ S) : ‖twist (o.X.ψ i) o.T w.asIdeal‖ = 1 := by
  refine (norm_mul ..).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, mul_one, GaussianFoundations.Statement.Hecke.norm_eq _ _ w.ne_bot]
  rw [(o.X.admissible i).modulus, isCoprime_place, place_dvd_iff]; exact fun h => o.notMem (h ▸ m)

theorem norm_z (i k) : ‖o.z i k‖ = 1 := by rw [z, norm_prod]; exact prod_eq_one fun w m => by simp [o.norm_twist i m]

theorem z_add (i k l) : o.z i (k + l) = o.z i k * o.z i l := by
  rw [z, z, z, ← prod_mul_distrib]; exact prod_congr rfl fun w m => zpow_add₀ (norm_ne_zero_iff.1 (by simp [o.norm_twist i m])) ..

theorem z_neg (i k) : o.z i (-k) = conj (o.z i k) := by rw [← Complex.inv_eq_conj (o.norm_z i k)]; simp [z]

theorem z_single (i) {w} (m : w ∈ S) : o.z i (Pi.single w 1) = twist (o.X.ψ i) o.T w.asIdeal := by simp [z, Pi.single_apply, m]

def pair (f g : o.X.ι → C(ℝ, ℂ)) (k : (Place F → ℤ) × ℝ) : ℂ :=
  (o.t ^ 50 : ℝ) * ∫ x in 0..o.h, ∑ i, o.X.w i * (o.z i k.1 * (f i (o.u + k.2 + x - shift S k.1) * conj (g i (o.u + k.2 + x))))

def Removes (e : Place F → ℤ) (s d : ℂ) (r : ℝ) (f f' : o.X.ι → C(ℝ, ℂ)) : Prop := ∀ i x,
  f' i x = f i x - s * r * o.z i e * f i (x - shift S e) + d * r ^ 2 * o.z i e ^ 2 * f i (x - shift S e - shift S e)

variable {o} {e : Place F → ℤ} {s d : ℂ} {r : ℝ} {f f' : o.X.ι → C(ℝ, ℂ)}

theorem combine {f g k l : ℝ → ℂ} {c : ℂ} {h} (cg : Continuous g) (ck : Continuous k) (cl : Continuous l) (e : ∀ x, f x = g x - s * k x + d * l x) :
    c * ∫ x in 0..h, f x = (c * ∫ x in 0..h, g x) - s • (c * ∫ x in 0..h, k x) + d • (c * ∫ x in 0..h, l x) := by
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul, smul_eq_mul]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) ..

theorem Removes.left (h : o.Removes e s d r f f') (g) : o.pair f' g = act (factor (e, 0) s d r) (o.pair f g) := by
  ext k; rw [factor, act_poly]
  refine combine (by fun_prop) (by fun_prop) (by fun_prop) fun x => ?_
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Prod.fst_add, Prod.snd_add, z_add, map_add, h _ _]; congr! 1; ring_nf

theorem Removes.right (h : o.Removes e s d r f f') (g) : o.pair g f' = act (factor (-(e, shift S e)) (conj s) (conj d) r) (o.pair g f) := by
  ext k; rw [factor, act_poly]
  refine combine (by fun_prop) (by fun_prop) (by fun_prop) fun x => ?_
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Prod.fst_add, Prod.snd_add, z_add, map_add, h _ _, Prod.neg_mk, z_neg, map_neg,
    map_sub, map_mul, map_pow, Complex.conj_ofReal]; congr! 1; ring_nf

def mirror (ε : o.X.ι → ℂ) (κ : ℝ) (f : o.X.ι → C(ℝ, ℂ)) (i : o.X.ι) : C(ℝ, ℂ) := ⟨fun x => ε i * conj (f i (κ - x)), by fun_prop⟩

theorem Removes.mirror (h : o.Removes e s d r f f') (ε κ) : o.Removes (-e) (conj s) (conj d) r (mirror ε κ f) (mirror ε κ f') := fun i x => by
  simp only [Setup.mirror, ContinuousMap.coe_mk, h _ _, z_neg, map_neg, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal]; ring_nf

variable (o)

def waves (a : Ideal (𝓞 F) → ℂ) (i : o.X.ι) : C(ℝ, ℂ) := ⟨twistedIdealSum a _ o.T (o.X.ψ i), continuous_twistedIdealSum o.big⟩

def long (a b : Ideal (𝓞 F) → ℂ) := o.pair (o.waves a) (o.waves b)

def short (a b : Ideal (𝓞 F) → ℂ) := o.pair (mirror o.ε o.κ (o.waves a)) (mirror o.ε' o.κ' (o.waves b))

theorem removes {c v α β Q} (one : ∀ v, c v 0 = 1) (m : v ∈ S) (n : v ∉ Q) (e : c v = sym α β) :
    o.Removes (Pi.single v 1) (α + β) (α * β) √(wt v.asIdeal) (o.waves (euler (without Q c))) (o.waves (euler (without (insert v Q) c))) := fun i x => by
  have : o.waves (euler (without (insert v Q) c)) i x = o.waves (euler (without Q c)) i x - (α + β) * o.waves (dilate v.asIdeal (euler (without Q c))) i x +
      α * β * o.waves (dilate v.asIdeal (dilate v.asIdeal (euler (without Q c)))) i x := by
    simp only [waves, ContinuousMap.coe_mk, twistedIdealSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, term]
    exact sum_congr rfl fun 𝔫 k => by rw [euler_without_eq one n e (mem_exp.1 k).1]; ring
  rw [this]; simp only [waves, ContinuousMap.coe_mk, characterSum_dilate_eq_shift v.ne_bot, o.z_single i m, form_single m]; ring

theorem act_prod {G} [AddCommGroup G] {r : Place F → _} (L : Finset (Place F) → G → ℂ) (h : ∀ v ∈ P, ∀ Q, v ∉ Q → L (insert v Q) = act (r v) (L Q)) :
    L P = act (∏ v ∈ P, r v) (L ∅) := by
  induction P using Finset.induction with
  | empty => simp
  | insert v Q n ih => rw [forall_mem_insert] at h; rw [prod_insert n, act_mul, h.1 Q n, ih h.2]

variable {c c' : Place F → ℕ → ℂ} {α β α' β' : Place F → ℂ} (sub : P ⊆ S) (one : ∀ v, c v 0 = 1) (one' : ∀ v, c' v 0 = 1)
  (roots : ∀ v ∈ P, c v = sym (α v) (β v)) (e' : ∀ v, c' v = sym (α' v) (β' v))
include sub one one' roots e'

theorem long_eq : o.long (euler (without P c)) (euler (without S c')) = act ((∏ w ∈ P, factor (step w 0) (α w + β w) (α w * β w) √(wt w.asIdeal)) *
    ∏ w ∈ S, factor (-step w (lg w.asIdeal)) (conj (α' w + β' w)) (conj (α' w * β' w)) √(wt w.asIdeal)) (o.long (euler c) (euler c')) := by
  rw [act_mul]
  refine (act_prod (fun Q => o.long (euler (without Q c)) _) fun v m _ n => (o.removes one (sub m) n (roots v m)).left _).trans (congrArg _ ?_)
  simpa only [without_empty] using act_prod (P := S) (fun Q => o.long (euler c) (euler (without Q c')))
    (r := fun w => factor (-step w (lg w.asIdeal)) (conj (α' w + β' w)) (conj (α' w * β' w)) √(wt w.asIdeal)) fun v m _ n =>
    ((o.removes one' m n (e' v)).right _).trans (by rw [form_single m]; rfl)

theorem short_eq : o.short (euler (without P c)) (euler (without S c')) = act ((∏ w ∈ P, factor (-step w 0) (conj (α w + β w)) (conj (α w * β w)) √(wt w.asIdeal)) *
    ∏ w ∈ S, factor (step w (lg w.asIdeal)) (α' w + β' w) (α' w * β' w) √(wt w.asIdeal)) (o.short (euler c) (euler c')) := by
  rw [act_mul]
  refine (act_prod (fun Q => o.short (euler (without Q c)) _) (r := fun w => factor (-step w 0) (conj (α w + β w)) (conj (α w * β w)) √(wt w.asIdeal))
    fun v m _ n => (((o.removes one (sub m) n (roots v m)).mirror _ _).left _).trans (by simp [step, short])).trans (congrArg _ ?_)
  simpa only [without_empty] using act_prod (P := S) (fun Q => o.short (euler c) (euler (without Q c')))
    (r := fun w => factor (step w (lg w.asIdeal)) (α' w + β' w) (α' w * β' w) √(wt w.asIdeal)) fun v m _ n =>
    (((o.removes one' m n (e' v)).mirror _ _).right _).trans (by simp [step, short, form_single m])

end Automorphic.Reflection.Setup
