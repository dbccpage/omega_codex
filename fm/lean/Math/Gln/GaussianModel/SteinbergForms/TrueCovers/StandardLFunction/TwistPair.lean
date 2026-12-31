import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Growth
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Entire
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Defs

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles ComplexConjugate Analysis Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical

variable [Rank] {S : Finset (Place F)} {Φ : AdelicMatrices → ℂ} {φ φ' : AdelicMatricesˣ → ℂ} {α α' : Place F → Fin n → ℂ}

theorem isMirrored (h : IsForm S α φ) (k : IsForm S α' φ') (b : IsBalanced Φ) (p : IsSteep Φ) (q : IsSteep (transform Φ)) (u : IsUsual S Φ)
    (w : IsUsual S (transform Φ)) {x c} (z : c ≠ 0) (ne : ∫ g in core S, term Φ (fun g => φ (x * g)) (n + 2) g ≠ 0)
    (direct : ∀ g ∈ core S, Φ g ≠ 0 → φ' (x * g) = c * φ (x * g)) (dual : ∀ g ∈ core S, transform Φ g ≠ 0 → φ' (x * g⁻¹) = c * φ (x * g⁻¹)) :
    IsMirrored (traces S α - traces S α') := by
  have same {Φ φ φ'} (e : ∀ g ∈ core S, Φ g.1 ≠ 0 → φ' g = c * φ g) (s) : ∫ g in core S, term Φ φ' s g = c * ∫ g in core S, term Φ φ s g :=
    .trans (setIntegral_congr_fun (isOpen_core S).measurableSet fun g i => by
      by_cases z : Φ g = 0
      exacts [by simp [term, z], by simp only [term, e g i z]; ring]) (integral_const_mul ..)
  have A := orderOne_zeta h.1 b p q x c
  have B := orderOne_zeta k.1 b p q x 1
  have d {Z : ℂ → ℂ} (d : Differentiable ℂ Z) : Differentiable ℂ fun s => conj (Z (1 - conj s)) := fun s =>
    (differentiableAt_conj_conj_iff (f := fun s => Z (1 - s))).2 (by fun_prop)
  refine ⟨_, _, A, B, Function.ne_iff.2 ⟨n + 2, ?_⟩, ⟨n + 1, fun s l => ?_⟩, 0, 0,
    eq_of_large (A.1.fun_mul (d B.1)) ((Differentiable.fun_mul (by fun_prop) B.1).fun_mul (d A.1)) (σ := n + 1) fun s l => ?_⟩
  · have l : n + 1 < (n + 2 : ℂ).re := by simp
    rw [zeta_eq k.1 b x l, k.euler_direct l x b.1 u, same direct, one_mul]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero z ne)
  all_goals beta_reduce; rw [zeta_eq h.1 b x l, zeta_eq k.1 b x l, h.euler_direct l x b.1 u, k.euler_direct l x b.1 u, same direct]
  · have l : 1 < s.re := (le_add_of_nonneg_left n.cast_nonneg).trans_lt l
    simp only [Pi.sub_apply, sub_div, (summable_traces h.norm l).tsum_sub (summable_traces k.norm l), Complex.exp_sub, euler]; field_simp
  · have l : n + 1 < (conj s).re := l
    rw [zeta_one_sub h.1 b x l, zeta_one_sub k.1 b x l, h.euler_dual l x b.1 w, k.euler_dual l x b.1 w, same dual, euler_inv h.norm, euler_inv k.norm]
    simp only [map_mul conj, Complex.conj_conj, zero_mul, add_zero, Complex.exp_zero, one_mul]; ring

theorem norm_eq_one {v : Place F} {a : v.adicCompletion F} (l : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  rw [← sub_add_cancel a 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (l.ne.trans_eq norm_one.symm), norm_one, max_eq_right l.le]

def conductor : ℕ := (Automorphic.Tate.exists_conductor F).choose

theorem conductor_ne_zero : conductor ≠ 0 := (Automorphic.Tate.exists_conductor F).choose_spec.1

structure IsLevel (S : Finset (Place F)) (P Q : ℕ) : Prop where
  one : 1 < Q
  eq : 2 * conductor * Q = P
  small : ∀ v ∈ S, ‖(Q : v.adicCompletion F)‖ < 1
  coprime : ∀ v ∉ S, (pnorm v).Coprime P
  different : ∀ v ∉ S, ‖ev v (Automorphic.Tate.different F).1‖ = 1

abbrev deep (S) (P : ℕ) := test S P (2 / P ^ 2)

namespace IsLevel
variable {P Q : ℕ} (l : IsLevel S P Q) {γ : Inf → ℂ} {ξ : AdelicMatrices}
include l

theorem ne_zero : P ≠ 0 := l.eq ▸ mul_ne_zero (mul_ne_zero two_ne_zero conductor_ne_zero) l.one.ne_bot

theorem dvd : Q ∣ P := Dvd.intro_left _ l.eq

theorem units {z : Idele F} (a : ∀ v ∉ S, ‖ev v z.1‖ = 1) (b : z.1 - 1 ∈ multiples F Q) : (∀ v, ‖ev v z.1‖ = 1) ∧ z.1 - 1 ∈ multiples F Q :=
  ⟨fun v => (em (v ∈ S)).elim (fun s => norm_eq_one (by simpa only [map_sub, map_one] using (b v).trans_lt (l.small v s))) (a v), b⟩

theorem unit (v) (s : v ∉ S) : ‖algebraMap F (v.adicCompletion F) (2 / P ^ 2)‖ = 1 := by
  rw [map_div₀, map_pow, map_natCast, map_ofNat, norm_div, norm_pow, norm_nat_eq_one.2 (l.coprime v s), one_pow, div_one]
  exact_mod_cast norm_nat_eq_one.2 ((l.coprime v s).coprime_dvd_right (n := 2) ⟨_, l.eq ▸ mul_assoc ..⟩)

theorem usual : IsUsual S (deep S P γ) := isUsual_test fun v s => (l.unit v s).le

theorem divides (h : ξ ∈ lattice S P) : Divides P ξ := fun i j v => (em (v ∈ S)).elim (h.2 v · i j) fun s =>
  (mem_whole.1 (mem_order.1 h.1 v s) i j).trans (norm_nat_eq_one.2 (l.coprime v s)).ge

theorem near (z : deep S P γ ξ ≠ 0) : ξ.det - 1 ∈ multiples F Q := multiples_le l.dvd (taylor l.ne_zero (l.divides (mem_of_test z))).1

theorem far (z : transform (deep S P γ) ξ ≠ 0) : algebraMap F _ (P ^ 2 / 2) ^ n * ξ.det - 1 ∈ multiples F Q := by
  rw [transform_test] at z
  have k (i j) : conductor * (P * (ξ - withArch 0 (algebraMap F (Adele F) (2 / P ^ 2)) • (1 : AdelicMatrices)) i j) ∈ integral F := by
    refine (Automorphic.Tate.exists_conductor F).choose_spec.2 _ fun u o => .trans (congrArg psi ?_)
      (psi_period (y := .single j i (u * P)) (base_add (Divides.mem fun a b => ?_) (funext fun p => ?_)) (left_ne_zero_of_mul z))
    · rw [Matrix.trace_single_mul, smul_eq_mul, mul_assoc]
    · rw [Matrix.single_apply]; split
      exacts [fun v => by grw [map_mul, norm_mul, o.2 v, one_mul, map_natCast], zero_mem _]
    · rw [infinite_apply, Matrix.single_apply]; split <;> simp [norm_le_zero_iff.1 o.1]
  suffices _ by simpa only [Matrix.det_smul, Fintype.card_fin] using (taylor (x := algebraMap F (Adele F) (P ^ 2 / 2) • ξ) l.one.ne_bot this).1
  refine fun i j v => le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (k i j v))
  rw [← norm_mul]; refine (congrArg norm ?_).le
  simp only [map_sub, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ev_withArch, ev_algebraMap, map_div₀, map_pow, map_natCast, map_ofNat, ← l.eq]
  have : (Q : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 l.one.ne_bot
  have := conductor_ne_zero
  push_cast; field_simp

theorem balanced (s : ∃ g : SchwartzMap Inf ℂ, ∀ u, γ u = g u) : IsBalanced (deep S P γ) := by
  have zero : 0 - 1 ∉ multiples F Q := fun k => by
    have := Fact.mk l.one
    simpa using norm_congr (Ideal.mem_span_singleton.2 (exists_nat_mul (F := F) (a := 0 - 1) l.one.ne_bot (by simpa using k)))
  exact ⟨isBruhat_test l.ne_zero s, fun x e => not_not.1 fun z => zero (e ▸ l.near z), fun x e => not_not.1 fun z => zero (by simpa only [e, mul_zero] using l.far z)⟩

theorem exists_far : ∃ a : Fˣ, ∀ γ, ∀ g ∈ core S, transform (deep S P γ) g ≠ 0 → (∀ v, ‖ev v (diag a * det g).1‖ = 1) ∧ (diag a * det g).1 - 1 ∈ multiples F Q := by
  refine ⟨.mk0 ((P : F) ^ 2 / 2) (by simpa using l.ne_zero) ^ n, fun γ g o z => l.units (fun v s => ?_) ?_⟩ <;>
    rw [Units.val_mul, map_pow, Units.val_pow_eq_pow_val, diag_val, val_det, Units.val_mk0]
  · rw [map_mul, norm_mul, norm_core o s, map_pow, norm_pow, ev_algebraMap, ← inv_div, map_inv₀, norm_inv, l.unit v s]; simp
  · exact l.far z

end IsLevel

theorem IsForm.exists_deep (h : IsForm S α φ) {x} (ne : φ x ≠ 0) : ∃ δ > 0, ∀ {P Q χ}, IsLevel S P Q → (∀ v ∈ S, ‖(Q : v.adicCompletion F)‖ < δ) →
    (∀ v ∉ S, charAt v χ ≠ 0) → IsDeep P χ → ∀ γ : Inf → ℝ, (∃ g : SchwartzMap Inf ℂ, ∀ u, γ u = g u) → (∀ u, 0 ≤ γ u) → γ 0 = 1 →
      ∃ t > 0, ∫ g in core S, term (deep S P fun u => (gauss t u * γ u : ℝ)) (fun g => φ (x * g) * pull χ (det (x * g))) (n + 2) g ≠ 0 := by
  refine (h.exists_ne ne (n + 2)).imp fun δ narrow => ⟨narrow.1, fun {P Q χ} l small u high γ s pos one => ?_⟩
  have conv := (h.twist u).direct (l.balanced s).1 x
  refine narrow.2 P _ γ _ (pull χ (det x)) (fun v s => (norm_nat_le_of_dvd v l.dvd).trans (small v s).le)
    pos one (Circle.coe_ne_zero _) conv (conv.integrable (by simp)).integrableOn fun g o k => ?_
  obtain ⟨p, q⟩ := taylor l.ne_zero (l.divides k)
  rw [map_mul det, map_mul, Circle.coe_mul, high (det g) _ (l.units (z := det g) (fun _ => norm_core o) (multiples_le l.dvd p)).1 p q]; ring

theorem IsLevel.mirrored {P Q t x χ} (l : IsLevel S P Q) (h : IsForm S α φ) (p : 0 < t) (ne : ∫ g in core S, term (deep S P (gauss t ·)) (fun g => φ (x * g)) (n + 2) g ≠ 0)
    (u : ∀ v ∉ S, charAt v χ ≠ 0) (shallow : IsShallow Q χ) : IsMirrored (traces S α - traces S fun v i => charAt v χ * α v i) := by
  refine isMirrored h (h.twist u) (l.balanced (exists_schwartz p)) ((isSteep_base p).shift _ _) ?_ l.usual (l.usual.transform l.different)
    (pull χ (det x)).coe_ne_zero ne (fun g o z => ?_) fun g o z => ?_
  · rw [funext (f := transform (deep S P (gauss t ·))) fun _ => transform_test]; exact (isSteep_transform p).shift _ _
  · rw [mul_comm, map_mul det, map_mul (pull χ), Circle.coe_mul, (l.units (z := det g) (fun _ => norm_core o) (l.near z)).elim (shallow (det g)), mul_one]
  · obtain ⟨a, k⟩ := l.exists_far
    have := (k _ g o z).elim (shallow _)
    rw [map_mul, GaussianFoundations.HeckeCharacters₂.pull_diag, one_mul, Circle.coe_eq_one] at this
    rw [mul_comm, map_mul det, map_mul (pull χ), map_inv, map_inv, this, inv_one, mul_one]

end SteinbergForms.Actual.Linear
