import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.FinitelyAdditiveMeans
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.SecondDifferenceBound
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls Asymptotics
open scoped Matrix.Norms.Elementwise
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

structure IsMoment (Γ : Form ι) : Prop where
  comm (X Y) : Γ X Y = Γ Y X
  nonneg (X) : 0 ≤ Γ X X
  transpose (X) (Y : Cls ι) : Γ X (fun f => (Y f)ᵀ) = Γ X Y

theorem IsMoment.two_mul_le {Γ : Form ι} (h : IsMoment Γ) (X Y) (t : ℝ) : 2 * t * Γ X Y ≤ t ^ 2 * Γ X X + Γ Y Y := by
  have := h.nonneg (t • X - Y)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.comm Y X] at this
  linarith

theorem IsMoment.abs_le {Γ : Form ι} (h : IsMoment Γ) (X Y) : |Γ X Y| ≤ 2⁻¹ * (Γ X X + Γ Y Y) :=
  _root_.abs_le.2 ⟨by linarith [h.two_mul_le X Y (-1)], by linarith [h.two_mul_le X Y 1]⟩

def Form.bracket (Γ : Form κ) : Form κ := ∑ f, ∑ i, ∑ j,
  Γ.compl₁₂ (.single ℝ _ f ∘ₗ .mulRight ℝ (single i j 1) ∘ₗ .proj f) (.single ℝ _ f ∘ₗ .mulRight ℝ (single j i 1) ∘ₗ .proj f)

theorem Form.bracket_apply (Γ : Form κ) (Z Z') :
    Γ.bracket Z Z' = ∑ f, ∑ i, ∑ j, Γ (Pi.single f (Z f * single i j 1)) (Pi.single f (Z' f * single j i 1)) := by
  simp only [bracket, LinearMap.sum_apply]; rfl

theorem Cls.deg_single (M : Cls ι) (f X) : M.deg (Pi.single f X) = (M f * X).trace := by cases f <;> simp [deg]

theorem Law.bracket_push (g : Law (Cls ι)) (R : Matrix ι κ ℝ) (Z Z') : g.bracket (push R Z) (push R Z') =
    ∑ f, ∑ i, ∑ j, g.form (push R (Pi.single f (Z f * single i j 1))) (push R (Pi.single f (Z' f * single j i 1))) := by
  have t (A : Matrix ι κ ℝ) : (A * Rᵀ).trace = (Rᵀ * A).trace := trace_mul_comm ..
  have s {J : Type} [Fintype J] (φ : J → Cls ι → ℝ) : ∑ j, g.mean (φ j) = g.mean fun M => ∑ j, φ j M := by
    simp only [mean, Finset.mul_sum]; exact Finset.sum_comm
  simp only [form, s, bracket, push_single, deg_single]
  congr! 3 with M f
  simp only [push, ← Matrix.mul_assoc, t, trace_mul_single]
  rw [show Rᵀ * M f * R * Z f * Rᵀ * M f * R * Z' f = (Rᵀ * M f * R * Z f) * (Rᵀ * M f * R * Z' f) by simp only [Matrix.mul_assoc]]
  simp only [MulOpposite.op_one, one_smul]
  rw [Finset.sum_comm]; rfl

namespace Chains
variable (S : Chains ι)

def size (x : S.Chain × Matrix ι κ ℝ) : ℝ := S.chainSigmaSq x.1 (push x.2 1) + growth x.2

theorem one_le_size (x : S.Chain × Matrix ι κ ℝ) : 1 ≤ S.size x := le_add_of_nonneg_of_le (sq_nonneg _) (one_le_growth _)

theorem tame {φ : Matrix ι κ ℝ → ℝ} (h : Tame growth φ) : Tame S.size fun x => φ x.2 :=
  (h.comp_tendsto (k := Prod.snd) tendsto_top).trans (.of_norm_le fun x =>
    (Real.norm_of_nonneg (zero_le_one.trans (one_le_growth _))).trans_le (le_add_of_nonneg_left (sq_nonneg _)))

theorem tame_form (B : Form ι) (X Y : Cls κ) : Tame S.size fun x => B (push x.2 X) (push x.2 Y) :=
  S.tame (φ := fun R => B (push R X) (push R Y))
    (.of_smul 4 (B.continuous (continuous_push X) (continuous_push Y)) fun t R => by simp [smul_push]; ring)

structure Bounds (g : S.Chain → Law (Cls ι)) : Prop where
  symm (c i f) : ((g c).val i f).IsSymm
  le (c) {Z : Cls ι} : Z.Nonneg → (g c).formBilinear Z Z ≤ S.chainSigmaSq c Z

variable {S} {g : S.Chain → Law (Cls ι)}

theorem Bounds.isMoment (b : S.Bounds g) (c) : IsMoment (g c).formBilinear := by
  refine ⟨Law.formBilinear_comm _, Law.formBilinear_self_nonneg _, fun X Y => ?_⟩
  simp only [← Law.form_eq, Law.form, Law.mean, deg]
  congr! 4 with i _ f
  rw [← trace_transpose, transpose_mul, b.symm c i f, transpose_transpose, trace_mul_comm]

theorem Bounds.transpose (b : S.Bounds g) (c X) (R : Matrix ι κ ℝ) (Y : Cls κ) :
    (g c).formBilinear X (push R fun f => (Y f)ᵀ) = (g c).formBilinear X (push R Y) := by
  rw [← (b.isMoment c).transpose X (push R Y)]
  congr 1; funext f; simp [push, Matrix.mul_assoc]

variable [L : Fact S.Lawful]

theorem bounds_g : S.Bounds S.g := ⟨L.out.g_symm, fun c => L.out.form_le c⟩
theorem bounds_M : S.Bounds fun _ => S.M := ⟨fun _ => L.out.M_symm, L.out.le_σ⟩

theorem tame_chainSigmaSq_push {Z : Cls κ} (z : Z.Nonneg) : Tame S.size fun x => S.chainSigmaSq x.1 (push x.2 Z) := by
  let t := Fintype.card κ * ‖Z‖
  refine .of_le (((isBigO_refl _ _).const_mul_left (t ^ 2)).add (S.tame_form S.slack Z (t • 1 - Z))) fun x => ?_
  have := (nonneg_sub z.isSymm).push x.2
  rw [push_sub, push_smul] at this ⊢
  refine (abs_sq _).trans_le (((L.out.isHeat x.1).le_smul (z.push _) (nonneg_one.push _) (by positivity) this).trans ?_)
  gcongr
  exact le_add_of_nonneg_right (zero_le_one.trans (one_le_growth _))

theorem Bounds.tame (b : S.Bounds g) (X Y : Cls κ) : Tame S.size fun x => (g x.1).formBilinear (push x.2 X) (push x.2 Y) := by
  have step (X Y : Cls κ) (h : ∀ Z : Cls κ, Z.Nonneg → Tame S.size fun x => (g x.1).formBilinear (push x.2 Z) (push x.2 X)) :
      Tame S.size fun x => (g x.1).formBilinear (push x.2 X) (push x.2 Y) := by
    obtain ⟨t, n⟩ : ∃ t : ℝ, (t • 1 - (Y + fun f => (Y f)ᵀ)).Nonneg := ⟨_, nonneg_sub fun f => isSymm_add_transpose_self _⟩
    refine ((((h _ nonneg_one).const_mul_left t).sub (h _ n)).const_mul_left 2⁻¹).congr_left fun x => ?_
    simp only [Law.formBilinear_comm _ _ (push x.2 X), push_sub, push_add, push_smul]
    simp only [map_sub, map_add, map_smul, b.transpose, smul_eq_mul]
    ring
  refine step X Y fun Z z => step Z X fun W w => .of_le (((tame_chainSigmaSq_push w).add (tame_chainSigmaSq_push z)).const_mul_left 2⁻¹) fun x => ?_
  linarith [(b.isMoment x.1).abs_le (push x.2 W) (push x.2 Z), b.le x.1 (z.push x.2), b.le x.1 (w.push x.2)]

end Chains
open Chains

abbrev State (S : Chains ι) (κ : Type) [Fintype κ] [DecidableEq κ] := Mean (S.size (κ := κ))

namespace State
variable {S : Chains ι} (μ : State S κ) {g : S.Chain → Law (Cls ι)} {Z Z' Ξ : Cls κ} {t ε : ℝ}

def meanInstability (Z : Cls κ) : ℝ := μ.val fun x => S.chainSigmaSq x.1 (push x.2 Z)

def form (g : S.Chain → Law (Cls ι)) : Form κ := by
  refine (LinearMap.mk₂ ℝ (fun X Y (x : S.Chain × Matrix ι κ ℝ) => (g x.1).formBilinear (push x.2 X) (push x.2 Y)) ?_ ?_ ?_ ?_).compr₂ μ.val <;>
    intros <;> ext <;> simp [push_add, push_smul]

abbrev G := μ.form S.g
abbrev Q := μ.form fun _ => S.M

def along (φ : S.Chain → (ι → ℝ) → ℝ) (s : κ → ℝ) : ℝ := μ.val fun x => φ x.1 (x.2 *ᵥ s)

def Coarser (ν : State S κ) : Prop := ∀ φ, Tame S.size φ → (∀ R, Monotone fun c => φ (c, R)) → μ.val φ ≤ ν.val φ

variable [L : Fact S.Lawful]

theorem has_instability_push (z : Z.Nonneg) : μ.Has (fun x => S.chainSigmaSq x.1 (push x.2 Z)) (μ.meanInstability Z) := μ.has (tame_chainSigmaSq_push z)

theorem has_form (b : S.Bounds g) (X Y) : μ.Has (fun x => (g x.1).formBilinear (push x.2 X) (push x.2 Y)) (μ.form g X Y) := μ.has (b.tame X Y)

theorem has_bracket (b : S.Bounds g) (X Y) : μ.Has (fun x => (g x.1).bracket (push x.2 X) (push x.2 Y)) ((μ.form g).bracket X Y) := by
  simp only [Law.bracket_push, Form.bracket_apply]
  exact .sum _ fun _ => .sum _ fun _ => .sum _ fun _ => μ.has_form b _ _

def slack : Form κ := (2 : ℝ) • (μ.Q.bracket - μ.Q)

theorem has_slack (X Y) : μ.Has (fun x => S.slack (push x.2 X) (push x.2 Y)) (μ.slack X Y) :=
  ((μ.has_bracket bounds_M X Y).sub (μ.has_form bounds_M X Y)).mul 2

theorem isMoment (b : S.Bounds g) : IsMoment (μ.form g) where
  comm _ _ := congrArg μ.val (funext fun _ => Law.formBilinear_comm ..)
  nonneg X := (μ.has_form b X X).nonneg fun _ => Law.formBilinear_self_nonneg ..
  transpose _ _ := congrArg μ.val (funext fun _ => b.transpose ..)

theorem form_le (b : S.Bounds g) (z : Z.Nonneg) : μ.form g Z Z ≤ μ.meanInstability Z := (μ.has_form b Z Z).le (μ.has_instability_push z) fun _ => b.le _ (z.push _)

theorem isHeat : IsSublinearSquare μ.meanInstability μ.slack where
  nonneg z := (μ.has_instability_push z).nonneg fun _ => sq_nonneg _
  smul z p := (((μ.has_instability_push z).mul _).congr fun x => by rw [push_smul, (L.out.isHeat _).smul (z.push _) p]).2
  add z w p := (μ.has_instability_push (z.add w)).le (((μ.has_instability_push z).mul _).add ((μ.has_instability_push w).mul _)) fun x => by
    rw [push_add]; exact (L.out.isHeat _).add (z.push _) (w.push _) p
  mono z w := (μ.has_instability_push z).le ((μ.has_instability_push (z.add w)).add (μ.has_slack _ _)) fun x => by
    rw [push_add]; exact (L.out.isHeat _).mono (z.push _) (w.push _)

theorem bogomolov (z : Z.Nonneg) (w : Z'.Nonneg) :
    μ.Q Z Z' - μ.Q.bracket Z Z' + μ.G.bracket Z Z' ≤ 2⁻¹ * (μ.meanInstability (Z + Z') - μ.meanInstability Z) :=
  (((μ.has_form bounds_M _ _).sub (μ.has_bracket bounds_M _ _)).add (μ.has_bracket bounds_g _ _)).le
    (((μ.has_instability_push (z.add w)).sub (μ.has_instability_push z)).mul _) fun x => by
      rw [push_add, ← div_eq_inv_mul]; exact L.out.bogomolov _ (z.push _) (w.push _)

namespace Coarser
variable {μ} {ν : State S κ} (h : μ.Coarser ν)
include h

theorem meanInstability_le (z : Z.Nonneg) : μ.meanInstability Z ≤ ν.meanInstability Z := h _ (tame_chainSigmaSq_push z) fun _ _ _ l => L.out.chainSigmaSq_mono l (z.push _)
theorem G (X) : μ.G X X ≤ ν.G X X := h _ (bounds_g.tame X X) fun _ _ _ l => L.out.g_mono _ l

theorem Q : ν.Q = μ.Q := LinearMap.ext₂ fun X Y =>
  have t := (bounds_M (S := S)).tame X Y
  le_antisymm (neg_le_neg_iff.1 ((μ.val.map_neg _).ge.trans ((h _ t.neg_left fun _ _ _ _ => le_rfl).trans (ν.val.map_neg _).le)))
    (h _ t fun _ _ _ _ => le_rfl)

end Coarser

theorem touch {a : ℝ} (o : 0 ≤ a) (i : (a • Z - 1).Nonneg) (z : Z.Nonneg) (u : (Z + Ξ).Nonneg) (v : (Z - Ξ).Nonneg) (p : 0 < t) (q : t < 1)
    (e : 0 < ε) : ∃ ν : State S κ, μ.Coarser ν ∧
    (1 - t) ^ 2 * ν.meanInstability Z ≤ (1 + t) ^ 2 * μ.meanInstability Z + t * ((2 - t) * μ.slack Z Z - t * μ.slack Ξ Ξ) + ε ∧
    μ.meanInstability (Z + t • Ξ) + μ.meanInstability (Z - t • Ξ) ≤ 2 * μ.meanInstability Z + 2 * t ^ 2 * ν.G Ξ Ξ + ε := by
  choose r l h k using fun x : S.Chain × Matrix ι κ ℝ =>
    L.out.touch x.1 (z.push x.2) (push_add x.2 Z Ξ ▸ u.push _) (push_sub x.2 Z Ξ ▸ v.push _) p q e
  have B := (((μ.has_instability_push z).mul ((1 + t) ^ 2)).add ((((μ.has_slack Z Z).mul (2 - t)).sub ((μ.has_slack Ξ Ξ).mul t)).mul t)).add (μ.const ε)
  have T : Tame S.size fun x => S.chainSigmaSq (r x) (push x.2 Z) :=
    .of_le (B.1.const_mul_left ((1 - t) ^ 2)⁻¹) fun x => (abs_sq _).trans_le ((le_inv_mul_iff₀ (pow_pos (sub_pos.2 q) 2)).2 (h x))
  have T : Tame S.size fun x => S.size (r x, x.2) := by
    refine .add (Tame.of_le ((T.const_mul_left (a ^ 2)).add (S.tame_form S.slack 1 (a • Z - 1))) fun x => ?_) (S.tame (isBigO_refl _ _))
    have := i.push x.2
    rw [push_sub, push_smul] at this ⊢
    exact (abs_sq _).trans_le ((L.out.isHeat _).le_smul (nonneg_one.push _) (z.push _) o this)
  let ν : State S κ := μ.map _ S.one_le_size T
  have back {φ a} (h : ν.Has φ a) : μ.Has (fun x => φ (r x, x.2)) a := ⟨(h.1.comp_tendsto (k := fun x => (r x, x.2)) tendsto_top).trans T, h.2⟩
  refine ⟨ν, fun φ t m => (μ.has t).le (back (ν.has t)) fun x => m x.2 (l x), ((back (ν.has_instability_push z)).mul _).le B h, ?_⟩
  refine ((μ.has_instability_push (z.between u p.le q.le)).add (μ.has_instability_push (z.between' v p.le q.le))).le
    ((((μ.has_instability_push z).mul 2).add ((back (ν.has_form bounds_g Ξ Ξ)).mul _)).add (μ.const ε)) fun x => ?_
  simpa only [push_add, push_sub, push_smul] using k x

theorem touch_all {J : Type} {a : ℝ} (o : 0 ≤ a) (i : (a • Z - 1).Nonneg) (z : Z.Nonneg) (s : Finset J) (Ξ : J → Cls κ) (q : J → ℝ)
    (y : ∀ j f, (Ξ j f).IsSymm)
    (h : ∀ j, ∃ᶠ t : ℝ in 𝓝[>] 0, 2 * μ.meanInstability Z + 2 * t ^ 2 * q j ≤ μ.meanInstability (Z + t • Ξ j) + μ.meanInstability (Z - t • Ξ j)) (e : 0 < ε) :
    ∃ ν : State S κ, μ.Coarser ν ∧ ν.meanInstability Z ≤ μ.meanInstability Z + ε ∧ ∀ j ∈ s, q j ≤ ν.G (Ξ j) (Ξ j) + ε := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨μ, fun _ _ _ => le_rfl, by linarith, by simp⟩
  | cons j s _ ih =>
  let m := Fintype.card κ * ‖Ξ j‖
  let b := m * a + 1
  have b0 : 0 < b := by positivity
  have n (X : Cls κ) (h : (m • 1 - X).Nonneg) : (Z - b⁻¹ • X).Nonneg := by
    convert (((i.smul (by positivity : 0 ≤ m)).add h).add z).smul (inv_pos.2 b0).le using 1
    rw [show m • (a • Z - 1) + (m • 1 - X) + Z = b • Z - X by simp only [b]; module, smul_sub, inv_smul_smul₀ b0.ne']
  let X := b⁻¹ • Ξ j
  have u : (Z + X).Nonneg := by simpa using n (-Ξ j) (by simpa only [norm_neg] using nonneg_sub (Ξ := -Ξ j) fun f => (y j f).neg)
  have E : ∀ᶠ t : ℝ in 𝓝 0, t < 1 ∧
      (1 + t) ^ 2 * (μ.meanInstability Z + ε / 4) + t * ((2 - t) * μ.slack Z Z - t * μ.slack X X) + ε / 4 < (1 - t) ^ 2 * (μ.meanInstability Z + ε) :=
    (eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith))
  obtain ⟨t, h, ⟨t1, l⟩, t0⟩ := ((h j).and_eventually (((((continuous_mul_const b).tendsto' 0 0 (zero_mul b)).eventually E).filter_mono
    nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  have t0 : 0 < t := t0
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ ≤ ε / 4 ∧ δ ≤ t ^ 2 * ε / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨ν, c, f, g⟩ := ih d0
  obtain ⟨ρ, c', f', g'⟩ := ν.touch o i z u (n _ (nonneg_sub (y j))) (mul_pos t0 b0) t1 d0
  refine ⟨ρ, fun φ t m => (c φ t m).trans (c' φ t m), ?_, Finset.forall_mem_cons _ _ |>.2 ⟨?_, fun j m => by linarith [g j m, c'.G (Ξ j)]⟩⟩
  · rw [slack, c.Q, ← slack] at f'
    have : (1 + t * b) ^ 2 * ν.meanInstability Z ≤ (1 + t * b) ^ 2 * (μ.meanInstability Z + ε / 4) := by gcongr; linarith
    exact le_of_mul_le_mul_left (by linarith) (pow_pos (sub_pos.2 t1) 2)
  · have p := c.meanInstability_le (z.between u (mul_pos t0 b0).le t1.le)
    have p' := c.meanInstability_le (z.between' (n _ (nonneg_sub (y j))) (mul_pos t0 b0).le t1.le)
    simp only [X, mul_smul, smul_inv_smul₀ b0.ne'] at p p' g'
    rw [show 2 * (t * b) ^ 2 * ρ.G (b⁻¹ • Ξ j) (b⁻¹ • Ξ j) = 2 * t ^ 2 * ρ.G (Ξ j) (Ξ j) by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp] at g'
    exact le_of_mul_le_mul_left (by linarith) (pow_pos t0 2)

end State
