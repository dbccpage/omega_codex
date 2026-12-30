import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.ConvexCone
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls
variable {ι : Type} [Fintype ι]

theorem Cls.Nonneg.between {Z Ξ : Cls ι} {t : ℝ} (z : Z.Nonneg) (u : (Z + Ξ).Nonneg) (p : 0 ≤ t) (q : t ≤ 1) : (Z + t • Ξ).Nonneg := by
  convert (z.smul (sub_nonneg.2 q)).add (u.smul p) using 1
  module

theorem Cls.Nonneg.between' {Z Ξ : Cls ι} {t : ℝ} (z : Z.Nonneg) (u : (Z - Ξ).Nonneg) (p : 0 ≤ t) (q : t ≤ 1) : (Z - t • Ξ).Nonneg := by
  convert (z.smul (sub_nonneg.2 q)).add (u.smul p) using 1
  module

namespace Law

theorem mean_le {α : Type} (X : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a ≤ ψ a) : X.mean φ ≤ X.mean ψ :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (X.nonneg i)

theorem zero_le_mean {α : Type} (X : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) : 0 ≤ X.mean φ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (X.nonneg i) (h _)

variable (g : Law (Cls ι)) (Z Z' : Cls ι)

def formBilinear : Form ι := by
  refine LinearMap.mk₂ ℝ g.form ?_ ?_ ?_ ?_ <;> intros <;>
    simp only [form, mean, deg_add, deg_smul, ← Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum] <;> congr! 1 <;> ring

def bracketL : Form ι := by
  refine LinearMap.mk₂ ℝ g.bracket ?_ ?_ ?_ ?_ <;> intros <;>
    simp only [bracket, mean, Fintype.sum_bool, ← Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum] <;> congr! 1 <;>
    simp [Matrix.mul_add, Matrix.add_mul] <;> ring

theorem form_eq : g.form Z Z' = g.formBilinear Z Z' := rfl
theorem bracket_eq : g.bracket Z Z' = g.bracketL Z Z' := rfl
theorem formBilinear_comm : g.formBilinear Z Z' = g.formBilinear Z' Z := by simp only [← form_eq, form, mul_comm]
theorem formBilinear_self_nonneg : 0 ≤ g.formBilinear Z Z := g.zero_le_mean fun M => mul_self_nonneg (M.deg Z)

theorem bracketL_comm : g.bracketL Z Z' = g.bracketL Z' Z := by
  simp only [← bracket_eq, bracket]
  congr! 3 with M f
  rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]

end Law

namespace Chains
variable (S : Chains ι)

def chainSigmaSq (c : S.Chain) (Z : Cls ι) : ℝ := S.σ c Z ^ 2

def slack : Form ι := (2 : ℝ) • (S.M.bracketL - S.M.formBilinear)

theorem slack_apply (Z Z') : S.slack Z Z' = 2 * (S.M.bracketL Z Z' - S.M.formBilinear Z Z') := rfl

namespace Lawful
variable {S} (L : S.Lawful) {Z Ξ : Cls ι} {ε t : ℝ}
include L

theorem bracket_nonneg (c) {Z' : Cls ι} (z : Z.Nonneg) (z' : Z'.Nonneg) : 0 ≤ (S.g c).bracket Z Z' := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg ((S.g c).nonneg i) (Finset.sum_nonneg fun f _ => ?_)
  have h := z.push ((S.g c).val i f) f
  rw [push, L.g_symm c i f] at h
  obtain ⟨n, v, e⟩ := posSemidef_iff_eq_sum_vecMulVec.1 (z' f)
  rw [e, Matrix.mul_sum, trace_sum]
  exact Finset.sum_nonneg fun j _ => by rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]; exact h.dotProduct_mulVec_nonneg _

theorem isHeat (c) : IsSublinearSquare (S.chainSigmaSq c) S.slack where
  nonneg _ := sq_nonneg _
  smul {Z t} z p := by
    rw [chainSigmaSq, chainSigmaSq, ← mul_pow, (L.σ_smul c z p).antisymm]
    obtain rfl | q := p.eq_or_lt
    · simpa using L.σ_nonneg c nonneg_zero
    have := L.σ_smul c (z.smul p) (inv_nonneg.2 p)
    rwa [inv_smul_smul₀ q.ne', le_inv_mul_iff₀ q] at this
  add {Z Z' t} z z' p := by
    refine (pow_le_pow_left₀ (L.σ_nonneg c (z.add z')) (L.σ_add c z z') 2).trans ?_
    have := two_mul_le_add_mul_sq (a := S.σ c Z) (b := S.σ c Z') p
    unfold chainSigmaSq
    linarith
  mono z z' := by
    have := L.bogomolov c z z'
    have := L.bracket_nonneg c z z'
    rw [slack_apply, chainSigmaSq, chainSigmaSq, ← Law.form_eq, ← Law.bracket_eq]
    linarith

theorem chainSigmaSq_mono {c c'} (l : c ≤ c') (z : Z.Nonneg) : S.chainSigmaSq c Z ≤ S.chainSigmaSq c' Z := pow_le_pow_left₀ (L.σ_nonneg c z) (L.σ_mono l z) 2

theorem chainSigmaSq_le_of_sigma_le {c c'} (z : Z.Nonneg) (h : S.σ c' Z ≤ S.σ c Z) : S.chainSigmaSq c' Z ≤ S.chainSigmaSq c Z := pow_le_pow_left₀ (L.σ_nonneg c' z) h 2

theorem chainSigmaSq_eq (c) (z : Z.Nonneg) : S.chainSigmaSq c Z = S.σ₀ c Z ^ 2 + (S.g c).formBilinear Z Z := L.σ_sq c z

theorem form_le (c) (z : Z.Nonneg) : (S.g c).formBilinear Z Z ≤ S.chainSigmaSq c Z := by linarith [L.chainSigmaSq_eq c z, sq_nonneg (S.σ₀ c Z)]

theorem spread (c) (z : Z.Nonneg) (p : (Z + Ξ).Pos) (e : 0 < ε) : ∃ c', c ≤ c' ∧ S.chainSigmaSq c' (Z + Ξ) ≤ S.chainSigmaSq c (Z + Ξ) ∧
    S.chainSigmaSq c (Z + Ξ) ≤ S.chainSigmaSq c Z + 2 * (S.g c).formBilinear Z Ξ + 2 * (S.σ₀ c (Z + Ξ) * S.σ₀ c Z) + (S.g c').formBilinear Ξ Ξ + ε := by
  obtain ⟨c', l, a, b, d⟩ := L.refine c p e
  refine ⟨c', l, L.chainSigmaSq_le_of_sigma_le p.nonneg a, ?_⟩
  have d := d Z z
  have m := L.g_mono Z l
  have h := L.chainSigmaSq_eq c' p.nonneg
  simp only [Law.form_eq, map_add, LinearMap.add_apply, Law.formBilinear_comm _ Ξ Z] at d m h
  linarith [L.chainSigmaSq_mono l p.nonneg, L.form_le c z]

theorem touch_pos (c) (z : Z.Pos) (u : (Z + Ξ).Nonneg) (v : (Z - Ξ).Nonneg) (p : 0 < t) (q : t < 1) (e : 0 < ε) : ∃ c', c ≤ c' ∧
    (1 - t) ^ 2 * S.chainSigmaSq c' Z ≤ (1 + t) ^ 2 * S.chainSigmaSq c Z + t * ((2 - t) * S.slack Z Z - t * S.slack Ξ Ξ) ∧
    S.chainSigmaSq c (Z + t • Ξ) + S.chainSigmaSq c (Z - t • Ξ) ≤ 2 * S.chainSigmaSq c Z + 2 * t ^ 2 * (S.g c').formBilinear Ξ Ξ + 6 * ε := by
  let K (Ξ : Cls ι) := (1 + t) ^ 2 * S.chainSigmaSq c Z + S.slack (Z + t • Ξ) (t • (Z - Ξ))
  obtain ⟨k, k0, k1, k2⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (K Ξ)).and (eventually_ge_atTop (K (-Ξ))))).exists
  obtain ⟨b, l, hb, small, -⟩ := L.refine c z (by positivity : 0 < ε ^ 2 / k)
  have hb := L.chainSigmaSq_le_of_sigma_le z.nonneg hb
  have key (Ξ : Cls ι) (u : (Z + Ξ).Nonneg) (v : (Z - Ξ).Nonneg) (k1 : K Ξ ≤ k) : ∃ c', c ≤ c' ∧
      (1 - t) ^ 2 * S.chainSigmaSq c' Z ≤ (1 + t) ^ 2 * S.chainSigmaSq c Z + t * ((2 - t) * S.slack Z Z - t * S.slack Ξ Ξ) ∧
      S.chainSigmaSq c (Z + t • Ξ) ≤ S.chainSigmaSq c Z + 2 * t * (S.g b).formBilinear Z Ξ + t ^ 2 * (S.g c').formBilinear Ξ Ξ + 3 * ε := by
    have e1 : (1 - t) • Z + t • (Z + Ξ) = Z + t • Ξ := by module
    have y : (Z + t • Ξ).Pos := e1 ▸ (z.smul (sub_pos.2 q)).add (u.smul p.le)
    obtain ⟨c', l', h, h'⟩ := L.spread b z.nonneg y e
    have m := (L.isHeat c').mono (z.smul (sub_pos.2 q)).nonneg (u.smul p.le)
    have m' := (L.isHeat b).mono y.nonneg (v.smul p.le)
    rw [e1, (L.isHeat c').smul z.nonneg (by linarith)] at m
    rw [show Z + t • Ξ + t • (Z - Ξ) = (1 + t) • Z by module, (L.isHeat b).smul z.nonneg (by linarith)] at m'
    have m' : S.chainSigmaSq b (Z + t • Ξ) ≤ K Ξ := m'.trans (by simp only [K]; gcongr)
    have : S.σ₀ b (Z + t • Ξ) * S.σ₀ b Z ≤ ε := by
      refine le_of_sq_le_sq ?_ e.le
      rw [mul_pow, ← mul_div_cancel₀ (ε ^ 2) k0.ne']
      gcongr
      linarith [L.chainSigmaSq_eq b y.nonneg, (S.g b).formBilinear_self_nonneg (Z + t • Ξ)]
    have s : S.slack Ξ Z = S.slack Z Ξ := by rw [slack_apply, Law.formBilinear_comm, Law.bracketL_comm, slack_apply]
    simp only [K, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, s] at m m' h'
    exact ⟨c', l.trans l', by linarith, by linarith [L.chainSigmaSq_mono l y.nonneg]⟩
  obtain ⟨c₁, l₁, a₁, b₁⟩ := key Ξ u v k1
  obtain ⟨c₂, l₂, a₂, b₂⟩ := key (-Ξ) (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add]) k2
  simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_neg, ← sub_eq_add_neg] at a₂ b₂
  obtain h | h := le_total (t ^ 2 * (S.g c₁).formBilinear Ξ Ξ) (t ^ 2 * (S.g c₂).formBilinear Ξ Ξ)
  exacts [⟨c₂, l₂, a₂, by linarith⟩, ⟨c₁, l₁, a₁, by linarith⟩]

theorem touch (c) (z : Z.Nonneg) (u : (Z + Ξ).Nonneg) (v : (Z - Ξ).Nonneg) (p : 0 < t) (q : t < 1) (e : 0 < ε) : ∃ c', c ≤ c' ∧
    (1 - t) ^ 2 * S.chainSigmaSq c' Z ≤ (1 + t) ^ 2 * S.chainSigmaSq c Z + t * ((2 - t) * S.slack Z Z - t * S.slack Ξ Ξ) + ε ∧
    S.chainSigmaSq c (Z + t • Ξ) + S.chainSigmaSq c (Z - t • Ξ) ≤ 2 * S.chainSigmaSq c Z + 2 * t ^ 2 * (S.g c').formBilinear Ξ Ξ + ε := by
  classical
  let I (d : ℝ) : Cls ι := d ^ 2 • 1
  have n d : (I d).Nonneg := nonneg_one.smul (sq_nonneg d)
  have T {Y : Cls ι} (y : Y.Nonneg) : Tendsto (fun d => S.chainSigmaSq c (I d + Y)) (𝓝 0) (𝓝 (S.chainSigmaSq c Y)) :=
    ((L.isHeat c).continuous (by fun_prop) fun d => (n d).add y).tendsto' _ _ (by simp [I])
  have B : Tendsto (fun d => S.slack (I d + Z) (I d + Z)) (𝓝 0) (𝓝 (S.slack Z Z)) :=
    (S.slack.continuous (by fun_prop) (by fun_prop)).tendsto' _ _ (by simp [I])
  have B' : Tendsto (fun d => S.slack Z (I d)) (𝓝 0) (𝓝 0) := (S.slack.continuous (by fun_prop) (by fun_prop)).tendsto' _ _ (by simp [I])
  have h := ((((T z).const_mul ((1 + t) ^ 2)).add (B.const_mul (t * (2 - t)))).add (B'.const_mul ((1 - t) ^ 2))).eventually_le_const
    (lt_add_of_pos_right _ e)
  have k := ((((T z).const_mul 2).sub (T (z.between u p.le q.le))).sub (T (z.between' v p.le q.le))).eventually_le_const
    (lt_add_of_pos_right _ (half_pos e))
  obtain ⟨d, d0, h, k⟩ := (h.and k).exists_gt
  obtain ⟨c', l, a, b⟩ := L.touch_pos c (Z := I d + Z) (Ξ := Ξ) ((pos_one.smul (by positivity)).add z)
    (by rw [add_assoc]; exact (n d).add u) (by rw [add_sub_assoc]; exact (n d).add v) p q (by positivity : 0 < ε / 12)
  rw [add_assoc (I d), add_sub_assoc (I d)] at b
  have m := mul_le_mul_of_nonneg_left ((L.isHeat c').mono z (n d)) (sq_nonneg (1 - t))
  rw [add_comm Z] at m
  exact ⟨c', l, by linarith, by linarith⟩

end Lawful
end Chains
