import Gln.GaussianModel.RankTwo.TameSystems.Norm.RiemannSums
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails
import Gln.GaussianModel.MaassForms.Variety.Degree.ProductDistribution
import Gln.GaussianModel.MaassForms.Variety.Cut.Systems

namespace Maass.Norms
open GaussianFoundations Lin.Sub MeasureTheory Finset
noncomputable section

variable {L : Lin} [World L] {X X' Y Y' Z Z' B N : L.Sub Unit} {a b e y δ : ℝ} {n : ℕ}

structure Sq (Y' Y : L.Sub Unit) : Prop where
  subq : IsSubbundlePair Y' Y
  integrable : Integrable (fun x => x ^ 2) (slopes Y' Y)

def sqs (Y' Y : L.Sub Unit) : ℝ := ∫ x, x ^ 2 ∂slopes Y' Y

theorem secondMoment_nonneg (Y' Y : L.Sub Unit) : 0 ≤ sqs Y' Y := integral_nonneg fun _ => sq_nonneg _

theorem sq_of_slopes (h : IsSubbundlePair Y' Y) (lo : SlopesGe 0 Y' Y a) (hi : SlopesLe 0 Y' Y b) : Sq Y' Y :=
  ⟨h, .of_bound (by fun_prop) (a ^ 2 + b ^ 2) (by
    filter_upwards [(slopesGe_iff_ae h).1 lo, (slopesLe_iff_ae h).1 hi] with x p q
    rw [Real.norm_of_nonneg (sq_nonneg x)]
    obtain s | s := le_total x 0 <;> nlinarith)⟩

theorem Sq.perm (h : Sq Y' Y) (g) : Sq (perm g Y') (perm g Y) :=
  ⟨⟨(subbundle_perm_iff g).2 h.1.1, (subbundle_perm_iff g).2 h.1.2, by simpa using h.1.3⟩, by rw [slopes_perm g h.1]; exact h.2⟩

theorem Sq.integrable_quadratic (h : Sq Y' Y) (A B D : ℝ) : Integrable (fun x => A * x ^ 2 + B * x + D) (slopes Y' Y) :=
  ((h.2.const_mul A).add ((integrable_slopes h.1).const_mul B)).add (integrable_const D)

theorem Sq.integral_quadratic (h : Sq Y' Y) (A B D : ℝ) :
    ∫ x, A * x ^ 2 + B * x + D ∂slopes Y' Y = A * sqs Y' Y + B * (ht Y' - ht Y) + D * (rk Y - rk Y') := by
  have i := (integrable_slopes h.1).const_mul B
  rw [integral_add (by exact (h.2.const_mul A).add i) (integrable_const D), integral_add (h.2.const_mul A) i, integral_const_mul, integral_const_mul,
    integral_slopes h.1, integral_const, slopes_univ h.1, smul_eq_mul, mul_comm D, sqs]

theorem Sq.adds (x : Sq X' X) (y : Sq Y' Y) (p : Adds X' X Y' Y Z' Z) : Sq Z' Z ∧ rk Z - rk Z' = (rk X - rk X') * (rk Y - rk Y') ∧
    sqs Z' Z = (rk Y - rk Y') * sqs X' X + 2 * (ht Y' - ht Y) * (ht X' - ht X) + sqs Y' Y * (rk X - rk X') := by
  have f (s t : ℝ) : (s + t) ^ 2 = 1 * t ^ 2 + 2 * s * t + s ^ 2 := by ring
  have e (s : ℝ) : ∫ t, (s + t) ^ 2 ∂slopes Y' Y = (rk Y - rk Y') * s ^ 2 + 2 * (ht Y' - ht Y) * s + sqs Y' Y := by
    simp only [f, y.integral_quadratic]; ring
  have i : Integrable (fun x => x ^ 2) (slopes X' X ∗ slopes Y' Y) := (integrable_conv_iff (by fun_prop)).2
    ⟨.of_forall fun s => by simpa only [f] using y.integrable_quadratic .., by
      simpa only [Real.norm_of_nonneg (sq_nonneg _), e] using x.integrable_quadratic ..⟩
  refine ⟨⟨p.isSubbundlePair_tensor, p.slopes_eq ▸ i⟩, ?_, ?_⟩
  · have := integral_conv (μ := slopes X' X) (ν := slopes Y' Y) (integrable_const (1 : ℝ))
    simpa [← p.slopes_eq, slopes_univ x.1, slopes_univ y.1, slopes_univ p.isSubbundlePair_tensor] using this
  · rw [sqs, p.slopes_eq, integral_conv i]
    simp only [e, x.integral_quadratic]

theorem sq_inf {α : Type} {J : α → L.Sub Unit} {r : ℝ} (i : ∀ l m, l ≠ m → Indep (J l) (J m))
    (h : ∀ l, Sq ⊥ (J l) ∧ rk (J l) = r ∧ ht (J l) = r * a ∧ sqs ⊥ (J l) = r * (a ^ 2 + b)) (s : Finset α) :
    Sq ⊥ (s.inf J) ∧ ht (s.inf J) = rk (s.inf J) * (#s * a) ∧ sqs ⊥ (s.inf J) = rk (s.inf J) * ((#s * a) ^ 2 + #s * b) := by
  induction s using Finset.cons_induction with
  | empty =>
    have t := isSubbundlePair_bot (Y := (⊤ : L.Sub Unit)) Bdl.top
    refine ⟨sq_of_slopes t (slopesGe_top _) (slopesLe_bot _), by simp, ?_⟩
    rw [inf_empty, sqs, integral_eq_zero_of_ae]
    · simp
    filter_upwards [(slopesGe_iff_ae t).1 (slopesGe_top _), (slopesLe_iff_ae t).1 (slopesLe_bot _)] with x p q using by simp [q.antisymm p]
  | cons l s m k =>
    have j : Indep (J l) (s.inf J) := Cut.indep_inf fun x o => i l x (by rintro rfl; exact m o)
    obtain ⟨x, x₁, x₂, x₃⟩ := h l
    obtain ⟨z, -, e⟩ := x.adds k.1 (adds_sub_sub x.1.2 k.1.1.2 j)
    rw [inf_cons, e, j.ht_inf x.1.2 k.1.1.2, j.rk_inf, x₁, x₂, x₃, k.2.1, k.2.2]
    refine ⟨z, ?_, ?_⟩ <;> simp <;> ring

theorem integral_riemannSum_comm {μ : Measure ℝ} {F : ℝ → ℝ → ℝ} (i : ∀ u, Integrable (F · u) μ) :
    Integrable (fun x => riemannLowerSum y δ n (F x)) μ ∧ ∫ x, riemannLowerSum y δ n (F x) ∂μ = riemannLowerSum y δ n fun u => ∫ x, F x u ∂μ := by
  have j := (integrable_finsetSum (range n) fun k _ => i (y + (k + 1) * δ)).const_mul (2 * δ)
  refine ⟨((i y).const_mul _).add j, ?_⟩
  simp only [riemannLowerSum]
  rw [integral_add ((i y).const_mul _) j, integral_const_mul, integral_const_mul, integral_finsetSum _ fun _ _ => i _]

theorem Sq.moments (h : Sq Y' Y) (e0 : 0 < e) : Moments (fun u => h0 Y' Y (-(u * e)) / e) (rk Y - rk Y') ((ht Y' - ht Y) / e) (sqs Y' Y / e ^ 2) := by
  intro y A B D _ _ p q δ d n
  have f (u) : h0 Y' Y (-(u * e)) / e = ∫ x, max (x / e - u) 0 ∂slopes Y' Y := by
    simp only [h0_eq_integral h.1, ← integral_div, ← max_div_div_right e0.le, ← sub_eq_add_neg, sub_div, mul_div_cancel_right₀ _ e0.ne', zero_div]
  obtain ⟨i, r⟩ := integral_riemannSum_comm (y := y) (δ := δ) (n := n) (F := fun x u => max (x / e - u) 0)
    fun u => (((integrable_slopes h.1).div_const e).sub (integrable_const u)).pos_part
  simp only [f, ← r]
  refine (integral_mono i (h.integrable_quadratic (A / e ^ 2) (B / e) D) fun x => ?_).trans_eq (by rw [h.integral_quadratic]; ring)
  refine (le_of_add_le_of_nonneg_left (riemannSum_posPart_add_sq_le d.le) (sq_nonneg _)).trans ?_
  obtain l | l := le_total (x / e - y) 0
  · rw [max_eq_right l]; linear_combination p (x / e)
  · rw [max_eq_left l]; linear_combination q (x / e)

theorem sqs_le_riemannSum (c : Neutral N) (h : IsSubbundlePair B N) (lo : SlopesGe 0 ⊥ B (-a)) (hi : SlopesLe 0 B N a) (e0 : 0 < e) (d : 0 ≤ δ) (l : a ≤ n * δ * e) (s : Bool) :
    Sq (cond s B ⊥) (cond s N B) ∧
      sqs (cond s B ⊥) (cond s N B) / e ^ 2 ≤ 2 * δ * (tailHt s B N (0 * e) / e) + riemannLowerSum 0 δ n fun u => tailHt s B N (u * e) / e := by
  obtain ⟨σ, one, q, m, t⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ Sq (cond s B ⊥) (cond s N B) ∧ (∀ᵐ x ∂slopes (cond s B ⊥) (cond s N B), 0 ≤ σ * x ∧ σ * x ≤ a) ∧
      ∀ u, tailHt s B N u = ∫ x, max (σ * x - u) 0 ∂slopes (cond s B ⊥) (cond s N B) := by
    have k := isSubbundlePair_bot h.1
    cases s
    · refine ⟨-1, by simp, sq_of_slopes k lo (slopesLe_bot _), ?_, by simp [tailHt, h1_eq_integral k]⟩
      filter_upwards [(slopesGe_iff_ae k).1 lo, (slopesLe_iff_ae k).1 (slopesLe_bot _)] with x _ _ using by constructor <;> linarith
    · refine ⟨1, by simp, sq_of_slopes h (slopesGe_neutral c _) hi, ?_, by simp [tailHt, h0_eq_integral h, sub_eq_add_neg]⟩
      filter_upwards [(slopesGe_iff_ae h).1 (slopesGe_neutral c _), (slopesLe_iff_ae h).1 hi] with x _ _ using by constructor <;> linarith
  have f (u) : tailHt s B N (u * e) / e = ∫ x, max (σ * x / e - u) 0 ∂slopes (cond s B ⊥) (cond s N B) := by
    simp only [t, ← integral_div, ← max_div_div_right e0.le, sub_div, mul_div_cancel_right₀ _ e0.ne', zero_div]
  have j (u) : Integrable (fun x => max (σ * x / e - u) 0) (slopes (cond s B ⊥) (cond s N B)) :=
    ((((integrable_slopes q.1).const_mul σ).div_const e).sub (integrable_const u)).pos_part
  obtain ⟨i, r⟩ := integral_riemannSum_comm (y := 0) (δ := δ) (n := n) j
  refine ⟨q, ?_⟩
  simp only [f, ← r]
  rw [← integral_const_mul, ← integral_add ((j 0).const_mul _) i, sqs, ← integral_div]
  refine integral_mono_ae (q.2.div_const _) (((j 0).const_mul _).add i) (m.mono fun x m => ?_)
  have p := div_nonneg m.1 e0.le
  simpa [p, div_pow, mul_pow, one] using sq_le_add_riemannSum_posPart d p ((div_le_iff₀ e0).2 (m.2.trans l))

end
end Maass.Norms
