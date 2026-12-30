import Gln.GaussianModel.RationalPoints.Construction.Restriction.QuotientSections
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology MeasureTheory Rules Lin.Sub
open scoped RealInnerProductSpace
variable {Z : Flow} {ψ σ : Z → ℝ}

def graphs (ψ : Z → ℝ) : Measure Z := volume.withDensity fun z => .ofReal (ψ z)

section
variable {S : Zeros.Spectrum Z} (s : S.Divisor ψ) {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U]
include s

theorem integral_graphs (f : Z → ℝ) : ∫ z, f z ∂graphs ψ = ∫ z, ψ z * f z := by
  rw [graphs, integral_withDensity_eq_integral_toReal_smul s.test.continuous.measurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (s.nonneg _)]

theorem integrable_graphs {f : Z → ℝ} : Integrable f (graphs ψ) ↔ Integrable fun z => ψ z * f z := by
  rw [graphs, integrable_withDensity_iff s.test.continuous.measurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (s.nonneg _), mul_comm]

theorem finite_graphs : IsFiniteMeasure (graphs ψ) := isFiniteMeasure_withDensity_ofReal s.test.integrable.2

theorem graphs_univ : (graphs ψ).real .univ = mass ψ := by simpa [mass] using integral_graphs s fun _ => 1

theorem integrable_form (g : Form U) (x v : U) : Integrable (fun z : Z => g (Probe.shift z x + v)) (graphs ψ) := (integrable_graphs s).2 (g.integral x v s.fin).1

theorem integral_form (g : Form U) (x v : U) :
    ∫ z : Z, g (Probe.shift z x + v) ∂graphs ψ = comass ψ * g x + 2 * g.bil (Probe.mul x (S.classOf ψ)) v + mass ψ * g v := by
  rw [integral_graphs s, (g.integral x v s.fin).2, g.inner_kappa]

theorem integrable_affine (a : ℝ) (t : S.N) (u : ℝ) : Integrable (fun z => a * Z.exp z + 2 * t.eval z + u) (graphs ψ) :=
  (integrable_graphs s).2 (Cut.integral_affine s a t u).1

theorem integral_affine (a : ℝ) (t : S.N) (u : ℝ) : ∫ z, a * Z.exp z + 2 * t.eval z + u ∂graphs ψ = a * comass ψ + 2 * ⟪t, S.classOf ψ⟫ + u * mass ψ := by
  rw [integral_graphs s, (Cut.integral_affine s a t u).2]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι]

theorem _root_.GaussianFoundations.Points.Construction.Vars.IsFiniteDegreeSubquotient.h0_le_abs {V : Vars c} {x} {X Y : L.Sub ι} (h : V.IsFiniteDegreeSubquotient x X Y) (t : ℝ) :
    V.h0 x X Y t ≤ |t| * (rk Y - rk X) - V.deg x X := by
  have q := (V.lifts x).isFiniteDegreeSubquotient_eval h
  obtain ⟨b, s⟩ := (V.lifts x).fits.bundle_and_slopesLe_eval_ambient
  have m := Vars.moving_of_subsheaf V.subsheaf_ambient
  have y := Vars.moving_of_subsheaf h.right.1
  refine h0_le q fun A a l l' => ?_
  have := slopesLe_zero.1 ((alike_pow ι (isSubbundlePair_bot b)).le s) A a (by simp) (l'.trans ((PHom.mono _ y (Class.pow _ m) h.le_ambient_pow).trans_eq (PHom.map_pow _ m)))
  simp only [pow_bot, ht_bot, rk_bot] at this
  rw [Vars.deg, ← (V.ev (V.lift x)).rk_eq y, ← (V.ev (V.lift x)).rk_eq (Vars.moving_of_subsheaf h.left.1)]
  linarith [mul_le_mul (le_abs_self t) (sub_le_sub_right (rk_mono l') (rk (V.ev (V.lift x) X))) (sub_nonneg.2 (rk_mono l)) (abs_nonneg t)]

namespace Piece.Fin
variable {P : Piece c U} {X Y : L.Sub ι} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y)
include h

theorem ht_isForm : ∃ g : Form U, ∀ p, g p = P.ht p X :=
  ⟨P.vars.form P.probe (P.bot : L.Sub ι) - P.vars.form P.probe X + P.rk X • P.form, fun p => by
    simp only [Form.add_apply, Form.sub_apply, Form.smul_apply, Vars.form_apply h.fin h.le_ambient_pow, Vars.form_apply (P.fin_bot (ι := ι)).fin P.has_bot.le_ambient_pow, Piece.ht, mul_comm]⟩

include h' l

theorem h0_le_add_max (p) (t u : ℝ) : P.h0 p X Y u ≤ P.h0 p X Y t + max (u - t) 0 * (P.rk Y - P.rk X) := by
  have q := h.isSubbundlePair_ev_of_le h' l p
  have a := h0_le_add q (le_add_of_nonneg_right (a := P.shift p + t) (le_max_right (u - t) 0))
  have b := GaussianFoundations.h0_mono q (show P.shift p + u ≤ P.shift p + t + max (u - t) 0 by grind)
  rw [h.rk_ev, h'.rk_ev] at a; simp only [h0_eq, Piece.rk]; linarith

theorem integrable_h0 (s : c.spectrum.Divisor ψ) (x v : U) (k : Continuous σ) (i : Integrable σ (graphs ψ)) :
    Integrable (fun z => P.h0 (Probe.shift z x + v) X Y (σ z)) (graphs ψ) := by
  have co : Continuous fun z : Z => P.form (Probe.shift z x + v) := by
    have := (P.form.kappa x v).continuous_eval
    simp only [Form.apply_add, Form.apply_shift, ← Form.eval_kappa]; fun_prop
  refine (((i.sub' (integrable_form s P.form x v)).abs.mul_const (rk Y - rk X)).sub' (integrable_form s (P.vars.form P.probe X) x v)).mono'
    (Vars.continuous_h0_graph (h.isSubbundlePair_of_fin h' l) (fun u => (Vars.form_apply h.fin h.le_ambient_pow u).symm) (fun u => (Vars.form_apply h'.fin h'.le_ambient_pow u).symm) x v
      (k.sub co)).aestronglyMeasurable (.of_forall fun z => ?_)
  generalize Probe.shift z x + v = p
  rw [Real.norm_of_nonneg (h.h0_nonneg h' l ..), Vars.form_apply h.fin h.le_ambient_pow]
  exact (h.isSubbundlePair_of_fin h' l p).h0_le_abs _

end Piece.Fin

namespace Stage
variable (W : Stage c U) {μ : Measure Z} {f : W.J → Z → ℝ} (i : ∀ j, Integrable (f j) μ)
include i

theorem integrable_sum : Integrable (fun z => W.sum (f · z)) μ := integrable_finsetSum _ fun j _ => (i j).const_mul _

theorem integral_sum : ∫ z, W.sum (f · z) ∂μ = W.sum fun j => ∫ z, f j z ∂μ := by
  simp only [Stage.sum, integral_finsetSum _ fun j _ => (i j).const_mul _, integral_const_mul]

end Stage

namespace Stages
variable {W : Stages c U I} {𝒰 : Ultrafilter I} {X Y : W.Family ι} {x v : U} {ε : ℝ} {B : Set U} (s : c.spectrum.Divisor ψ)

theorem Fin.ht_isForm (h : W.Fin X) (n) : ∃ g : Form U, ∀ p, g p = (W n).ht p (X n) := by
  choose g e using fun j => (h.piece n j).ht_isForm
  exact ⟨∑ j, (W n).weight j • g j, by simp [e, Stage.ht, Stage.sum]⟩

include s

theorem exists_small_form (x v : U) (pos : 0 < ε) : ∃ q : Form U, q.PosDef ∧ ∫ z : Z, q (Probe.shift z x + v) ∂graphs ψ < ε := by
  obtain ⟨q, p⟩ := Form.exists_posDef U
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt pos (∫ z : Z, q (Probe.shift z x + v) ∂graphs ψ)
  exact ⟨δ • q, fun y n => mul_pos d (p y n), by simpa only [Form.smul_apply, integral_const_mul, mul_comm _ δ] using l⟩

theorem Fin.integrable_ht (h : W.Fin X) (n) (x v : U) : Integrable (fun z : Z => (W n).ht (Probe.shift z x + v) (X n)) (graphs ψ) := by
  obtain ⟨g, e⟩ := h.ht_isForm n
  simpa only [e] using integrable_form s g x v

theorem Fin.integrable_h0 (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y) (n) (x v : U) : Integrable (fun z : Z => (W n).h0 (Probe.shift z x + v) (X n) (Y n) 0) (graphs ψ) :=
  (W n).integrable_sum fun j => (h.piece n j).integrable_h0 (h'.piece n j) (l n j) s x v continuous_const (by simp)

theorem BestOn.price_eventually_stageDegreeExcess_shift_le (b : W.BestOn 𝒰 X B) (h : W.Fin X) (size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) (m : ∀ z : Z, Probe.shift z x + v ∈ B)
    (i : Integrable σ (graphs ψ)) (pos : 0 < ε) : ∀ᶠ T in atTop, ∃ f : Z → ℝ, Integrable f (graphs ψ) ∧ ∫ z, f z ∂graphs ψ ≤ ε ∧
      ∀ᶠ n in 𝒰, ∀ z, (W n).price (Probe.shift z x + v) (X n) (T + σ z) ≤ f z := by
  have := finite_graphs s
  obtain ⟨q, p, small⟩ := exists_small_form s x v pos
  obtain ⟨t, b⟩ := b q p
  have iq := integrable_form s q x v
  let u (z) := t * q (Probe.shift z x + v) - σ z
  have iu : Integrable u (graphs ψ) := (iq.const_mul t).sub' i
  have it (T : ℝ) : Integrable (fun z => max (u z - T) 0) (graphs ψ) := (iu.sub' (integrable_const T)).pos_part
  have lim : Tendsto (fun T : ℝ => ∫ z, max (u z - T) 0 ∂graphs ψ) atTop (𝓝 (∫ _, 0 ∂graphs ψ)) :=
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun T => (it T).1)
      ((eventually_ge_atTop 0).mono fun T _ => .of_forall fun z => by rw [Real.norm_eq_abs]; grind) iu.abs
      (.of_forall fun z => tendsto_const_nhds.congr' ((eventually_ge_atTop (u z)).mono fun T _ => by simpa))
  filter_upwards [((lim.mul_const (Nat.card ι * 2 : ℝ)).const_add (∫ z : Z, q (Probe.shift z x + v) ∂graphs ψ)).eventually_le_const (u := ε) (by simpa)] with T l
  refine ⟨_, iq.fun_add ((it T).mul_const (Nat.card ι * 2 : ℝ)), by rwa [integral_add iq ((it T).mul_const _), integral_mul_const], ?_⟩
  filter_upwards [b, size.eventually_le_const one_lt_two] with n b size z
  grw [← b _ (m z), ← size]
  gather_sums
  refine (W n).sum_le fun j => ?_
  simp only [u, Piece.price]
  generalize Probe.shift z x + v = p
  have f := h.piece n j
  have a₁ := f.h0_le_add_max (W n j).fin_top f.le_top p (-(t * q p)) (-(T + σ z))
  have a₂ := (W n j).fin_bot.h0_le_add_max f f.bot_le p (t * q p) (T + σ z)
  rw [show -(T + σ z) - -(t * q p) = t * q p - σ z - T by ring, Piece.rk_top] at a₁
  rw [show max (T + σ z - t * q p) 0 = max (t * q p - σ z - T) 0 + (T + σ z - t * q p) by grind] at a₂
  have e := (W n j).has_bot.h0_sub_h1 f.toHas p
  rw [Piece.rk_bot] at a₂ e
  linarith [e (t * q p), e (T + σ z)]

end Stages
end GaussianFoundations.Points.Construction.Flat
