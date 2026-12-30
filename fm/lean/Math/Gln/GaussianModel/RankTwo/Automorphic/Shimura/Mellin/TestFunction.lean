import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Mellin.Unfolding
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {T : Finset (Place F)} {φ : Vectors.Fn F} {χ : Class F →ₜ* Circle}
open Vectors (W IsVector)
attribute [-simp] Valued.toNormedField.norm_le_one_iff

theorem norm_one_mixed : ‖(1 : mixedSpace F)‖ ≤ 1 := norm_prod_le_iff.2 (by simp [pi_norm_le_iff_of_nonneg])

theorem exists_cut (T : Finset (Place F)) {ε : ℝ} (p : 0 < ε) (l : ε < 1) : ∃ Φ : Adele F → ℝ, Cut T (Φ ·) ∧ Φ 1 = 1 ∧
    ∀ x, Φ x ≠ 0 → 0 < Φ x ∧ ‖arch x - 1‖ ≤ ε ∧ ∀ v ∈ T, ‖ev v x - 1‖ ≤ ε := by
  let η : ContDiffBump (1 : mixedSpace F) := ⟨ε / 2, ε, half_pos p, half_lt_self p⟩
  let R (x y : Adele F) := ∀ v, dist (ev v x) (ev v y) ≤ if v ∈ T then ε else 1
  have same {x y} (h : R x y) : R x 1 ↔ R y 1 := forall_congr' fun v =>
    ⟨fun k => (IsUltrametricDist.dist_triangle_max ..).trans (max_le ((dist_comm ..).trans_le (h v)) k),
      fun k => (IsUltrametricDist.dist_triangle_max ..).trans (max_le (h v) k)⟩
  let Φ (x) := if R x 1 then η (arch x) else 0
  have sup (x) (n : Φ x ≠ 0) : 0 < Φ x ∧ ‖arch x - 1‖ ≤ ε ∧ R x 1 := by
    obtain ⟨r, z⟩ := ite_ne_right_iff.1 n
    exact ⟨(η.nonneg.lt_of_ne' z).trans_eq (ite_eq_left r).symm, (mem_ball_iff_norm.1 (η.support_eq.le z)).le, r⟩
  have mem {x} (n : (Φ x : ℂ) ≠ 0) : x ∈ cube F 2 := by
    obtain ⟨-, a, r⟩ := sup x (mod_cast n)
    refine ⟨by linarith [norm_le_norm_sub_add (arch x) 1, norm_one_mixed (F := F)], sub_add_cancel x 1 ▸ add_mem (fun v => ?_) (one_mem _)⟩
    rw [map_sub, ← dist_eq_norm]; exact (r v).trans (by split <;> linarith)
  refine ⟨Φ, ⟨⟨fun x => ⟨fun u => (if R x 1 then η u else 0 : ℝ), ?_, ?_⟩, .intro isCompact_cube fun _ => not_imp_comm.1 mem⟩,
    by_contra fun n => l.not_ge ?_, fun x => ?_, mem, fun {v x y} n a b c => ?_⟩, ?_, fun x n => ⟨(sup x n).1, (sup x n).2.1, fun v m => ?_⟩⟩
  · split; exacts [Complex.ofRealCLM.contDiff.comp η.contDiff, contDiff_const]
  · filter_upwards [(tendsto_sub_nhds_zero_iff.2 Filter.tendsto_id).eventually (isOpen_integral.mem_nhds (zero_mem (integral F))),
      T.eventually_all.2 fun v _ => ((continuous_ev v).tendsto x).eventually (Metric.closedBall_mem_nhds _ p)] with y a b
    simp only [Φ, same (x := y) (y := x) fun v => by split; exacts [b v ‹_›, by simpa [dist_eq_norm] using a v]]
  · have := mixedNorm_le (norm_sub_rev (arch (0 : Adele F)) 1 ▸ (sup 0 (mod_cast n)).2.1)
    exact (one_le_pow_iff_of_nonneg p.le Module.finrank_pos.ne').1 (by simpa using this)
  · simp only [Φ]; split <;> simp [abs_of_nonneg η.nonneg, η.le_one]
  · simp only [Φ, a, same (x := x) (y := y) fun w => (eq_or_ne w v).elim (by rintro rfl; simpa [n, dist_eq_norm]) fun h => by rw [b w h, dist_self]; positivity]
  · exact (ite_eq_left fun v => by rw [dist_self]; positivity).trans (η.one_of_mem_closedBall (by simpa using η.rIn_pos.le))
  · simpa [m, dist_eq_norm] using (sup x n).2.2 v

theorem inv_mem_cube {t : Idele F} (o : t ∈ unitsOff T) (a : ‖arch t.1 - 1‖ ≤ 1 / 2) (e : ∀ v ∈ T, ‖ev v t.1 - 1‖ ≤ 1 / 2) : t⁻¹.1 ∈ cube F 2 := by
  refine ⟨?_, fun v => ?_⟩
  · have := norm_sub_le 1 (arch t⁻¹.1 * (arch t.1 - 1))
    grw [norm_mul_le, a, norm_one_mixed, mul_sub_one, ← map_mul, t.inv_mul, map_one, sub_sub_cancel] at this
    linarith
  suffices ‖ev v t.1‖ = 1 by simp [this]
  by_cases i : v ∈ T
  · simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := ev v t.1) (y := -1) (lt_max_of_lt_right (by grw [← sub_eq_add_neg, e v i]; norm_num))
  · exact o v i

theorem differentiable_laplace {X : Type} [MeasurableSpace X] {μ : Measure X} {A : X → ℂ} {p : X → ℝ} {R : ℝ} (m : Measurable p)
    (i : ∀ s : ℂ, Integrable (fun x => A x * Complex.exp ((1 - s) * p x)) μ) (b : ∀ᵐ x ∂μ, A x ≠ 0 → ‖p x‖ ≤ R) :
    Differentiable ℂ fun s : ℂ => ∫ x, A x * Complex.exp ((1 - s) * p x) ∂μ := fun s => by
  have j : Integrable A μ := by simpa using i 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos) (.of_forall fun s => (i s).1) (i s)
    (F' := fun s x => A x * Complex.exp ((1 - s) * p x) * -p x) ((i s).1.mul (Measurable.aestronglyMeasurable (by fun_prop))) (b.mono fun x b z l => ?_)
    ((j.norm.mul_const (Real.exp ((‖1 - s‖ + 1) * R))).mul_const R) (.of_forall fun x z _ =>
      ((((hasDerivAt_id' z).const_sub 1).mul_const (p x : ℂ)).cexp.const_mul (A x)).congr_deriv (by ring))).2.differentiableAt
  by_cases n : A x = 0
  · simp [n]
  have := (norm_nonneg _).trans (b n)
  grw [norm_mul, norm_mul, Complex.norm_exp_le_exp_norm, norm_mul, norm_neg, Complex.norm_real, b n, norm_sub_le_norm_sub_add_norm_sub 1 s z, mem_ball_iff_norm'.1 l, b n]

variable (m : IsVector f T φ) (b : ∀ v ∉ T, ¬v.asIdeal ∣ f.level) (u : ∀ v ∉ T, ∀ u, ‖u.val‖ = 1 → χ (atFin v u) = 1)
include m b u

theorem integrand_unit (s) {t : Idele F} (a : arch t.1 = 1) (e : ∀ v ∈ T, ev v t.1 = 1) (o : ∀ v, ‖ev v t.1‖ = 1) : integrand φ 1 χ s t = W φ 1 := by
  obtain ⟨𝔫, -, d, g⟩ := m.level
  have k : diagonalGL t t⁻¹ ∈ congruence 𝔫 := by
    refine mem_congruence.2 ⟨by simp [show Units.map (arch (K := F) : Adele F →* mixedSpace F) t = 1 from Units.ext a], fun v => ?_⟩
    by_cases i : v ∈ T
    · simp [show Units.map (ev v : Adele F →* v.adicCompletion F) t = 1 from Units.ext (e v i)]
    rw [localLevel_eq_top (absAt_eq_one (mt (d v i) (b v i))), map_diagonalGL, mem_localLevel_top, diagonalGL_inv]
    simp [Fin.forall_fin_two, o]
  have x : χ t = 1 := by
    refine (eq_prod (GaussianFoundations.HeckeCharacters₂.pull χ) t).trans ?_
    rw [finprod_eq_one_of_forall_eq_one fun v => ?_]
    · simp [arch_eq_one_iff.1 a]
    by_cases i : v ∈ T
    · rw [show fin v t = 1 from Units.ext (e v i), map_one, map_one]
    · exact u v i _ (o v)
  simp [integrand, x, torus, Vectors.W_apply, g.right _ k, pos_mk, inorm_eq, a, o]

theorem exists_local (n : W φ 1 ≠ 0) (s) : ∃ Φ, Cut T Φ ∧ Differentiable ℂ (fun s => ∫ y in unitsOff T, integrand φ Φ χ s y) ∧
    ∫ y in unitsOff T, integrand φ Φ χ s y ≠ 0 := by
  let K := {t : Idele F | t.1 ∈ cube F 2 ∧ t⁻¹.1 ∈ cube F 2}
  have k : IsCompact K := isCompact_units isCompact_cube
  have cts {Φ} (c : Continuous Φ) (s) : Continuous (integrand φ Φ χ s) := by unfold integrand; fun_prop
  let G (Φ t) := (integrand φ Φ χ s t / W φ 1).re
  have g {Φ} (c : Continuous Φ) : Continuous (G Φ) := Complex.continuous_re.comp ((cts c s).div_const _)
  have bad := (k.inter_right (isClosed_le (g continuous_one) continuous_zero)).image (f := fun t => (arch t.1, fun v : T => ev v.1 t.1)) (by fun_prop)
  obtain ⟨ε, p, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 <| bad.isClosed.compl_mem_nhds (x := 1) fun ⟨t, ⟨i, l⟩, e⟩ => by
    have o (v) : ‖ev v t.1‖ = 1 := (i.1.2 v).antisymm ((inv_le_one₀ (norm_pos_iff.2 (fin v t).ne_zero)).1 (by simpa [fin_eq_ev] using i.2.2 v))
    norm_num [G, integrand_unit m b u s (congrArg Prod.fst e) (fun v i => congr($(e).2 ⟨v, i⟩)) o, n] at l
  obtain ⟨Φ, c, one, sup⟩ := exists_cut T (lt_min p one_half_pos) (min_lt_of_right_lt one_half_lt_one)
  simp only [le_min_iff] at sup
  have good : ∀ᵐ t : Idele F ∂volume.restrict (unitsOff T), Φ t.1 ≠ 0 → t ∈ K ∧ 0 < G 1 t := by
    refine ae_restrict_of_forall_mem measurableSet_unitsOff fun t o n => ?_
    obtain ⟨-, a, e⟩ := sup _ n
    have i : t ∈ K := ⟨c.mem (Complex.ofReal_ne_zero.2 n), inv_mem_cube o a.2 fun v i => (e v i).2⟩
    refine ⟨i, not_le.1 fun l => h ?_ (Set.mem_image_of_mem _ (Set.mem_inter i l))⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_pi_le_iff p.le]
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, dist_eq_norm]
    exact ⟨a.1, fun v => (e v v.2).1⟩
  have i (s) : IntegrableOn (integrand φ (Φ ·) χ s) (unitsOff T) :=
    ((cts c.continuous s).continuousOn.integrableOn_compact k).integrable_of_ae_notMem_eq_zero
      (good.mono fun t h n => by simp [integrand, not_imp_comm.1 (fun z => (h z).1) n])
  obtain ⟨R, r⟩ := k.exists_bound_of_continuousOn (f := fun t : Idele F => pos (t : Class F)) (by fun_prop)
  refine ⟨_, c, differentiable_laplace (Continuous.measurable (by fun_prop)) i (good.mono fun t h n => r t (h fun z => by simp [z] at n).1), fun z => ?_⟩
  have e (t) : G (Φ ·) t = Φ t.1 * G 1 t := by simp only [G, integrand, ← Complex.re_ofReal_mul, Pi.one_apply]; ring_nf
  have j := (i s).div_const (W φ 1)
  have pos : 0 < ∫ t in unitsOff T, G (Φ ·) t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (good.mono fun t h => ?_) j.re).2
      (((g c.continuous).isOpen_support.inter isOpen_unitsOff).measure_pos _ ⟨1, by simp [G, integrand, torus, one, n], one_mem _⟩)
    refine le_of_le_of_eq ?_ (e t).symm
    by_cases n : Φ t.1 = 0
    · simp [n]
    · exact (mul_pos (sup _ n).1 (h n).2).le
  exact pos.ne' ((integral_re j).trans (by simp [integral_div, z]))

end Automorphic.Shimura
