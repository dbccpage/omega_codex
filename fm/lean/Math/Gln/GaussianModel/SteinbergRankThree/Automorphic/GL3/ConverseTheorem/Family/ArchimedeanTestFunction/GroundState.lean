import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Perturbation
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.DerivativeBounds
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Weights

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic
open Matrix (single unitaryGroup)
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {c : ℝ} {f f' : G k n → ℂ} {w : ℕ+ → G k n → ℂ}
open MeasureTheory Filter Topology

theorem span_terms_le : Submodule.span ℂ (terms k n c) ≤ milds k n := Submodule.span_mono <| by
  rintro _ ⟨a, p, β, ha, hp, -, rfl⟩
  exact ⟨_, p, SmoothOnGL.isSmooth (Φ := fun g => additiveChar c (phase (borel₂ g)) * a (height g)) (onGL_factor c ha), hp, rfl⟩

variable (k n) in
def archWhittakerSpace (c : ℝ) : Submodule ℂ (G k n → ℂ) where
  carrier := {f | IsSmooth f ∧ IsArchWhittakerEquivariant c f ∧ Function.support f ⊆ strip k n}
  zero_mem' := ⟨isSmooth_zero, by simp [IsArchWhittakerEquivariant], by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun g g' u a b e => by simp [h.2.1 g g' u a b e, h'.2.1 g g' u a b e, mul_add],
    (Function.support_add _ _).trans (Set.union_subset h.2.2 h'.2.2)⟩
  smul_mem' z _ h := ⟨h.1.smul z, fun g g' u a b e => by simp [h.2.1 g g' u a b e, mul_left_comm],
    (Function.support_const_smul_subset _ _).trans h.2.2⟩

def rightL (a : G k n) : Module.End ℂ (G k n → ℂ) := LinearMap.funLeft ℂ ℂ (· * a)

def like (c : ℝ) (f : G k n → ℂ) : Submodule ℂ (G k n → ℂ) :=
  archWhittakerSpace k n c ⊓ ⨅ R ∈ Submodule.span ℂ (Set.range (rightL (k := k) (n := n))), ⨅ _ : R f = 0, LinearMap.ker R

theorem mem_like : f' ∈ like c f ↔
    f' ∈ archWhittakerSpace k n c ∧ ∀ R ∈ Submodule.span ℂ (Set.range (rightL (k := k) (n := n))), R f = 0 → R f' = 0 := by
  simp [like]

theorem boxL_mem_like (h : f' ∈ like c f) (H) : boxLinearExtension H f' ∈ like c f := by
  obtain ⟨⟨sm, eq, sup⟩, rel⟩ := mem_like.1 h
  refine mem_like.2 ⟨?_, fun R hR z => ?_⟩
  · rw [boxLinearExtension_eq sm]
    exact box_mem (W := archWhittakerSpace k n c) (fun L => ⟨sm.derivs L, eq.derivs L, support_derivs_subset isClosed_strip sup L⟩) H
  suffices R (boxLinearExtension H f') = boxLinearExtension H (R f') by rw [this, rel R hR z, map_zero]
  clear z
  induction hR using Submodule.span_induction with
  | mem R h =>
    obtain ⟨a, rfl⟩ := h
    change right a (boxLinearExtension H f') = boxLinearExtension H (right a f')
    rw [boxLinearExtension_eq sm, boxLinearExtension_eq (sm.right a), box, box, casimir_right sm]; rfl
  | zero => simp
  | add _ _ _ _ h h' => simp [h, h']
  | smul _ _ _ h => simp [h]

variable {a : (Fin n → ℝ) → ℂ}

theorem whittaker_topPol_pow_mul_unitary (m : ℕ) (g : G k n) {o : G k n} (h : mat o ∈ unitaryGroup (Fin n) ℂ) :
    archWhittaker c a (topPol n ^ m) (g * o) = additiveChar c (phase (borel₂ (mat g))) * a (height (mat g)) * top (kap (mat g) * mat o) ^ m := by
  have hg := iwasawa_mat g
  rw [IsIwasawaDecomposition.archWhittaker_eq_of_iwasawa ⟨by rw [mat_mul, ← Matrix.mul_assoc, ← hg.eq], hg.tri, hg.diag, mul_mem hg.uni h⟩]; simp

def density (x : Fin n → ℝ) : ℝ := ∏ i, Real.exp (x i) ^ (2 * i.1 + 1 - n : ℤ)

theorem density_pos (x : Fin n → ℝ) : 0 < density x := by unfold density; positivity

theorem contDiff_density : ContDiff ℝ ∞ (density (n := n)) := by
  unfold density
  simp only [← Real.rpow_intCast, ← Real.exp_mul]; fun_prop

theorem torus_eq (x : Fin n → ℝ) : (torus fun i => realUnit k (x i) 1) = atInfinity (diagExp x) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [torus_apply, atInfinity_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply, diagExp, realUnit, MulEquiv.prodUnits, Prod.zero_eq_mk]

theorem isGround_of_like {ψ : AddChar (Adele k) Circle} (hψ : ∀ z : ℂ, ψ (z, 0) = Circle.exp (c * z.im)) {m : ℕ}
    (h : f ∈ like c (archWhittaker c a (topPol n ^ m))) (int : ∫ x, f (atInfinity (diagExp x)) * density x = 1) : IsGround ψ (2 * m) f := by
  obtain ⟨⟨sm, eq, sup⟩, rel⟩ := mem_like.1 h
  have mem (o : G k n) : rightL o ∈ Submodule.span ℂ (Set.range (rightL (k := k) (n := n))) := Submodule.subset_span ⟨o, rfl⟩
  refine ⟨sm, fun g g' e => ?_, fun u hu g => ?_, fun o ho g => ?_, fun g ne => ?_, by simpa only [torus_eq, density] using int,
    fun l hl => ?_⟩
  · have k (g' : G k n) (e : infPart g = infPart g') := eq g g' 1 Matrix.blockTriangular_one (by simp) (by simp [mat, e])
    exact (k g rfl).trans (k g' (agree_none_iff.1 e)).symm
  · have one (i) : mat u i i = 1 := by rw [mat, infPart_apply, hu i i le_rfl]; simp
    rw [eq g _ (mat u) (fun i j (lt : j < i) => by rw [mat, infPart_apply, hu i j lt.le]; simp [lt.ne']) one (mat_mul _ _),
      additiveChar, ← Circle.coe_exp, ← hψ, generic]
    congr 3
    simp only [phase, one, inv_one, mul_one, atInfinity_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨rfl, (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      Matrix.one_apply_ne (by have := (Finset.mem_filter.1 hj).2; omega)).symm⟩
  · have uni : mat o ∈ unitaryGroup (Fin n) ℂ := ho.2.1
    have orth : star (mat o) = (mat o).transpose := by
      obtain ⟨o, rfl⟩ := ho.1
      ext i j
      obtain ⟨r, hr⟩ := (o j i).2.1
      change star (o j i).1.1 = (o j i).1.1
      simp [← hr]
    simpa [rightL, sub_eq_zero] using congrFun (rel _ (sub_mem (mem o) (mem 1)) (funext fun g => by
      change archWhittaker _ _ _ (g * o) - archWhittaker _ _ _ (g * 1) = 0
      rw [whittaker_topPol_pow_mul_unitary m g uni, top_mul_orthogonal _ (orth ▸ uni.2)]; simp [archWhittaker])) g
  · obtain ⟨u, κ, tri, one, e⟩ := exists_unipotent g
    refine ⟨atInfinity u, fun i j le => ?_, fun i => realUnit k (height (mat g) i) 1, atInfinity (Unitary.toUnits κ),
      atInfinity_mem_maximalCompact_iff.2 κ.2, by rw [torus_eq, mul_assoc, ← map_mul, ← map_mul, ← e], ?_⟩
    · rw [atInfinity_apply]
      rcases le.eq_or_lt with rfl | lt
      · simp [one]
      · simp [tri lt, lt.ne']
    have r (x) : (realUnit k x 1).1 = ((Real.exp x : ℂ), 1) := by simp [realUnit, MulEquiv.prodUnits]
    have o (v) : (1 : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k) v = 1 := rfl
    refine ⟨fun i => ⟨by simp [r, IsInt, o], ?_⟩, by simp [r, NumberField.FiniteAdeleRing.norm_def, o]⟩
    have := abs_le.1 ((dist_le_pi_dist _ _ i).trans (sup ne))
    rw [r, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨Real.one_le_exp (by linarith), (Real.le_log_iff_exp_le two_pos).1 (by linarith)⟩
  · obtain ⟨s, z, h1, h2⟩ := exists_killer m (l := l) fun l' dom e => hl (by simpa [IsWeight, e, topSq] using dom.gap)
    refine ⟨s, z, h1, fun κ hκ => ?_⟩
    have := rel _ (Submodule.sum_mem _ (t := s) fun t _ => Submodule.smul_mem _ (z t) (mem (atInfinity (circleDiag t * κ))))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
    refine this (funext fun g => ?_)
    rw [Finset.sum_apply, Pi.zero_apply, ← mul_zero (additiveChar c (phase (borel₂ (mat g))) * a (height (mat g))), ← h2 (kap (mat g)) κ.1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : mat (atInfinity (circleDiag t * κ) : G k n) = .diagonal (fun i => (t i : ℂ)) * κ.1 := mat_atInfinity _
    change z t * archWhittaker _ _ _ (g * _) = _
    rw [whittaker_topPol_pow_mul_unitary m g (e ▸ mul_mem (Matrix.mem_unitaryGroup_iff.2 (by
      simp [Matrix.star_eq_conjTranspose, Complex.mul_conj])) hκ), e, Matrix.mul_assoc]; ring

theorem tendsto_norm_eps : Tendsto (fun m => ‖eps m‖) atTop (𝓝 0) := by
  simpa [eps] using ((Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).inv_tendsto_atTop).norm

theorem exists_sequence (c : ℝ) (J d : ℕ) : ∃ (a : (Fin n → ℝ) → ℂ) (w : ℕ+ → G k n → ℂ) (A B : ℝ),
    Tendsto (fun m => ∫ x, w m (atInfinity (diagExp x)) * density x) atTop (𝓝 1) ∧ ∀ m : ℕ+,
    w m ∈ like c (archWhittaker c a (topPol n ^ (m : ℕ))) ∧ Tame d (A * (m : ℕ) ^ d) (w m) ∧
      Tame d (‖eps m‖ ^ J * (B * (m : ℕ) ^ d)) ((boxLinearExtension (2 * (m : ℕ)) ^ J) (w m)) := by
  have pos := Real.log_pos one_lt_two
  let b : ContDiffBump fun _ : Fin n => Real.log 2 / 2 := ⟨Real.log 2 / 4, Real.log 2 / 2, by positivity, by linarith⟩
  let a (x : Fin n → ℝ) : ℂ := (b.normed volume x / density x : ℝ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp (b.contDiff_normed.div contDiff_density fun x => (density_pos x).ne')
  have out {x} (h : x ∉ cube n) : b.normed volume x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_normed_eq])
  obtain ⟨h₀, q, ⟨w₁, h₁, e₁⟩, w₂, h₂, e₂⟩ := exists_state (k := k) c ha J
  set w := Polynomial.aeval boxSeq q fun m : ℕ+ => (archWhittaker c a (topPol n ^ (m : ℕ)) : G k n → ℂ)
  have lk (m : ℕ+) : w m ∈ like c (archWhittaker c a (topPol n ^ (m : ℕ))) :=
    aeval_mem (W := Submodule.pi .univ fun m : ℕ+ => like c (archWhittaker c a (topPol n ^ (m : ℕ)) : G k n → ℂ)) (T := boxSeq)
      (fun w h m _ => boxL_mem_like (h m trivial) _) q (fun m _ => mem_like.2 ⟨⟨isSmooth_whittaker ha, equi_whittaker,
        Function.support_subset_iff'.2 fun g hg => by simp [archWhittaker, a, out hg]⟩, fun _ _ h => h⟩) m trivial
  have e (m : ℕ+) : (boxLinearExtension (2 * (m : ℕ)) ^ J) (w m) = eps m ^ J • w₂ m := by
    have h (J : ℕ) (w : ℕ+ → G k n → ℂ) :
        (boxSeq ^ J) w m = (boxLinearExtension (2 * (m : ℕ)) ^ J) (w m) ∧ (epsSeq ^ J) w m = eps m ^ J • w m := by
      induction J with
      | zero => simp
      | succ J ih => simp [pow_succ', boxSeq_apply, epsSeq_apply, ih, mul_smul]
    rw [← (h J w).1, e₂, (h J w₂).2]
  have lk₂ (m : ℕ+) : w₂ m ∈ archWhittakerSpace k n c := by
    have ne : eps m ≠ 0 := fun h => by simpa [h] using eps_sq m
    exact (Submodule.smul_mem_iff _ (pow_ne_zero J ne)).1
      (e m ▸ (Module.End.pow_apply_mem_of_forall_mem J (fun _ h => boxL_mem_like h _) _ (lk m)).1)
  have hw : w ∈ milds k n := e₁ ▸ span_terms_le (add_mem (Submodule.subset_span h₀)
    ((Submodule.span_le (p := (Submodule.span ℂ (terms k n c)).comap epsSeq)).2 (fun _ => epsSeq_terms) h₁))
  obtain ⟨A, hA⟩ := tame_of_milds hw (fun m => (lk m).1.2.1) (fun m => (lk m).1.2.2) d
  obtain ⟨B, hB⟩ := tame_of_milds (span_terms_le h₂) (fun m => (lk₂ m).2.1) (fun m => (lk₂ m).2.2) d
  refine ⟨a, w, A, B, ?_, fun m => ⟨lk m, hA m, by rw [e, ← norm_pow]; exact (hB m).smul _⟩⟩
  have ct : Continuous fun x => (atInfinity (diagExp x) : G k n) := continuous_atInfinity.comp continuous_diagExp
  have cd := Complex.continuous_ofReal.comp (contDiff_density (n := n)).continuous
  obtain ⟨C, -, hC⟩ := bounded_of_milds (span_terms_le h₁) (isCompact_cube.image ct)
  obtain ⟨C', hC'⟩ := isCompact_cube.exists_bound_of_continuousOn cd.continuousOn
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (by simpa using ((tendsto_norm_eps.mul_const C).mul_const C').mul_const (volume.real (cube n))))
  have one : ∫ x in cube n, (b.normed volume x : ℂ) = 1 := by
    rw [integral_complex_ofReal, setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => out, b.integral_normed]; rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube n) fun x hx => by
    rw [Function.support_subset_iff'.1 (lk m).1.2.2 _ (by rwa [← (iwasawa_diagExp (k := k) x).height_eq] at hx), zero_mul],
    ← one, ← integral_sub]
  · refine norm_setIntegral_le_of_norm_le_const isCompact_cube.measure_lt_top fun x hx => le_of_eq_of_le ?_
      (norm_mul_le_of_le (norm_mul_le_of_le le_rfl (hC m _ ⟨x, hx, rfl⟩)) (hC' x hx))
    have ph : phase (diagExp x).1 = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
      have := (Finset.mem_filter.1 hj).2
      simp [diagExp, show i ≠ j by omega]
    congr 1
    simp [e₁, epsSeq_apply, (iwasawa_diagExp (k := k) x).archWhittaker_eq_of_iwasawa, ph, additiveChar, a, add_mul, (density_pos x).ne']
  · exact (((lk m).1.1.cont.comp ct).mul cd).continuousOn.integrableOn_compact isCompact_cube
  · exact b.integrable_normed.ofReal.integrableOn

theorem _root_.AutomorphicGLn.Family.exists_ground {p₀ : ℕ} {ψ : AddChar (Adele k) Circle} (hψ : IsChar p₀ ψ) (n d : ℕ) :
    ∃ C : ℕ, ∀ c : ℕ, ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, Even H →
      ∃ f : G k n → ℂ, IsGround ψ H f ∧ Tame d (H ^ C) f ∧ Tame d (H ^ c)⁻¹ ((box H)^[J] f) := by
  obtain ⟨c, -, hc⟩ := hψ.infinite
  refine ⟨d + 1, fun e => ⟨2 * (e + d + 1), ?_⟩⟩
  obtain ⟨a, w, A, B, lim, h⟩ := exists_sequence (k := k) (n := n) c (2 * (e + d + 1)) d
  have big (x : ℝ) := (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).eventually_ge_atTop x
  obtain ⟨m₀, h₀⟩ := eventually_atTop.1 ((lim.eventually_ne one_ne_zero).and
    (((lim.inv₀ one_ne_zero).norm.eventually_le_const (u := 2) (by simp)).and ((big A).and (big (2 * B * 2 ^ e)))))
  filter_upwards [eventually_ge_atTop (2 * (m₀ : ℕ))] with H le ev
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, H = 2 * (m : ℕ) := by
    obtain ⟨m, rfl⟩ := ev
    exact ⟨⟨m, by have := m₀.pos; omega⟩, (two_mul m).symm⟩
  obtain ⟨ne, two, hA, hB⟩ := h₀ m ((PNat.coe_le_coe _ _).1 (by omega))
  obtain ⟨lk, t₁, t₂⟩ := h m
  set z := ∫ x, w m (atInfinity (diagExp x)) * density x
  have pos := one_le_cast m
  simp only [Function.comp] at hA hB
  refine ⟨z⁻¹ • w m, isGround_of_like hc (Submodule.smul_mem _ _ lk) ?_,
    (t₁.smul _).mono le_rfl ((mul_le_mul_of_nonneg_right two t₁.nonneg).trans ?_), ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; exact inv_mul_cancel₀ ne
  · push_cast; rw [pow_succ', mul_assoc]; gcongr; linarith
  have it (H J : ℕ) {f : G k n → ℂ} (sm : IsSmooth f) : (box H)^[J] f = (boxLinearExtension H ^ J) f := by
    induction J generalizing f with
    | zero => rfl
    | succ J ih =>
      rw [Function.iterate_succ_apply, ih (box_mem (W := smooths k n) sm.derivs H), pow_succ, Module.End.mul_apply, boxLinearExtension_eq sm]
  rw [it _ _ (lk.1.1.smul _), map_smul]
  refine (t₂.smul _).mono le_rfl ((mul_le_mul_of_nonneg_right two t₂.nonneg).trans ?_)
  rw [pow_mul, eq_inv_of_mul_eq_one_left (norm_eps_sq m)]
  push_cast
  simp only [inv_pow, mul_pow, pow_add, pow_one]
  field_simp
  linarith

end AutomorphicGLn.Family.Ground
