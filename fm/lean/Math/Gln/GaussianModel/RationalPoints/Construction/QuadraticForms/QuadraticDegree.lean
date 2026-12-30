import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.ContinuousCase
import Mathlib.Analysis.Convex.Continuous

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory Zeros Probe
open scoped ENNReal
variable {Z : Flow} {S : Spectrum Z} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [FiniteDimensional ℝ E]

namespace Maximum
variable {H : Type*} [NormedAddCommGroup H] {h : H → ℝ≥0∞} {Φ : Z → ℝ} {n : ℕ} {x y : H} {a : ℝ}

def env (h : H → ℝ≥0∞) (n : ℕ) (x : H) : ℝ := ⨅ y : {y // h y ≠ ⊤}, (h y).toReal + n * ‖x - y‖ ^ 2

theorem moreau_env_nonneg : 0 ≤ env h n x := Real.iInf_nonneg fun _ => by positivity

theorem moreau_env_le (k : h y ≠ ⊤) : env h n x ≤ (h y).toReal + n * ‖x - y‖ ^ 2 :=
  ciInf_le_of_le ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩ ⟨y, k⟩ le_rfl

variable (zero : h 0 = 0)
include zero

theorem le_moreau_env (k : ∀ y, h y ≠ ⊤ → a ≤ (h y).toReal + n * ‖x - y‖ ^ 2) : a ≤ env h n x :=
  have : Nonempty {y // h y ≠ ⊤} := ⟨0, by simp [zero]⟩
  le_ciInf fun y => k y y.2

theorem moreau_env_mono : Monotone (env h · x) := fun _ _ _ => le_moreau_env zero fun _ k => (moreau_env_le k).trans (by gcongr)

theorem exists_le_moreau_env (lsc : LowerSemicontinuous h) (lt : .ofReal a < h x) : ∃ n, a ≤ env h n x := by
  obtain ⟨r, pr, near⟩ := Metric.eventually_nhds_iff.1 (lsc x _ lt)
  obtain ⟨n, big⟩ := exists_nat_ge (a / r ^ 2)
  refine ⟨n, le_moreau_env zero fun y k => ?_⟩
  obtain d | d := lt_or_ge ‖x - y‖ r
  · exact le_add_of_le_of_nonneg ((ENNReal.ofReal_le_iff_le_toReal k).1 (near (by rwa [dist_eq_norm'])).le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (((div_le_iff₀ (by positivity)).1 big).trans (by gcongr))

variable [InnerProductSpace ℝ H]

theorem continuous_moreau_env [FiniteDimensional ℝ H] : Continuous (env h n) := by
  have : ConcaveOn ℝ .univ fun x => env h n x - n * ‖x‖ ^ 2 := by
    refine ⟨convex_univ, fun x _ v _ a b p q e => le_sub_iff_add_le.2 (le_moreau_env zero fun y k => ?_)⟩
    have s := mul_le_mul_of_nonneg_left (moreau_env_le (n := n) (x := x) k) p
    have t := mul_le_mul_of_nonneg_left (moreau_env_le (n := n) (x := v) k) q
    obtain rfl := eq_sub_of_add_eq e
    simp only [norm_sub_sq_real, inner_add_left, real_inner_smul_left, smul_eq_mul] at s t ⊢
    linarith
  exact (this.locallyLipschitz.continuous.add (g := fun x => n * ‖x‖ ^ 2) (by fun_prop)).congr (by simp)

variable [ShiftRightModule S H] (iso : ∀ (z : Z) (x : H), ‖rot z x‖ = ‖x‖)
include iso

theorem moreau_env_shift (inv : ∀ (z : Z) x, h (shift z x) = .ofReal (Z.exp z) * h x) (z : Z) (x) : env h n (shift z x) = Z.exp z * env h n x := by
  have key (z : Z) (x) : (Z.exp z)⁻¹ * env h n (shift z x) ≤ env h n x := le_moreau_env zero fun y k => by
    refine (inv_mul_le_iff₀ (Z.exp_pos z)).2 ((moreau_env_le (y := shift z y) (by rw [inv]; finiteness)).trans_eq ?_)
    rw [← map_sub, norm_shift iso]; simp [inv, mul_pow, (Z.exp_pos z).le]; ring
  exact ((inv_mul_le_iff₀ (Z.exp_pos z)).1 (key z x)).antisymm (by simpa [Probe.shift_shift] using key z⁻¹ (shift z x))

variable [FiniteDimensional ℝ H] (normal : Normal S Φ) (le : ∀ x v, h x ≠ ⊤ → h v ≠ ⊤ → ∫⁻ z, .ofReal (Φ z) * h (shift z x + v) ≤ h x + h v)
include normal le

theorem obeys_moreau_env : Obeys Φ (env h n) := fun x v f i k => by
  refine sub_le_iff_le_add.1 (le_moreau_env zero fun x' a => sub_le_comm.1 (le_moreau_env zero fun v' b => ?_))
  let g : Form H := .ofBil (innerₗ H) (by simp [iso])
  have eg (x) : g x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  obtain ⟨j, e⟩ := ((n : ℝ) • g).integral (x - x') (v - v') normal.principal.fin
  suffices ∫ z, f z - Φ z * ((n : ℝ) • g) (shift z (x - x') + (v - v')) ≤ (h x' + h v').toReal by
    rw [integral_sub i j, e, normal.principal.classOf, inner_zero_right, normal.mass, normal.comass, ENNReal.toReal_add a b] at this
    simp only [Form.smul_apply, eg] at this
    linarith
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (i.sub' j)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (by finiteness) ((lintegral_mono fun z => ?_).trans (le x' v' a b)))
  have p : 0 ≤ Φ z := normal.smooth.nonneg z
  have q (w y : H) : .ofReal (env h n w - n * ‖w - y‖ ^ 2) ≤ h y := by
    obtain t | t := eq_or_ne (h y) ⊤
    exacts [t ▸ le_top, ENNReal.ofReal_le_of_le_toReal (sub_le_iff_le_add.2 (moreau_env_le t))]
  grw [← q (shift z x + v), ← ENNReal.ofReal_mul p, k z]
  rw [Form.smul_apply, eg, mul_sub, map_sub, add_sub_add_comm]

theorem general {s : Set H} (lsc : LowerSemicontinuous h) (inv : ∀ (z : Z) x, h (shift z x) = .ofReal (Z.exp z) * h x) (gen : span s = ⊤) (fin : ∀ x ∈ s, h x ≠ ⊤) :
    ∃ g : Form H, (∀ x, 0 ≤ g x) ∧ ∀ x, h x = .ofReal (g x) := by
  have self {x} (k : h x ≠ ⊤) (n) : env h n x ≤ (h x).toReal := by simpa using moreau_env_le (x := x) (n := n) k
  have mem (n) : env h n ∈ forms H := bounded iso (continuous_moreau_env zero) (fun _ => moreau_env_nonneg) (moreau_env_nonneg.antisymm' (by simpa [zero] using @self 0 (by simp [zero]) n))
    (moreau_env_shift zero iso inv) normal (obeys_moreau_env zero iso normal le)
  let g (n) : Form H := ⟨_, mem n⟩
  let V : Submodule ℝ H :=
    { carrier := {x | ∃ C, ∀ n, g n x ≤ C}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {x v} ⟨A, a⟩ ⟨B, b⟩ => ⟨2 * A + 2 * B, fun n => by linarith [a n, b n, (g n).parallelogram x v, show 0 ≤ g n (x - v) from moreau_env_nonneg]⟩
      smul_mem' := fun c x ⟨A, a⟩ => ⟨c ^ 2 * A, fun n => by grw [Form.apply_smul, a]⟩ }
  have all (x) : h x ≠ ⊤ := fun e => by
    obtain ⟨C, c⟩ : x ∈ V := Probe.span_le (U := V) (fun x m => ⟨_, self (fin x m)⟩) (fun z x ⟨A, a⟩ => V.smul_mem _ ⟨A, by simpa using a⟩) (gen.ge trivial)
    obtain ⟨n, k⟩ := exists_le_moreau_env zero lsc (a := C + 1) (x := x) (by simp [e])
    exact (lt_add_one C).not_ge (k.trans (c n))
  refine ⟨⟨fun x => (h x).toReal, isClosed_forms.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun x => ?_) (.of_forall mem)⟩, by simp, by simp [all]⟩
  refine tendsto_atTop_isLUB (moreau_env_mono zero) ⟨Set.forall_mem_range.2 (self (all x)), fun C c => le_of_forall_lt_imp_le_of_dense fun a lt => ?_⟩
  obtain p | p := le_total a 0
  · exact p.trans (moreau_env_nonneg.trans (c ⟨0, rfl⟩))
  obtain ⟨n, k⟩ := exists_le_moreau_env zero lsc ((ENNReal.ofReal_lt_iff_lt_toReal p (all x)).2 lt)
  exact k.trans (c ⟨n, rfl⟩)

end Maximum

theorem exists_form' {h : E → ℝ≥0∞} {s : Set E} {Φ : Z → ℝ}
    (lsc : ∀ k (L : (Fin k → ℝ) →ₗ[ℝ] E), LowerSemicontinuous (h ∘ L)) (zero : h 0 = 0) (inv : ∀ (z : Z) x, h (shift z x) = .ofReal (Z.exp z) * h x)
    (gen : span s = ⊤) (fin : ∀ x ∈ s, h x ≠ ⊤) (smooth : Smooth Φ) (principal : S.Principal Φ) (mass : Rules.mass Φ = 1) (comass : Rules.comass Φ = 1)
    (le : ∀ x v, h x ≠ ⊤ → h v ≠ ⊤ → ∫⁻ z, .ofReal (Φ z) * h (shift z x + v) ≤ h x + h v) :
    ∃ g : Form E, (∀ x, 0 ≤ g x) ∧ ∀ x, h x = .ofReal (g x) := by
  obtain ⟨n, p⟩ := Form.exists_posDef E
  let c : InnerProductSpace.Core ℝ E :=
    { inner x v := n.bil x v
      conj_inner_symm x v := n.bil_comm v x
      re_inner_nonneg := by simpa using p.nonneg
      add_left := by simp
      smul_left := by simp
      definite x k := by_contra fun m => (p x m).ne' (by simpa using k) }
  let _ := c.toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore c.toCore
  let b := (Module.finBasis ℝ E).equivFun
  refine Maximum.general (S := S) (H := E) zero (fun z x => congrArg Real.sqrt (n.bil_rot x x z)) ⟨smooth, principal, mass, comass⟩ le ?_ inv gen fin
  simpa [Function.comp_def] using (lsc _ b.symm.toLinearMap).comp b.toLinearMap.continuous_of_finiteDimensional

theorem exists_form [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {h : E → ℝ≥0∞} {s : Set E} {Φ : Z → ℝ}
    (lsc : LowerSemicontinuous h) (zero : h 0 = 0) (inv : ∀ (z : Z) x, h (shift z x) = .ofReal (Z.exp z) * h x)
    (gen : span s = ⊤) (fin : ∀ x ∈ s, h x ≠ ⊤) (smooth : Smooth Φ) (principal : S.Principal Φ) (mass : Rules.mass Φ = 1) (comass : Rules.comass Φ = 1)
    (le : ∀ x v, h x ≠ ⊤ → h v ≠ ⊤ → ∫⁻ z, .ofReal (Φ z) * h (shift z x + v) ≤ h x + h v) :
    ∃ g : Form E, (∀ x, 0 ≤ g x) ∧ ∀ x, h x = .ofReal (g x) := 
  exists_form' (fun _ L => lsc.comp L.continuous_of_finiteDimensional) zero inv gen fin smooth principal mass comass le

end GaussianFoundations.Points.Construction
