import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Main

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {Φ Ψ : Adele F → ℂ}

def Regular (Φ : Adele F → ℂ) : Prop := ∀ x, ∃ f : mixedSpace F → ℂ, ContDiff ℝ ∞ f ∧ ∀ᶠ y in 𝓝 x, Φ y = f (arch y)

structure Test (Φ : Adele F → ℂ) : Prop where
  regular : Regular Φ
  compact : HasCompactSupport Φ

def chirp (x : Adele F) (t : Idele F) (Φ : Adele F → ℂ) (ξ : Adele F) : ℂ := psi (-(x * ξ ^ 2)) * Φ (t.1 * ξ)

@[fun_prop] theorem continuous_withArch_zero : Continuous fun u : mixedSpace F => withArch u (0 : Adele F) := by
  have := ((Units.continuous_val.comp (continuous_archGL (F := F))).comp continuous_lowerGL).matrix_elem 1 0
  simpa [archGL_apply] using this

theorem regular_psi : Regular fun x : Adele F => (psi x : ℂ) := fun x =>
  ⟨fun u => psi x * Complex.exp ((2 * Real.pi * tr (u - arch x) : ℝ) * Complex.I),
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (by fun_prop))).mul contDiff_const).cexp, by
    filter_upwards [(isOpen_integral.preimage (continuous_sub_right x)).mem_nhds (x := x) (by simp)] with y m
    rw [← map_sub, ← Real.fourierChar_apply, ← psi_integral m, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_sub_cancel]⟩

def slope (a : mixedSpace F) (Φ : Adele F → ℂ) (x : Adele F) : ℂ := fderiv ℝ (fun u => Φ (x + withArch u 0)) 0 a

theorem slice_eq {f : mixedSpace F → ℂ} {x} (e : ∀ᶠ y in 𝓝 x, Φ y = f (arch y)) : (fun u => Φ (x + withArch u 0)) =ᶠ[𝓝 0] fun u => f (arch x + u) := by
  have := Continuous.tendsto' (f := fun u => x + withArch u 0) (by fun_prop) 0 x (by apply Adele.ext <;> simp)
  exact (this.eventually e).mono fun u h => by simpa using h

theorem slope_eq {f : mixedSpace F → ℂ} {x} (e : ∀ᶠ y in 𝓝 x, Φ y = f (arch y)) (a) : slope a Φ x = fderiv ℝ f (arch x) a := by
  rw [slope, (slice_eq e).fderiv_eq, fderiv_comp_add_left, add_zero]

namespace Regular
variable (h : Regular Φ)
include h

theorem continuous : Continuous Φ := continuous_iff_continuousAt.2 fun x =>
  have ⟨_, d, e⟩ := h x
  (d.continuous.comp continuous_arch).continuousAt.congr (.symm e)

theorem mul (k : Regular Ψ) : Regular fun x => Φ x * Ψ x := fun x =>
  have ⟨_, d, e⟩ := h x
  have ⟨_, d', e'⟩ := k x
  ⟨_, d.mul d', Filter.EventuallyEq.mul e e'⟩

theorem conjugate : Regular fun x => conj (Φ x) := fun x =>
  have ⟨_, d, e⟩ := h x
  ⟨_, Complex.conjCLE.contDiff.comp d, e.mono fun _ => congrArg conj⟩

theorem comp {p : Adele F → Adele F} (q : mixedSpace F → mixedSpace F) (c : Continuous p := by fun_prop) (d : ContDiff ℝ ∞ q := by fun_prop)
    (a : ∀ x, arch (p x) = q (arch x) := by simp) : Regular fun x => Φ (p x) := fun x =>
  have ⟨_, d', e⟩ := h (p x)
  ⟨_, d'.comp d, ((c.tendsto x).eventually e).mono fun y e => by rwa [a] at e⟩

theorem hasFDerivAt (x u) : ContDiffAt ℝ ∞ (fun u => Φ (x + withArch u 0)) u ∧ ∀ a, fderiv ℝ (fun u => Φ (x + withArch u 0)) u a = slope a Φ (x + withArch u 0) := by
  obtain ⟨f, d, e⟩ := h (x + withArch u 0)
  have : (fun u => Φ (x + withArch u 0)) =ᶠ[𝓝 u] fun u => f (arch x + u) :=
    ((Continuous.tendsto (f := fun u => x + withArch u 0) (by fun_prop) u).eventually e).mono fun u h => by simpa using h
  exact ⟨.congr_of_eventuallyEq (by fun_prop) this, fun a => by simp [this.fderiv_eq, fderiv_comp_add_left, slope_eq e]⟩

theorem hasDerivAt (x a) (t : ℝ) : HasDerivAt (fun t : ℝ => Φ (x + withArch (t • a) 0)) (slope a Φ (x + withArch (t • a) 0)) t := by
  obtain ⟨d, e⟩ := h.hasFDerivAt x (t • a)
  rw [← e]
  exact (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (f := fun t : ℝ => t • a) (by simpa using (hasDerivAt_id t).smul_const a)

end Regular

namespace Test
variable (h : Test Φ)
include h

theorem continuous : Continuous Φ := h.regular.continuous

theorem mul (k : Regular Ψ) : Test fun x => Φ x * Ψ x := ⟨h.regular.mul k, h.compact.mul_right⟩

theorem translate (p) : Test fun x => Φ (x + p) := ⟨h.regular.comp (· + arch p), h.compact.comp_homeomorph (.addRight p)⟩

protected theorem chirp (x t) : Test (chirp x t Φ) :=
  ⟨.mul (regular_psi.comp fun u => -(arch x * u ^ 2)) (h.regular.comp (arch t.1 * ·)), .mul_left (h.compact.comp_homeomorph (.smul t))⟩

protected theorem slope (a) : Test (slope a Φ) := by
  refine ⟨fun x => ?_, h.compact.mono' (Function.support_subset_iff'.2 fun x m => ?_)⟩
  · obtain ⟨f, d, e⟩ := h.regular x
    exact ⟨fun u => fderiv ℝ f u a, (d.fderiv_right le_rfl).clm_apply contDiff_const, e.eventually_nhds.mono fun y e => slope_eq e a⟩
  · simpa using slope_eq (f := 0) (notMem_tsupport_iff_eventuallyEq.1 m) a

theorem exists_level : ∃ N : ℕ, N ≠ 0 ∧ (∀ x, Φ x ≠ 0 → N * x ∈ integral F) ∧ ∀ x, ∀ u ∈ small F N 0, Φ (x + u) = Φ x := by
  obtain ⟨N, n, s⟩ := exists_denominator_compact h.compact
  obtain ⟨M, m, p⟩ := exists_small_subset (h.compact.isCompact.eventually_forall_of_forall_eventually (x₀ := 0)
    (P := fun u x => arch u = 0 → Φ (x + u) = Φ x) fun x _ => by
      obtain ⟨f, -, e⟩ := h.regular x
      filter_upwards [(continuous_snd.tendsto ((0 : Adele F), x)).eventually e,
        ((continuous_snd.add continuous_fst).tendsto' ((0 : Adele F), x) x (add_zero x)).eventually e] with z a b c
      exact b.trans (by simp [a, c]))
  refine ⟨N * M, mul_ne_zero n m, fun x z => integral_of_dvd (s x (subset_closure z)) (dvd_mul_right ..), fun x u i => ?_⟩
  have key (x) {u} (i : u ∈ small F (N * M) 0) (z : Φ x ≠ 0) : Φ (x + u) = Φ x :=
    p (small_mono (dvd_mul_left ..) (by positivity) i) x (subset_closure z) (norm_le_zero_iff.1 i.1)
  have a := key x i
  have b := key (x + u) (neg_mem_small.2 i)
  rw [add_neg_cancel_right] at b
  grind

theorem bruhat : Bruhat₁ Φ := by
  obtain ⟨N, n, s, p⟩ := h.exists_level
  refine .of_slices n s p fun x => ⟨HasCompactSupport.toSchwartzMap (f := fun u => Φ (withArch u x)) ?_ ?_, fun _ => rfl⟩
  · exact .of_support_subset_isCompact (h.compact.isCompact.image continuous_arch) fun u z => ⟨_, subset_closure z, by simp⟩
  · convert contDiff_iff_contDiffAt.2 fun u => (h.regular.hasFDerivAt (withArch 0 x) u).1 using 3
    apply Adele.ext <;> simp

theorem finite : (Function.support fun a : F => Φ (algebraMap F _ a)).Finite := (finite_of_isCompact h.compact).subset fun _ z => subset_closure z

end Test
end Automorphic.Shimura
