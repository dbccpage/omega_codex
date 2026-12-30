import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.CasimirWhittaker

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic
open Matrix (single unitaryGroup)
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {c : ℝ} {f f' : G k n → ℂ} {w : ℕ+ → G k n → ℂ}

variable (k n) in
def milds : Submodule ℂ (ℕ+ → G k n → ℂ) :=
  .span ℂ {w | ∃ s p, IsSmooth s ∧ Mild p ∧ w = fun m => s * fun g => ev (kap (mat g)) (p m)}

theorem isSmooth_ev (p : Pol n) : IsSmooth fun g : G k n => ev (kap (mat g)) p :=
  SmoothOnGL.isSmooth (Φ := fun g => ev (kap g) p) (smoothOnGL_eval_compactPart p)

theorem isSmooth_of_milds (h : w ∈ milds k n) (m) : IsSmooth (w m) := by
  induction h using Submodule.span_induction with
  | mem w h => obtain ⟨s, p, hs, -, rfl⟩ := h; exact hs.mul (isSmooth_ev _)
  | zero => exact isSmooth_zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul a _ _ h => exact h.smul a

theorem derivs_ev (X : Lie n) : ∃ Y : Fin n → Fin n → G k n → ℂ, (∀ i j, IsSmooth (Y i j)) ∧ ∀ p g,
    derivs [X] (fun g => ev (kap (mat g)) p) g = ∑ i, ∑ j, Y i j g * ev (kap (mat g)) (lie (single i j 1) p) := by
  have sm (i l) : IsSmooth fun g : G k n => kap (mat g) i l := SmoothOnGL.isSmooth (Φ := fun g => kap g i l) (smoothOnGL_compactPart i l)
  refine ⟨_, fun i j => isSmooth_sum (s := .univ) fun l _ => ((sm i l).derivs [X]).mul (sm j l).star, fun p g => ?_⟩
  let K : Mat n := .of fun i l => derivs [X] (fun g => kap (mat g) i l) g
  refine (hasDerivAt_ev (γ := fun t => kap (mat (g * flow X t))) (Y := K * star (kap (mat g))) (fun i l => ?_) p).deriv.trans ?_
  · simpa [Matrix.mul_assoc, (iwasawa_mat g).uni.1, K] using (sm i l).hasDerivAt X g 0
  · have e (Y : Mat n) : lie Y p = ∑ i, ∑ j, Y i j • lie (single i j 1) p := by
      let l : Mat n →ₗ[ℂ] Pol n := ⟨⟨(lie · p), by simp⟩, by simp⟩
      change l Y = ∑ i, ∑ j, Y i j • l (single i j 1)
      simp only [← map_smul, ← map_sum]; simp [← Matrix.matrix_eq_sum_single]
    rw [e]; simp [K, Matrix.mul_apply]

theorem derivs_milds (h : w ∈ milds k n) (L : List (Lie n)) :
    (fun m => (eps m ^ 2) ^ L.length • derivs L (w m)) ∈ milds k n := by
  have one (X) {w} (h : w ∈ milds k n) : (fun m => eps m ^ 2 • derivs [X] (w m)) ∈ milds k n := by
    induction h using Submodule.span_induction with
    | mem w h =>
      obtain ⟨s, p, hs, hp, rfl⟩ := h
      obtain ⟨Y, sm, hY⟩ := derivs_ev (k := k) X
      convert (milds k n).add_mem (Submodule.subset_span
        ⟨_, _, hs.derivs [X], (hp.smul eps norm_eps_le).smul eps norm_eps_le, rfl⟩)
        (Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.sum_mem _ (t := .univ) fun j _ =>
          Submodule.subset_span ⟨_, _, hs.mul (sm i j), hp.lie (single i j 1), rfl⟩) using 1
      ext m g
      simp only [derivs_mul hs (isSmooth_ev _), Pi.smul_apply, Pi.add_apply, Pi.mul_apply, hY, Finset.sum_apply, map_smul,
        smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | zero => simp [← Pi.zero_def]
    | add w w' hw hw' h h' =>
      convert add_mem h h' using 2
      simp [derivs_add (isSmooth_of_milds hw _) (isSmooth_of_milds hw' _)]
    | smul a _ _ h =>
      convert Submodule.smul_mem _ a h using 2
      simp [derivs_smul, smul_comm a]
  induction L with
  | nil => simpa
  | cons X L ih => simpa only [derivs_smul, smul_smul, ← pow_succ', List.length_cons, ← derivs_cons X L] using one X ih

theorem bounded_of_milds (h : w ∈ milds k n) {C : Set (G k n)} (hC : IsCompact C) : ∃ A ≥ 0, ∀ m, ∀ g ∈ C, ‖w m g‖ ≤ A := by
  suffices ∃ A, ∀ m, ∀ g ∈ C, ‖w m g‖ ≤ A from this.elim fun A h => ⟨|A|, abs_nonneg A, fun m g hg => (h m g hg).trans (le_abs_self A)⟩
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨s, p, hs, hp, rfl⟩ := h
    obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn hs.cont.continuousOn
    obtain ⟨B, hB⟩ := hp.bounded
    exact ⟨A * B, fun m g hg => norm_mul_le_of_le (hA g hg) (hB m _ (iwasawa_mat g).uni)⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
    exact ⟨A + B, fun m g hg => norm_add_le_of_le (hA m g hg) (hB m g hg)⟩
  | smul a _ _ h =>
    obtain ⟨A, hA⟩ := h
    exact ⟨‖a‖ * A, fun m g hg => norm_mul_le_of_le le_rfl (hA m g hg)⟩

def cube (n : ℕ) : Set (Fin n → ℝ) := Metric.closedBall (fun _ => Real.log 2 / 2) (Real.log 2 / 2)

theorem isCompact_cube : IsCompact (cube n) := isCompact_closedBall _ _

variable (k n) in
def strip : Set (G k n) := {g | height (mat g) ∈ cube n}

theorem isClosed_strip : IsClosed (strip k n) :=
  isCompact_cube.isClosed.preimage (smoothOnGL_height.continuousOn.comp_continuous (f := fun g : G k n => mat g)
    (Units.continuous_val.comp continuous_infPart) det_mat)

def diagExp (x : Fin n → ℝ) : GL (Fin n) ℂ :=
  ⟨.diagonal fun i => Real.exp (x i), .diagonal fun i => Real.exp (-x i), by simp [← Complex.exp_add], by simp [← Complex.exp_add]⟩

theorem continuous_diagExp : Continuous (diagExp (n := n)) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (by fun_prop), Continuous.matrix_diagonal (by fun_prop)⟩

theorem iwasawa_diagExp (x : Fin n → ℝ) : IsIwasawaDecomposition (mat (atInfinity (diagExp x) : G k n)) x (diagExp x).1 1 :=
  ⟨by simp, Matrix.blockTriangular_diagonal _, by simp [diagExp], one_mem _⟩

theorem exists_unipotent (g : G k n) : ∃ (u : GL (Fin n) ℂ) (κ : unitaryGroup (Fin n) ℂ), u.1.BlockTriangular id ∧
    (∀ i, u.1 i i = 1) ∧ infPart g = u * (diagExp (height (mat g)) * Unitary.toUnits κ) := by
  have h := iwasawa_mat g
  let u := infPart g * (Unitary.toUnits ⟨_, h.uni⟩)⁻¹ * (diagExp (height (mat g)))⁻¹
  have e : u.1 = borel₂ (mat g) * .diagonal fun i => (Real.exp (-height (mat g) i) : ℂ) := rfl
  refine ⟨u, ⟨_, h.uni⟩, e ▸ h.tri.mul (Matrix.blockTriangular_diagonal _), fun i => ?_, by simp only [u]; group⟩
  rw [e]; simp [h.diag, ← Complex.exp_add]

theorem tame_of_milds (h : w ∈ milds k n) (eq : ∀ m, IsArchWhittakerEquivariant c (w m)) (sup : ∀ m, Function.support (w m) ⊆ strip k n) (d) :
    ∃ A : ℝ, ∀ m : ℕ+, Tame d (A * (m : ℕ) ^ d) (w m) := by
  have : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_unitary (R := Mat n)) fun κ h i _ j _ => by simpa using entry_norm_bound_of_unitary h i j
  have hC := (isCompact_cube.prod (isCompact_univ (X := unitaryGroup (Fin n) ℂ))).image
    (f := fun x => (atInfinity (diagExp x.1 * Unitary.toUnits x.2) : G k n))
    (continuous_atInfinity.comp ((continuous_diagExp.comp continuous_fst).mul
      (Units.continuous_iff.2 ⟨continuous_snd.subtype_val, continuous_snd.subtype_val.star⟩)))
  choose A h0 hA using fun L => bounded_of_milds (derivs_milds h L) hC
  obtain ⟨s, sub, hs⟩ := exists_finset_words (k := k) n d
  refine ⟨∑ L ∈ s, A L, fun m L hL g => (hs _ (isSmooth_of_milds h m) L hL g).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun L hL => ?_
  have := h0 L
  by_cases z : derivs L (w m) g = 0
  · rw [z, norm_zero]; positivity
  obtain ⟨u, κ, tri, one, e⟩ := exists_unipotent g
  have le := hA L m _ ⟨(height (mat g), κ), ⟨support_derivs_subset isClosed_strip (sup m) L z, trivial⟩, rfl⟩
  rw [(eq m).derivs L (atInfinity (diagExp (height (mat g)) * Unitary.toUnits κ)) g u.1 tri one
    (by rw [mat_atInfinity]; exact congrArg Units.val e), norm_mul, norm_additiveChar₃, one_mul]
  refine le_of_eq_of_le ?_ (mul_le_mul le (pow_le_pow_right₀ (one_le_cast m) (sub hL).1) (by positivity) this)
  rw [Pi.smul_apply, norm_smul, norm_pow, norm_pow, mul_right_comm, ← mul_pow, norm_eps_sq, one_pow, one_mul]

end AutomorphicGLn.Family.Ground
