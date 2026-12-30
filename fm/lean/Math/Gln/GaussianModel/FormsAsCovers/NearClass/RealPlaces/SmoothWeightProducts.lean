import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Weights

namespace FormsAsCovers.Near.Copy
open Grand Grand.Limit Real Set Filter Topology Infinity Infinity.Patch
open FormsAsCovers.Graph (IsDivisor)
open FormsAsCovers.Tests.Flat (IsUnits Label std)
open scoped Matrix

variable {n k : ℕ} {P : Type} [Divisors P] {c : P → Chain n} (K : Complexify n k)

theorem exists_logAtom (t : Atom k) : ∀ᶠ C in atTop, ∀ {c : Chain n} {b : BlurredBall n n} {x}, c.IsSmoothedChain b → Represents K b.toBallForms x →
    alphaAt x t ≠ 0 → x.2.1 ≠ 0 → logAtom t x ≤ C + log (rho b) := by
  obtain ⟨L, pL, hL⟩ := (((EuclideanSpace.equiv (Fin k) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp K.euc.toContinuousLinearMap).bound
  filter_upwards [eventually_ge_atTop (n * ‖K.e.symm (atomVec t)‖ + log L)] with C big c b x hb h α p
  have tr : b.q'.trace = ‖K.euc.symm x.2.1‖ ^ 2 + ‖K.euc.symm (Complex.I • x.2.1)‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => .trans (by simp) ((h.blur (Pi.single i 1)).trans (by simp; rfl))
  have e : len x.2.1 = ‖WithLp.toLp 2 x.2.1‖ := (EuclideanSpace.norm_eq (WithLp.toLp 2 x.2.1)).symm
  have pos : 0 < len x.2.1 := by simpa [e]
  have right : len x.2.1 ≤ L * √b.q'.trace := by
    grw [← le_sqrt_of_sq_le (x := ‖K.euc.symm x.2.1‖) (tr ▸ le_add_of_nonneg_right (sq_nonneg _)), ← hL]; simp [e]
  have left : log (√(b.quad _) / _) ≤ _ := Deep.log_quad_le b.q_nonneg (K.e.symm (atomVec t))
  obtain ⟨z, z'⟩ := mul_ne_zero_iff.1 (rho_pos hb).ne'
  rw [h.quad, K.e.apply_symm_apply, sqrt_sq (norm_nonneg _), ← alphaAt, log_div (by simpa) z] at left
  replace right := log_le_log pos right
  rw [log_mul pL.ne' z'] at right
  rw [logAtom, rho, log_mul z z', log_mul (by simpa) pos.ne']; linarith

variable [NeZero k]

theorem exists_column : ∃ N₀, ∀ᶠ ε in 𝓝[>] 0, ∀ {P : Type} [Divisors P] {c : P → Chain n}, IsUnits c → ∀ N > N₀, ∀ e, IsDivisor e → 0 ≤ e →
    ∀ j (ψ : Vec k → ℝ), ContDiff ℝ 2 ψ → ∃ V, IsDivisor V ∧ ∀ p b x, InPatch (c p) ε b → HasCells b N (fun i => 𝔸.finite (Tube.diag (Pi.single i 1))) →
      Represents K b.toBallForms x → e p ≤ -((c p).z * log (rho b)) → V p = e p * ψ (address x (probe k j)) := by
  obtain ⟨ρ, L, N₀, pol⟩ := exists_polarises k 2
  obtain ⟨C, log⟩ := (eventually_all.2 fun j => exists_logAtom K (probe k j)).exists
  obtain ⟨A, -, comp⟩ := exists_comparable K
  refine ⟨N₀, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).eventually (eventually_leafPatch (k := k) pol.pos)),
    Ioc_mem_nhdsGT (exp_pos (-2 * C))] with ε patch small P _ c U N big e de pe j ψ smooth
  have : NeZero N := ⟨by omega⟩
  have atom ψ (s : ContDiff ℝ 2 ψ) : ∃ V, IsDivisor V ∧ ∀ p, ∀ x ∈ leafPatch k 2 ρ, OnLeaf K (c p) N (fun i => 𝔸.finite (Tube.diag (Pi.single i 1))) x →
      V p = -2 * (c p).z * logAtom (probe k j) x * ψ (address x (probe k j)) := by
    obtain ⟨_, -, dom⟩ := pol.atom j ψ s
    obtain ⟨_, a, x⟩ := (HasUnits.mk U.1 U.2).leafConvex (fun i => Tube.finite_diag_mem (Pi.single i 1)) K (dom N big.le).1
    obtain ⟨_, b, y⟩ := (HasUnits.mk U.1 U.2).leafConvex (fun i => Tube.finite_diag_mem (Pi.single i 1)) K (dom N big.le).2
    exact ⟨_, b.isDivisor.sub a.isDivisor, fun p _ m on => by simp only [x p _ m on, y p _ m on]; ring⟩
  obtain ⟨⟨_, d₁, e₁⟩, _, d₂, e₂⟩ := And.intro (atom 1 contDiff_const) (atom ψ smooth)
  obtain ⟨B, bound⟩ := (isCompact_closedBall (0 : Fin k → Fin k → ℂ) 2).exists_bound_of_continuousOn (f := fun g => ψ (address (g, 0) (probe k j)))
    (smooth.continuous.comp (Continuous.matrix_mulVec continuous_id continuous_const)).continuousOn
  refine (exists_ratio d₁ d₂ de pe B).imp fun V => .imp_right fun eq p b x h cells r le => ?_
  have mem := (patch x ((comp r).2.1 ε h) (r.tame h.1)).1
  have on : OnLeaf K (c p) N _ x := ⟨b, h.1, r, cells⟩
  refine eq p _ (bound x.1 (mem_closedBall_zero_iff.2 mem.2.1.1)) ?_ (by simp [e₁ p x mem on, e₂ p x mem on])
  have := (log_le_iff_le_exp (rho_pos h.1)).2 (h.small.trans small.2)
  rw [e₁ p x mem on, Pi.one_apply]
  nlinarith [h.1.z_pos, log j h.1 r (mem.1.alpha_ne _ (Unit.probe_ne_zero j)) mem.1.p_ne]

theorem exists_weighs : ∃ N₀, ∀ᶠ ε in 𝓝[>] 0, ∀ {P : Type} [Divisors P] {c : P → Chain n}, IsUnits c → (∀ p, IsComplex K (c p)) → ∀ N > N₀,
    ∀ {W e u : P → ℝ} {g}, IsDivisor e → IsDivisor u → 0 ≤ u → u ≤ e → NearWeighs (whole P) (fun p => (c p).z) W e g e →
      (∀ p, 0 < e p → e p ≤ 3 * W p ∧ Labelled (c p) N ε (e p) (g p)) → ∃ M, ∀ w, IsGentle w 1 → DominatedSizeLE (fun p => w (g p) * u p) M := by
  obtain ⟨δ, pδ, leaf⟩ := exists_leaf K
  refine (exists_column K).imp fun N₀ column => ?_
  filter_upwards [column, Ioc_mem_nhdsGT pδ, Ioc_mem_nhdsGT one_pos] with ε column l₁ l₂ P _ c U complex N big W e u g de du pu le ⟨H, dH, near⟩ on
  have pe := pu.trans le
  have bound p (q : 0 < e p) i j : |g p i j| ≤ 2 := by
    have d : dist (g p) std ≤ ε := by have := (on p q).2; generalize g p = y at this; cases this; exacts [‹dist y std ≤ ε›, Deep.dist_labelOf ‹InPatch ..›]
    have := (((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist (g p) std i)).trans d).trans l₂.2
    simp only [Real.dist_eq, std, Pi.single_apply] at this
    clear * - this; grind
  refine exists_domLE_comp_mul de du pu le bound fun i j => ?_
  let w : Tests.Weight (Label n) := .mk (· i j) (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop))
  obtain ⟨v, cv, near⟩ := near ((2⁻¹ : ℝ) • w).clip (Tests.Weight.abs_clip_apply_le_one _)
  obtain ⟨l, near⟩ := (near 1 one_pos).exists
  choose V dV eV using fun a => column U N big e de pe (a, a, true) (fun y => K.e.symm ((K.e (Pi.single i 1) a / 2) • y) j)
    (contDiff_pi.1 (K.e.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.const_smul _)) j)
  refine divisor_of_near (z := fun p => (c p).z) (v := fun p => 2 * (v p - H p)) (V := fun p => ∑ a, V a p) (C := 12 * l + 2) (convex_z U).isDivisor
    (de.const_mul 2) (((IsConvex.isDivisor cv).sub (isWhole.div.1 dH)).const_mul 2) (.sum dV) (fun p => (c p).z_nonneg) (fun p => ?_) (fun p q => ?_) fun p q z => ?_
  · obtain z | q := (show 0 ≤ e p from pe p).eq_or_lt'
    · simp [z]
    · grw [abs_mul, bound p q, abs_of_pos q, mul_comm]
  all_goals replace q : 0 < e p := by linarith
  · have := (c p).z_nonneg
    refine (lt_or_ge (l * (c p).z) (W p)).imp (fun deep => ?_) fun _ => by linarith [(on p q).1]
    have x := abs_le.1 (near p q deep)
    rw [show g p i j = _ from (w.mul_clip_inv_smul_of_abs_le two_pos (bound p q i j)).symm, abs_le]
    have : 0 ≤ l * (c p).z := by positivity
    simp only [Pi.sub_apply, Pi.add_apply, Tests.weigh] at x
    constructor <;> linarith [x.1, x.2]
  have := (on p q).2
  generalize g p = y at this
  obtain ⟨o⟩ | @⟨b, h, cells, le⟩ := this
  · exact absurd o z.ne'
  obtain ⟨x, r⟩ := leaf (complex p) (h.mono l₁.2)
  simp only [eV _ p b x h cells r le, ← Finset.mul_sum, ← Finset.sum_apply, ← map_sum]
  rw [show ∑ a, (K.e (Pi.single i 1) a / 2) • address x (probe k (a, a, true)) = K.e (b.g *ᵥ Pi.single i 1) by
    rw [r.pos]; ext s; rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by
      simp [address, probe, atomVec, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply, apply_ite GaussianInt.toComplex]; ring]
  simp [Deep.labelOf]

end FormsAsCovers.Near.Copy
