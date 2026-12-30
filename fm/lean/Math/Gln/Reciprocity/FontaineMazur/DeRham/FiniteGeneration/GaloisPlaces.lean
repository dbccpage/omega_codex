import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.TraceField
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor
import Gln.Reciprocity.FontaineMazur.Registers.Main

noncomputable section

open Finset Function Real Filter Topology CatZeroCone EuclideanCone
open scoped BigOperators

namespace FontaineMazurTheory.Traces

theorem tendsto_sum_window {a : ℕ → ℝ} {δ θ w : ℝ} (h : Primes.HasDensity a δ θ) (hw : 0 ≤ w) :
    Tendsto (fun X => ∑ p ∈ window w X, log p / p * a p) atTop (𝓝 (δ * w)) := by
  obtain ⟨A, posA, upper⟩ := h.sum_le
  obtain ⟨B, posB, lower⟩ := h.le_sum
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => _root_.norm_nonneg _) ?_
    (mul_zero (A + B) ▸ (tendsto_rpow_neg_atTop h.saving_pos).const_mul (A + B)))
  filter_upwards [eventually_gt_atTop 0] with X pos
  have le : X ≤ exp w * X := le_mul_of_one_le_left pos.le (one_le_exp hw)
  have h₁ := upper (window w X) X _ pos le Window.subset_between
  have h₂ := lower (window w X) X _ pos le fun p hp lt lt' => mem_window.2 ⟨hp, lt.le, lt'⟩
  rw [mul_div_cancel_right₀ _ pos.ne', log_exp] at h₁ h₂
  have := rpow_pos_of_pos pos (-θ)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {Λ : DepthSpace} (G : Ground Λ) [Registers G]
  {P : PrimeDepths Λ} (V : PlaceDepths P (Primes.ramified F) (Primes.law F))

theorem tendsto_integral_window (f : Gal(F/ℚ) → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun X => (V.model G).integral (window w X) fun _ v => f v.1) atTop (𝓝 (w * 𝔼 g, f g)) := by
  have lim := tendsto_finset_sum univ fun g _ => (tendsto_sum_window (Primes.hasDensity_law F g) hw).mul_const (f g)
  refine Tendsto.congr' ?_ (lim.trans_eq (congrArg 𝓝 ?_))
  · filter_upwards [(eventually_all_finset (Primes.ramified F)).2 fun p _ => eventually_gt_atTop (p : ℝ)] with X far
    simp only [sum_mul, Model.integral]
    rw [sum_comm]
    refine sum_congr rfl fun p mem => ?_
    obtain ⟨hp, ge, -⟩ := mem_window.1 mem
    simp only [mul_assoc, ← mul_sum]
    exact congrArg _ (V.expect_frobenii hp (fun bad => (far p bad).not_ge ge) f).symm
  · rw [← mul_sum, Fintype.expect_eq_sum_div_card]
    ring

namespace Rep

variable (R : Rep) (n : ℕ)

structure IsFieldOf (f : R.Γ →* Gal(F/ℚ)) : Prop where
  onto : Surjective f
  ker_le : f.ker ≤ R.level n
  unramified : ∀ {p}, R.Good p → p ∉ Primes.ramified F
  lift : ∀ {p g}, R.Good p → 0 < Primes.law F p g → ∃ γ, f γ = g ∧ IsConj (R.frob p) γ

variable {R n}

theorem IsFieldOf.exists_curveThetaIntegral {f : R.Γ →* Gal(F/ℚ)} (h : R.IsFieldOf n f) (level : R.copyLevel ≤ n)
    {act : Gal(F/ℚ) → Equiv.Perm (R.Sample n)} (hact : ∀ γ, R.left n γ = act (f γ)) {e e' θ X : ℝ}
    (bezout : ∀ {α β : Type} {Z : R.Sample n → α} {Z' : R.Sample n → β}, IsUniform Z → IsUniform Z' →
      G.points.drift (G.points.info Z) ^ 2 ≤ e' → G.points.drift (G.points.info Z') ^ 2 ≤ e' →
      (V.model G).Bezout (fun _ v => act v.1) e θ X (G.points.noise Z) (G.points.info Z'))
    (cancels : ∀ {q j : ℕ} (v : (V.model G).Place q) {x x'}, q.Prime → q ∉ Primes.ramified F → 1 ≤ j →
      G.points.IsMark x → G.points.IsMark x' → ‖G.points.relabel (act v.1 ^ j) x ∔ x'‖ ^ 2 ≤ e' →
      (V.model G).Cancels (fun _ v => act v.1) e (q ^ j) x x') : ∃ φ, R.Curved n (V.model G) φ e e' θ X := by
  classical
  have lift (p) (v : (V.model G).Place p) : ∃ γ, f γ = v.1 ∧ (R.Good p → IsConj (R.frob p) γ) := by
    by_cases good : R.Good p
    · have pos : 0 < 𝔼 v' : (V.model G).Place p, if v'.1 = v.1 then (1 : ℝ) else 0 :=
        expect_pos' (fun _ _ => by positivity) ⟨v, mem_univ v, by simp⟩
      have pos := pos.trans_eq (V.expect_frobenii good.1 (h.unramified good) fun g => if g = v.1 then 1 else 0)
      exact (h.lift (g := v.1) good (by simpa using pos)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact (h.onto _).imp fun _ eq => ⟨eq, fun h => (good h).elim⟩
  choose φ below conj using lift
  refine ⟨φ, fun good v => conj _ v good, fun {w} hw c => ?_, ?_, fun v _ _ good => ?_⟩
  · obtain ⟨copy, eq⟩ : ∃ copy : Gal(F/ℚ) →* R.Copy, ∀ γ, R.copy γ = copy (f γ) :=
      ⟨f.liftOfSurjective h.onto ⟨R.copy, fun γ mem => R.copy_eq_one.2 (R.level_le_level level (h.ker_le mem))⟩, by simp⟩
    have same (c' : R.Copy) : (𝔼 g, if copy g = c' then (1 : ℝ) else 0) = 𝔼 g, if copy g = 1 then (1 : ℝ) else 0 :=
      (Fintype.expect_equiv (.mulLeft (f (R.liftCopy c'))) _ _ fun g => by simp [← eq]).symm
    have total : ∑ c', (𝔼 g, if copy g = c' then (1 : ℝ) else 0) = 1 := by
      rw [← expect_sum_comm]
      simp only [sum_ite_eq, mem_univ, if_true, Fintype.expect_const]
    rw [sum_congr rfl fun c' _ => (same c').trans (same c).symm, sum_const, card_univ, nsmul_eq_mul] at total
    simp only [eq, below]
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right total]
    exact tendsto_integral_window G V (fun g => if copy g = c then 1 else 0) hw.le
  · simp only [hact, below]
    exact bezout
  · simp only [hact, below]
    exact cancels v good.1 (h.unramified good)

end Rep

end FontaineMazurTheory.Traces
