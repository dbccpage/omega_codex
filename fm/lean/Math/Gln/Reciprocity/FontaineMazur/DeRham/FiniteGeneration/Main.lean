import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.ReadingsOfSmallCost
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.LatticeWeights
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Cancellation.Main
import Gln.Reciprocity.FontaineMazur.DeRham.DivisionFields.Main
import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.Main
import Gln.Reciprocity.FontaineMazur.Zeros.Conductor

noncomputable section

open Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.DeRham.Generation

theorem norm_sq_le_of_isMark {P : Points} {A : Type} [Finite A] [Nonempty A] {x : P.Point A} (h : P.IsMark x) :
    ‖x‖ ^ 2 ≤ ‖P.whole A‖ ^ 2 := by
  obtain ⟨B, B', _, _, _, _, e, eq⟩ := h
  have : ‖x‖ ^ 2 = log (Nat.card B) := by
    obtain rfl | rfl := eq <;> rw [← EuclideanCone.inner_self, P.inner_relabel, P.inner_sum] <;>
      simp [P.norm_whole_sq, P.norm_neg_sq]
  rw [this, P.norm_whole_sq, ← Nat.card_congr e]
  exact log_le_log (mod_cast Nat.card_pos) (mod_cast Nat.card_le_card_of_surjective _ Prod.fst_surjective)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]}

theorem exists_bezout_setting {m : Type} [Fintype m] [DecidableEq m] (τ : Gal(Ω/ℚ) →* Matrix m m ℤ_[ℓ]) (first w : ℕ)
    (c : Setting.Constants) (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ ε' > 0, ∃ θ > 0, ∃ X, ∀ {n}
    (s : Setting ρ τ m first w c n) {A : Type} [Finite A] [Nonempty A] (act : Gal(s.F/ℚ) →* Equiv.Perm A)
    {x x' : s.G.points.Point A} {T : ℝ}, 0 < T → s.G.points.IsMark x → s.G.points.IsMark x' → ‖x‖ ≤ T → ‖x'‖ ≤ T →
    IsNearLinearlyBoundedMark s.L act (C * T ^ 2) (ε' * T) x → IsNearLinearlyBoundedMark s.L act (C * T ^ 2) (ε' * T) x' →
    (s.V.model s.G).Bezout (fun _ v => act v.1) (ε * T ^ 2) θ X x x' := by
  obtain ⟨ε', pos', bezout⟩ := exists_bezout pos
  obtain ⟨C', hC, hfirst, discr⟩ :=
    ((eventually_ge_atTop C).and ((eventually_ge_atTop (first : ℝ)).and (eventually_ge_atTop (c.discr + 4)))).exists
  obtain ⟨θ, hθ, X, bezout⟩ := bezout C' (first.cast_nonneg.trans hfirst)
  refine ⟨ε', pos', θ, hθ.1, X, fun s A _ _ act x x' T T0 hx hx' norm norm' near near' => ?_⟩
  obtain ⟨S, curve, loss, apart⟩ := s.curves 1 one_pos
  have small (p) (h : p ∈ Primes.ramified s.F) : (p : ℝ) ≤ C' := (Nat.cast_le.2 (s.ramified_lt p h).le).trans hfirst
  have cost {x : s.G.points.Point A} (h : IsNearLinearlyBoundedMark s.L act (C * T ^ 2) (ε' * T) x) :
      NearCostLinearlyBoundedMarks s.L (ε' * T) (C' * T ^ 2) fun κ => Registers.Point.filt (s.G.points.relabel (act κ⁻¹) x) := fun μ hμ => by
    obtain ⟨y, cost, near⟩ := h μ hμ
    refine ⟨_, fun κ => ?_, cost.mono hμ le_rfl (by gcongr)⟩
    simp only [map_inv]
    exact (s.G.points.dist_relabel (act κ)⁻¹ y x).trans_le near
  exact bezout curve loss (fun p prime lt => apart p prime fun bad => (small p bad).not_gt lt) small
    s.hasCurve.conductorLE (by linarith [NumberField.logRootDiscr_nonneg s.F])
    (by rw [s.P.size_eq Fact.out]; linarith [s.discr_le_different]) act hx hx' T0 norm norm' (cost near) (cost near')

variable [IsAlgClosed Ω] {first w : ℕ} (C₀ : ℕ) (U : UPlus) (hρ : Continuous ρ)
  (unramified : UnramifiedFrom first ρ.ker) (rank : ¬ℓ ∣ r)

local notation "𝐑" => Moving.largeRep C₀ U hρ unramified rank

theorem hasCurves (weights : Kummer.WeightsIn w ρ) : Rep.HasCurves 𝐑 := fun ε pos => by
  obtain ⟨c, settings⟩ := exists_setting (first := first + ℓ + 1) hρ (unramified.mono (by omega) le_rfl) (by omega)
    (continuous_sampleLattice C₀ U hρ unramified rank) w.succ_pos
    (weightsIn_sampleLattice C₀ U hρ unramified rank (weights.mono w.le_succ)) (Rep.Copy 𝐑 × Rep.Index 𝐑)
  obtain ⟨B, B0, hB⟩ : ∃ B > (0 : ℝ), Rep.dim 𝐑 * log ℓ ≤ B ^ 2 :=
    ((eventually_gt_atTop 0).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop _)).exists
  have pos₀ : 0 < ε / B ^ 2 := by positivity
  obtain ⟨C, cheap⟩ := exists_isNearLinearlyBoundedMark ℓ (Rep.Copy 𝐑 × Rep.Index 𝐑) c.k_pos c.a c.tate c.compares
  obtain ⟨ε₁, pos₁, θ, hθ, X, bezout⟩ :=
    exists_bezout_setting (ρ := ρ) (Rep.sampleLattice 𝐑) (first + ℓ + 1) w.succ c (C / B ^ 2) pos₀
  obtain ⟨ε₂, pos₂, cancels⟩ := exists_cancels pos₀
  refine ⟨min (ε₁ * B / 2) (ε₂ * B) ^ 2, by positivity, θ, hθ, X, ?_⟩
  filter_upwards [cheap (ε₁ * B) (by positivity), eventually_gt_atTop (Rep.copyLevel 𝐑)] with n cheap level
  obtain ⟨s⟩ := settings n
  have n0 : 0 < n := by omega
  have T0 : 0 < B * √n := by positivity
  have unit (a : ℝ) : a / B ^ 2 * (B * √n) ^ 2 = a * n := by rw [mul_pow, sq_sqrt n.cast_nonneg]; field_simp
  have root {a b : ℝ} (hb : 0 ≤ b) (le : a ^ 2 ≤ b ^ 2 * n) : a ≤ b * √n :=
    le_of_sq_le_sq (by rwa [mul_pow, sq_sqrt n.cast_nonneg]) (by positivity)
  have norm {x : s.G.points.Point (Rep.Sample 𝐑 n)} (h : s.G.points.IsMark x) : ‖x‖ ≤ B * √n :=
    root B0.le ((norm_sq_le_of_isMark h).trans ((Rep.norm_whole_sq_le 𝐑 _ n).trans (by
      grw [← hB]; exact le_of_eq (by ring))))
  have field := isFieldOf_restrict C₀ U hρ unramified rank s.ker_le fun p h => Nat.le_of_lt_succ (s.ramified_lt p h)
  obtain ⟨act, hact⟩ : ∃ act : Gal(s.F/ℚ) →* _, ∀ γ, Rep.left 𝐑 n γ = act (restrict Ω s.F γ) :=
    ⟨(restrict Ω s.F).liftOfSurjective field.onto ⟨Rep.left 𝐑 n, s.ker_le.trans (Rep.level_le_ker_left 𝐑 level.le)⟩,
      by simp⟩
  have near {α : Type} {Z : Rep.Sample 𝐑 n → α} (hZ : IsUniform Z)
      (drift : s.G.points.drift (s.G.points.info Z) ^ 2 ≤ min (ε₁ * B / 2) (ε₂ * B) ^ 2 * n) :
      IsNearLinearlyBoundedMark s.L act (C / B ^ 2 * (B * √n) ^ 2) (ε₁ * (B * √n)) (s.G.points.info Z) := by
    rw [unit, ← mul_assoc]
    exact cheap s.hasTate (s.compares act (Rep.toSample 𝐑 n) (Rep.toSample_surjective 𝐑 n) (Rep.pow_nsmul_sample 𝐑 n)
      fun g v => hact g ▸ Rep.left_toSample 𝐑 n g v) (fun _ => Rep.mem_seeds 𝐑 n)
      ((s.V.model s.G).height_of_isMark (s.G.points.isMark_info hZ))
      ((root (by positivity) drift).trans (by grw [min_le_left]))
  rw [← unit ε]
  refine ⟨_, field.exists_curveThetaIntegral s.G s.V level.le hact (fun hZ hZ' drift drift' => ?_)
    fun {q j} v x x' prime good hj hx hx' opposite => ?_⟩
  · have hx := s.G.points.isMark_infoSubWhole_for_noise hZ
    have hx' := s.G.points.isMark_info hZ'
    exact bezout s act T0 hx hx' (norm hx) (norm hx') ((near hZ drift).coneAdd_neg ((s.V.model s.G).height_neg _))
      (near hZ' drift')
  · refine cancels act v (fun d hd => ?_) prime good hj hx hx' T0 (norm hx) (norm hx')
      ((root (by positivity) opposite).trans (by grw [min_le_right, mul_assoc]))
    obtain ⟨S, curve, -, apart⟩ := s.curves d hd
    exact ⟨_, _, _, S, curve.isWeakCurve, apart q prime good⟩

theorem exists_sizesLE (weights : Kummer.WeightsIn w ρ) :
    ∃ (O : Size.Order ℤ_[ℓ]) (C : ℕ), ∀ x, Rep.SizesLE 𝐑 O x ((x + 2) ^ C) :=
  (hasCurves C₀ U hρ unramified rank weights).exists_sizesLE

end FontaineMazurTheory.DeRham.Generation
