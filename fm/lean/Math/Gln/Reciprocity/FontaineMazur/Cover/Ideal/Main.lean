import Gln.Reciprocity.FontaineMazur.Cover.Ideal.FreeDivisor
import Gln.Reciprocity.FontaineMazur.Cover.Ideal.UnevenSubspaces

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

open Ideal in
theorem HasUnevenSubspaces.hasFreeBumps {X : Scales ℕ} [X.IsFar] [law.Along X] (h : HasUnevenSubspaces G V X) :
    HasFreeBumps G V := by
  intro r hr
  obtain ⟨B, hB, diam⟩ := (isCompact_univ (X := K)).isBounded.subset_closedBall_lt 0 1
  obtain ⟨ε, hε, one, small⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ r / 2 / B := ⟨min 1 (r / 2 / B), by positivity, by simp⟩
  obtain ⟨c, κ, s₀, d₀, S₀, hc, h0, lives, hκ, lt, hS₀, h⟩ := h (r / 2) (half_pos hr) (ε / 8) (by positivity)
  obtain ⟨d₁, S₁, room₁⟩ := exists_hasRoom hS₀ hc h0
  obtain ⟨s₁, room₁, le₁⟩ := (room₁.and (eventually_ge_atTop s₀)).exists
  have hS₁ := (room₁ 0).curve.tensorLeft G.tensor
  obtain ⟨d₂, S₂, room₂⟩ := exists_hasRoom hS₁ hc h0
  have hγ : 0 < ε * κ / 16 := by positivity
  obtain ⟨s₂, room₂, le₂⟩ := (room₂.and (eventually_ge_atTop (d₁ * (8 * d₁ / κ * s₁) / (ε * κ / 16)))).exists
  obtain ⟨C₀, bound⟩ := hc.exists_abs_le
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ : ∃ C, C₀ ≤ C ∧ (κ / 8)⁻¹ ≤ C ∧ d₂ ≤ C ∧ 2 * s₂ ≤ C :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).exists
  refine ⟨C, lt_of_lt_of_le (by positivity) h₂, fun u => ?_⟩
  obtain ⟨R, slopes, jets, length⟩ := h u
  have hb : IsDivisor (base (translate u c) : Pt K → ℝ) := isDivisor_base (room₁ u).nonneg (room₁ u).integrable
  have hA : IsDivisor (outside (r / 2) (translate u c) : Pt K → ℝ) :=
    hb.indicator (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have leA : (outside (r / 2) (translate u c) : Pt K → ℝ) ≤ base (translate u c) :=
    indicator_le_self' fun x _ => hb.1 x
  obtain ⟨f₁, hf₁, below₁, height, most⟩ := (room₁ u).exists_degGE (X := X) hS₀ (by rwa [Weil.deg_translate])
    (slopes.mono (by gcongr)) hA leA hε one hκ jets (by rwa [Weil.deg_translate])
  obtain ⟨f, free, above, below, near⟩ := (room₂ u).exists_isFree hS₁ (room₁ u).lt hf₁ below₁ height hγ
    (by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).1 le₂) (exp_pos u).le])
  have hf := free.isDivisor
  have hI := hb.sub hA leA
  set I : Pt K → ℝ := base (translate u c) - outside (r / 2) (translate u c) with eI
  have out : IsDivisor (f ⊔ I - I) := (hf.sup hI).sub hI le_sup_right
  have most : deg (f ⊔ I - I) + ε * (κ / 8) ≤ ε * deg f := by
    linarith [(hf.sup hI).deg_sub hI, deg_sup_add_deg_inf hf.2 hI.2, deg_sup_add_deg_inf hf₁.2 hI.2,
      (hf₁.inf hI).deg_mono (hf.inf hI) (inf_le_inf_right _ above),
      mul_le_mul_of_nonneg_left (hf₁.deg_mono hf above) hε.le]
  have le_c : left (.central u)⁻¹ f ≤ base c := fun x => by simpa using below (.central u * x)
  refine ⟨left (.central u)⁻¹ f, .of_le (fun x hx => by simpa using lives x.u hx) (hf.left _).1 le_c,
    fun x => (le_c x).trans ((le_abs_self _).trans ((bound _).trans h₁)), ?_, ?_, ?_⟩
  · rw [deg_left]
    exact (inv_le_of_inv_le₀ (by positivity) h₂).trans (le_of_mul_le_mul_left (by linarith [out.deg_nonneg]) hε)
  · calc _ = ∫ x, dist x.sheet 1 * f x := by
          simpa using integral_mul_left_eq_self (μ := volume) (fun x : Pt K => dist x.sheet 1 * f x) (.central u)
      _ ≤ deg ((r / 2) • f + B • (f ⊔ I - I)) := by
          refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg dist_nonneg (hf.1 x))
            ((hf.2.smul _).add (out.2.smul _)) (.of_forall fun x => ?_)
          change dist x.sheet 1 * f x ≤ r / 2 * f x + B * (max (f x) (I x) - I x)
          have := hf.apply_nonneg x
          rcases le_total (r / 2) (dist x.sheet 1) with far | near
          · have e : I x = 0 := by simp [eI, outside, far]
            rw [e, max_eq_left this]
            linarith [mul_le_mul_of_nonneg_right (Metric.mem_closedBall.1 (diam (mem_univ x.sheet))) this,
              mul_nonneg hr.le this]
          · linarith [mul_le_mul_of_nonneg_right near this, mul_le_mul_of_nonneg_left (le_max_right (f x) (I x)) hB.le]
      _ ≤ _ := by
          rw [deg_add (hf.2.smul _) (out.2.smul _), deg_smul, deg_smul, deg_left]
          linarith [mul_le_mul_of_nonneg_left most hB.le, mul_pos hB hγ,
            mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).1 small) hf.deg_nonneg]
  · rw [left_left, mul_inv_cancel, left_one]
    exact free.mono h₃ (by rw [← mul_assoc]; gcongr)

theorem HasWeakCurve.exists_freeBumps (h : HasWeakCurve G V) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      HasWeakCurve G' (V.map φ) ∧ HasFreeBumps G' (V.map φ) := by
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨_, G', φ, later, h⟩ := h.exists_unevenSubspaces X
  obtain ⟨_, _, _, _, _, -, -, -, -, -, hS, -⟩ := h 1 one_pos 1 one_pos
  exact ⟨_, G', φ, later, hS.exists_degree one_pos, h.hasFreeBumps⟩

end FontaineMazurTheory.Cover
