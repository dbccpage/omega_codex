import Gln.Reciprocity.FontaineMazur.Cover.Ideal.Product
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Cover.Product.FreeDivisors
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}
  {X : Scales ℕ} [X.IsFar] [law.Along X] {d d' a s ε η η' : ℝ} {S S' : (Pt K → ℝ) → G.Sub} {c c' : ℝ → ℝ} {U U' R : G.Sub} {A f : Pt K → ℝ} {κ γ : ℝ}

namespace Ideal.HasRoom

theorem exists_degGE (h : HasRoom V d S c d' s) (hS' : IsWeakCurve V d' S') (lt : Weil.deg c < d')
    (slopes : SlopesGE Sub.deg ⊥ R (-s)) (hA : IsDivisor A) (le : A ≤ base c) (hε : 0 < ε) (one : ε ≤ 1) (hκ : 0 < κ)
    (jets : d' * (1 - val (R ⊔ S' A)) ≤ ε / 8 * κ)
    (length : ∀ᶠ ψ in thin K, lengthMod (X.farDepth V (base c)) (X.old R) (X.farSections S' ψ) ≤
      (Weil.deg c - κ) * (deg ψ / d')) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ (G.tensor.left (S f)).DegGE (-(8 * d / κ * s)) ∧
      deg (f ⊔ (base c - A)) - deg (base c - A) + ε * κ / 4 ≤ ε * deg f := by
  have hd := h.curve.pos
  have hs := h.pos
  have curve := h.curve.tensorLeft G.tensor
  have hc : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.nonneg h.integrable
  have hB := hc.sub hA le
  have below : base c - A ≤ base c := sub_le_self _ hA.1
  have dim : ∀ {D}, IsDivisor D → D ≤ base c → d * val (G.tensor.left (S D)) = d - deg D := fun hD le =>
    curve.val_of_admissible hD (.of_le_base le h.integrable h.lt)
  set I := G.tensor.left (S (base c - A)) with hI
  let g (U : G.Sub) := d * (ε * (1 - val U) - relVal I U)
  have bdd : ∀ U, g U ≤ d * ε := fun U => mul_le_mul_of_nonneg_left
    (by nlinarith [relVal_nonneg I U, CompleteMetricLattice.val_nonneg U]) hd.le
  obtain ⟨M, hM, eM, eM'⟩ : ∃ M > 0, M * (ε * κ / 4) = 2 * s ∧ M * (d * ε) = 8 * d / κ * s :=
    ⟨8 * s / (ε * κ), by positivity, by field_simp; ring, by field_simp⟩
  have : IsDegree fun U : G.Sub => U.deg + M * g U := .add_continuous _ (by simp only [g, relVal]; fun_prop)
    ⟨_, fun U => mul_le_mul_of_nonneg_left (bdd U) hM.le⟩ fun U W => by
      simp only [g, ← mul_add M, ← mul_add d, relVal]
      gcongr M * (d * ?_)
      nlinarith [val_inf_supermodular I U W, val_sup_add_val_inf U W]
  have start : ∀ η > 0, ∃ U : G.Sub, (IsSheaf X V d S c U η ∧ U.FinDeg) ∧ 2 * s ≤ U.deg + M * g U := fun η hη => by
    obtain ⟨θ, hθ, h₁, h₂⟩ : ∃ θ > 0, θ ≤ η ∧ θ ≤ ε * κ / 16 := ⟨min η (ε * κ / 16), by positivity, by simp⟩
    have adm : Admissible d' A := .of_le_base le h.integrable lt
    obtain ⟨Δ, ⟨hΔ, U, sheaf, slopes, ge, profile⟩, length, outer⟩ := ((h.eventually_exists_sheaf X hS' slopes hθ).and
      (length.and (hS'.eventually_le_lengthMod X hA (adm.deg_lt hA.2) hθ))).exists
    refine ⟨U, ⟨sheaf.mono h₁, by fin_deg⟩, ?_⟩
    have sum := div_le_div_of_nonneg_right (add_le_lengthMod_add (X.farDepth_nonneg V hB) (X.farDepth_nonneg V hA)
      (X.old R) (X.farSections S' Δ)) hΔ.le
    rw [← X.farDepth_add V hB.2 hA.2, sub_add_cancel, add_div] at sum
    have outer := (le_div_iff₀ hΔ).2 (outer R)
    have length := (div_le_iff₀ hΔ).2 length
    have whole := abs_le.1 (profile _ hc le_rfl)
    have inner := (abs_le.1 (profile _ hB below)).2
    rw [relVal_of_ge ge, mul_sub, dim hc le_rfl, deg_base] at whole
    rw [relVal_eq_val_sup_sub, mul_sub, hS'.val_of_admissible hA adm] at outer
    have valI := dim hB below
    rw [hc.deg_sub hA, deg_base] at valI
    have a : κ - θ ≤ d * (1 - val U) := by linarith [whole.2]
    have b : d * relVal I U ≤ ε / 8 * κ + 3 * θ := by
      linarith [whole.1, congrArg (d * ·) (val_sub_val U I)]
    have : 2 * (ε * κ / 4) ≤ g U := by
      dsimp only [g]
      linarith [mul_le_mul_of_nonneg_left a hε.le, mul_le_mul_of_nonneg_right one hθ.le]
    have le_one : val U ≤ 1 := (val_mono le_top).trans G.dim_eq.le
    linarith [mul_le_mul_of_nonneg_left this hM.le, slopes.degGE.2, mul_le_mul_of_nonneg_left le_one hs.le]
  obtain ⟨f, hf, le', fin, large⟩ := exists_divisor_of_degree (fun U : G.Sub => U.deg + M * g U) (fun f U fin => by
    have := (onRight G f).relVal_sub I U
    rw [hI, onRight_left, ← hI] at this
    simp only [g, this, Embedding.deg_sub _ fin, Embedding.val_sub]) start
  refine ⟨f, hf, le', ⟨fin, by linarith [mul_le_mul_of_nonneg_left (bdd (G.tensor.left (S f))) hM.le]⟩, ?_⟩
  have : ε * κ / 4 ≤ g (G.tensor.left (S f)) := le_of_mul_le_mul_left (by linarith [IsNeutral.deg_nonpos fin]) hM
  dsimp only [g] at this
  rw [relVal, inf_comm, hI, ← curve.map_sup hf hB] at this
  linarith [dim hB below, dim (hf.sup hB) (sup_le le' below), congrArg (ε * ·) (dim hf le')]

theorem exists_isFree (h : HasRoom V d S c d' s) (hS' : IsWeakCurve V d' S') (lt : Weil.deg c < d')
    (hf : IsDivisor f) (le : f ≤ base c) (height : (S' f).DegGE (-a)) (hγ : 0 < γ) (large : d' * a ≤ s * γ) :
    ∃ f', IsFree G V d (2 * s) f' ∧ f ≤ f' ∧ f' ≤ base c ∧ deg f' ≤ deg f + 2 * γ := by
  obtain ⟨X, _, _⟩ := law.exists_along
  have hd := h.curve.pos
  have hd' := hS'.pos
  have hs := h.pos
  have curve := h.curve.tensorLeft G.tensor
  have hc : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.nonneg h.integrable
  have dim : ∀ {D}, IsDivisor D → D ≤ base c → d * val (G.tensor.left (S D)) = d - deg D := fun hD le =>
    curve.val_of_admissible hD (.of_le_base le h.integrable h.lt)
  obtain ⟨R, inside, slopes, -, codim⟩ := height.exists_slopesGE hs.le
  have jets : Weil.deg c - deg f - γ ≤ d' * relVal R (S' (base c)) := by
    have a : d' * (val (S' f) - val R) ≤ γ := le_of_mul_le_mul_left (by nlinarith) hs
    have b := hS'.val_of_admissible hc (admissible_base h.integrable lt)
    rw [deg_base] at b
    linarith [hS'.le_val hf, congrArg (d' * ·) (val_sub_val R (S' (base c))),
      mul_nonneg hd'.le (relVal_nonneg (S' (base c)) R)]
  obtain ⟨g, hg, below, big, sub, slopes⟩ := exists_divisor_of_slopesGE (X := X) (V := V) (d := d) (S := S) (c := c)
    (R := S f) (s := -(2 * s)) (a := (d - deg f - 2 * γ) / d) fun η hη => by
      obtain ⟨θ, hθ, h₁, h₂, h₃⟩ : ∃ θ > 0, θ ≤ η ∧ θ ≤ d * η / 2 ∧ θ ≤ γ / 2 :=
        ⟨min η (min (d * η / 2) (γ / 2)), by positivity, by simp⟩
      obtain ⟨Δ, ⟨hΔ, U, sheaf, slopes, ge, profile⟩, vanish, length⟩ := ((h.eventually_exists_sheaf X hS' slopes hθ).and
        ((hS'.eventually_lengthMod_le X hf hθ).and (hS'.eventually_le_lengthMod X hc (by rwa [deg_base]) hθ))).exists
      have vanish := (div_le_iff₀ hΔ).2 ((lengthMod_mono le_rfl (OrderHomClass.mono X.old inside) le_rfl).trans vanish)
      have whole := (abs_le.1 (profile _ hc le_rfl)).1
      rw [relVal_of_ge ge, mul_sub, dim hc le_rfl, deg_base] at whole
      exact ⟨U, ⟨sheaf.mono h₁, slopes, le_of_mul_le_mul_left (by linarith [(abs_le.1 (profile f hf le)).2]) hd⟩,
        (div_le_iff₀' hd).2 (by linarith [(le_div_iff₀ hΔ).2 (length R)])⟩
  rw [← inf_eq_right.2 sub, ← curve.map_sup hf hg] at big slopes
  have below := sup_le le below
  rw [div_le_iff₀' hd, dim (hf.sup hg) below] at big
  obtain ⟨N, null, above, room, wt⟩ := h.exists_null
  exact ⟨f ⊔ g, .of_slopesGE curve.isWeakCurveIn (hf.sup hg) null (below.trans (base_mono above))
    (.of_le_base below h.integrable h.lt) le_rfl (by linarith) (by linarith) slopes, le_sup_left, below, by linarith⟩

end HasRoom

theorem exists_hasRoom (hS' : IsWeakCurve V d' S') (hc : Weil.IsTest c) (h0 : 0 ≤ c) :
    ∃ (d : ℝ) (S : (Pt K → ℝ) → G.Sub), ∀ᶠ s in atTop, ∀ u, HasRoom V d S (translate u c) d' (s * exp u) := by
  obtain ⟨N, null, le, small⟩ := Weil.exists_nullDivisor_ge hc.contDiff.continuous hc.hasCompactSupport h0 one_pos
  have hd := hS'.pos
  have : 0 ≤ Weil.deg c := integral_nonneg h0
  have lt : Weil.deg c < d' + Weil.deg c + 2 := by linarith
  obtain ⟨S, hS⟩ := hS'.exists_degree (this.trans_lt lt)
  obtain ⟨C, hC, slopes⟩ := exists_slopes_base K hc h0 lt
  refine ⟨d' + Weil.deg c + 2, S, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (Weil.wt N)] with s h₁ h₂ u
  exact ⟨⟨hS, fun v => h0 (v - u), (hc.translate u).integrable, by rwa [Weil.deg_translate]⟩,
    mul_pos (hC.trans_le h₁) (exp_pos u), (slopes hS.1 u).1.mono (by gcongr), translate u N, null.translate u,
    fun v => le _, by rw [Weil.deg_translate]; linarith, by rw [Weil.wt_translate, mul_comm]; gcongr⟩

end FontaineMazurTheory.Cover.Ideal
