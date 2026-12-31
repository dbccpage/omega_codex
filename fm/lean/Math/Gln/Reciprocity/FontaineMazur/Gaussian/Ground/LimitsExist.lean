import Gln.Reciprocity.FontaineMazur.Gaussian.Ground.GaussianLimit
import Gln.Reciprocity.FontaineMazur.Gaussian.Ground.LimitConeFiltrations
import Gln.Reciprocity.FontaineMazur.Model.CentredPointBundle

noncomputable section

open Filter Topology NumberField MetricLattice CatZeroCone EuclideanCone Ultralimit ModP
open FiltrationCone (NearHeightLE)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]
  {V : FieldDepths P F} {X : FiltrationCone F} {ξ : Cone X} {h ε : ℝ}

theorem exists_centred {x y : RealFiltration G.Sub} (hx : x.mean = 0) (hy : HtLE y h) :
    ∃ z : RealFiltration G.Sub, z.mean = 0 ∧ dist x z ≤ dist x y ∧ HtLE z h := by
  have one : CompleteMetricLattice.mass G.Sub = 1 := G.dim_eq
  refine ⟨_, by simp [RealFiltration.mean_translate, one], le_of_sq_le_sq ?_ dist_nonneg, hy.translate (-y.mean)⟩
  have le := dist_coneAdd_sq_le x y (.const (-y.mean))
  simp only [EuclideanCone.inner_comm (RealFiltration.const _), RealFiltration.inner_const_right, hx,
    RealFiltration.norm_const, one, Real.sqrt_one, mul_one, sq_abs, RealFiltration.coneAdd_const] at le
  linarith [sq_nonneg y.mean]

theorem HeightAtMost.eventually_exists_near (hξ : HeightAtMost ξ h) (R : Receives G.toBundle V X)
    {u : Index → X} (hu : Represents u ξ) (centred : ∀ i, IsCentered (u i)) (pos : 0 < ε) :
    ∀ᶠ i in stages, ∃ y : RealFiltration G.Sub,
      y.mean = 0 ∧ dist (R.point (u i)) y ≤ ε ∧ HtLE y ((h + ε) * i.scale) := by
  have h₀ := hξ.nonneg
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, L * ε = h + ε := ⟨⟨(h + ε) / ε, by positivity⟩, div_mul_cancel₀ _ pos.ne'⟩
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (L + 1)
  filter_upwards [hξ.near (fun i => i.unit • u i) (by simpa [Rep, (Index.unit_pos _).ne'] using hu) η hη] with i near
  have unit : (0 : ℝ) < i.unit := i.unit_pos
  have scale : (0 : ℝ) < i.scale := i.scale_pos
  replace near : NearHeightLE η (u i) ((h + η) * i.scale) := by
    convert near.smul i.unit⁻¹ using 1
    · push_cast; field_simp
    · rw [inv_smul_smul₀ i.unit_pos.ne']
    · rw [sq, ← mul_assoc (i.m : ℝ), ← i.unit_sq, Index.scale]; push_cast; field_simp
  obtain ⟨y, k, hy, lt⟩ := R.exists_near (u i) (c := (h + ε) * i.scale)
    ((near (L * i.scale)).trans_lt (by push_cast; nlinarith))
  obtain ⟨z, mean, le, hz⟩ := exists_centred (R.mean_eq (u i)) hy
  refine ⟨z, mean, le.trans (lt_of_mul_lt_mul_left ?_ (L * i.scale).coe_nonneg).le,
    hz.mono ((le_add_of_nonneg_right (by positivity)).trans lt.le)⟩
  rw [← hL, dist_comm] at lt
  push_cast at lt ⊢
  linarith [hy.nonneg]

theorem exists_realises (R : Receives G.toBundle V X) : ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'),
    G.IsIteratedLimit G' φ ∧ Nonempty (Realises G'.toBundle (V.map φ) X) := by
  obtain ⟨Λ₁, G₁, φ₁, later₁, ⟨N₁⟩⟩ := exists_normalMap G
  let c : Scales Index := ⟨stages, fun i => i.scale, Index.scale_pos, _, tendsto_N⟩
  have : c.IsFar := ⟨tendsto_scale⟩
  obtain ⟨Λ₂, D, G₂, ⟨L⟩⟩ := c.exists_limit fun _ => G₁
  obtain ⟨Λ₃, G₃, φ₃, later₃, ⟨N₃⟩⟩ := exists_normalMap G₂
  have rep (ξ : Cone X) : ∃ u : Index → X, (∀ i, IsCentered (u i)) ∧ (HasHeight ξ → Represents u ξ) := by
    by_cases hξ : HasHeight ξ
    · obtain ⟨x, hx, _⟩ := hξ.choose_spec.centred
      exact ⟨fun i => i.unit⁻¹ • x i, fun _ => inferInstance, fun _ => hx⟩
    · exact ⟨fun _ => 0, fun _ => inferInstance, fun h => (hξ h).elim⟩
  choose u centred rep using rep
  have mean (ξ i) := R.mean_eq (u ξ i)
  have near {ξ h} (hξ : HeightAtMost ξ h) (ε) (pos : 0 < ε) : ∀ᶠ i in c.filter, ∃ y,
      dist (N₁.map (R.point (u ξ i))) y ≤ ε ∧ HtLE y ((h + ε) * c.factor i) :=
    (hξ.eventually_exists_near R (rep ξ ⟨h, hξ⟩) (centred ξ) pos).mono fun i ⟨y, hy, le, ht⟩ =>
      ⟨N₁.map y, by rwa [N₁.dist_eq (mean ξ i) hy], by simpa using (N₁.stepHtLE hy ht).htLE⟩
  have ex (ξ) (hξ : HasHeight ξ) : L.HasFiltLim fun i => N₁.map (R.point (u ξ i)) :=
    .of_approx_htLE (fun _ => G₁.exists_dist_truncate_le_of_isGaussian (fun i => N₁.isGaussian (mean ξ i))
      ((rep ξ hξ).tendsto_norm.congr fun i => by rw [N₁.norm_eq (mean ξ i), R.norm_eq]))
      fun ε pos => ⟨_, near hξ.choose_spec ε pos⟩
  choose! j lim using ex
  have zero {ξ} (hξ : HasHeight ξ) : (j ξ).mean = 0 :=
    (lim ξ hξ).mean_eq (.of_forall fun i => (N₁.isGaussian (mean ξ i)).mean_eq)
  refine ⟨Λ₃, G₃, _, (later₁.trans L.backports_of_isFar).trans later₃, ⟨fun ξ => N₃.map (j ξ),
    fun hξ => N₃.isGaussian (zero hξ), fun {ξ η} hξ hη => ?_, fun {ξ η} hξ hη 𝔭 => ?_,
    fun {ξ h} hξ => N₃.stepHtLE (zero ⟨h, hξ⟩) ((lim ξ ⟨h, hξ⟩).htLE_of_approx (near hξ))⟩⟩
  · rw [N₃.inner_eq (zero hξ) (zero hη)]
    refine tendsto_nhds_unique ((lim ξ hξ).tendsto_inner (lim η hη))
      (((rep ξ hξ).tendsto_inner (rep η hη)).congr fun i => ?_)
    rw [N₁.inner_eq (mean ξ i) (mean η i), R.inner_eq]
  · have nonneg := φ₁.nonneg (V.nonneg 𝔭)
    refine (N₃.pairing_eq (zero hξ) (zero hη) (D.hom.nonneg nonneg)).trans <|
      tendsto_nhds_unique ((lim ξ hξ).tendsto_pairing (lim η hη) (D.lim_hom _)
        (.of_forall fun i => smul_nonneg (c.factor_pos i).le nonneg))
      (((BusemannPairing.tendsto_atScales _ Index.scale_pos (rep ξ hξ) (rep η hη)).const_mul _).congr fun i => ?_)
    rw [← map_smul φ₁, N₁.pairing_eq (mean ξ i) (mean η i) (smul_nonneg (c.factor_pos i).le (V.nonneg 𝔭)),
      R.pairing_smul _ _ 𝔭 i.scale, mul_div_assoc]

end FontaineMazurTheory.Gaussian
