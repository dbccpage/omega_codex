import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Liouville
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

variable {δ : Λ} {κ ε σ t : ℝ} {w m : Pt K → RealFiltration G.Sub}

theorem pairing_truncate_le (hδ : 0 ≤ δ) (Y : G.Sub) (x x' : RealFiltration G.Sub) (r : ℝ≥0) :
    |pairing δ (indicator Y) (x.truncate r) - pairing δ (indicator Y) (x'.truncate r)| ≤ √(size δ * (2 * defect δ x x')) := by
  refine ge_of_tendsto (((Pairing.tendsto_defect x.tendsto_truncate x'.tendsto_truncate hδ).const_mul 2).const_mul _).sqrt ?_
  filter_upwards [eventually_ge_atTop r] with R (le : (r : ℝ) ≤ R)
  have twice (x : RealFiltration G.Sub) : x.truncate r = (x.truncate R).truncate r := by
    ext a
    simp only [step_truncate]
    split_ifs <;> first | rfl | (exfalso; linarith)
  have near := dist_filtLat_le_defect hδ (x.isBounded_truncate R) (x'.isBounded_truncate R)
  rw [G.dim_eq, one_mul] at near
  simp only [pairing_eq_lovasz_vol hδ (isBounded_truncate _ r)]
  grw [abs_lovasz_vol_sub_le (Pairing.isBounded_indicator Y) zero_le_one, one_mul, ← near, twice x, twice x',
    filtLat_truncate hδ (x.isBounded_truncate R), filtLat_truncate hδ (x'.isBounded_truncate R), dist_sup_sup_le_add, dist_inf_inf_le_add]
  simp

theorem relVal_le_dist_sub {W : Bundle Λ} (Y Z : W.Sub) : relVal Y Z ≤ dist Y Z :=
  dist_eq_relVal_add_relVal Y Z ▸ le_add_of_nonneg_right (relVal_nonneg ..)

theorem sqrt_defect_le (hδ : 0 ≤ δ) (hε : 0 ≤ ε) {e : ℝ} (le : e ≤ ε ^ 2 / 2 * size δ) : √(size δ * (2 * e)) ≤ ε * size δ :=
  have := size_nonneg hδ
  Real.sqrt_le_iff.2 ⟨by positivity, by linear_combination 2 * size δ * le⟩

variable (V) in
structure IsFunction (x : Pt K → RealFiltration G.Sub) : Prop where
  uniformContinuous : ∀ γ, UniformContinuous fun u => x ⟨u, γ⟩
  congruent : ∀ γ, ∀ ε > 0, ∀ᶠ p in atTop, ∀ g u,
    defect (exp u • V.above p {g}) (x ⟨u, γ⟩) (x (.frob p g * ⟨u, γ⟩)) ≤ ε * size (exp u • V.above p {g})

variable (V) in
structure IsMoving (κ : ℝ) (w : Pt K → RealFiltration G.Sub) : Prop extends IsFunction V w where
  val_step : ∀ x s, |val ((w x).step s) - 1 / 2| ≤ |s| / κ
  pos : 0 < κ
  height : ∀ γ, ∀ ε > 0, ∃ C, ∀ u, ∃ z, dist (w ⟨u, γ⟩) z ≤ ε ∧ HtLE z (C * exp u)

omit [Fintype K] in
variable (V) in
theorem place_nonneg (u : ℝ) (p : ℕ) (g : K) : 0 ≤ exp u • V.above p {g} :=
  smul_nonneg (Real.exp_pos u).le (V.above_nonneg p (measurableSet_singleton g))

theorem IsFunction.eventually_dist_le (h : IsFunction V m) (pos : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ γ u, ∀ v ∈ Set.Ico u (u + η), dist (m ⟨u, γ⟩) (m ⟨v, γ⟩) ≤ ε := eventually_all.2 fun γ => by
  obtain ⟨r, hr, near⟩ := Metric.uniformContinuous_iff.1 (h.uniformContinuous γ) ε pos
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη u v hv
  exact (near (abs_lt.2 ⟨by linarith [hv.2, hη.2], by linarith [hv.1]⟩)).le

variable (V) in
def Pairs (A : Pt K → G.Sub) (u η : ℝ) (γ : K) (y : RealFiltration G.Sub) (b : ℝ) : Prop :=
  ∀ᶠ p in atTop, ∀ g, ∀ v ∈ Set.Ico u (u + η),
    b * size (exp v • V.above p {g}) ≤ pairing (exp v • V.above p {g}) (indicator (A (.frob p g * ⟨v, γ⟩))) y

omit [Fintype K] in
theorem Pairs.translate {A : Pt K → G.Sub} {u η γ y b} (h : Pairs V A u η γ y b) (half : ∀ x, val (A x) = 1 / 2) (t : ℝ) :
    Pairs V A u η γ (y.translate (-t)) (b - t / 2) := h.mono fun p h g v hv => by
  rw [pairing_translate_right (place_nonneg ..), mean_indicator, half]
  linarith [h g v hv]

theorem IsFunction.eventually_pairs (h : IsFunction V m) {A : Pt K → G.Sub} (zero : ∀ x r, weight ((m x).truncate r) (A x) = 0)
    (pos : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ u γ r, Pairs V A u η γ ((m ⟨u, γ⟩).truncate r) (-ε) := by
  filter_upwards [h.eventually_dist_le (half_pos pos)] with η near u γ r
  filter_upwards [h.congruent γ ((ε / 2) ^ 2 / 2) (by positivity)] with p hp g v hv
  have hδ := place_nonneg V v p g
  have := size_nonneg hδ
  have h1 := (pairing_truncate_le hδ (A (.frob p g * ⟨v, γ⟩)) _ _ r).trans (sqrt_defect_le hδ (half_pos pos).le (hp g v))
  have h2 := (pairing_truncate_le hδ (A (.frob p g * ⟨v, γ⟩)) (m ⟨u, γ⟩) (m ⟨v, γ⟩) r).trans <|
    sqrt_defect_le hδ (half_pos pos).le <| by
      grw [← near γ u v hv]
      linarith [defect_le_dist_sq hδ (m ⟨u, γ⟩) (m ⟨v, γ⟩)]
  have h3 := inner_le_pairing hδ (indicator (A (.frob p g * ⟨v, γ⟩))) ((m (.frob p g * ⟨v, γ⟩)).truncate r)
  rw [← weight, zero] at h3
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]

def mark {W : Bundle Λ} (σ : ℝ) (Y : W.Sub) : RealFiltration W.Sub := (σ.toNNReal • indicator Y).translate (-σ)

theorem step_mark {W : Bundle Λ} (hσ : 0 ≤ σ) (Y : W.Sub) (a : ℝ) :
    (mark σ Y).step a = if a ≤ -σ then ⊤ else if a ≤ 0 then Y else ⊥ := by
  simp [mark, step_translate, step_smul_indicator, hσ, le_neg_iff_add_nonpos_right]

theorem pairing_mark {W : Bundle Λ} (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (Z Y : W.Sub) :
    pairing δ (indicator Z) (mark σ Y) = -lengthMod (σ • δ) Z Y := by
  rw [mark, pairing_translate_right hδ, pairing_smul_right hδ, Real.coe_toNNReal _ hσ,
    pairing_indicator_indicator (smul_nonneg hσ hδ), contact, mean_indicator, size_smul, relVal]
  ring

namespace IsMoving

variable (h : IsMoving V κ w)
include h

omit [Fintype K] in
theorem half (x) : val ((w x).step 0) = 1 / 2 := by simpa [sub_eq_zero] using h.val_step x 0

omit [Fintype K] in
theorem exists_radius (pos : 0 < ε) : ∃ r > 0, ∀ x z c, dist (w x) z ≤ r → |c| ≤ r → dist ((w x).step 0) (z.step c) ≤ ε := by
  have := h.pos
  obtain ⟨s, hs, eq⟩ : ∃ s > 0, 2 * s / κ = ε / 4 := ⟨ε * κ / 8, by positivity, by field_simp; ring⟩
  refine ⟨min s √(ε / 4 * s ^ 2), by positivity, fun x z c near small => ?_⟩
  replace near := (Real.le_sqrt dist_nonneg (by positivity)).1 (le_min_iff.1 near).2
  obtain ⟨c1, c2⟩ := abs_le.1 (le_min_iff.1 small).1
  have h1 := le_of_mul_le_mul_right ((relVal_mul_sq_le (w x) z c hs.le).trans near) (by positivity)
  have h2 := le_of_mul_le_mul_right ((relVal_mul_sq_le z (w x) (c - s) hs.le).trans (dist_comm z _ ▸ near)) (by positivity)
  have law {a} (le : |a| ≤ 2 * s) := abs_le.1 ((h.val_step x a).trans (by grw [le, eq] : _ ≤ ε / 4))
  have h3 := relVal_triangle ((w x).step 0) ((w x).step (c + s)) (z.step c)
  have h4 := relVal_triangle (z.step c) ((w x).step (c - s)) ((w x).step 0)
  rw [relVal_of_ge ((w x).antitone_step (by linarith : 0 ≤ c + s))] at h3
  rw [relVal_of_ge ((w x).antitone_step (by linarith : c - s ≤ 0))] at h4
  rw [sub_add_cancel] at h2
  rw [dist_eq_relVal_add_relVal]
  linarith [(law (a := c + s) (abs_le.2 ⟨by linarith, by linarith⟩)).1, (law (a := c - s) (abs_le.2 ⟨by linarith, by linarith⟩)).2]

omit [Fintype K] in
theorem exists_height (γ : K) (pos : 0 < ε) : ∃ C, ∀ u, ∃ Y : G.Sub, dist ((w ⟨u, γ⟩).step 0) Y ≤ ε ∧ Y.DegGE (-(C * exp u)) := by
  obtain ⟨r, hr, near⟩ := h.exists_radius pos
  obtain ⟨C, hC⟩ := h.height γ r hr
  refine ⟨C / r, fun u => ?_⟩
  obtain ⟨z, le, ht⟩ := hC u
  obtain ⟨c, mem, low⟩ := ht.exists_step hr
  exact ⟨_, near _ z c le (abs_le.2 ⟨by linarith [mem.1], mem.2.le⟩), by rwa [sub_zero, mul_div_right_comm] at low⟩

theorem eventually_pairs (pos : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ σ ∈ Set.Ioc 0 η, ∀ u γ,
    Pairs V (fun x => (w x).step 0) u η γ (mark σ ((w ⟨u, γ⟩).step 0)) (-(σ * ε)) := by
  obtain ⟨r, hr, step⟩ := h.exists_radius (half_pos pos)
  filter_upwards [h.toIsFunction.eventually_dist_le hr, Ioc_mem_nhdsGT hr] with η near hη σ ⟨σ0, ση⟩ u γ
  filter_upwards [h.congruent γ ((σ * ε / 2) ^ 2 / 2) (by positivity)] with p hp g v hv
  have hδ := place_nonneg V v p g
  replace hp := hp g v
  generalize exp v • V.above p {g} = δ at hδ hp
  have := size_nonneg hδ
  have h1 := lengthMod_step_le_defect' hδ (w ⟨v, γ⟩) (w (.frob p g * ⟨v, γ⟩)) 0 σ0.le
  rw [G.dim_eq, one_mul] at h1
  have h2 := step _ _ (0 - σ) (near γ u v hv) (by simpa [abs_of_pos σ0] using ση.trans hη.2)
  rw [pairing_mark hδ σ0.le]
  grw [lengthMod_triangle _ _ ((w ⟨v, γ⟩).step (0 - σ)), h1, sqrt_defect_le hδ (by positivity) hp,
    lengthMod_le (smul_nonneg σ0.le hδ), size_smul, relVal_le_dist_sub, dist_comm, h2]
  linarith

end IsMoving

end FontaineMazurTheory.Transfer
