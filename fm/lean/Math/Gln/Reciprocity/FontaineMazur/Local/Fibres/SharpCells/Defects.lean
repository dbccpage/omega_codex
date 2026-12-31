import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Barycentre
import Gln.Reciprocity.FontaineMazur.Local.Fibres.MarkingBarycentre
import Gln.Reciprocity.FontaineMazur.Local.Fibres.DefectGrowth
import Gln.Reciprocity.FontaineMazur.Registers.Model

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}

namespace Step

section Close

variable {δ : Λ} {ε ε' e N t : ℝ} {h y h' y' : RealFiltration G.Sub}

def Close (δ : Λ) (ε : ℝ) (h y : RealFiltration G.Sub) : Prop := defect δ h y + defect δ y h ≤ ε * size δ

theorem close_iff (hδ : 0 ≤ δ) :
    Close δ ε h y ↔ pairing δ h h + pairing δ y y - pairing δ h y - pairing δ y h ≤ ε * size δ := by
  simp only [Close, defect, pairing_self hδ]
  constructor <;> intro <;> linarith

theorem truncate_eq {R : ℝ≥0} (h : y.IsBounded R) : y.truncate R = y := by
  rw [truncate, inf_eq_left.2 (show y ≤ const R from h.2), sup_eq_left.2 (show const (-R) ≤ y from h.1)]

theorem dist_truncate_le {R : ℝ≥0} (b : y.IsBounded R) : dist h (h.truncate R) ≤ 2 * dist y h := by
  have : dist (y.truncate R) (h.truncate R) ≤ dist y h := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    have a := (le_add_of_nonneg_right (sq_nonneg _)).trans (IsSortingLattice.sort y h (const R) (const R))
    have b := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (IsSortingLattice.sort (y ⊓ const R) (h ⊓ const R) (const (-R)) (const (-R)))
    simp only [dist_self, truncate] at a b ⊢
    linarith
  rw [truncate_eq b] at this
  linarith [dist_triangle_left h (h.truncate R) y]

theorem close_truncate (hδ : 0 ≤ δ) {R : ℝ≥0} (bh : h.IsBounded N) (by' : y.IsBounded R) (mean : y.mean - h.mean ≤ 2 * e)
    (le : relVal (filtLat δ h) (filtLat δ y) ≤ e * size δ) : Close δ (8 * (R * e)) (h.truncate R) y := by
  have eq := truncate_eq by'
  have near : dist (filtLat δ (h.truncate R)) (filtLat δ (y.truncate R)) ≤ 4 * e * size δ := by
    grw [filtLat_truncate hδ bh, filtLat_truncate hδ by', dist_sup_sup_le_add, dist_inf_inf_le_add, dist_self, dist_self,
      dist_eq_relVal_add_relVal]
    have := val_sub_val (filtLat δ h) (filtLat δ y)
    rw [val_filtLat hδ bh, val_filtLat hδ by'] at this
    linarith [mul_le_mul_of_nonneg_left mean (size_nonneg hδ)]
  rw [eq] at near
  grw [Close, defect_le_dist_filtLat hδ (h.isBounded_truncate R) by' R.coe_nonneg, near]
  linarith

namespace Close

variable (c : Close δ ε h y) (hδ : 0 ≤ δ)
include c

theorem symm : Close δ ε y h := by rwa [Close, add_comm]

include hδ

theorem mono (le : ε ≤ ε') : Close δ ε' h y := le_trans c (mul_le_mul_of_nonneg_right le (size_nonneg hδ))

theorem defect_le : defect δ h y ≤ ε * size δ := (le_add_of_nonneg_right (defect_nonneg hδ y h)).trans c

theorem translate (a : ℝ) : Close δ ε (h.translate a) (y.translate a) := by
  rw [close_iff hδ] at c ⊢
  simp only [pairing_translate_left hδ, pairing_translate_right hδ]
  linarith

theorem smul (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Close (t • δ) ε h y := by
  simp only [Close, defect, size_smul] at c ⊢
  linear_combination t * c + mul_pairing_le_pairing_smul hδ h y h₀ h₁ + mul_pairing_le_pairing_smul hδ y h h₀ h₁

theorem norm_sub_sq_le (pos : 0 < size δ) : (‖h‖ - ‖y‖) ^ 2 ≤ ε := by
  simp only [Close, defect] at c
  refine le_of_mul_le_mul_right ?_ pos
  linarith [le_of_abs_le (abs_pairing_le hδ h y), le_of_abs_le (abs_pairing_le hδ y h)]

theorem perturb (ε1 : ε ≤ 1) (e1 : e ≤ 1) (dh : dist h h' ≤ e) (dy : dist y y' ≤ e) (norm : ‖y'‖ + 3 ≤ N) :
    Close δ (ε + 8 * (N * e)) h' y' := by
  obtain zero | pos := (size_nonneg hδ).eq_or_lt
  · have a := defect_le_dist_sq hδ h' y'
    have b := defect_le_dist_sq hδ y' h'
    simp only [Close, ← zero] at a b ⊢
    linarith
  have n₁ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ((c.norm_sub_sq_le hδ pos).trans ε1))
  have n₂ := abs_le.1 (abs_norm_sub_le h h')
  have n₃ := abs_le.1 (abs_norm_sub_le y y')
  have N0 : 0 ≤ N := by linarith [EuclideanCone.norm_nonneg y']
  have key {a a' b b' : RealFiltration G.Sub} (ha : dist a a' ≤ e ∧ ‖a‖ ≤ N ∧ ‖a'‖ ≤ N)
      (hb : dist b b' ≤ e ∧ ‖b‖ ≤ N ∧ ‖b'‖ ≤ N) : |pairing δ a b - pairing δ a' b'| ≤ 2 * (N * e) * size δ := by
    grw [abs_pairing_sub_le hδ, hb.2.1, ha.2.2, ha.1, hb.1]; linarith
  have H : dist h h' ≤ e ∧ ‖h‖ ≤ N ∧ ‖h'‖ ≤ N := ⟨dh, by linarith, by linarith⟩
  have Y : dist y y' ≤ e ∧ ‖y‖ ≤ N ∧ ‖y'‖ ≤ N := ⟨dy, by linarith, by linarith⟩
  rw [close_iff hδ] at c ⊢
  linarith [abs_le.1 (key H H), abs_le.1 (key H Y), abs_le.1 (key Y H), abs_le.1 (key Y Y)]

theorem exists_barycentre {H A : ℝ} (ht : HtLE h H) (pos : 0 < A) (large : A ≤ size δ) :
    ∃ u, (∀ [Registers G] {Ω : Type} [Finite Ω] [Nonempty Ω] {P : Placement Ω},
      Registers.IsPoint P y → Registers.IsPoint P u) ∧ HtLE u (A * ‖y‖ ^ 2 / 4) ∧ dist h u ^ 2 ≤ 2 * ε + 2 * (H / A) := by
  have s0 := pos.trans_le large
  obtain ⟨d, d0, eq, c⟩ : ∃ d : Λ, 0 ≤ d ∧ size d = A ∧ Close d ε h y := ⟨_, smul_nonneg (div_pos pos s0).le hδ,
    by simp [s0.ne'], c.smul hδ (div_pos pos s0).le ((div_le_one s0).2 large)⟩
  have apart : Depth.Apart {()} fun _ => d := ⟨fun _ _ => d0, fun _ _ _ _ ne => (ne rfl).elim⟩
  have norm := norm_barycentre_le apart fun _ => y
  have height := htLE_barycentre apart fun _ => y
  have test := (isBarycentre_barycentre apart fun _ => y).le_inner ht
  have le := c.defect_le d0
  simp only [Finset.sum_singleton, eq, defect] at norm height test le
  have coe : (A⁻¹.toNNReal : ℝ) = A⁻¹ := Real.coe_toNNReal _ (by positivity)
  refine ⟨_, fun k => (Registers.isSubcone_isPoint _).2 A⁻¹.toNNReal _ (Registers.isPoint_barycentre apart fun _ => k),
    (height.smul A⁻¹.toNNReal).mono (by rw [coe]; field_simp; rfl), ?_⟩
  generalize barycentre {()} _ (fun _ => y) = β at *
  have norm' : ‖A⁻¹.toNNReal • β‖ ≤ ‖y‖ := by rwa [EuclideanCone.norm_smul, coe, inv_mul_le_iff₀ pos]
  have : (‖h‖ ^ 2 + ‖y‖ ^ 2) / 2 - ε ≤ A⁻¹ * (⟪h, β⟫ + H) := by rw [le_inv_mul_iff₀ pos]; linarith
  rw [EuclideanCone.dist_sq_eq, EuclideanCone.inner_smul_right, coe]
  linear_combination 2 * this + pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) norm' 2

end Close

end Close

variable {bad : Finset ℕ} {x X : Pt K} {B : Set T.Place} {Z Z' : Set (Pt K)} {η : Pt K → RealFiltration G.Sub}
  {h h' y : RealFiltration G.Sub} {r r' X₀ X₀' δ δ' ε ε' κ κ' ω ω' : ℝ}

variable (g T) in
structure Takes (bad : Finset ℕ) (x X : Pt K) (r : ℝ) (B : Set T.Place) : Prop where
  measurableSet : MeasurableSet B
  finite : volume B ≠ ⊤
  near : ∀ v ∈ B, (T.prime v).Prime ∧ T.prime v ∉ bad ∧ ∃ j : ℕ, 1 ≤ j ∧ g.dist (T.frob v ^ j * x) X ≤ r

namespace Takes

variable (t : Takes g T bad x X r B)
include t

theorem mono (le : r ≤ r') : Takes g T bad x X r' B :=
  ⟨t.1, t.2, fun v m => ⟨(t.near v m).1, (t.near v m).2.1, (t.near v m).2.2.imp fun _ k => ⟨k.1, k.2.trans le⟩⟩⟩

theorem integrable (a : ℝ) : Integrable (B.indicator fun _ => a) := (integrableOn_const t.2).integrable_indicator t.1

theorem nonneg (hδ : 0 ≤ δ) : 0 ≤ δ • T.depth B :=
  smul_nonneg hδ (T.chart.nonneg (t.integrable 1) (indicator_nonneg fun _ _ => zero_le_one))

theorem size_eq : size (δ • T.depth B) = δ * volume.real B := by
  rw [size_smul, Sites.depth, T.chart.size_eq (f := B.indicator 1) (t.integrable 1), integral_indicator_one t.1]

theorem lower (c : Close (δ • T.depth B) ε h y) (pos : 0 < δ') (le : δ' ≤ δ) : Close (δ' • T.depth B) ε h y := by
  have k := pos.trans_le le
  simpa [smul_smul, k.ne'] using c.smul (t.nonneg k.le) (div_pos pos k).le ((div_le_one k).2 le)

end Takes

variable (g T) in
def IsFibreOn (bad : Finset ℕ) (η : Pt K → RealFiltration G.Sub) (Z : Set (Pt K)) (x : Pt K) (h : RealFiltration G.Sub)
    (r X₀ δ ε κ : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (B : ι → Set T.Place) (X : ι → Pt K), (s : Set ι).PairwiseDisjoint B →
    (∀ i ∈ s, X i ∈ Z ∧ X₀ ≤ (X i).freq ∧ Takes g T bad x (X i) r (B i) ∧ ¬Close (δ • T.depth (B i)) ε h (η (X i))) →
    ∑ i ∈ s, volume.real (B i) ≤ κ

variable (g) in
def IsSteady (η : Pt K → RealFiltration G.Sub) (Z : Set (Pt K)) (r ε : ℝ) : Prop :=
  ∀ X ∈ Z, ∀ X' ∈ Z, g.dist X X' ≤ r → dist (η X) (η X') ≤ ε

theorem _root_.FontaineMazurTheory.Local.IsAmple.weaken (a : IsAmple Z X₀ ω) (le : X₀ ≤ X₀') (le' : ω ≤ ω') : IsAmple Z X₀' ω' :=
  ⟨a.1, a.2, fun h => (a.volume_le (le.trans h)).trans (ENNReal.ofReal_le_ofReal le')⟩

namespace IsFibreOn

variable (f : IsFibreOn g T bad η Z x h r X₀ δ ε κ)
include f

theorem mono (sub : Z' ⊆ Z) (hr : r' ≤ r) (hX : X₀ ≤ X₀') (pos : 0 < δ') (hδ : δ' ≤ δ) (hκ : κ ≤ κ') :
    IsFibreOn g T bad η Z' x h r' X₀' δ' ε κ' := fun _ s B X disj k => le_trans (f s B X disj fun i m =>
  let ⟨a, b, t, c⟩ := k i m
  ⟨sub a, hX.trans b, t.mono hr, fun k => c (t.lower k pos hδ)⟩) hκ

theorem imp (hδ : 0 ≤ δ) (imp : ∀ d : Λ, 0 ≤ d → ∀ X, Close d ε h (η X) → Close d ε' h' (η X)) :
    IsFibreOn g T bad η Z x h' r X₀ δ ε' κ := fun _ s B X disj k => f s B X disj fun i m =>
  let ⟨a, b, t, c⟩ := k i m
  ⟨a, b, t, fun k => c (imp _ (t.nonneg hδ) _ k)⟩

theorem close (mem : X ∈ Z) (far : X₀ ≤ X.freq) (t : Takes g T bad x X r B) (lt : κ < volume.real B) :
    Close (δ • T.depth B) ε h (η X) := by_contra fun k => lt.not_ge <| by
  simpa using f {()} (fun _ => B) (fun _ => X) (by simp) fun _ _ => ⟨mem, far, t, k⟩

end IsFibreOn

theorem IsFibreOn.eventually_close {𝒞 : T.Curves G g} (f : IsFibreOn g T 𝒞.bad η Z x h r X₀ δ ε κ) (a : IsAmple Z X₀' ω)
    (hr : 0 < r) (hδ : 0 < δ) (A : ℝ) : ∀ᶠ X in comap Pt.u atTop, ∃ d : Λ, 0 ≤ d ∧ A ≤ size d ∧ Close d ε h (η X) := by
  filter_upwards [a.2, (tendsto_exp_atTop.comp tendsto_comap).eventually_ge_atTop X₀,
    𝒞.exists_places x hr (max (κ + 1) (A / δ))] with X mem far ⟨B, m, fin, large, near⟩
  have t : Takes g T 𝒞.bad x X r B := ⟨m, fin, fun v k => ⟨(near v k).1, (near v k).2.1, 1, le_rfl, by simpa using (near v k).2.2⟩⟩
  rw [max_le_iff, div_le_iff₀' hδ] at large
  exact ⟨_, t.nonneg hδ.le, t.size_eq ▸ large.2, f.close mem far t (by linarith)⟩

end Step

end FontaineMazurTheory.Local
