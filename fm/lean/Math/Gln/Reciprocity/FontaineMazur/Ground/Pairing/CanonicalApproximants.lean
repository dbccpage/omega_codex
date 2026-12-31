import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum

noncomputable section

open Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ} {δ : Λ} {y u u' : RealFiltration E.Sub} {h : ℝ}

def approximant (δ : Λ) (x : RealFiltration E.Sub) : RealFiltration E.Sub :=
  ‖δ‖₊⁻¹ • barycentre {()} (fun _ => δ) fun _ => x

theorem CongruentMod.approximant_eq {x : RealFiltration E.Sub} (h : CongruentMod δ x y) :
    approximant δ x = approximant δ y := by rw [approximant, barycentre_congr fun _ _ => h, approximant]

variable [E.IsNeutral] [F.IsNeutral] [P.IsNeutral]

section

variable (hδ : 0 < δ) (x x' : RealFiltration E.Sub)
include hδ

private theorem apart_unit : Depth.Apart {()} fun _ => δ := ⟨fun _ _ => hδ.le, by simp⟩

private theorem coe_nnnorm_depth : (‖δ‖₊ : ℝ) = size δ := norm_eq_size hδ.le

theorem isBarycentre_approximant : IsBarycentre (pairing δ · x) (‖δ‖₊ • approximant δ x) := by
  rw [approximant, smul_inv_smul₀ (nnnorm_ne_zero_iff.2 hδ.ne')]
  simpa using isBarycentre_barycentre (apart_unit hδ) fun _ => x

theorem pairing_le_inner_approximant (hy : HtLE y h) : pairing δ y x ≤ size δ * ⟪y, approximant δ x⟫ + h := by
  simpa only [EuclideanCone.inner_smul_right, coe_nnnorm_depth hδ, sub_le_iff_le_add] using
    (isBarycentre_approximant hδ x).le_inner hy

theorem htLE_approximant_pairing :
    HtLE (approximant δ x) (pairing δ (approximant δ x) x - size δ * ‖approximant δ x‖ ^ 2) := by
  have pos := size_pos hδ
  have := (isBarycentre_approximant hδ x).htLE.smul ‖δ‖₊⁻¹
  rw [inv_smul_smul₀ (nnnorm_ne_zero_iff.2 hδ.ne'), pairing_smul_left hδ.le, EuclideanCone.norm_smul, NNReal.coe_inv,
    coe_nnnorm_depth hδ] at this
  exact this.mono (le_of_eq (by field_simp))

theorem htLE_approximant : HtLE (approximant δ x) (size δ * (‖x‖ ^ 2 - ‖approximant δ x‖ ^ 2) / 2) :=
  (htLE_approximant_pairing hδ x).mono (by linarith [sub_nonneg.1 (defect_nonneg hδ.le (approximant δ x) x)])

theorem norm_approximant_le : ‖approximant δ x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith [(htLE_approximant hδ x).nonneg]) (size_pos hδ))
    (EuclideanCone.norm_nonneg x)

theorem dist_approximant_le : dist (approximant δ x) (approximant δ x') ≤ dist x x' := by
  rw [approximant, approximant, dist_smul_smul, NNReal.coe_inv, coe_nnnorm_depth hδ, inv_mul_le_iff₀ (size_pos hδ)]
  simpa using dist_barycentre_le (apart_unit hδ) (fun _ => x) fun _ => x'

theorem mean_approximant : (approximant δ x).mean = x.mean := by
  rw [approximant, mean_smul, NNReal.coe_inv, coe_nnnorm_depth hδ, mean_barycentre (apart_unit hδ)]
  simp [(size_pos hδ).ne']

theorem approximant_minimises (hy : HtLE y h) : size δ * (‖x‖ ^ 2 - ‖approximant δ x‖ ^ 2) / 2 +
    size δ * dist y (approximant δ x) ^ 2 / 2 ≤ h + defect δ y x := by
  rw [defect, dist_sq_eq]; linarith [pairing_le_inner_approximant hδ x hy]

theorem norm_sq_sub_approximant_le (hy : HtLE y h) :
    size δ * (‖x‖ ^ 2 - ‖approximant δ x‖ ^ 2) / 2 ≤ h + size δ * dist y x ^ 2 / 2 := by
  linarith [approximant_minimises hδ x hy, defect_le_dist_sq hδ.le y x,
    mul_nonneg (size_pos hδ).le (sq_nonneg (dist y (approximant δ x)))]

theorem htLE_approximant_of_near (hy : HtLE y h) : HtLE (approximant δ x) (h + size δ * dist y x ^ 2 / 2) :=
  (htLE_approximant hδ x).mono (norm_sq_sub_approximant_le hδ x hy)

theorem dist_approximant_self_le (hy : HtLE y h) : dist (approximant δ y) y ≤ √(2 * h / size δ) := by
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (size_pos hδ)).2 ?_)
  have := approximant_minimises hδ y hy
  rw [defect, pairing_self hδ.le, dist_comm] at this
  linarith [(htLE_approximant hδ y).nonneg]

theorem dist_approximant_le_of_near (hy : HtLE y h) : dist (approximant δ x) x ≤ 2 * dist y x + √(2 * h / size δ) := by
  linarith [dist_triangle4 (approximant δ x) (approximant δ y) y x, dist_approximant_le hδ x y, dist_comm x y,
    dist_approximant_self_le hδ hy]

theorem splits_approximant (opposite : IsOpposite u u') (hu : HtLE u 0) (hu' : HtLE u' 0) (hy : Splits u u' y) :
    Splits u u' (approximant δ y) := (splits_barycentre (apart_unit hδ) _ opposite hu hu' fun _ _ => hy).smul _

theorem approximant_mono : Monotone (approximant (E := E) δ) := fun _ _ le =>
  smul_le_smul_of_le _ (barycentre_mono (apart_unit hδ) fun _ _ => le)

theorem approximant_eq_self (hy : HtLE y 0) : approximant δ y = y := by
  simpa using dist_approximant_self_le hδ hy

theorem isBounded_approximant {R : ℝ} (hy : y.IsBounded R) : (approximant δ y).IsBounded R :=
  ⟨(approximant_eq_self hδ (htLE_const _)).ge.trans (approximant_mono hδ hy.1),
    (approximant_mono hδ hy.2).trans (approximant_eq_self hδ (htLE_const _)).le⟩

theorem approximant_filt (e : Embedding E F) : approximant δ (e.filt x) = e.filt (approximant δ x) := by
  rw [approximant, barycentre_filt (apart_unit hδ), approximant, e.filt_smul]

theorem approximant_sum (t : Tensor E F P) (y : RealFiltration F.Sub) :
    approximant δ (t.sum x y) = t.sum (approximant δ x) (approximant δ y) := by
  rw [approximant, barycentre_sum (apart_unit hδ), t.smul_sum]; rfl

variable {G : Ground Λ} {ι : Type*} [Countable ι]

theorem filtOn_approximant {s : Set ι} {x : RealFiltration G.Sub} (hx : G.FiltOn s x) : G.FiltOn s (approximant δ x) :=
  (filtOn_barycentre (apart_unit hδ) fun _ _ => hx).smul _

theorem approximant_copySum (s : Finset ι) (x : ι → RealFiltration G.Sub) :
    approximant δ (G.copySum s x) = G.copySum s fun i => approximant δ (x i) :=
  (congrArg _ (barycentre_copySum (apart_unit hδ) s fun i _ => x i)).trans (G.smul_copySum ..)

theorem approximant_stable (s : Finset ι) (x : ι → RealFiltration G.Sub) {z : RealFiltration G.Sub} (hz : HtLE z h) :
    (∃ k : ι → ℝ, (∀ i, HtLE (approximant δ (x i)) (k i)) ∧
      ∑ i ∈ s, k i ≤ h + size δ * dist z (G.copySum s x) ^ 2 / 2) ∧
    √(∑ i ∈ s, dist (approximant δ (x i)) (x i) ^ 2) ≤ 2 * dist z (G.copySum s x) + √(2 * h / size δ) := by
  refine ⟨⟨_, fun i => htLE_approximant hδ (x i), le_trans (le_of_eq ?_) (norm_sq_sub_approximant_le hδ _ hz)⟩, ?_⟩
  · simp only [approximant_copySum hδ, ← inner_self, G.inner_copySum', mean_approximant hδ, ← Finset.sum_div,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  · rw [← G.dist_copySum_sq fun i _ => mean_approximant hδ (x i), Real.sqrt_sq dist_nonneg, ← approximant_copySum hδ]
    exact dist_approximant_le_of_near hδ _ hz

end

theorem tendsto_approximant {ι : Type*} {l : Filter ι} {δ : ι → Λ} (pos : ∀ᶠ i in l, 0 < δ i)
    (large : Tendsto (fun i => size (δ i)) l atTop) (x : RealFiltration E.Sub) :
    Tendsto (fun i => approximant (δ i) x) l (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨y, ⟨h, hy⟩, near⟩ := (dense_htLE E).exists_dist_lt x (ε := ε / 3) (by positivity)
  filter_upwards [pos, (large.const_div_atTop (2 * h)).sqrt.eventually_lt_const (u := ε / 3) (by simpa)] with i hδ lt
  linarith [dist_approximant_le_of_near hδ x hy, dist_comm x y]

variable (Λ) in
theorem Pairing.exists_large_depths : ∃ δ : ℕ → Λ, (∀ n, 0 < δ n) ∧ Tendsto (fun n => size (δ n)) atTop atTop := by
  choose δ nonneg eq using fun n : ℕ => exists_size_eq Λ n.cast_add_one_pos.le
  exact ⟨δ, fun n => Depth.pos_of_size_pos (nonneg n) (eq n ▸ n.cast_add_one_pos),
    by simpa only [eq] using tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop⟩

theorem htLE_iff_approximant : HtLE y h ↔ ∀ δ : Λ, 0 < δ → size δ * (‖y‖ ^ 2 - ‖approximant δ y‖ ^ 2) / 2 ≤ h := by
  refine ⟨fun hy δ hδ => by simpa using norm_sq_sub_approximant_le hδ y hy, fun le => ?_⟩
  obtain ⟨δ, pos, large⟩ := Pairing.exists_large_depths Λ
  exact .of_tendsto (tendsto_approximant (.of_forall pos) large y) tendsto_const_nhds
    (.of_forall fun n => (htLE_approximant (pos n) y).mono (le _ (pos n)))

theorem Tensor.height_sum_eq (t : Tensor E F P) (hE : E.dim = 1) (hF : F.dim = 1) (x : RealFiltration E.Sub)
    (y : RealFiltration F.Sub) : height (t.sum x y) = height x + height y := by
  refine le_antisymm ?_ ?_
  · by_cases top : height x + height y = ⊤
    · simp [top]
    obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 top
    have := (t.htLE_sum (htLE_toReal hx) (htLE_toReal hy)).le
    rwa [hE, hF, one_mul, one_mul, ← ENNReal.toReal_add hx hy, ENNReal.ofReal_toReal top] at this
  by_cases top : height (t.sum x y) = ⊤
  · simp [top]
  obtain ⟨δ, pos, large⟩ := Pairing.exists_large_depths Λ
  have closed : IsClosed {p : RealFiltration E.Sub × RealFiltration F.Sub | height p.1 + height p.2 ≤ height (t.sum x y)} :=
    ((lowerSemicontinuous_height.comp continuous_fst).add (lowerSemicontinuous_height.comp continuous_snd)).isClosed_preimage _
  refine closed.mem_of_tendsto ((tendsto_approximant (.of_forall pos) large x).prodMk_nhds
    (tendsto_approximant (.of_forall pos) large y)) (.of_forall fun n => ?_)
  have hx := htLE_approximant (pos n) x
  have hy := htLE_approximant (pos n) y
  have := htLE_iff_approximant.1 (htLE_toReal top) _ (pos n)
  simp only [approximant_sum (pos n), t.norm_sum_sq, mean_approximant (pos n), hE, hF] at this
  refine (add_le_add hx.le hy.le).trans ?_
  rw [← ENNReal.ofReal_add hx.nonneg hy.nonneg]
  exact ENNReal.ofReal_le_of_le_toReal (by linarith)

namespace Ground

variable {G : Ground Λ} {ι : Type*} [Countable ι]

theorem FiltOn.height_coneAdd {s : Set ι} {x y : RealFiltration G.Sub} (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) :
    height (x ∔ y) = height x + height y := by rw [← hx.sum hy, Tensor.height_sum_eq _ G.dim_eq G.dim_eq]

theorem height_copySum (s : Finset ι) (x : ι → RealFiltration G.Sub) :
    height (G.copySum s x) = ∑ i ∈ s, height (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [G.copySum_cons, (G.filtOn_copy_self i _).height_coneAdd (G.filtOn_copySum_compl hi _), ih,
      Embedding.height_filt, Finset.sum_cons]

end Ground

end FontaineMazurTheory
