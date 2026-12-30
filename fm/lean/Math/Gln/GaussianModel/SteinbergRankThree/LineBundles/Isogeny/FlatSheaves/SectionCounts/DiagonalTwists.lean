import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.DiagonalTwists.TensorCodes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.DiagonalTwists.SurfaceCodes
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane
variable {S ι : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ}

namespace Diagonal
open Function Fintype
variable {b : ℕ} (W : Sharp S ι τ b) (d : Bool → ι → ℕ) (c : Bool → ι → ℂ)

theorem realDim_sections_diagonal : realDim (W.F.sections (fun f => diagonal fun i => d f i) c) = realDim (tensor (surface W.F d c) .univ) := by
  let e : (Bool → ι → ℂ) ≃ (ι → ℂ × ℂ) :=
    ⟨fun x i => (x true i, x false i), fun x f i => bif f then (x i).1 else (x i).2, fun x => by ext ⟨⟩ <;> rfl, fun _ => rfl⟩
  let E := LinearEquiv.funCongrLeft S W.M e
  suffices tensor (surface W.F d c) .univ = (W.F.sections (fun f => diagonal fun i => d f i) c).comap E.toLinearMap by
    rw [this, realDim_comap_of_injective E.injective, E.range, top_inf_eq]
  have shift f i a (φ : ℂ → W.M) : (fun y => φ (a + y)) ∈ W.F.Γ f (Pi.single i 1) (d f i) (d f i * a + c f i) ↔ φ ∈ axis W.F d c f i :=
    ⟨fun m => by simpa using (flat W.F f i).shift m (-a), fun m => by simpa [add_comm] using (flat W.F f i).shift m a⟩
  have move f i x (y : ℂ) : e (x + Pi.single f (Pi.single i y)) = update (e x) i (bif f then (x f i + y, x false i) else (x true i, x f i + y)) := by
    ext1 j
    obtain rfl | n := eq_or_ne j i <;> cases f <;> simp [e, *]
  ext Φ
  trans ∀ f i x, (fun y => Φ (update (e x) i (bif f then (y, x false i) else (x true i, y)))) ∈ axis W.F d c f i
  · refine mem_tensor.trans ⟨fun m f i x => ?_, fun m i _ x => ⟨fun z => ?_, fun z => ?_⟩⟩
    · cases f
      exacts [(m i (by simp) _).2 _, (m i (by simp) _).1 _]
    · simpa [e] using m true i (e.symm (update x i (0, z)))
    · show (fun y => Φ (update x i (z, y))) ∈ _
      simpa [e] using m false i (e.symm (update x i (z, 0)))
  · refine forall₃_congr fun f i x => ?_
    rw [← shift f i (x f i)]
    simp [E, move, mulVec_diagonal]

theorem density_bounds {C : ℝ} (one : 1 ≤ C) (hb : C ^ 2 ≤ b) (pos : ∀ i, 0 < d false i) (le : ∀ f i, d f i ≤ C * b) :
    letI v i : ℝ := max (d true i / b * (d false i / b) - 1) 0
    W.density (fun f => diagonal fun i => d f i) c ∈ Set.Icc (∏ i, v i - card ι * (9 / b) * (C ^ 2 + C) ^ card ι) (∏ i, (v i + C / b)) := by
  set v : ι → ℝ := fun i => max (d true i / b * (d false i / b) - 1) 0
  show _ ∈ Set.Icc (∏ i, v i - _) (∏ i, (v i + C / b))
  have b₁ : (1 : ℝ) ≤ b := by nlinarith
  have r := W.sharp.size_pos
  have hv i : v i * b ^ 2 = max (d true i * d false i - b ^ 2 : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]; field_simp
  have v₀ i : 0 ≤ v i := le_max_right _ _
  have rows i : ∃ n : ℕ, v i * b ^ 2 < n * d false i ∧ n * d false i ≤ v i * b ^ 2 + C * b := by
    have := pos i
    have := v₀ i
    refine ⟨⌊v i * b ^ 2 / d false i⌋₊ + 1, (div_lt_iff₀ (by positivity)).1 (Nat.lt_succ_floor _), ?_⟩
    grw [Nat.cast_succ, Nat.floor_le (by positivity), ← le false i]
    field_simp; rfl
  choose n low high using rows
  have info i := surface_eq_zero W.F d c (i := i) (n := n i) W.sharp (by rify; linarith [low i, (le_max_left _ _).trans (hv i).ge])
  have area i : (d true i * d false i : ℝ) ≤ C * b * (C * b) := by grw [le, le]
  have Cb : C * b ≤ C * b ^ 2 := by gcongr; nlinarith
  rw [Sharp.density, realDim_sections_diagonal, Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), pow_right_comm]
  constructor
  · grw [← le_realDim_tensor info (extend W.F d c) (extend_injective _ _ _) surface_le_range
      (fun i j n Ψ m y => sum_coordInterpolant_mem_surface n (fun a => sum_coordInterpolant_mem_surface n (fun k => m (a, k)) y.2) y.1) (fun i _ => surface_spread (info i))
      (G := (C ^ 2 + C) * b ^ 2) (ε := 9 / b) (by positivity)]
    · have : ∏ i, v i * b ^ 2 ≤ ∏ i, (card (Fin (n i) × Fin (d false i)) : ℝ) := by
        gcongr with i
        simpa using (low i).le
      rw [← Finset.prod_mul_pow_card, Finset.card_univ] at this
      rw [mul_pow]
      linear_combination size S W.M * this
    all_goals intro i; simp only [card_prod, card_fin, Nat.cast_mul]
    · nlinarith [area i]
    · have : v i * b ^ 2 ≤ C * b * (C * b) := hv i ▸ max_le (by nlinarith [area i]) (by positivity)
      linarith [high i]
    have e : 9 / b * ((C ^ 2 + C) * b ^ 2) = 9 * (C ^ 2 + C) * b := by field_simp
    have k : n i * d false i - 9 * (C ^ 2 + C) * b ≤ v i * b ^ 2 - 4 * b - 4 := by nlinarith [high i, mul_nonneg (sq_nonneg C) b.cast_nonneg]
    grw [e, k, hv]
    obtain e | e := max_choice (d true i * d false i - b ^ 2 : ℝ) 0 <;> rw [e]
    · rw [realDim_surface]
      linear_combination W.sharp.le_dim i (d true i) (d := d false i) (c true i) (c false i) (by rify; grw [le, mul_pow, hb]; linarith)
    · exact le_trans (by nlinarith) (realDim_nonneg _)
  · grw [realDim_tensor_le info, mul_comm (size S _), ← mul_assoc, ← Finset.card_univ (α := ι), Finset.prod_mul_pow_card]
    gcongr with i
    grw [card_prod, card_fin, card_fin, Nat.cast_mul, high]
    field_simp; rfl

end Diagonal

variable {d : ℕ → Bool → ι → ℤ} {t : Bool → ι → ℝ} (h : ∀ f i, Tendsto (fun b : ℕ => (d b f i / b : ℝ)) atTop (𝓝 (t f i))) (p : ∀ f i, 0 < t f i)
include h p

variable (S τ) in
theorem Diagonal.exists_bounds : letI v := ∏ i, max (t true i * t false i - 1) 0
    ∃ l u : ℕ → ℝ, Tendsto l atTop (𝓝 v) ∧ Tendsto u atTop (𝓝 v) ∧
      ∀ᶠ b in atTop, ∀ (W : Sharp S ι τ b) c, W.density (fun f => diagonal fun i => d b f i) c ∈ Set.Icc (l b) (u b) := by
  obtain ⟨C, one, lt⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun f => eventually_all.2 fun i => eventually_gt_atTop (t f i))).exists
  have v i := (((h true i).mul (h false i)).sub_const 1).max (tendsto_const_nhds (x := 0))
  have z := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have l := (tendsto_finsetProd .univ fun i _ => v i).sub (((z 9).const_mul (Fintype.card ι : ℝ)).mul_const ((C ^ 2 + C) ^ Fintype.card ι))
  have u := tendsto_finsetProd .univ fun i _ => (v i).add (z C)
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at l u
  refine ⟨_, _, l, u, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C ^ 2),
    eventually_all.2 fun f => eventually_all.2 fun i => (h f i).eventually (Ioo_mem_nhds (p f i) (lt f i))] with b hb m W c
  have b₀ : (0 : ℝ) < b := by nlinarith
  simp only [div_pos_iff_of_pos_right b₀, div_lt_iff₀ b₀, Int.cast_pos] at m
  choose n e using fun f i => Int.eq_ofNat_of_zero_le (m f i).1.le
  simp only [e, Int.cast_natCast, Int.natCast_pos] at m ⊢
  exact Diagonal.density_bounds W n c one hb (fun i => (m _ i).1) fun f i => (m f i).2.le

theorem atMost_diagonal : AtMost S τ (fun b f => diagonal fun i => d b f i) (∏ i, max (t true i * t false i - 1) 0) := fun r k => by
  obtain ⟨_, _, -, u, m⟩ := Diagonal.exists_bounds S τ h p
  filter_upwards [m, u.eventually_lt_const k] with b m k W c using (m W c).2.trans_lt k

theorem atLeast_diagonal : AtLeast S τ (fun b f => diagonal fun i => d b f i) (∏ i, max (t true i * t false i - 1) 0) := fun r k => by
  obtain ⟨_, _, l, -, m⟩ := Diagonal.exists_bounds S τ h p
  filter_upwards [m, l.eventually_const_lt k] with b m k W c using k.trans_le (m W c).1
