import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.RelationRow
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Dilation
namespace FormsAsCovers.Blur.Thin
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Scalar NumberField Real Finset
open GaussianFoundations.Motives (Qbar)
open RankTwoForms.Planes (Adm)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem hasSize_row_number {K : Type} [Field K] [NumberField K] {e : K →+* Qbar} {x : κ → τ → Qbar} {D : κ → Weil.Divisor K} {E} (h : ∀ j, HasLogs e (D j) (x j))
    (l : ∀ j, D j ≤ E) (p : 0 ≤ E) : HasSize (row fun j => (number W (x j)).1.graph) (Weil.deg E) 0 := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  obtain ⟨u, V, z, adm, inv, q, d, size⟩ := Weil.exists_unit e W p
  have mul {a b} (s : Adm a) (t : Adm b) (y) : F.act (fun i => (a i * b i) • 1) y = F.act (fun i => a i • 1) (F.act (fun i => b i • 1) y) := by
    simpa [smul_smul, mul_comm] using congr($(F.act_mul (.scalar s) (.scalar t)) y)
  have inj : Function.Injective (F.act fun i => u i • 1) := Function.LeftInverse.injective (g := F.act fun i => (u i)⁻¹ • 1) fun y => by
    rw [← mul inv adm]; simp [z, F.act_one]
  let g := (Lin.Map.cotuple fun j => F.act fun i => (u i * x j i) • 1).copair (-F.act fun i => u i • 1)
  have one : W.Size V u := by simpa using size _ ((Weil.Poles.const 1).mono p)
  have m : g.Mor 0 fun _ => V := by
    simpa using (Lin.Map.Mor.cotuple (D := 0) fun j => F.mor_act (.scalar (size _ ((h j).poles.mono (l j))))).copair (F.mor_act (.scalar one)).neg
  have eq : (row fun j => (number W (x j)).1.graph) = g.ker := by
    ext y
    rw [row_graph, Lin.Map.mem_graph, ← inj.eq_iff, Lin.Map.cotuple_apply, ← Finset.sum_fn, map_sum]
    simp [g, add_neg_eq_zero, mul adm (h _).poles.adm, (h _).val_eq F, Finset.sum_fn]
  have k := m.ht_ker_add_image (Class.top _)
  rw [top_inf_eq, (Class.top Neutral).2] at k
  refine eq ▸ .of_height_le₂ (m.bundle_preimage₂ (Class.bot _)) ?_
  linarith [ht_nonneg (m.bundle_image (Class.top _)), mul_le_of_le_one_right (d ▸ Weil.deg_nonneg p : 0 ≤ ddeg V) (rk_le_one (g.image ⊤))]

variable {n : ℕ} [HasField n] {H : FarHeight W n} {b : ∀ k, H.K k} {c : ℝ}

variable (H) in
def IsLine : Prop := ∀ᶠ k in H.𝒰, H.side k ≤ exp (H.excess k)

theorem norm_window {k t} (m : t ∈ H.window k) : ‖t‖ ≤ 2 * H.side k ^ 2 := by
  obtain ⟨u, box, rfl⟩ := mem_image.1 m
  have f : (1 : ℝ) ≤ k.factorial := mod_cast k.factorial_pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have l := ((Int.cast_le (R := ℝ)).2 (abs_le.2 (mem_Icc.1 (Fintype.mem_piFinset.1 box i)))).trans
    (Int.ceil_le_two_mul (by nlinarith [one_le_pow₀ (n := 2) (H.dir k).one_le]))
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]; push_cast at l ⊢
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]; linarith

namespace IsLine
variable (line : IsLine H) (o : H.IsOffset b c)
include line

theorem tendsto : Tendsto H.excess H.𝒰 atTop := tendsto_exp_comp_atTop.1 (tendsto_atTop_mono' _ line H.tendsto_side)

include o

theorem deg_site (χ : Test (Fin n) ℝ) : ∀ᶠ k in H.𝒰, ∀ t ∈ H.window k, χ (addr (H.side k) t) ≠ 0 →
    Weil.deg |Weil.logs (b k + (H.dir k).site t)| ≤ (2 * n + 8) * (1 + c) * H.excess k := by
  obtain ⟨A, -, bound⟩ := SmallDir.deg_logs_le n
  filter_upwards [line, o.out, line.tendsto.eventually_ge_atTop (A + 2 * log χ.level + log 3)] with k big ⟨mem, small⟩ late t m ne
  have z := χ.level_ne_zero; have T := H.excess_pos k; have X := H.side_pos k; have c0 := o.1
  have house : house (b k + (H.dir k).site t) ≤ exp (log 3 + (c + 2) * H.excess k) := by
    grw [house_add_le, small, (H.dir k).house_le, norm_window m, show 2 * H.side k ^ 2 / H.side k = 2 * H.side k by field, big, exp_add, exp_log three_pos,
      mul_left_comm, ← exp_add]
    linarith [exp_le_exp.2 (show c * H.excess k ≤ (c + 2) * H.excess k by linarith), exp_le_exp.2 (show H.excess k + H.excess k ≤ (c + 2) * H.excess k by nlinarith)]
  replace house : log⁺ (NumberField.house (b k + (H.dir k).site t)) ≤ log 3 + (c + 2) * H.excess k :=
    (posLog_le_posLog (by linarith [house_nonneg (b k + (H.dir k).site t)]) house).trans (by simp [posLog_def]; positivity)
  obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 (finite_addr _ t ▸ lives dvd_rfl z _ ne)
  have h₁ := bound (H.dir k) (χ.level * (b k + (H.dir k).site (frac χ.level u))) (by
    rw [SmallDir.mul_site _ z]; exact add_mem ((H.dir k).nat_mul_mem mem _) ((H.dir k).site_mem u))
  have h₂ := Weil.deg_mono (abs_logs_add_le z (b k + (H.dir k).site (frac χ.level u)) 0)
  rw [add_zero, add_zero, map_add] at h₂
  linear_combination h₁ + h₂ + deg_logs_nat (K := H.K k) χ.level + 2 * (posLog_nat_mul_le χ.level (b k + (H.dir k).site (frac χ.level u)) + house + late) +
    2 * n * (log_le_iff_le_exp X).2 big + (2 * n + 6) * H.excess k * c0

theorem hasSize_row [NeZero n] {φ : κ → Test (Fin n) ℝ} {χ : ι → Test (Fin n) ℝ} (l : ∀ j x, |φ j x| ≤ ∑ i, |χ i x|) :
    HasSize (row fun j => (H.scalar b (φ j)).1.graph) ((2 * n + 8) * (1 + c) * ∑ i, ∫ x, |χ i x|) 0 := by
  have t : H.limit.To (fun k => Lin.Sub.pi fun j => (number W (H.scalarTerm b (φ j) k)).1.graph) (.pi fun j => (H.scalar b (φ j)).1.graph) :=
    .pi fun j => (o.isNumber_scalar (φ j)).to_number
  refine (ModelUltralimit.hasSize_iff (t.map (rowMat κ))).2 fun ε p => ?_
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p ((2 * n + 8) * (1 + c) * Fintype.card ι)
  filter_upwards [eventually_all.2 fun i => (line.deg_site o (χ i)).and (H.eventually_sum_abs_le (χ i) (lt_add_of_pos_right _ q))] with k h
  have T := H.excess_pos k; have X := H.side_pos k; have c0 := o.1
  refine (hasSize_row_number (E := ∑ i, ∑ t ∈ H.window k, |χ i (addr (H.side k) t)| • |Weil.logs (b k + (H.dir k).site t)|)
    (fun j => (o.isNumber_scalar (φ j)).logs k) (fun j => (Weil.abs_sum_le _ _ _).trans' (le_abs_self _) |>.trans ?_)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => smul_nonneg (abs_nonneg _) (abs_nonneg _))).mono ?_ (by positivity)
  · rw [sum_comm]; exact sum_le_sum fun t _ => by rw [← sum_smul]; exact smul_le_smul_of_nonneg_right (l j _) (abs_nonneg _)
  have each i : Weil.deg (∑ t ∈ H.window k, |χ i (addr (H.side k) t)| • |Weil.logs (b k + (H.dir k).site t)|) ≤
      ((∫ x, |χ i x|) + δ) * H.side k ^ n * ((2 * n + 8) * (1 + c) * H.excess k) := by
    grw [← (h i).2 (H.window k), map_sum, sum_mul]
    refine sum_le_sum fun t m => ?_
    obtain e | e := eq_or_ne (χ i (addr (H.side k) t)) 0
    · simp [e]
    · grw [map_smul, smul_eq_mul, (h i).1 t m e]
  grw [map_sum, sum_le_sum fun i _ => each i, ← sum_mul, ← sum_mul, sum_add_distrib, FarHeight.unit, ← lt]
  simp only [sum_const, card_univ, nsmul_eq_mul]; linarith

end IsLine
end FormsAsCovers.Blur.Thin
