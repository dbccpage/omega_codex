import Gln.GaussianModel.FormsAsCovers.ShearedStability.KoszulTwist
import Gln.GaussianModel.FormsAsCovers.ShearedStability.PointCentralCharge
import Gln.GaussianModel.FormsAsCovers.ShearedStability.MapToLine
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ : Stability (𝔸.Mod R)}

def twIterate (g : G) : ∀ (n : ℕ) (E : 𝔸.Mod R), (tw 𝔸 R g).obj^[n] E ≅ (tw 𝔸 R (n • g)).obj E
  | 0, E => (twZero (zero_smul ..) E).symm
  | n + 1, E => twIterate g n _ ≪≫ twAdd (succ_nsmul' ..).symm E

theorem standard_twist_dies (E : 𝔸.Mod R) : VanishesAfterFibres (tw 𝔸 R 𝔸.h) (r + 1) E := by
  have h := Large.vanishesAfterDifferences_succ E.obj
  generalize r + 1 = d at h
  induction d generalizing E with
  | zero => exact FinPart.isZero_iff.2 h
  | succ d ih =>
    obtain ⟨K, t, h⟩ := h
    exact ⟨⟨K, t.fin₃ E.2 (KeepsFin.fin E.2)⟩, FinPart.isExt_iff.2 t, ih _ h⟩

variable [NeZero r]

theorem isComplete_of_standard [Algebra ℚ R] (h : Standard s σ) : IsComplete σ :=
  have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
  have := (Grand.GradedComplexes.exists_free R 𝔸).choose_spec.1.some.isRightAdjoint
  have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
  have k : KeepsSize (𝔸.U R) s.C := ⟨zero_le_one.trans s.one_le_C, esize_U_le s, esize_le_U s⟩
  (k.milnor (RamanujanBound.Lines.stab_milnor _) h.turns_U).complete.of_le σ.isNorm h.norm_le h.mass_le

theorem turns_iterate (h : Standard s σ) {k : ℕ} (l : k ≤ s.v) : σ.Turns σ.toSlicing (tw 𝔸 R 𝔸.h).obj^[k] s.ε :=
  .of_iso (natCast_zsmul 𝔸.h k ▸ h.turns_twist (n := k) (by simpa)) fun E => (twIterate 𝔸.h k E).symm

theorem raises_tw (h : Standard s σ) (l : r ≤ s.v) : σ.Raises σ.toSlicing (tw 𝔸 R 𝔸.h).obj 0 := fun θ E b => by
  have e := twIterate 𝔸.h r _ ≪≫ twAdd (a := (-r : ℤ) • 𝔸.h) rfl E ≪≫ twZero (by simp) E
  have := s.le; have := pi_gt_three
  have := (standard_twist_dies _).below (fun k _ => ((turns_iterate h (by omega)).1 ((h.turns_twist (n := -r) (by simpa)).1 b)).mono) (b.of_iso e.symm)
  rw [Function.iterate_succ_apply'] at this
  exact (this.of_iso (Functor.mapIso _ e)).mono

variable (𝔸 s) in
theorem exists_mass_tw_le (g : G) : ∃ K ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)), Standard s σ →
    ∀ E, σ.mass ((tw 𝔸 R g).obj E) ≤ K * σ.mass E := by
  obtain ⟨C, k⟩ := 𝔸.exists_esize_twist_le g
  have := s.one_le_C
  refine ⟨s.C * C * s.C, by positivity, fun R _ _ σ h E => ?_⟩
  have l : ‖(tw 𝔸 R g).obj E‖ ≤ C * ‖E‖ :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.property.ne) (k R E.obj)).trans (by simp [FinPart.norm_def])
  grw [h.mass_le, l, h.norm_le E]; linarith

variable (𝔸 s) in
theorem exists_strict {n : ℕ} (l : r ≤ n) (l' : n + r < s.v) : ∃ a ≥ 0, ∃ β ∈ Ioc (0 : ℝ) (1 / 2),
    ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)), Standard s σ →
      IsTest σ (fun E => rank σ ((tw 𝔸 R (n • 𝔸.h)).obj E)) a ∧ Strict σ (fun E => rank σ ((tw 𝔸 R (n • 𝔸.h)).obj E)) β := by
  choose K K₀ mass using fun k : ℕ => exists_mass_tw_le 𝔸 s (k • 𝔸.h)
  obtain ⟨c, comb⟩ := VanishesAfterFibres.exists_combination Fin.val (sum_re_coef_pos s).ne' (fun i => (s.coef i).im) l
  obtain ⟨C, big⟩ := ((Finset.range (n + 1)).image fun k => max (K k) |c k|).exists_le
  simp only [Finset.forall_mem_image, Finset.mem_range_succ_iff, max_le_iff] at big
  have C₀ : 0 ≤ C := (K₀ n).trans (big le_rfl).1
  have p : (0 : ℝ) < (1 + C) * (n + 1) * (r + 1) ^ n * (2 * C + 1) := by positivity
  refine ⟨K n, K₀ n, min (1 / 5) (1 / 8 / _), ⟨lt_min (by norm_num) (div_pos (by norm_num) p), min_le_of_left_le (by norm_num)⟩, fun R _ _ σ h =>
    ⟨⟨(rank_additive σ).comp _, fun E => ((isTest_rank σ).2 _).trans ((one_mul _).trans_le (mass n R σ h E))⟩, ?_⟩⟩
  simp only [← (rank_additive σ).iso (twIterate 𝔸.h n _)]
  refine strict_rank_iterate_twist (C := 1 + C) (K := C) standard_twist_dies (fun k _ => (turns_iterate h (by omega)).2.mono (by linarith [s.le, pi_gt_three]))
    (raises_tw h (by omega)) (fun k l E => ?_) (fun E => ?_) (by positivity) C₀ ⟨by positivity, min_le_left ..⟩ ((le_div_iff₀' p).1 (min_le_right ..))
  · have := σ.mass_nonneg E
    grw [σ.mass_iso (twIterate ..), mass k R σ h, (big l).1]
  have e i k : ((tw 𝔸 R 𝔸.h).obj^[i + k] E).obj.chi 0 = ((tw 𝔸 R 𝔸.h).obj^[k] E).obj.chi (i • 𝔸.h) := by
    rw [Function.iterate_add_apply]
    refine ((𝔸.chi_additive R 0).iso (twIterate ..)).trans ?_
    change ((𝔸.twist R _).obj _).chi 0 = _
    simp only [Large.chi, cohomologyLength_twist₂, zero_add]; rfl
  have im : (σ.Z E).im = ∑ k ∈ .range (n + 1), c k * rank σ ((tw 𝔸 R 𝔸.h).obj^[k] E) := by
    have := comb _ ((standard_twist_dies E).fwdDiff_eq (𝔸.chi_additive R 0))
    simp only [e, fun i : Fin (r + 1) => (e i 0 : ((tw 𝔸 R 𝔸.h).obj^[i] E).obj.chi 0 = E.obj.chi _)] at this
    simp only [rank, h.Z_eq, Complex.re_sum, Complex.im_sum, Complex.re_mul_ofReal, Complex.im_mul_ofReal, ← this]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (e i 0).symm
  grw [Complex.norm_le_abs_re_add_abs_im, add_mul, one_mul, Finset.mul_sum, im, Finset.abs_sum_le_sum_abs]
  refine add_le_add (Finset.single_le_sum (f := fun k => |rank σ ((tw 𝔸 R 𝔸.h).obj^[k] E)|) (a := 0) (fun _ _ => abs_nonneg _) (by simp))
    (Finset.sum_le_sum fun k m => ?_)
  grw [abs_mul, (big (Finset.mem_range_succ_iff.1 m)).2]

end FormsAsCovers.Shear
