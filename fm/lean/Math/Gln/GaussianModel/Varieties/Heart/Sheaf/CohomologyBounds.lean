import Gln.GaussianModel.Varieties.Heart.Sheaf.SectionModel
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Class
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern
import Mathlib.LinearAlgebra.Lagrange

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Real RamanujanBound GaussianCohomology GaussianCohomology.Cx GaussianCohomology.Cut Jets GaussianFoundations.Laurent Filter Topology Finset
open RamanujanBound.Axes (space)
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] {n m l : ℕ} [NeZero n] {s : Scale S.width} {θ : ℝ} {a : ℤ}
  {A : FiniteComplexes X R}

theorem Setup.vanish (Z : Setup X R n m s) (h : Z.σ.below (3 * π) A) (t j : ℤ) (l : j > (S.width + 3 : ℕ)) : A.obj.hl (t • (polar X n).deg) j = 0 :=
  Z.std.cohomologyDim_eq_zero_of_below h j (by have : (S.width + 3 + 1 : ℝ) ≤ j := mod_cast l
                                               nlinarith [pi_gt_three, Z.small]) t

variable (X R s m) in
theorem exists_model (b : ℤ) : ∃ b' ≥ b, ∃ c ≥ b + m, ∃ C ≥ (0 : ℝ), ∀ {n} [NeZero n] (Z : Setup X R n m s) {α : Type} [Fintype α] {A} (f : A ⟶ sheaf R α (c • (polar X n).deg)),
    Z.σ.below (3 * π) A → ∃ M : Model (polar X n) m f b b' (S.width + 3), ∀ q < S.width + 3, ∀ k ≤ n,
      M.high.cochains.hom q (-M.low.tw (q + 1) • (polar X n).deg + k • e.step) ≤ C * Z.σ.mass A := by
  obtain ⟨C, W, twist⟩ := Heart.exists_cohomologyLength_le X R 1
  choose D size using (space S.width).exists_tsum_cohomologyLength_le
  obtain ⟨gap, hg⟩ : ∃ g : ℕ, g = (S.width + 5) * (m + S.width) := ⟨_, rfl⟩
  obtain ⟨D', le⟩ := ((Icc (-b - gap - W) (-b + W)).image D).exists_le
  refine ⟨b + gap + m + W, by omega, b + gap + m + W + gap, by omega, C * D' * |s.C|, by positivity, fun {n} _ Z α _ A f low => ?_⟩
  have short (q : ℕ) (l : q ≤ S.width + 5) : (q * (m + S.width) : ℤ) ∈ Set.Icc 0 ↑gap := ⟨by positivity, mod_cast hg ▸ Nat.mul_le_mul_right _ l⟩
  obtain ⟨M⟩ := nonempty_model (l := S.width + 3) Z.good f (b := b) (b' := b + gap + m + W) (by have := (short 1 (by omega)).2; omega) (by simp [hg]; linarith) (Z.vanish low)
  refine ⟨M, fun q l k near => ?_⟩
  have ⟨_, _⟩ := short (q + 1) (by omega); have := (M.tw (q + 1)).1
  rw [M.hom_eq ⟨fun _ _ j neg => by rw [dim_shift, sheaf, cohomologyDim_of_eq_zero_of_neg _ _ neg]; rfl, fun top j pos => ?_⟩ fun p => Z.regularSaturatedFrom₂.1.at ?_]
  · grw [mul_assoc, ← le_abs_self, ← Z.std.size_le]; swap; exact Z.σ.mass_nonneg _
    have fin : esize (((polar X n).toLarge R).obj A.obj) ≠ ⊤ := (polar X n).axes.toSpace.esize_push (R := R) _ ▸ ne_of_lt (KeepsFin.fin (F := Heart.push X R n) A.2)
    refine (ENNReal.toReal_mono (by finiteness) (twist n _ (within_step near) _ _ _ (D' * esize (((polar X n).toLarge R).obj A.obj)) fun i _ a l => ?_)).trans_eq (by simp [mul_assoc, Polar.size])
    grw [← Heart.cohomologyLength_push₃, ← le (D (-M.low.tw (q + 1) + a)) (mem_image_of_mem _ (by rw [abs_le] at l; simp; omega)), ← (polar X n).axes.toSpace.esize_push (R := R)]
    exact (ENNReal.le_tsum i).trans (size ..)
  · rw [dim_shift, nonpos_iff_eq_zero.1 ((twist n _ (within_step near) _ _ j 0 fun i _ a l => (top _ (by rw [abs_le] at l; omega) i (by omega)).le).trans_eq (mul_zero _))]; rfl
  have := (M.tw p).2; have : (0 : ℤ) ≤ p * (m + S.width) := by positivity
  convert add_mem (polar_mem (X := X) (n := n) (a := M.high.tw p - M.low.tw (q + 1) - m) (by omega)) (step_mem k) using 1; module

theorem slight_poly (N : ℕ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ x in slight, ∀ (f : ℕ → ℝ) (C), (fwdDiff 1)^[N] f = 0 → (∀ k ≤ x.1, |f k| ≤ C) → ∀ k ≤ x.2, |f k - f 0| ≤ ε * C := by
  let L (i : ℕ) := (Lagrange.basis (range N) (Nat.cast (R := ℝ)) i).eval
  obtain ⟨δ, δ0, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((Continuous.tendsto' (f := fun x => ∑ i ∈ range N, |L i x - L i 0|) (by fun_prop) 0 0 (by simp)).eventually_le_const pos)
  refine eventually_slight.2 ⟨δ / (2 * (N + 1)), by positivity, (eventually_ge_atTop (N + 1)).mono fun n big d le f C zero bound k hk => ?_⟩
  obtain ⟨m, m0, lo, hi⟩ : ∃ m > 0, (N + 1) * m ≤ n ∧ n ≤ 2 * (N + 1) * m :=
    have := Nat.div_pos big N.succ_pos; ⟨_, this, Nat.mul_div_le .., by nlinarith [Nat.lt_mul_div_succ n N.succ_pos]⟩
  let P : Polynomial ℝ := ∑ i ∈ range N, ((fwdDiff 1)^[i] f 0 / i.factorial) • (descPochhammer ℝ i).comp (.C m * .X)
  have val (k : ℕ) : f k = P.eval (k / m : ℝ) := by
    rw [(congrArg f (show k = 0 + k • 1 by simp)).trans (shift_eq_sum_fwdDiff_iter 1 f k 0),
      sum_subset (range_mono (Nat.le_add_right _ N)) (by simp +contextual [Nat.choose_eq_zero_iff]),
      ← sum_subset (range_mono (N.le_add_left _)) fun i _ l => ?_]
    · simp [P, Polynomial.eval_finsetSum, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m0.ne' : (m : ℝ) ≠ 0), Nat.cast_choose_eq_descPochhammer_div]; congr! 1; ring
    rw [← Nat.sub_add_cancel (show N ≤ i by simpa using l), Function.iterate_add_apply, zero, Function.iterate_fixed (funext (by simp [fwdDiff]))]; simp
  have sum (k : ℕ) : f k = ∑ i ∈ range N, f (i * m) * L i (k / m) := by
    rw [val, Lagrange.eq_interpolate (f := P) (s := range N) Nat.cast_injective.injOn (Polynomial.mem_degreeLT.1 (sum_mem fun i l => Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2
      (Polynomial.degree_le_natDegree.trans_lt (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by positivity)]; simpa using l)))))]
    simp [val, Polynomial.eval_finsetSum, m0.ne', L]
  have := (abs_nonneg _).trans (bound 0 bot_le)
  grw [sum k, sum 0, ← sum_sub_distrib, abs_sum_le_sum_abs, ← small (x := k / m) (by simp [abs_div]; dsimp at hk; grw [hk, le, hi]; push_cast; field_simp; rfl), sum_mul]
  gcongr with i l
  grw [← mul_sub, abs_mul, bound _ (le_trans (by gcongr; grind) lo)]; simp [mul_comm]

theorem poly_chi (A : FiniteComplexes X R) (g : X.G) : (fwdDiff 1)^[S.width + 1] (fun k : ℕ => ClassSpace.chi (ClassSpace.twist (g + k • e.step) A.obj.cl)) = 0 := by
  have all (r : ℕ) : (fwdDiff 1)^[r] (fun k : ℕ => ClassSpace.chi (ClassSpace.twist (g + k • e.step) A.obj.cl)) =
      fun k => (-1) ^ r * ClassSpace.chi (ClassSpace.twist (g + k • e.step) (((1 - ClassSpace.twist e.step) ^ r : ClassSpace X R →L[ℝ] _) A.obj.cl)) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, pow_succ' (1 - _)]; ext; simp [fwdDiff, ClassSpace.twist_twist, add_smul, add_comm, add_left_comm]; ring
  have : (1 - ClassSpace.twist e.step : ClassSpace X R →L[ℝ] _) ^ _ = 0 := ClassSpace.one_sub_twist_system (e.axes _)
  rw [Fintype.card_fin] at this
  rw [all, this]; ext; simp

theorem Setup.exists_poly (Z : Setup X R n m s) (G : Rig R s θ l) (z : Place X R n) (h : Z.σ.Between (-0.1) (π / 6 - 0.1) A) (le : 0 ≤ a ∧ a + l ≤ s.v) :
    ∃ f : ℕ → ℝ, (fwdDiff 1)^[S.width + 1] f = 0 ∧ ∀ (L : Layers X) (k), (∀ i, k + L.ht i ≤ n) → ((G.view z L k).rank a).dim A = ∑ i, f (k + L.ht i) := by
  let f (a : ℤ) (k : ℕ) := Z.σ.proj θ ((FinPart.map (Cx.twist X R (a • (polar X n).deg))).obj ((FinPart.map (Cx.twist X R (k • e.step))).obj A))
  refine ⟨∑ i : Fin (l + 1), (2 * Fintype.card z.μ : ℝ) • f (a + i.1), ?_, fun L k near => ?_⟩
  · have eq (a) : f a = ∑ j : Fin (S.width + 1), (cos θ * (s.coef j).re + sin θ * (s.coef j).im) • fun k : ℕ =>
        ClassSpace.chi (ClassSpace.twist (j.1 • (polar X n).deg + a • (polar X n).deg + k • e.step) A.obj.cl) := funext fun k => by
      simp [f, Stability.proj, Z.std.Z_eq, chi_cl A.2, Axes.Large.chi, mul_sum, add_mul, sum_add_distrib, mul_assoc]
    simp only [eq, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, poly_chi]; simp
  rw [← FormsAsCovers.Hall.Angles.RankFn.r_id, G.rank_eq]
  simp only [Finset.sum_apply, FormsAsCovers.Hall.Angles.RankFn.r_id, FormsAsCovers.Hall.Angles.RankFn.comap_dim, FormsAsCovers.Hall.Angles.dim_rankFn]
  refine (sum_congr rfl fun i _ => ?_).trans sum_comm
  have ⟨_, _⟩ := abs_le.1 G.mid; have := pi_gt_three
  obtain ⟨_, w⟩ := (z.tilt L (k • e.step)).induction A.obj
    (C := fun t B => ∃ h, (s.lines R).proj θ ((Twist R _ (a + i.1) ⋙ Up R _).obj ⟨B, h⟩) = ∑ p ∈ t, f (a + i.1) (k + L.ht p.2))
    (fun _ h => ⟨(isFin _).prop_of_isZero h, ((s.lines R).proj_additive θ).zero (Functor.map_isZero _ (.of_full_of_faithful_of_isZero (isFin _).ι _ h))⟩) fun p _ _ _ new t ⟨fin, w⟩ => by
      have last := KeepsFin.fin (F := Heart.push X R n) (KeepsFin.fin (F := Cx.twist X R (k • e.step + L.ht p.2 • e.step)) A.2)
      use t.fin₂ fin last
      rw [sum_insert new, ← w, (s.lines R).proj_additive θ ((FinPart.isExt_iff (A := ⟨_, fin⟩) (B := ⟨_, t.fin₂ fin last⟩) (C := ⟨_, last⟩) |>.2 t).map _), add_comm, add_left_inj]
      simp only [f, Stability.proj, ← Z.std.Z_U, add_smul k]
      exact ((s.lines R).proj_additive θ).iso (ObjectProperty.isoMk _ ((Axes.up _ R).mapIso (pushTwist n (a + i.1) _)).symm)
  rw [(s.lines R).rk_eq_proj ((Z.turns z near (abs_le.2 (by omega))).between h).mono]
  refine (congrArg _ w).trans ?_
  simp [Fintype.sum_prod_type, mul_sum, mul_assoc]

end GaussianVarieties.Heart
