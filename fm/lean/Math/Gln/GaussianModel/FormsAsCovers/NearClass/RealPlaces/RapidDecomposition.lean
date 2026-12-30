import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticePartitionOfUnity
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Main

noncomputable section
namespace FormsAsCovers.Near.Copy
open Grand Filter Topology NumberField Tests.Global
open Infinity.Norm (Two)
open Tests.Flat (Label std frame)
open scoped Matrix.Norms.Operator

theorem exists_normal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → E → ℝ} {a : ℕ}
    (h : ∀ q : ℕ, ∃ C : ℝ, ∀ i : ℕ, IsGentle (v i) (C * (i + 2) ^ a / (i + 2) ^ q)) :
    ∃ c : ℕ → ℝ, (∀ i, IsGentle ((c i)⁻¹ • v i) 1 ∧ ∀ y, c i * ((c i)⁻¹ * v i y) = v i y) ∧ ∀ q : ℕ, Summable fun i : ℕ => |c i| * (i + 2) ^ q := by
  have least i : IsGentle (v i) (sInf {a | IsGentle (v i) a}) :=
    let ⟨_, g⟩ := h 0; ⟨(g i).1, fun x j l => le_csInf ⟨_, g i⟩ fun _ g => g.two x j l⟩
  have pos i := two_nonneg ((least i).two 0)
  refine ⟨_, fun i => ⟨((least i).smul _).mono (by rw [abs_inv, abs_of_nonneg (pos i)]; exact inv_mul_le_one), fun y => ?_⟩, fun q => ?_⟩
  · rw [inv_mul_eq_div]; exact mul_div_cancel_of_imp' fun z => by simpa [z] using (least i).abs_le y
  obtain ⟨C, g⟩ := h (a + q + 2)
  refine (Infinity.Polar.summable_squares.mul_left C).of_nonneg_of_le (fun _ => by positivity) fun i => ?_
  grw [abs_of_nonneg (pos i), csInf_le (s := {a | IsGentle (v i) a}) ⟨0, fun _ g => two_nonneg (g.two 0)⟩ (g i)]
  apply le_of_eq; field_simp; ring

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

open FormsAsCovers.Tube in
variable (n) in
theorem exists_commute : ∃ S : Set (Matrix (Fin n) (Fin n) ℤ), S.Finite ∧ (∀ x ∈ frames n, ∀ A ∈ S, Commute (A.map Int.cast) x.1.1) ∧
    ∀ g : GL (Fin n) ℝ, (∀ A ∈ S, Commute (A.map Int.cast) g.1) → (g, 1) ∈ frames n := by
  obtain ⟨S, e⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 (Fld n))
  refine ⟨_, S.finite_toSet.image fun a => toInt (Tube.coords n).vec (a • 1), fun x m => Set.forall_mem_image.2 fun a _ => ?_, fun g h => ?_⟩
  · obtain rfl | z := eq_or_ne a 0
    · simp
    have := (Commute.map (mem_linearGL.1 m (.mk0 (a : Fld n) (by simpa using z))) reframe.symm).units_val
    rw [isInt_mult (a := a) rfl, show reframe.symm (Frame.toGL x) = adelic x from reframe.symm_apply_apply _] at this
    exact Matrix.ext fun i j => by simpa [Matrix.mul_apply, Prod.fst_sum, adelic_apply] using congr(($this.eq i j).1).symm
  let φ (a : 𝓞 (Fld n)) := (Int.castRingHom ℝ).mapMatrix (toInt (Tube.coords n).vec (a • 1))
  have key a (k : a ∈ Submodule.span ℤ S) : Commute g.1 (φ a) := by
    induction k using Submodule.span_induction with
    | mem a k => exact (h _ ⟨a, k, rfl⟩).symm
    | zero => simp [φ]
    | add _ _ _ _ a b => simpa only [φ, add_smul, map_add] using a.add_right b
    | smul k _ _ a => simpa only [φ, smul_assoc, map_zsmul] using a.smul_right k
  refine reframe_mem (g := Chain.join g 1) fun a => Matrix.ext fun i j => Prod.ext ?_ ?_
  · simpa [φ, Matrix.mul_apply, Prod.fst_sum, Chain.join, 𝔸.joinGL] using congrFun₂ (key a (e ▸ trivial)) i j
  · simp [Matrix.mul_apply, Prod.snd_sum, Chain.join, 𝔸.joinGL, Matrix.one_apply]

variable (n) in
theorem exists_generators : ∃ S : Set (Matrix (Fin n) (Fin n) ℤ), S.Finite ∧ ∀ g, (g, 1) ∈ frames n ↔ ∀ A ∈ S, Commute (A.map Int.cast) g.1 :=
  (exists_commute n).imp fun _ h => ⟨h.1, fun g => ⟨h.2.1 _, h.2.2 g⟩⟩

theorem real_mem {x : Frame n} (m : x ∈ frames n) : (x.1, 1) ∈ frames n := let ⟨_, _, a, b⟩ := exists_commute n; b _ (a x m)

variable (n) in
theorem exists_projection : ∃ π : Label n →L[ℝ] Label n, (∀ y, π (π y) = π y) ∧ ∀ g, (g, 1) ∈ frames n ↔ π (columns g.1) = columns g.1 := by
  obtain ⟨S, -, mem⟩ := exists_generators n
  obtain ⟨_, c⟩ := ((Subalgebra.centralizer ℝ ((·.map Int.cast) '' S)).toSubmodule.comap (columnsL (n := n)).symm.toLinearMap).exists_isCompl
  refine ⟨(Submodule.projection _ _ c).toContinuousLinearMap, by simp, fun g => ?_⟩
  rw [mem, LinearMap.coe_toContinuousLinearMap', Submodule.projection_eq_self_iff]
  exact (Set.forall_mem_image (p := (Commute · g.1))).symm

variable [NeZero n] [NeZero N]

variable (n N) in
theorem eventually_linear : ∀ᶠ a in 𝓝 1, ∀ g : GL (Fin n) ℝ, g.1 = a → ∀ h ∈ frames n, ∀ x ∈ frames n, about (mark N h) g = span N x → (g, 1) ∈ frames n := by
  obtain ⟨S, fin, mem⟩ := exists_generators n
  filter_upwards [fin.eventually_all.2 fun A _ => ContinuousAt.eventually_lt (f := fun a : Matrix (Fin n) (Fin n) ℝ => ‖A.map Int.cast * a - a * A.map Int.cast‖)
    (x₀ := 1) (g := fun _ => 4⁻¹) (by fun_prop) continuousAt_const (by simp), Metric.closedBall_mem_nhds _ (inv_pos.2 two_pos)]
  rintro _ small half g rfl h mh x mx e
  obtain ⟨γ, eq, -⟩ := lattice_eq.1 e
  refine (mem g).2 fun A m => ?_
  have c : Commute _ (h.1⁻¹ * x.1).1 := (mem _).1 (real_mem (mul_mem (inv_mem mh) mx)) A m
  rw [show x.1 = h.1 * g * _ from eq, mul_assoc, inv_mul_cancel_left] at c
  have int : g⁻¹.1 * (A.map Int.cast * g.1 - g.1 * A.map Int.cast) = (Int.castRingHom ℝ).mapMatrix (γ.1 * A * γ⁻¹.1 - A) := by
    rw [Units.inv_mul_eq_iff_eq_mul, map_sub, mul_sub, map_mul, map_mul]; congr 1
    simp only [← mul_assoc]; exact (Units.eq_mul_inv_iff_mul_eq (intCastGL ℝ γ)).2 ((mul_assoc ..).trans c.eq)
  rw [Commute, SemiconjBy, ← sub_eq_zero, ← g⁻¹.mul_right_eq_zero]
  have bound := norm_mul_le_of_le (max_le_iff.1 (size_le (mem_closedBall_iff_norm.1 half))).2 (small A m).le
  rw [int] at bound ⊢
  generalize γ.1 * A * γ⁻¹.1 - A = B at bound
  ext i j
  have : |(B i j : ℝ)| < 1 := ((entry_le _ i j).trans bound).trans_lt (by norm_num)
  simpa using Int.abs_lt_one_iff.1 (by exact_mod_cast this)

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] in
theorem about_mark (h : Frame n) (g) : about (mark N h) g = span N (h * (g, 1)) := by obtain ⟨_, _⟩ := h; simp [about, span, mark]

variable (N) in
theorem exists_cover {O : Set (Matrix (Fin n) (Fin n) ℝ)} (o : O ∈ 𝓝 1) : ∃ η > 0, ∃ (h : ℕ → Unimodular n) (M : ℕ), (∀ l : ℕ, (h l).size ≤ l + 1) ∧
    ∀ x ∈ frames n, |spot (span N x)| < η → ∃ (l : ℕ) (g : GL (Fin n) ℝ), l + 1 ≤ (4 * size x.1) ^ M ∧ g.1 ∈ O ∧ about (mark N (h l).1) g = span N x := by
  let t (σ : ℝ) : GL (Fin n) ℝ := Units.map (algebraMap ℝ _).toMonoidHom (.mk0 _ (Real.exp_ne_zero (-σ / n)))
  have val σ : (t σ).1 = Real.exp (-σ / n) • 1 := Algebra.algebraMap_eq_smul_one _
  have lim : Tendsto (fun σ => (t σ).1) (𝓝 0) (𝓝 1) := by simp only [val]; exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have mul := (continuous_fst.tendsto ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : ℝ))).mul (lim.comp (continuous_snd.tendsto _))
  rw [mul_one] at mul
  obtain ⟨η, pη, near⟩ := Metric.eventually_nhds_iff.1 ((mul.eventually o).and ((lim.comp (continuous_snd.tendsto _)).eventually (Metric.closedBall_mem_nhds _ (inv_pos.2 two_pos))))
  obtain ⟨h, M, le, net⟩ := exists_net (fun h : Unimodular n => h.1.1.1) (fun h => (mark N h.1.1).2) (o := default) rfl (half_pos pη)
  refine ⟨η, pη, h, M, le, fun x m small => ?_⟩
  obtain ⟨S, -, mem⟩ := exists_generators n
  obtain ⟨l, early, cell, close⟩ := net ⟨⟨x * (t (spot (span N x)), 1)⁻¹, mul_mem m (inv_mem ((mem _).2 fun _ _ => Algebra.commute_algebraMap_right ..))⟩, by
    have pos := abs_pos.2 x.1.det_ne_zero
    rw [Prod.fst_mul, Prod.fst_inv, Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv, val]
    simp [← Real.exp_nat_mul, mul_div_cancel₀, NeZero.ne n, spot_span, -Real.log_abs, Real.exp_log pos, pos.ne']⟩
  obtain ⟨inside, half⟩ := @near (_, spot (span N x)) (max_lt ((dist_eq_norm ..).trans_lt (close.trans_lt (half_lt_self pη))) (by simpa))
  refine ⟨l, (h l).1.1.1⁻¹ * (x.1 * (t (spot (span N x)))⁻¹) * t (spot (span N x)),
    early.trans (pow_le_pow_left₀ (mul_pos two_pos (size_pos _)).le ?_ _), inside, congrArg QuotientGroup.mk (Prod.ext ?_ (cell.trans ?_))⟩
  · have two : size (t (spot (span N x)))⁻¹ ≤ 2 := by simpa only [size, inv_inv, max_comm] using size_le (mem_closedBall_iff_norm.1 half)
    have := size_pos x.1
    grw [Prod.fst_mul, size_mul, Prod.fst_inv, two]; linarith
  · show (h l).1.1.1 * _ = x.1; simp [mul_assoc]
  · show Matrix.GeneralLinearGroup.map _ (x.2 * 1⁻¹) = _; rw [inv_one, mul_one]; rfl

def IsRapid (f : Lattices n N → ℝ) : Prop := ∀ d : ℕ, ∃ C ≥ 0, ∀ x ∈ frames n, ∃ y ∈ frames n, span N y = span N x ∧ ∃ F : Label n → ℝ,
  ContDiff ℝ 2 F ∧ Two F std (C / size y.1 ^ d) ∧ ∀ᶠ a in 𝓝 std, ∀ g, (g, 1) ∈ frames n → columns g.1 = a → f (span N ((g, 1) * x)) = F a

variable (n N) in
set_option maxHeartbeats 800000 in
theorem exists_parts {δ : ℝ} (pδ : 0 < δ) : ∃ η > 0, ∀ f : Lattices n N → ℝ, IsRapid f → (∀ z, f z ≠ 0 → |spot z| < η) →
    ∃ π : Parts n δ, ∀ x ∈ frames n, HasSum (fun i => π.c i * push (mark N (π.h i).1) (π.w i) (span N x)) (f (span N x)) := by
  obtain ⟨π, idem, mem⟩ := exists_projection n
  have back : Tendsto columnsL.symm (𝓝 (std (n := n))) (𝓝 1) := columns_one (n := n) ▸ columnsL.symm.continuous.tendsto _
  have good := back.comp (π.continuous.tendsto' std std (columns_one (n := n) ▸ (mem 1).1 (one_mem _)))
  have unit {y} (g : GL (Fin n) ℝ) (e : π y = columns g.1) : ∀ᶠ y in 𝓝 y, ∃ g : GL (Fin n) ℝ, π y = columns g.1 :=
    ((columnsL.symm.continuous.comp π.continuous).continuousAt.eventually (Units.isOpen.mem_nhds ⟨g, congrArg columnsL.symm e.symm⟩)).mono
      fun _ => .imp fun _ e => congrArg columns e.symm
  have bump {O} (o : O ∈ 𝓝 (std (n := n))) : ∃ b : ContDiffBump (std (n := n)), tsupport b ⊆ O :=
    let ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 o; ⟨⟨_, r, half_pos p, half_lt_self p⟩, by rwa [ContDiffBump.tsupport_eq]⟩
  obtain ⟨β, outer⟩ := bump ((unit 1 (columns_one (n := n) ▸ (mem 1).1 (one_mem _) : π std = columns 1)).and ((good.eventually (Metric.closedBall_mem_nhds _ (inv_pos.2 two_pos))).and
    (Tendsto.eventually_le_const (f := fun y : Label n => n * dist y std) pδ (Continuous.tendsto' (by fun_prop) _ _ (by simp)) |>.and (back.eventually (eventually_linear n N)))))
  obtain ⟨w, inner⟩ := bump (β.eventuallyEq_one.and (back.eventually (Metric.closedBall_mem_nhds _ (by simp : (0 : ℝ) < 5⁻¹))))
  replace inner {y} (ne : w y ≠ 0) := inner (subset_tsupport _ ne)
  obtain ⟨η, pη, h, M, le, cover⟩ := exists_cover N ((columnsL.continuous.tendsto' 1 _ (columns_one (n := n))).eventually w.eventuallyEq_one)
  obtain ⟨⟨_, -, gw⟩, b, pb, gβ⟩ := And.intro (exists_gentle w.contDiff w.hasCompactSupport) (exists_gentle β.contDiff β.hasCompactSupport)
  obtain ⟨j, χ, gχ, supp, sum⟩ := Narrow.exists_cutoffs (w := w) (fun _ ne => mem_closedBall_iff_norm.1 (inner ne).2) gw w.nonneg' (fun i => mark N (h i).1) le
  refine ⟨η, pη, fun f rapid narrow => ?_⟩
  obtain ⟨A, pA, lA⟩ := (columnsL (n := n)).toContinuousLinearMap.bound
  obtain ⟨B, pB, lB⟩ := ((columnsL (n := n)).symm.toContinuousLinearMap ∘L π).bound
  let v i y := f (span N ((h i).1.1 * (frame (π y), 1))) * (χ i (π y) * β y)
  obtain ⟨c, normal, fast⟩ := exists_normal (v := v) (a := 4 + j) fun q => by
    obtain ⟨C, pC, rapid⟩ := rapid (M * q)
    use 4 * (C * (2 * 4 ^ M) ^ q * (1 + 2 * A * B) ^ 2) * (4 * (1 + ‖π‖) ^ 2 * b)
    intro i
    suffices ∀ y ∈ tsupport β, ∃ u, v i =ᶠ[𝓝 y] u ∧ ContDiff ℝ 2 u ∧ (v i y ≠ 0 → Two u y
        (4 * (C * (2 * 4 ^ M) ^ q / (i + 2) ^ q * ((1 + 2 * A * B) * (i + 2) ^ 2) ^ 2) * (4 * ((i + 2) ^ j * (1 + ‖π‖) ^ 2) * b))) by
      refine (isGentle_of_support (contDiff_iff_contDiffAt.2 fun y => ?_) (by positivity) fun y ne =>
        let ⟨_, e, _, t⟩ := this y (subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul ne))); (t ne).congr e).mono (le_of_eq (by field_simp; ring))
      by_cases m : y ∈ tsupport β
      · obtain ⟨_, e, s, -⟩ := this y m; exact s.contDiffAt.congr_of_eventuallyEq e
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun y z => by simp [v, z])
    intro y m
    obtain ⟨⟨g, eg⟩, half, -⟩ := outer m
    have linear {y g} (e : π y = columns g.1) : (h i).1.1 * (g, 1) ∈ frames n := mul_mem (h i).1.2 ((mem g).2 (e ▸ idem y))
    obtain ⟨x, mx, same, F, smooth, two, eq⟩ := rapid _ (linear eg)
    let L : Label n →L[ℝ] Label n := columnsL.toContinuousLinearMap ∘L
      ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (h i).1.1.1.1 ((h i).1.1.1 * g)⁻¹.1 ∘L columnsL.symm.toContinuousLinearMap ∘L π
    have eL {y} {k : GL (Fin n) ℝ} (e : π y = columns k.1) : L y = columns ((h i).1.1.1 * k * ((h i).1.1.1 * g)⁻¹).1 := by
      show columns ((h i).1.1.1.1 * columnsL.symm (π y) * ((h i).1.1.1 * g)⁻¹.1) = _
      rw [e]; rfl
    have centre : L y = std := by rw [eL eg, mul_inv_cancel]; exact columns_one
    have big := max_le_iff.1 ((le i).trans (by simp : (i + 1 : ℝ) ≤ i + 2))
    refine ⟨fun y => F (L y) * (χ i (π y) * β y), ?_, (smooth.comp L.contDiff).mul (((gχ i).1.comp π.contDiff).mul gβ.1), fun ne =>
      two_mul (smooth.comp L.contDiff) (((gχ i).1.comp π.contDiff).mul gβ.1) (two_comp smooth (fun k l => centre ▸ (two k l).trans ?_)
        (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])))
        (L.opNorm_le_bound (by positivity) fun t => (lA _).trans ?_))
      (two_mul ((gχ i).1.comp π.contDiff) gβ.1 (two_comp (gχ i).1 ((gχ i).two _) (by simp) (by simp)) (gβ.two y))⟩
    · filter_upwards [unit g eg, (L.continuous.tendsto' _ _ centre).eventually eq] with t ⟨k, ek⟩ eq
      rw [← eq _ (real_mem (mul_mem (linear ek) (inv_mem (linear eg)))) (eL ek).symm]
      simp only [v, ek, frame_columns]; congr 3; ext1 <;> simp [mul_assoc]
    · simp only [v, eg, frame_columns, mul_ne_zero_iff] at ne
      obtain ⟨l, k, early, one, e⟩ := cover x mx (narrow _ (same ▸ ne.1))
      have : (i + 2 : ℝ) ≤ 2 * (4 * size x.1) ^ M := by
        linarith [Nat.cast_le (α := ℝ).2 ((sum l k one).1 i g ne.2.1 (by rw [e, same, about_mark])), l.cast_nonneg (α := ℝ)]
      have _ := size_pos x.1
      grw [this]; apply le_of_eq; simp only [mul_pow, pow_mul]; field_simp
    have small : ‖g⁻¹.1‖ ≤ 2 := (max_le_iff.1 (size_le (g := g) (by rw [Function.comp, eg] at half; exact mem_closedBall_iff_norm.1 half))).2
    refine (mul_le_mul_of_nonneg_left (norm_mul_le_of_le (norm_mul_le_of_le big.1 (lB t)) (norm_mul_le_of_le small big.2)) pA.le).trans ?_
    linarith [show 0 ≤ (i + 2) ^ 2 * ‖t‖ by positivity]
  refine ⟨⟨h, c, _, le, fun i => (normal i).1, fun i y ne =>
    (outer (subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul ne))))).2.2.1, fast⟩, fun x m => ?_⟩
  have term i : c i * push (mark N (h i).1) ((c i)⁻¹ • v i) (span N x) = f (span N x) * push (mark N (h i).1) (χ i) (span N x) := by
    simp only [push, ← tsum_mul_left]
    refine tsum_congr fun ⟨g, e⟩ => ((normal i).2 _).trans ?_
    have one (ne : χ i (columns g.1) ≠ 0) : β (columns g.1) = 1 := (inner (supp _ _ ne)).1
    by_cases z : β (columns g.1) = 0
    · simp [v, z, not_imp_comm.1 one (by simp [z])]
    simp only [v, (mem g).1 ((outer (subset_tsupport _ z)).2.2.2 g rfl _ (h i).1.2 x m e), frame_columns, ← about_mark, e]
    clear * - one; grind
  simp only [term]
  by_cases z : f (span N x) = 0
  · simp [z]
  obtain ⟨l, g, -, one, e⟩ := cover x m (narrow _ z)
  simpa [e] using (sum l g one).2.mul_left (f (span N x))

end FormsAsCovers.Near.Copy
