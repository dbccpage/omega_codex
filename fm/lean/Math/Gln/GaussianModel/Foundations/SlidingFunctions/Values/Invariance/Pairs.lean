import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Invariance.FormulaRank
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.BoundedMarking

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Marks (Term Kind midTerm shares)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {M h P ξ : ℝ} {N : ℕ} {y : L.SubspaceFlag}

structure Tests (A : Stage D Z) (M : ℝ) (N : ℕ) (y : L.SubspaceFlag) : Prop extends Sizes M N where
  levels : A.HasLevels
  b_le : A.b ≤ M
  small : A.ε ≤ ((N : ℝ) ^ 34)⁻¹
  neutral : y.In (Neutral ·)
  lies : y.In (On A.S ·)
  mean_eq : y.mean = 0
  testLawSupportedInIcc : y.LawSupportedIn (Icc (-M) M)

theorem twist (a : A.Allows h ξ P) (N τ z) : A.Matches h z P (A.K (part N τ * h) z) fun ω => twistAt _ _ (part N τ * D.thick h (Z.pos z - A.t) ω) := by
  convert a.twist (part_mem N τ a.pos.le) z using 3; simp [PrimeDivisors.thick, mul_assoc]

namespace Tests
variable (s : Tests A M N y)
include s

theorem le_R (n : ℕ) (l : n < 34 := by norm_num) : 288 * (N : ℝ) ^ n ≤ A.R :=
  (s.gap n 34 l).trans ((inv_le_inv₀ A.R_pos (pow_pos s.pos' _)).1 (A.inv_le.trans s.small))

theorem low : A.R⁻¹ ≤ M⁻¹ := inv_anti₀ s.pos (by linarith [s.le_R 1, s.le', s.pos])

theorem thick (m : h ∈ Icc M⁻¹ M) : 2 * N * h ∈ Icc A.R⁻¹ (A.R / 2) :=
  ⟨by nlinarith [s.low, m.1, inv_pos.2 s.pos, s.big], by grw [m.2, s.le']; linarith [s.le_R 2, s.gap 0 2]⟩

theorem size {i} (m : i ∈ pairs N) : letI n := (midTerm i).size
    n ≤ A.R ∧ 0 ≤ n * A.ε ∧ n * A.ε ≤ n ^ 2 * A.ε ∧ 288 * (n ^ 2 * A.ε) ≤ ((N : ℝ) ^ 11)⁻¹ := by
  have := s.pos'; have := A.ε_pos; have := (midTerm i).one_le_size
  exact ⟨by linarith [s.size_le m, s.le_R 11], by positivity, by gcongr; exact le_self_pow₀ this two_ne_zero,
    by grw [s.size_le m, s.small]; field_simp; exact s.big⟩

theorem lawSupportedIn_Y (z) : (A.Y z).LawSupportedIn (Icc (-M) M) := (A.cellLawSupportedInIcc z).mono (Icc_subset_Icc (neg_le_neg s.b_le) s.b_le)

theorem grid : ∃ (τ r : ℕ → ℝ) (X : ℕ → L.Sub Unit), IsGrid N τ ∧ ∀ k, A.Level (τ k) (r k) (X k) :=
  s.levels.grid (s.small.trans (inv_anti₀ (pow_pos s.pos' _) (by linarith [s.gap 3 34, s.gap 0 3]))) _

theorem pairing : ∃ a, ∀ ξ, A.R ^ 20 ≤ exp ξ → Nearly (onBand Z ξ) M⁻¹ fun z => |pair (A.Y z) y - a| ≤ 2 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  let B : Square A := ⟨A.R, ⟨Square.thin.2, le_rfl⟩, τ, r, 0, X, fun k => y (τ k), x, fun _ => s.neutral _, fun _ => s.lies _, fun _ => ⟨le_rfl, A.R_pos.le⟩⟩
  choose a k using fun i : ℕ × ℕ => B.exists_share (.inf (.leaf (.lower, i.1)) (.leaf (.test, i.2)))
  have e : 288 * A.ε ≤ ((N : ℝ) ^ 11)⁻¹ := by have := s.pos'; grw [s.small]; field_simp; linarith [s.gap 0 23]
  have := A.ε_pos
  refine ⟨total N a - 4 * N ^ 2, fun ξ f => (s.all fun i _ => (k i ξ ((A.pow_le 10 20).trans f)).le (by simp; linarith)).imp fun z l => ?_⟩
  have u := s.total_sub (a := fun i => rk (A.Y z (τ i.1) ⊓ y (τ i.2))) (b := a) fun i m => by
    specialize l i m
    simp only [shares_eq, Term.eval, Term.size, Square.onCell, inputs, B] at l
    rw [← Marks.inf_sup_indep ⟨_, A.on_Y .., A.on_K ..⟩ ⟨_, s.lies _, A.on_K ..⟩, share_sup_self,
      A.share_on A.R_pos le_rfl ((On _).inf (A.on_Y ..) (s.lies _))] at l
    linarith
  have v := s.read_pair g (s.lawSupportedIn_Y z) (A.mean_Y z) s.testLawSupportedInIcc s.mean_eq
  rw [abs_le] at u v ⊢; constructor <;> linarith

theorem combine_le {x : ℝ} {a b : ℕ × ℕ → ℝ} (u : |x - combine N a| ≤ 2 * M⁻¹) (k : ∀ i ∈ pairs N, |a i - b i| ≤ ((N : ℝ) ^ 11)⁻¹) :
    |x - combine N b| ≤ 3 * M⁻¹ := by
  have v := s.total_sub k; unfold combine at *; rw [abs_le] at u v ⊢; constructor <;> linarith

theorem midpoint (m : h ∈ Icc M⁻¹ M) : ∃ a, ∀ ξ P, A.R ^ 20 ≤ exp ξ → A.R ^ 20 ≤ exp P → Nearly (onBand Z ξ) M⁻¹ fun z => Nearly (window D 1 P) M⁻¹ fun ω =>
    |midRampPairing ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω)) y - a| ≤ 3 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  have p := (inv_pos.2 s.pos).trans_le m.1; have t := s.thick m
  let B : Square A := ⟨2 * N * h, ⟨t.1, by linarith [t.2, A.big]⟩, τ, r, _, X, fun k => y (τ k), x, fun _ => s.neutral _, fun _ => s.lies _,
    fun k => part_mem N (τ k) (by positivity)⟩
  choose a k using fun i => B.exists_share (midTerm i)
  refine ⟨combine N a, fun ξ P f f' => ?_⟩
  have w : A.Allows (2 * N * h) ξ P := ⟨t, Square.thin.2.trans ((A.le_pow 20).trans f), f'⟩
  let U (z ω) : _ → A.Red (2 * N * h) z ω := inputs (fun k => redAt _ _ (A.Y z (τ k))) (fun k => redAt _ _ (A.Y (z * A.C.frob ω) (τ k)))
    (fun k => redAt _ _ (y (τ k))) fun k => twistAt _ _ (part N (τ k) * D.thick (2 * N * h) (Z.pos z - A.t) ω)
  have rows (i) : Nearly (onBand Z ξ) (5 * A.ε) fun z => A.Matches (2 * N * h) z P (B.onCell z i) (U z · i) := by
    have e : 0 ≤ 5 * A.ε := by linarith [A.ε_pos]
    obtain ⟨_ | _ | _ | _, k⟩ := i
    · exact .of_forall (w.average · _) e
    · exact ((x k).matches w).mono_ae le_rfl (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m l => by
        simpa [U, B, Square.onCell] using l (A.mem_free (by grw [← m.1, ← f]; exact A.le_pow 20)) 1 (one_mem _))
    · exact .of_forall (w.constant (s.lies _) (s.neutral _)) e
    · exact .of_forall (twist w _ _) e
  refine (s.all (Q := fun i z => Nearly (window D 1 P) ((N : ℝ) ^ 11)⁻¹ fun ω => |rk ((midTerm i).eval (U z ω)) - a i| ≤ ((N : ℝ) ^ 11)⁻¹) fun i m => ?_).imp
    fun z l => (s.all l).mono_ae le_rfl (Marks.ae_lies.mono fun ω o => s.combine_le (s.read_mid g (s.lawSupportedIn_Y _) (A.mean_Y _) (s.lawSupportedIn_Y _) (A.mean_Y _)
      s.testLawSupportedInIcc s.mean_eq _ (Marks.thick_pos o p _) (by simp [PrimeDivisors.thick, mul_assoc])))
  obtain ⟨n, _, _, _⟩ := s.size m
  exact ((k i ξ ((A.pow_le 10 20).trans f)).and (nearly_all rows (midTerm i))).mono_ae (by linarith) (w.ae.mono fun z w l =>
    (same w l.2 n).mono (by linarith) fun ω u => (abs_sub_le ..).trans ((add_le_add ((abs_sub_comm ..).trans_le u) l.1).trans (by linarith)))

theorem responds (m : h ∈ Icc M⁻¹ M) (low : M⁻¹ ≤ exp ξ) : ∃ a : Z → ℝ, ∀ P, A.R ^ 20 ≤ exp P → Nearly (onBand Z ξ) M⁻¹ fun z => Z.pos z ∈ A.free →
    Nearly (window D 1 P) M⁻¹ fun ω => |midRampPairing ω.2 (D.thick h (Z.pos z - A.t) ω) y y (A.Y (z * A.C.frob ω)) - a z| ≤ 3 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  have p := (inv_pos.2 s.pos).trans_le m.1
  let V (z) := inputs (fun k => y (τ k)) (fun k => y (τ k)) X fun k => A.K (part N (τ k) * (2 * N * h)) z
  refine ⟨fun z => combine N fun i => shares (A.K (2 * N * h) z) (V z) (midTerm i), fun P f => ?_⟩
  have w : A.Allows (2 * N * h) ξ P := ⟨s.thick m, s.low.trans low, f⟩
  let U (z ω) : _ → A.Red (2 * N * h) z ω := inputs (fun k => redAt _ _ (y (τ k))) (fun k => redAt _ _ (y (τ k)))
    (fun k => redAt _ _ (A.Y (z * A.C.frob ω) (τ k))) fun k => twistAt _ _ (part N (τ k) * D.thick (2 * N * h) (Z.pos z - A.t) ω)
  have rows (i) : Nearly (onBand Z ξ) (5 * A.ε) fun z => Z.pos z ∈ A.free → A.Matches (2 * N * h) z P (V z i) (U z · i) := by
    have e : 0 ≤ 5 * A.ε := by linarith [A.ε_pos]
    obtain ⟨_ | _ | _ | _, k⟩ := i
    iterate 2 exact .of_forall (fun z _ => w.constant (s.lies _) (s.neutral _) z) e
    · exact ((x k).matches w).imp fun z l m => by simpa [U, V] using l m 1 (one_mem _)
    · exact .of_forall (fun z _ => twist w _ _ z) e
  refine (s.all fun i m => (nearly_all rows (midTerm i)).le (by linarith [s.size m])).mono_ae le_rfl (w.ae.mono fun z w l free => ?_)
  exact (s.all fun i m => (same w ((l i m).imp fun _ k => k free) (s.size m).1).le (by linarith [s.size m])).mono_ae le_rfl (Marks.ae_lies.mono fun ω o k =>
    s.combine_le (s.read_mid (b := D.thick (2 * N * h) (Z.pos z - A.t) ω) g s.testLawSupportedInIcc s.mean_eq s.testLawSupportedInIcc s.mean_eq (s.lawSupportedIn_Y _) (A.mean_Y _) _
      (Marks.thick_pos o p _) (by simp [PrimeDivisors.thick, mul_assoc])) fun i m => (abs_sub_comm ..).trans_le ((k i m).trans (by linarith [s.size m])))

end Tests

theorem exists_clamp (a : ℝ) {B : ℝ} (p : 0 ≤ B) : ∃ c, |c| ≤ B ∧ ∀ x, |x| ≤ B → |x - c| ≤ |x - a| ∧ |x - c| ≤ 2 * B := ⟨max (-B) (min a B), by grind⟩

variable (T : Tower D Z) [Averaging L]

theorem near_translates {Z' m t S} {e : ℝ} {q : Onto Z Z'} {A} (h : Models T m t (e ^ 3) S q A) (k : Marked m) (p : 0 < e) (f : A.R ≤ exp P) (ξ) :
    Nearly (onBand Z ξ) (2 * e) fun z => Nearly (window D 1 P) e fun ω => d2 (A.Y (q z * A.C.frob ω)) (T.avg m t (z * T.θ ω)) ≤ e := by
  simpa only [h.frob, map_mul] using Nearly.translates (ξ := ξ) (η := 2 * e) (μ := window D 1 P) (ε := e ^ 2) (fun p : Nat.Primes => log p) T.measurable_θ
    measurable_fst T.pos_θ (.of_forall fun _ => h.nearly k p (by linarith) _) p (by grw [A.window_le f]; linarith)

variable [HasModels T]

theorem setup (k : ℕ) : ∀ᶠ j : ℕ in atTop, (100 : ℝ) ≤ j ∧ ∃ e ∈ Ioc (0 : ℝ) 1, 100 * j ^ 4 * e ≤ ((j : ℝ) ^ k)⁻¹ ∧ ∀ H m, T.Fine j H m →
    ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j → (∀ z, ‖T.avg m t z‖ ≤ j ^ 3) ∧
      ∃ (Z' : Flow) (q : Onto Z Z') (A M N y' S : _), Models T m t (e ^ 3) S q A ∧ Tests A M N y' ∧ j ≤ M ∧ M⁻¹ ≤ e ∧ d2 y' y ≤ e ∧
        ∀ ξ ≥ log j ^ 2, A.R ^ 20 ≤ exp ξ := by
  obtain ⟨b, h⟩ := HasModels.fine (T := T) ((k + 5) * 3)
  obtain ⟨K, h⟩ := h (b + 1) (by simp) ((b + (k + 5) * 3) * 5 * 34) (by omega)
  filter_upwards [h, eventually_cast_ge 288, eventually_log_ge (K * 20)] with j h big far
  have one : (1 : ℝ) ≤ j := by linarith
  have le (n) (l : n ≠ 0) := le_self_pow₀ one l
  refine ⟨by linarith, ((j : ℝ) ^ (k + 5))⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩, by rw [pow_add]; field_simp; linarith,
    fun H m f t y n z mo => ⟨fun z => ?_, ?_⟩⟩
  · grw [T.norm_avg_le f.marked, T.total_le (B := j) (fun ζ => (abs_of_nonneg (by simp)).trans_le ((f.moment ζ).norm_le one)) (log_natCast_nonneg j) fun ζ k => f.support (by simpa using k),
      log_le_self j.cast_nonneg]
    field_simp; nlinarith
  obtain ⟨φ, s, -, bound, mean, near⟩ := Marks.exists_truncation (M := j ^ (k + 5)) (by simp) (by linarith [le (k + 5) (by simp)]) z (mo.mono (le _ (by simp)))
  obtain ⟨S, c, o⟩ := exists_sites (y.comp φ s)
  obtain ⟨Z', q, A, a, eb, -, eε, eR, -⟩ := h H m f t S c
  have l := le (b + (k + 5) * 3) (by omega)
  refine ⟨Z', q, A, j ^ (b + (k + 5) * 3), (j ^ (b + (k + 5) * 3)) ^ 5, _, S, by rwa [inv_pow, ← pow_mul], ⟨⟨one.trans l, ?_⟩, a.levels,
    eb.trans_le (pow_le_pow_right₀ one (by omega)), by simp [eε, pow_mul], n.comp (isLat_class _) s, fun τ => On.mono (o τ) a.subset, mean,
    (lawSupportedIn_comp _ s measurableSet_Icc bound).mono ?_⟩, l, inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by omega)), near, fun ξ k => ?_⟩
  · push_cast; field_simp; linarith
  · rw [← pow_mul]; gcongr <;> omega
  · rw [eR, ← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith [log_natCast_nonneg j]

theorem pairing : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε) fun k => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  filter_upwards [setup T k] with j ⟨big, e, ⟨p, one⟩, small, h⟩ H m f t y n z mo
  obtain ⟨norm, Z', q, A, M, N, y', S, o, s, -, l, near, far⟩ := h H m f t y n z mo
  obtain ⟨a, h⟩ := s.pairing
  obtain ⟨c, -, clamp⟩ := exists_clamp a (B := j ^ 4) (by positivity)
  have ny := mo.norm_le (by linarith)
  replace clamp (z) := clamp (pair (T.avg m t z) y) (by grw [abs_pair_le, ny, norm, ← pow_succ]; simp)
  refine ⟨c, fun ξ k => (Nearly.integral_le (c := 4 * j ^ 4 * e) ((((h ξ (far ξ k)).onto q).and
    (o.nearly (e := e) f.marked p (by field_simp; exact one) ξ)).imp fun z ⟨u, v⟩ => (clamp z).1.trans ?_) (by positivity) (by positivity) fun z => (clamp z).2).trans ?_⟩
  · have x := abs_pair_sub_le (A.Y (q z)) (T.avg m t z) y'; have w := abs_pair_sub_le y' y (T.avg m t z)
    have : ‖y'‖ ≤ j ^ 4 := by nlinarith [le_of_abs_le (abs_norm_sub_le y' y), pow_le_pow_right₀ (a := (j : ℝ)) (by linarith) (show 2 ≤ 4 by simp)]
    have j4 : (j : ℝ) ^ 3 ≤ j ^ 4 := pow_le_pow_right₀ (by linarith) (by simp)
    replace x := x.trans (mul_le_mul v this (by simp) p.le); replace w := w.trans (mul_le_mul near ((norm z).trans j4) (by simp) p.le)
    have := le_mul_of_one_le_right p.le (one_le_pow₀ (a := (j : ℝ)) (n := 4) (by linarith))
    rw [Flag.pair_comm y, Flag.pair_comm y'] at w; rw [abs_le] at u x w ⊢; constructor <;> linarith
  · grw [l, probReal_univ]; linarith [show 0 ≤ j ^ 4 * e by positivity]

theorem midpoint : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε) fun k => ?_).imp
    fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  filter_upwards [setup T k] with j ⟨big, e, ⟨p, one⟩, small, all⟩ H m f t y n z mo h thick
  obtain ⟨norm, Z', q, A, M, N, y', S, o, s, jM, l, near, far⟩ := all H m f t y n z mo
  obtain ⟨a, all⟩ := s.midpoint (h := h) ⟨le_trans (by gcongr) thick.1, thick.2.trans jM⟩
  have ny := mo.norm_le (by linarith); have marked := f.marked; have pos : 0 ≤ j ^ 4 * e := by positivity
  obtain ⟨c, size, clamp⟩ := exists_clamp a (B := j ^ 4) (by positivity)
  replace clamp (v a z z') := clamp (midRampPairing v a (T.avg m t z) (T.avg m t z') y)
    ((abs_midRampPairing_le ..).trans ((mul_le_mul (b := (j : ℝ) ^ 3) (by linarith [norm z, norm z']) ny (by simp) (by positivity)).trans_eq (by ring)))
  refine ⟨c, fun ξ k P k' => ?_⟩
  have F := (A.le_pow 20).trans (far P k')
  have mean (z) : |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - c| ≤
      (∫ ω, |midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y - c| ∂window D 1 P) + e * j ^ 4 := by
    have w := (A.weight F).trans (s.small.trans ((inv_anti₀ s.pos (by linarith [s.gap 1 34, s.le', s.pos])).trans l))
    grw [← abs_integral_le_integral_abs, integral_sub (BddReal.integrable (by fun_prop)) (integrable_const _), ← size, ← w, ← abs_mul, ← abs_add_le]
    simp [sub_mul]
  refine (Nearly.integral_le (c := 20 * j ^ 4 * e) (B := 5 * j ^ 4) (((((all ξ P (far ξ k) (far P k')).onto q).and
    (o.nearly (e := e) marked p (by field_simp; exact one) ξ)).and (near_translates T o marked p F ξ)).imp fun z ⟨⟨u, v⟩, w⟩ => ?_)
    (by positivity) (by positivity) fun z => ?_).trans (by grw [l, probReal_univ]; linarith)
  · have j4 : (j : ℝ) ^ 3 ≤ j ^ 4 := pow_le_pow_right₀ (by linarith) (by simp)
    have ny' : ‖y'‖ ≤ j ^ 4 := by nlinarith [le_of_abs_le (abs_norm_sub_le y' y), pow_le_pow_right₀ (a := (j : ℝ)) (by linarith) (show 2 ≤ 4 by simp)]
    refine (mean z).trans ((add_le_add (Nearly.integral_le (c := 5 * j ^ 4 * e) ((u.and w).imp fun ω ⟨u, w⟩ => (clamp ..).1.trans ?_) (by positivity)
      (by positivity) fun _ => (clamp ..).2) le_rfl).trans (by grw [l, A.window_le F]; linarith))
    rw [q.pos_hom, o.t_eq] at u
    generalize D.thick h _ ω = d at u ⊢
    have x := (abs_midRampPairing_sub_left ω.2 d (A.Y (q z)) (A.Y (q z * A.C.frob ω)) (T.avg m t z) (T.avg m t (z * T.θ ω)) y').trans
      (mul_le_mul (by grw [rampDist_le_l2Dist, rampDist_le_l2Dist]; linarith) ny' (by simp) p.le)
    have w := (abs_midRampPairing_sub_right ω.2 d (T.avg m t z) (T.avg m t (z * T.θ ω)) y' y).trans
      (mul_le_mul (b := (j : ℝ) ^ 4) (by linarith [norm z, norm (z * T.θ ω)]) near (by simp) (by positivity))
    have := le_mul_of_one_le_right p.le (one_le_pow₀ (a := (j : ℝ)) (n := 4) (by linarith))
    rw [abs_le] at u x w ⊢; constructor <;> linarith
  · grw [mean, integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) (.of_forall fun _ => (clamp ..).2), integral_const, smul_eq_mul,
      A.window_le F, one]
    linarith

end GaussianFoundations.SlidingFunctions.Cells.Alike
