import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ReducedFlags.CommonFlag
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ThickStrips
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.BoundedMarking

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Value
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window)
open RampLaws (hat)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Tower D Z} {S : Set Site} {B G η h δ P₀ P : ℝ}

theorem abs_response_sub_le (v : L.Place) (a) {y y' z z' : L.SubspaceFlag} (p : d2 y' y ≤ η) (q : d2 z' z ≤ η) (r : ‖y‖ ≤ G) (s : ‖z'‖ ≤ G) :
    |response v a y' z' - response v a y z| ≤ 2 * (G * η) := by
  have := (d2_nonneg ..).trans p; have := y.norm_nonneg.trans r
  have u := (abs_rampPairing_sub_left v a y' y z').trans (mul_le_mul ((rampDist_le_l2Dist ..).trans p) s (by simp) ‹_›)
  have w := (abs_rampPairing_sub_right v a y z' z).trans (mul_le_mul r q (by simp) this)
  linarith [abs_sub_le (response v a y' z') (response v a y z') (response v a y z)]

theorem IsCommon.isValue {A : Stage D Z'} {q : Onto Z Z'} {Y : Z → L.SubspaceFlag} {b v z z' Λ} (c : IsCommon A b h η P₀ P v (q z) (q z') Λ)
    (frob : ∀ ω, A.C.frob ω = q (T.θ ω)) (sub : S ⊆ A.S) (a₀ : A.Allows h (-2) P₀) (a : A.Allows h (-2) P) (pη : 0 < η) (big : 4 ≤ G) (BG : B ≤ G - 2)
    (Gη : G ≤ η⁻¹) (hb : max A.b (η⁻¹ ^ 3) ≤ b) (δη : δ ≤ η) (norm : ∀ z, ‖Y z‖ ≤ G - 2) (here : d2 (A.Y (q z')) (Y z') ≤ η)
    (low : Nearly (window D 1 P₀) 0.1 fun ω => d2 (A.Y (q (z * T.θ ω))) (Y (z * T.θ ω)) ≤ η)
    (high : Nearly (window D 1 P) 0.1 fun ω => d2 (A.Y (q (z' * T.θ ω))) (Y (z' * T.θ ω)) ≤ η) {ε} (l : 10 * (G * η) ≤ ε) :
    T.IsValue Y S B G (h / η) δ ε A.t P₀ P v z z' Λ := by
  have ph := a.pos
  have ηG : η ≤ G * η := by nlinarith
  have one : η ≤ 1 := (one_le_inv₀ pη).1 (by linarith)
  have bound {y y' : L.SubspaceFlag} (d : d2 y' y ≤ η) (n : ‖y‖ ≤ G - 2) : ‖y'‖ + η ≤ G ∧ ‖y'‖ ≤ G ∧ ‖y‖ ≤ G := by
    and_intros <;> linarith [le_of_abs_le (abs_norm_sub_le y' y)]
  have cut {y : L.SubspaceFlag} (k : IsConstant S B y) : ∃ y', IsTest A.S b y' ∧ d2 y' y ≤ η ∧ ‖y'‖ ≤ G ∧ ‖y‖ ≤ G := by
    obtain ⟨φ, f, -, s, m, d⟩ := Marks.exists_truncation (by simp) (big.trans Gη) k.mean_eq (k.moment.mono (by linarith))
    rw [inv_inv] at d
    exact ⟨_, ⟨k.neutral.comp (isLat_class _) f, fun t => On.mono (k.on.comp (isLat_class _) f t) sub, m,
      (lawSupportedIn_comp _ f measurableSet_Icc s).mono (by gcongr <;> exact le_of_max_le_right hb)⟩, d, (bound d ((k.moment.mono BG).norm_le (by linarith))).2⟩
  have find {P} {Q R : PrimePlace L → Prop} (a : A.Allows h (-2) P) (u : Nearly (window D 1 P) (0.1 + 0.1) Q) (w : window D 1 P {ω | R ω} ≤ 2⁻¹) :
      ∃ ω, (Q ω ∧ ¬R ω) ∧ LiesOver D ω.1 ω.2 :=
    ((u.and ((Nearly.iff_le (ε := 2⁻¹) (by simp)).2 (by simpa [ENNReal.ofReal_inv_of_pos] using w))).and (.of_ae Marks.ae_lies le_rfl)).exists
      (by linarith [(abs_le.1 (A.weight a.far')).1, A.small])
  have ramps {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) (ξ) := ramps_le ω.2 (Marks.thick_pos o ph ξ) (Marks.thick_pos o (div_pos ph pη) ξ)
  have ratio {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) (ξ) : D.thick h ξ ω / D.thick (h / η) ξ ω = η := by
    have := Marks.thick_pos o one_pos ξ; rw [thick_eq h, thick_eq (h / η)]; field_simp
  have close {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) {ξ} {y y' w w' : L.SubspaceFlag} (i : d2 y' y ≤ η) (j : d2 w' w ≤ η) (k : ¬δ < rampDist ω.2 (D.thick (h / η) ξ ω) w y) :
      d2 (hat ω.2 (D.thick h ξ ω) y') (hat _ _ w') + η ≤ 5 * η := by
    have t := rampDist_triangle ω.2 (D.thick (h / η) ξ ω); have s := rampDist_le_l2Dist ω.2 (D.thick (h / η) ξ ω)
    rw [rampDist_comm] at k
    linarith [(ramps o ξ y' w').2, ratio o ξ, t y' y w', t y w w', s y' y, s w w', d2_comm w w']
  have pairing : IsPairing G Λ := by
    obtain ⟨ω, ⟨⟨i, j⟩, -⟩, -⟩ := find (R := fun _ => False) a (c.pairing.and high) (by simp)
    exact pairing_mono i (by simpa [frob] using (bound j (norm _)).1)
  have lip {y y' : L.SubspaceFlag} (n : y.In (Neutral ·)) (n' : y'.In (Neutral ·)) (d : d2 y' y ≤ η) : Λ y' - Λ y ≤ G * η ∧ Λ y - Λ y' ≤ G * η :=
    ⟨by grw [pairing.lipschitz n' n, d], by grw [pairing.lipschitz n n', d2_comm, d]⟩
  refine ⟨pairing, fun {y r} k w => ?_, fun {y γ} k g w => ?_, fun {y} k w => ?_⟩ <;> obtain ⟨y', t, d, n', n⟩ := cut k <;> have e := lip k.neutral t.neutral d
  · obtain ⟨ω, ⟨⟨i, j⟩, w⟩, o⟩ := find a₀ ((c.holds t).and low) w
    have x := (ramps o (Z.pos z - A.t) y' (A.Y (q (z * T.θ ω)))).1
    grw [ratio o, (bound j (norm _)).2.1] at x
    rw [frob, ← map_mul, q.pos_hom] at i
    linarith [abs_le.1 (abs_response_sub_le ω.2 (D.thick (h / η) (Z.pos z - A.t) ω) d j n (bound j (norm _)).2.1)]
  · obtain ⟨ω, ⟨⟨i, j⟩, w⟩, o⟩ := find a ((c.fixed t (On.mono g sub)).and high) w
    rw [frob, ← map_mul, q.pos_hom] at i; rw [← rampDist_aut _ _ γ⁻¹, inv_smul_smul] at w
    replace i := abs_le.1 (i.trans (mul_le_mul (close o (by simpa using j) j w) n' (by simp) (by positivity)))
    have := lip (y := γ • y) (y' := γ • y') (fun s => by simpa using k.neutral s) (fun s => by simpa using t.neutral s) (by simpa)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨s, ps, u⟩ := c.value t
    obtain ⟨ω, ⟨⟨i, j⟩, w⟩, o⟩ := find a (u.and high) w
    rw [frob, ← map_mul, q.pos_hom] at i
    replace i := i.trans (mul_le_mul (close o j here w) n' (by simp) (by positivity))
    replace hb := le_of_max_le_left hb
    filter_upwards [eventually_le_rampPairing_of_small_defect v ps (A.b_pos.trans_le hb) pη ((A.cellLawSupportedInIcc (q z')).mono (by gcongr)) t.isTestLawSupportedInIcc] with x f
    linarith [abs_le.1 (abs_response_sub_le v x here d (bound here (norm _)).2.2 n')]

variable (T) in
theorem thick [HasModels T] [Averaging L] (B : ℝ) : ∃ C, ∀ ε > 0, ∃ h > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H →
    IsMarking B (1 / 2) m → T.Steady U H δ m → ∀ S : Set Site, S.Countable → ∀ (t) (p : Nat.Primes), inertia p ≤ H →
    (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) → ∀ᵐ v ∂placesOver D p, ∀ k : ℕ, log j ^ 2 ≤ k * log p → ∀ P₀ ≥ log j ^ 2, ∀ P ≥ log j ^ 2,
      volume {z ∈ unitBand Z (-2) | ¬∃ Λ, T.IsValue (T.avg m t) S B C h δ ε t P₀ P v z (z * T.θ (p, v) ^ k) Λ} ≤ .ofReal ε := by
  obtain ⟨G, big, BG, BG'⟩ := ((eventually_ge_atTop (4 : ℝ)).and ((eventually_ge_atTop (B + 2)).and (eventually_ge_atTop (4096 * B + 2)))).exists
  refine ⟨G, fun ε pε => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_between (show 0 < min G⁻¹ (ε / (10 * G)) by positivity)
  rw [lt_min_iff, lt_inv_comm₀ pη (by positivity), lt_div_iff₀ (by positivity)] at small
  obtain ⟨b, δ, pδ, models⟩ := HasModels.steady (T := T) B (η * (η / 20)) (by positivity)
  obtain ⟨n, one, fine⟩ := ((eventually_cast_ge 1).and (eventually_cast_ge (304 * max (b : ℝ) (η⁻¹ ^ 3) ^ 2 / η ^ 2))).exists
  obtain ⟨κ, pκ, eκ⟩ : ∃ κ > 0, 10 * n * κ = η := ⟨η / (10 * n), by positivity, by field_simp⟩
  obtain ⟨w, wb, wide⟩ := ((eventually_ge_atTop (4 * b)).and (eventually_cast_ge (6 * b / κ))).exists
  obtain ⟨h, h₁, thick⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (w / κ ^ 2))).exists
  refine ⟨h / η, by positivity, min δ η, by positivity, fun U u => ?_⟩
  obtain ⟨K, pK, models⟩ := models w wb (min (1 / 10000) (min κ (1000 * n ^ 3 : ℝ)⁻¹)) ⟨by positivity, min_le_left ..⟩ U u
  filter_upwards [models, eventually_cast_ge (2 * h), eventually_cast_ge (exp 2), eventually_log_ge (K * 20)] with j models jh je jK H m tame marking
    ⟨e, e₁, e₂, e₃⟩ S cS t p good fixed
  obtain ⟨Z', q, A, M, eb, ew, eε, eR, -, mem⟩ := models H m tame marking ⟨e, e₁, e₂.trans (min_le_left ..), e₃⟩ t S p cS
  filter_upwards [A.ae_at (mem good fixed)] with v o k _ P₀ f₀ P f
  have jR : j ≤ A.R := eR ▸ le_self_pow₀ (by linarith) pK.ne'
  have allows {P} (f : log j ^ 2 ≤ P) : A.Allows h (-2) P := ⟨⟨by linarith [A.inv_le, A.small], by linarith⟩, by grw [exp_neg, ← jR, ← je]; linarith, by
    rw [← log_le_iff_le_exp (pow_pos A.R_pos _), eR, log_pow, log_pow]; push_cast; nlinarith [log_natCast_nonneg j]⟩
  have η₁ : η ≤ 1 := (one_le_inv₀ pη).1 (by linarith)
  have near := M.nearly marking.marked pη le_rfl
  have moved {P} (f : log j ^ 2 ≤ P) (ξ) := Nearly.translates (μ := window D 1 P) (ξ := ξ) (c := 0.1) (η := η) (fun p : Nat.Primes => log p) T.measurable_θ
    measurable_fst T.pos_θ (.of_forall fun _ => near _) (by norm_num) (by grw [A.window_le (allows f).far']; linarith)
  have c := (common (b := max (b : ℝ) (η⁻¹ ^ 3)) (κ := κ) M.levels o (by simp [eb]) one ⟨pη.le, η₁⟩
    (by rwa [← mul_div_assoc, div_le_comm₀ (by positivity) (by positivity)]) (by simp [eε]) (by simp [eε])
    (by field_simp; nlinarith) (by rwa [eb, ew, ← div_le_iff₀' pκ]) (by rwa [ew, ← div_le_iff₀' (by positivity)]) (allows f₀) (allows f) k).onto q
  have all := ((c.and (moved f₀ _)).and (.mul (T.θ (p, v) ^ k) ((moved f _).and (near _)))).le (η := ε) (by nlinarith)
  rw [Nearly.iff_le pε.le, Measure.restrict_apply' (band_measurableSet ..)] at all
  refine all.trans' (measure_mono fun z bad => ⟨fun ⟨⟨⟨Λ, c⟩, low⟩, high, here⟩ => bad.2 ⟨Λ, ?_⟩, bad.1⟩)
  rw [M.frob, ← map_pow, ← map_mul] at c
  simpa only [M.t_eq] using c.isValue (Y := T.avg m t) (B := B) M.frob M.subset (allows f₀) (allows f) pη big (by linarith) small.1.le (by rw [eb]) (min_le_right δ η)
    (fun z => ((T.momentLE_avg marking t z).mono (by linarith)).norm_le (by linarith)) here low high (ε := ε) (by linarith)

end GaussianFoundations.SlidingFunctions.Cells.Value
