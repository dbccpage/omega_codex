import Gln.GaussianModel.RankTwo.Planes.Lines.Descent
import Gln.GaussianModel.RankTwo.Planes.Codes.Count
import Gln.GaussianModel.RankTwo.Lattices.Haar

noncomputable section
namespace RankTwoForms.Planes.Lines
open GaussianFoundations Maass Lattices Filter Topology MeasureTheory
open Codes (Sums)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {h ε K : ℝ}

structure Uniform (Y : Rules W) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  sums {P l} : P.Size l → Sums W (Y.defect · P) (K * l)
  exact {V h P Q} : Modulus W V → Exact W V h P Q → Y.ex Q ≤ Y.ex P + Y.defect V P + K * h

theorem exact_translate {V P Q} (c : Exact W V h P Q) (v) : Exact W V h (P.translate v) (Q.translate v) := by
  induction c with
  | near n => exact .near (by simpa using n.translate v)
  | frobenius p i j a b c => simpa using Exact.frobenius p i j a b c
  | directions e α α' S D a b c d => exact .directions e α α' S D a b c d
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

theorem tendsto_move (C : ℝ) (B : G) : Tendsto (fun v => C * move (v * B⁻¹)) (𝓝 B) (𝓝 0) :=
  ((continuous_move.comp (continuous_mul_const B⁻¹)).const_mul C).tendsto' _ _ (by simp)

theorem near_translate (P : Problem) (B v : G) : Near (move (v * B⁻¹)) (P.translate v) (P.translate B) := by
  simpa [Problem.translate_translate] using (Near.of_move (P := P.translate B) (v * B⁻¹)).symm

theorem continuous_translate {f : Problem → ℝ} {C} (H : ∀ {h P Q}, Near h P Q → |f P - f Q| ≤ C * h) (P : Problem) : Continuous fun v => f (P.translate v) :=
  continuous_iff_continuousAt.2 fun B => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun v => H (near_translate P B v)) (tendsto_move C B))

abbrev ball (R : ℝ) : Set G := {g | size g ≤ R}

theorem integrableOn_ball {f : G → ℝ} (c : Continuous f) {R} : IntegrableOn f (ball R) := c.continuousOn.integrableOn_compact (isCompact_size_le R)

theorem Uniform.descends (u : Uniform Y K) (k : 0 < h) (R) :
    Descends W (fun P => ∫ v in ball R, Y.ex (P.translate v)) h (volume.real (ball R) * K * (2 * R + 1) * h) := by
  intro J S V P Q d z H
  have ex (P) := integrableOn_ball (R := R) (continuous_translate Y.ex_near P)
  have const (c : ℝ) := integrableOn_ball (R := R) (continuous_const (y := c))
  have df j (m : j ∈ S) : IntegrableOn (fun v => Y.defect (V j) (P.translate v)) (ball R) := integrableOn_ball <| by
    simpa [Pi.sub_def] using (continuous_translate (fun n => Y.ex_congruent (H j m).1 (.near n)) P).sub (continuous_translate Y.ex_near P)
  obtain ⟨j, m, l⟩ := exists_le_of_sum (e := fun j => ∫ v in ball R, Y.defect (V j) (P.translate v)) (ε := volume.real (ball R) * K * (2 * R) * h)
    (fun j m => (H j m).1.pos) (pos_of_mul_pos_right z.pos k.le) (by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j m => (df j m).const_mul _]
      refine (setIntegral_mono_on (integrable_finsetSum _ fun j m => (df j m).const_mul _) (const _) (isCompact_size_le R).measurableSet fun v (s : _ ≤ R) =>
        u.sums ((z.translate v).mono (l' := 2 * R * (h * ∑ j ∈ S, ddeg (V j))) (by have := z.pos; gcongr)) S V (fun j m => (H j m).1) d).trans ?_
      rw [setIntegral_const, smul_eq_mul]; exact le_of_eq (by ring))
  have := integral_mono ((ex (Q j)).sub (ex P)) ((df j m).add (const (K * h))) fun v => by
    simp only [Pi.sub_apply, Pi.add_apply]; linarith [u.exact (H j m).1 (exact_translate (H j m).2 v)]
  rw [integral_sub' (ex _) (ex _), integral_add' (df j m) (const _), setIntegral_const, smul_eq_mul] at this
  exact ⟨j, m, by linarith⟩

def Regular (Y : Rules W) (ε : ℝ) (r : Leg) (B : G) : Prop := ∀ᶠ ζ : ℕ in atTop, Y.ex ⟨B, r, 1, ζ⟩ ≤ ε

variable (W) in
theorem exists_regular (K M : ℝ) (e : 0 < ε) : ∃ R, ∀ Y : Rules W, Uniform Y K → ∃ r : Leg, r.cls = 0 ∧ (1 : ℝ) ≤ r ∧ ‖r‖ ≤ R ∧
    ∀ g, size g ≤ M → ∃ B, size B ≤ 3 ∧ Regular Y ε r B ∧ Regular Y ε r (B * g) := by
  have pos : 0 < volume.real (ball 3) := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume (x := (1 : G))
    (continuous_size.continuousAt.eventually_le_const (by norm_num))).ne' (isCompact_size_le 3).measure_ne_top
  obtain ⟨h, k, small⟩ := exists_pos_mul_lt (mul_pos pos (div_pos e four_pos)) (volume.real (ball (3 * M * 3)) * (1 + 3 * K * (2 * (3 * M * 3) + 1)))
  obtain ⟨R, down⟩ := descend W k
  refine ⟨R, fun Y u => ?_⟩
  have far : ∀ᶠ x : ℝ × ℕ in atTop.curry atTop, ∀ v, size v ≤ 3 * M * 3 → Y.ex ⟨v * upper (x.2 : Adele), .real x.1, 1, 0⟩ ≤ h := uniformly _ fun B =>
    ⟨_, (tendsto_move Y.C B).eventually_le_const (half_pos k), (tendsto_real_leg.eventually (Y.coordinate.far B (half_pos k))).mono fun r a =>
      a.mono fun ζ a v (m : _ ≤ h / 2) => by
        have b := le_of_abs_le (Y.ex_near (near_translate ⟨upper (ζ : Adele), .real r, 1, 0⟩ B v))
        specialize a 1; simp only [Problem.translate_mk, mul_one, Rules.coordinate_toRules] at a b; linarith⟩
  obtain ⟨t, far, down⟩ := ((eventually_curry_iff.1 far).and (down _ _ (u.descends k (3 * M * 3)))).exists
  obtain ⟨ζ, far, A, γ, r, cls, a, n, o, l, le⟩ := (far.and down).exists
  grw [setIntegral_mono_on (integrableOn_ball (continuous_translate Y.ex_near ⟨upper (ζ : Adele), .real t, 1, 0⟩)) (integrableOn_ball continuous_const)
    (isCompact_size_le _).measurableSet far, setIntegral_const, smul_eq_mul] at le
  let f (B : G) := Y.ex ⟨B * ofInt γ, r, 1, 0⟩
  have c (g) {R} : IntegrableOn (fun B => f (B * g)) (ball R) :=
    integrableOn_ball ((continuous_translate Y.ex_near ⟨ofInt γ, r, 1, 0⟩).comp (continuous_mul_const g))
  have mean {g} (z : size g ≤ M) : ∫ B in ball 3, f (B * g) < volume.real (ball 3) * (ε / 4) := by
    refine lt_of_le_of_lt ?_ (le.trans_lt (by linarith))
    simp only [Problem.translate_mk, ← mul_assoc]
    rw [← integral_indicator (isCompact_size_le _).measurableSet, ← integral_indicator (isCompact_size_le _).measurableSet]
    refine (integral_mono ((c g).integrable_indicator (isCompact_size_le _).measurableSet)
      (((c A).integrable_indicator (isCompact_size_le _).measurableSet).comp_mul_right (g * A⁻¹)) fun B => ?_).trans_eq (integral_mul_right_eq_self ..)
    refine Set.indicator_apply_le' (fun (m : _ ≤ (3 : ℝ)) => ?_) fun _ => Set.indicator_nonneg (fun _ _ => Y.ex_nonneg _) _
    have := size_pos A; have := size_pos g; have := this.trans_le z
    dsimp only; rw [Set.indicator_of_mem (s := ball (3 * M * 3)) (a := B * (g * A⁻¹)) (show size _ ≤ _ by grw [← mul_assoc, size_mul_le, size_inv, size_mul_le, m, z, a])]; simp [mul_assoc]
  have line {B} (z : f B ≤ ε / 2) : Regular Y ε r B := (Y.eventually_ex_le B n (Leg.coe_one.trans_le o) (half_pos e)).mono fun ζ l => by
    rw [Y.ex_eq (.upper_nat (Leg.coe_one.trans_le o) ζ), zero_add] at l; linarith
  refine ⟨r, cls, o, l, fun g z => ?_⟩
  obtain ⟨B, m, l⟩ : ∃ B ∈ ball 3, f (B * 1) + f (B * g) < ε / 2 := by
    by_contra! n
    have := setIntegral_mono_on (integrableOn_ball continuous_const) ((c 1).add (c g)) (isCompact_size_le _).measurableSet n
    rw [integral_add' (c 1) (c g), setIntegral_const, smul_eq_mul] at this
    linarith [mean z, mean (size_one.trans_le ((two_le_size g).trans z))]
  have p (B) : 0 ≤ f B := Y.ex_nonneg _
  rw [mul_one] at l
  exact ⟨B, m, line (by linarith [p (B * g)]), line (by linarith [p B])⟩

end RankTwoForms.Planes.Lines
