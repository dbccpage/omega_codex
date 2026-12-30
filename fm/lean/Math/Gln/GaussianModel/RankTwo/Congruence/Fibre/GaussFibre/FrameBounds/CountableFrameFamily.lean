import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.CountableBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoxCovers

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

structure IsGround (a : Fin 2 → ℝ) (ε : ℝ) (t : Finset (Sys Ω)) (X : Sys Ω) (κ : ℝ) : Prop where
  pos : 0 < κ
  alg : S.spanning.Alg X
  tilt (i) : ∀ Λ ≥ 0, (S.height i).tilt X Λ ≤ a i + ε
  lower : (1 - ε) * (a 0 * a 1 * κ) < X.hull S.const (a 0 * a 1 * κ)
  upper {Z y Λ} : Z ∈ t → Z.Over S.const ⊤ → (∀ i, a i + ε ≤ y i) → 0 ≤ Λ → (X * Z).hull S.const (Λ * κ) ≤ (S.hull Z y Λ + ε * Λ) * κ

private theorem small (c : ℝ) {d : ℝ} (p : 0 < d) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ c * x ≤ d :=
  eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <| (tendsto_id.const_mul c).eventually_le_const (by simpa)

theorem exists_fine_box {a : Fin 2 → ℝ} {ε η : ℝ} (p : ∀ i, 0 < a i) (e : 0 < ε) (q : 0 < η) : ∃ v : Fin 2 → Multiset Member,
    Height.IsBox S.height (S.prod <| v ·) a η η ∧ (∀ i, Member.degree (v 0 + v 1) i ≤ a i + ε) ∧
      ∀ i, ExactFrameFilter.Raises S.variety (fun j => (Pi.single i (a i) : _ → ℝ) j + ε) ε (S.prod (v i)) := by
  obtain ⟨δ, ⟨⟨d, le⟩, fine⟩, raises⟩ := (((small 1 q).and (eventually_all.2 fun i => small (a i) q)).and
    (eventually_all.2 fun i => ExactFrameFilter.raises_pow S i (p i) e)).exists
  obtain ⟨b, ⟨⟨b0, be⟩, -, bq⟩, skew⟩ := (((small 1 e).and (small 3 q)).and (eventually_all.2 fun i => small 1 (mul_pos d (p i)))).exists
  obtain ⟨n, ⟨n0, box⟩, tiny⟩ := (((eventually_gt_atTop 0).and (S.isBox_block d)).and
    (eventually_all.2 fun i => (tendsto_const_div_atTop_nhds_zero_nat (a i)).eventually_le_const d)).exists
  simp only [one_mul] at le be skew
  refine ⟨_, (box a b η (fun i => ⟨p i, (mul_comm ..).trans_le (fine i).2⟩) b0 bq).mono le_rfl le, ?_, fun i => ?_⟩
  · simp [Fin.forall_fin_two, Member.degree_block (p _) b0 n0, add_comm b, be]
  have := p i
  have scale (j) := Member.axis_scale (i := i) (j := j) (a := a i / n) (b := b / n) (by positivity) (by positivity)
  simpa [Member.block] using raises i (.axis i (a i / n) (b / n)) n (by simpa [scale] using tiny i)
    (by grw [scale, scale, ite_eq_left rfl, ite_eq_right (by fin_cases i <;> decide), (skew i).2, mul_div_assoc]) (by rw [scale, ite_eq_left rfl]; field_simp; rfl)

theorem exists_frame_list : ∃ 𝒟 : Set (Ω.Sub Unit), 𝒟.Countable ∧
    ∀ a : Fin 2 → ℝ, (∀ i, 0 < a i) → ∀ ε ∈ Set.Ioc 0 1, ∀ t, ∃ B ∈ 𝒟, ∃ κ, IsGround S a ε t (sys ⊤ B) κ := by
  classical
  obtain ⟨𝒟, count, list⟩ := exists_base_list S
  refine ⟨𝒟, count, fun a p ε ⟨e, e1⟩ t => ?_⟩
  obtain ⟨ε, rfl⟩ : ∃ x, 4 * x = ε := ⟨ε / 4, by ring⟩
  replace e : 0 < ε := by linarith
  obtain ⟨c, c0, base⟩ := S.hasBases ε e
  obtain ⟨z, ⟨⟨z0, ze⟩, -, zc⟩, za⟩ := (((small 1 e).and (small 1 (mul_pos e c0))).and (eventually_all.2 fun i => small (5 / ε) (p i))).exists
  rw [one_mul] at ze zc
  obtain ⟨η, q, flat⟩ := Variety.IsBaseAt.near_box S.variety e (by linarith) (lt_min (mul_pos c0 z0) z0) (min_le_right ..) (max (a 0) (a 1))
  obtain ⟨v, box, deg, raises⟩ := exists_fine_box S p e q
  obtain ⟨s, s', ν, ν', κ, weight, ν0, lt, -, share, base⟩ := base z z0 ((insert 1 t).image (S.prod (v 0 + v 1) * ·))
  rw [Member.weight_add] at weight
  have w (s) := (Member.total_nonneg s).trans (Member.total_le_weight s)
  have r := (S.over_prod s).pos; have := base.pos
  have layer := ExactFrameFilter.IsSmallDegreeAlgebraic.layer (S := S) (s := s) (η := ε) ν0 (ν0.trans lt) ((mul_pos c0 r).trans_le share) <| by
    grw [show Member.weight s ≤ ε * c by linarith [w s'], mul_assoc]; gcongr; exact share
  obtain ⟨B, m, alg, tilt, near⟩ := list s (s' + (v 0 + v 1)) ν ν0 ν' (ν0.trans lt) _ rfl (layer.alg.mul (S.spanning.alg _)) ε e
  rw [S.prod_add, ← mul_assoc] at near
  refine ⟨B, m, κ, this, alg, fun i Λ l => ?_, ?_, fun {Z y Λ} m o le l => ?_⟩
  · have sum := layer.alg.rat.deg_mul (Y := S.prod (s' + (v 0 + v 1))) (S.spanning.alg _).rat i
    have := (Bases.rat_of_tilt (S.over_prod (s' + (v 0 + v 1))) fun i _ l => S.tilt_prod _ i l).2 i
    rw [Member.degree_add] at this
    linarith [tilt i Λ l, layer.deg i, deg i, w s, Member.degree_le_total s' i, Member.total_le_weight s']
  · have pos := mul_pos (p 0) (p 1)
    have lo := (abs_le.1 (flat (base.mono le_rfl (min_le_left ..) le_rfl le_rfl) box (by simp)
      (fun i => ⟨(za i).2, by fin_cases i <;> simp⟩) _ pos.le)).1
    have := (abs_le.1 (near 1 .one _ (mul_pos pos this).le)).1
    simp only [Fin.prod_univ_two, min_self, le_sub_iff_add_le, le_div_iff₀ base.pos, ← S.prod_add, S.variety_const, mul_one] at lo this
    linarith [mul_pos e (mul_pos pos base.pos)]
  have hi := base.upper (X := S.prod (v 0 + v 1) * Z) (a := fun _ => z) (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem m))
    ((S.over_prod _).mul o) (fun _ => le_rfl) l
  have one := (raises 0).hull (y := fun _ => z) (y' := ![a 0 + 2 * ε, 2 * ε]) ((S.over_prod (v 1)).mul o)
    (by simp [Fin.forall_fin_two, z0]; constructor <;> linarith) l
  have two := (raises 1).hull (y := ![a 0 + 2 * ε, 2 * ε]) (y' := y) o
    (by simp [Fin.forall_fin_two]; and_intros <;> linarith [p 0, le 0, le 1]) l
  rw [div_le_iff₀ this] at hi; rw [← mul_assoc, ← S.prod_add] at one
  have key := (abs_le.1 (near Z o _ (mul_nonneg l this.le))).2
  simp only [S.variety_const, S.variety_hull, mul_assoc] at hi one two key
  linear_combination key + hi + κ * (one + two)

end RankTwoForms.Congruence.Fibre
