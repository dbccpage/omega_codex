import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Prime.DivisorIntersection
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Prime.MarkedFamilies
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Prime.Sandwich

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {θ ε r r' s K : ℝ} {p : ℕ} {R Y₀ Y₁ : ℝ → G.Sub}

theorem sandwich_steps (base : G.HasBaseCurve P) (hR : Rational P atTop R) (hp : p.Prime) (hθ : 0 < θ) (lt : r < r')
    (hK : 0 ≤ K) (below : ∀ᶠ u in atTop, Y₀ u ≤ R u ∧ SlopesGE Bundle.Sub.deg ⊥ (Y₀ u) (-(K * exp u)))
    (above : ∀ᶠ u in atTop, R u ≤ Y₁ u ∧ SlopesLE Bundle.Sub.deg (Y₁ u) ⊤ (K * exp u)) :
    Sandwich P (fun u => G.tensor.left (((Y₀ u).red ((θ * exp u) • P p)).hn.step (r' * exp u)))
      fun u => G.tensor.left (((Y₁ u).red ((θ * exp u) • P p)).hn.step (r * exp u)) := by
  obtain ⟨η, hη, rfl⟩ : ∃ η > (0 : ℝ), r' = r + 8 * (η * θ) :=
    ⟨(r' - r) / (8 * θ), div_pos (sub_pos.2 lt) (by positivity), by field_simp; ring⟩
  have gap := mul_pos hη hθ
  obtain ⟨S, hS⟩ := id base
  obtain ⟨A, B, d, C, hd, hA, hB, cross⟩ := exists_crossing hS G.dim_eq hp hη
  replace hA : Rational P atTop _ := (hA.shift (log θ)).right.germ
  replace hB : Rational P atTop _ := (hB.shift (log θ)).right.germ
  refine .cancel_inside (N := fun u => A (u + log θ)) (fun ε hε => ?_) (fun u => (cross _).1) hd
  obtain ⟨N₂, pos₂, large₂⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (θ + r + 5 * (η * θ) + C * θ + K))).exists
  obtain ⟨N₁, pos₁, large₁⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (N₂ - θ - r + C * θ + K))).exists
  obtain ⟨e, he, eε, eη⟩ := ((eventually_lt_nhds hε).and (eventually_lt_nhds gap)).exists_gt
  obtain ⟨Z, hZ, marked⟩ := exists_twice_marked (s := θ - N₂ + r + 3 * (η * θ)) (s' := θ - N₂ + r + 5 * (η * θ)) base
    (hB.sup hR.left) hA pos₁ pos₂ (by linarith) he p
  refine ⟨_, hZ.sup hA.left, ?_⟩
  filter_upwards [marked, below, above] with u ⟨δ₁, δ₂, h₁, apart, size₁, size₂, lower, upper⟩ below above
  have cross := (cross (u + log θ)).2
  rw [exp_add, exp_log hθ, mul_comm (exp u)] at cross
  have pos := exp_pos u
  have h₂ := Depth.nonneg_right apart
  rw [abs_le] at size₁ size₂
  have := mul_pos gap pos
  have := mul_lt_mul_of_pos_right eη pos
  have := mul_lt_mul_of_pos_right large₁ pos
  have := mul_lt_mul_of_pos_right large₂ pos
  constructor
  · refine le_trans ?_ ((relVal_sup_sup_le _ _ (G.tensor.left (G.tensor.right (A (u + log θ))))).trans (lower.trans eε.le))
    refine relVal_mono ?_ le_rfl
    rw [← SupHomClass.map_sup]
    exact G.tensor.left_mono (cross.le_step G.tensor.swap h₂ below.1 below.2 (by positivity) (by linarith) (by linarith))
  · rw [relVal_sup_eq_of_le (G.tensor.left_mono le_sup_right)]
    refine (relVal_mono le_rfl (G.tensor.left_mono (le_trans ?_ (sup_comm _ _).le))).trans (upper.trans eε.le)
    exact cross.step_le G.tensor.swap h₁ h₂
      (by simpa only [one_smul] using Depth.smul_inf_smul_eq_zero apart (mul_pos hθ pos).le zero_le_one)
      above.1 above.2 (by linarith) (by linarith)

theorem exists_between_bounded (base : G.HasBaseCurve P) (hR : Rational P atTop R) (hε : 0 < ε) :
    ∃ (R' : ℝ → G.Sub) (K : ℝ), Rational P atTop R' ∧ 0 ≤ K ∧ ∀ᶠ u in atTop,
      (∃ Y, (Y ≤ R' u ∧ SlopesGE Bundle.Sub.deg ⊥ Y (-(K * exp u))) ∧ relVal (G.tensor.left (R u)) Y ≤ 6 * ε) ∧
      ∃ Y, (R' u ≤ Y ∧ SlopesLE Bundle.Sub.deg Y ⊤ (K * exp u)) ∧ relVal Y (G.tensor.left (R u)) ≤ 6 * ε := by
  obtain ⟨θ, hθ, inv⟩ := rational_iff.1 hR ε hε
  obtain ⟨R', hR', h⟩ := exists_of_slope (h := θ⁻¹ / ε) base hR (by positivity) hε
  obtain ⟨K, hK, eq⟩ : ∃ K > (0 : ℝ), 2 * (θ⁻¹ / ε) = K * ε := ⟨2 * (θ⁻¹ / ε) / ε, by positivity, by field_simp⟩
  refine ⟨R', K, hR', hK.le, ?_⟩
  filter_upwards [inv, h] with u inv ⟨height, dim, test⟩
  obtain ⟨T, near, hT⟩ := inv.height
  replace test := test T θ⁻¹ (by rwa [inv_mul_eq_div])
  rw [show θ⁻¹ / (θ⁻¹ / ε) = ε by field_simp] at test
  rw [dist_eq_relVal_add_relVal] at near
  rw [eq, mul_right_comm] at height
  have tri := relVal_triangle (G.tensor.left (R u)) (G.tensor.left T) (R' u)
  have diff := val_sub_val (R' u) (G.tensor.left (R u))
  simp only [Tensor.relVal_left, Tensor.val_left, G.dim_eq, mul_one] at tri diff
  have pos := mul_pos hK (exp_pos u)
  constructor
  · obtain ⟨Y, le, slopes, -, small⟩ := height.exists_slopesGE pos.le
    refine ⟨Y, ⟨le, slopes⟩, ?_⟩
    linarith [le_of_mul_le_mul_left small pos, relVal_of_ge le, relVal_triangle (G.tensor.left (R u)) (R' u) Y]
  · obtain ⟨Y, le, slopes, -, small⟩ := height.exists_slopesLE pos.le
    refine ⟨Y, ⟨le, slopes⟩, ?_⟩
    linarith [le_of_mul_le_mul_left small pos, relVal_of_ge le, relVal_triangle Y (R' u) (G.tensor.left (R u))]

theorem exists_at_prime (base : G.HasBaseCurve P) (hR : Rational P atTop R) (hp : p.Prime) (hθ : 0 < θ) (hs : 0 < s)
    (hε : 0 < ε) :
    ∃ B : ℝ → G.Sub, Rational P atTop B ∧ ∀ᶠ u in atTop, relAt P p (θ * exp u) (B u) (G.tensor.left (R u)) ≤ 2 * s + ε ∧
      ∀ (S : G.Sub) (k : ℝ), S.DegGE (-(k * exp u)) →
        s * relVal (G.tensor.left S) (B u) ≤ relAt P p (θ * exp u) S (R u) + k / (θ * log p) + ε := by
  obtain ⟨e, he, rfl⟩ : ∃ e > (0 : ℝ), ε = (7 + s) * e := ⟨ε / (7 + s), by positivity, by field_simp⟩
  have logp := log_prime_pos hp
  obtain ⟨R', K, hR', hK, h⟩ := exists_between_bounded base hR he
  obtain ⟨Y₀, h₀⟩ := (h.mono fun _ => And.left).choice
  obtain ⟨Y₁, h₁⟩ := (h.mono fun _ => And.right).choice
  obtain ⟨B, hB, between⟩ := sandwich_steps (r := -(2 * s * (θ * log p))) (r' := -(s * (θ * log p))) base hR' hp hθ
    (by linarith [mul_pos hs (mul_pos hθ logp)]) hK (h₀.mono fun _ => And.left) (h₁.mono fun _ => And.left) e he
  obtain ⟨g, hg⟩ := Sample.exists_rename_eq_left (G := G) (IndexRelabelling.even.trans IndexRelabelling.even)
  refine ⟨_, hB.map (G.rename g), ?_⟩
  filter_upwards [h₀, h₁, between] with u h₀ h₁ between
  simp only [← hg, relAt_map, Embedding.relVal_sub]
  simp only [← G.rename_rename_sub, G.left_eq, neg_mul] at h₀ h₁ between ⊢
  set ℓ := G.rename IndexRelabelling.even
  have pos := mul_pos hθ (exp_pos u)
  have hδ := depth_nonneg P p pos.le
  refine ⟨?_, fun S k hS => ?_⟩
  · have len := lengthMod_step_red_le (r := 2 * s * (θ * log p) * exp u) hδ (by positivity) (Y₁ u)
    generalize ((Y₁ u).red ((θ * exp u) • P p)).hn.step _ = Z at len between
    rw [G.dim_eq] at len
    have : relAt P p (θ * exp u) Z (Y₁ u) ≤ 2 * s := (relAt_le_iff hp pos).2 (by linarith)
    refine (relAt_le_add _ _ (ℓ.sub Z) (ℓ.sub (Y₁ u))).trans ?_
    rw [relAt_map, ℓ.relVal_sub]
    linarith [h₁.2, mul_pos hs he]
  · have len := mul_relVal_step_red_le hδ (ℓ.degGE_sub hS) (Y₀ u) (s * (θ * log p) * exp u)
    generalize ((Y₀ u).red ((θ * exp u) • P p)).hn.step _ = Z at len between
    rw [lengthMod_eq_mul_relAt] at len
    have inside : s * relVal (ℓ.sub S) Z ≤ relAt P p (θ * exp u) (ℓ.sub S) (Y₀ u) + k / (θ * log p) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right (by linarith) (exp_pos u)
    have near := relAt_le_add (P := P) (p := p) (t := θ * exp u) (ℓ.sub S) (Y₀ u) (ℓ.sub S) (ℓ.sub (R u))
    have tri := relVal_triangle (ℓ.sub (ℓ.sub S)) (ℓ.sub Z) (B u)
    rw [relAt_map, relVal_eq_zero_iff.2 le_rfl] at near
    rw [ℓ.relVal_sub] at tri
    linarith [h₀.2, mul_le_mul_of_nonneg_left tri hs.le, mul_le_mul_of_nonneg_left between.1 hs.le]

end FontaineMazurTheory.Monodromy
