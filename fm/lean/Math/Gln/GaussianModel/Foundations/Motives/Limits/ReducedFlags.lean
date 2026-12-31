import Gln.GaussianModel.Foundations.Motives.Limits.Rounding
import Gln.GaussianModel.Foundations.Motives.Limits.LengthLaws
import Gln.GaussianModel.Foundations.Motives.Reductions.LocalVolume
import Gln.GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule.Over
open Filter Topology MeasureTheory Set Sheaf Places GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}
  {ι : Type} [Finite ι] {V V' μ μ'} (h : Λ.Over V V' μ μ') {Δ : ℝ} {y z : ℕ → L.SubspaceFlag} {y' z' : L'.SubspaceFlag}

theorem law_locVol {X : ℕ → L.Sub ι} {Y} (l : Λ.To X Y) (t : ι → ℝ) : h.joint.Law (fun n v => locVol v (fun i => t i * order V v) (X n) / order V v)
    fun v => locVol v (fun i => t i * order V' v) Y / order V' v := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  obtain ⟨B, B', k, d⟩ := l.exists_bundle_approx
  have K {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (q : 0 ≤ V) {B X : L.Sub ι} (b : Bdl B) {ε} (d : dist B X ≤ ε) : ∀ᵐ v, 0 < order V v →
      |lenTo (sheaf B ⊓ ideals fun i => (N - t i) • V) v (2 * N * order V v) / (2 * N * order V v) -
        (locVol v (fun i => t i * order V v) X / order V v + N * rk X) / (2 * N)| ≤ ε := (ae_hasOrder q).mono fun v o q => by
    have a : 0 < 2 * N * order V v := by positivity
    have m i : (N - t i) * order V v ∈ Icc 0 (2 * N * order V v) := ⟨mul_nonneg (m i).1.1 q.le, by gcongr; exact (m i).1.2⟩
    rw [← (o.regular q).rk_imAt a, (o.regular q).imAt_inf_ideals a (fun i => o.smul (by nlinarith [(m i).1])) fun i => (m i).2, imAt_sheaf _ _ b,
      locVol_eq X a (N := N * order V v) (by simpa only [← sub_mul] using m)]
    simp only [← sub_mul N]
    generalize box (L := Loc v _) (ι := ι) _ = Q
    refine le_of_eq_of_le ?_ ((abs_rk_sub_le (redAt v _ B ⊓ Q) (redAt v _ X ⊓ Q)).trans ((dist_inf_inf ..).trans (by simpa using (Spec.dist_le ..).trans d)))
    generalize rk (redAt v _ B ⊓ Q) = x, rk (redAt v _ X ⊓ Q) = y
    congr 1; field_simp; ring
  have := h.law_of_near (Δ := 2 * N) (by positivity) fun ε e => ⟨_, _, k.inf (matched_ideals fun i =>
    ⟨smul_div_nonneg (m i).1.1 h.nonneg, smul_div_nonneg (m i).1.1 h.nonneg', smul_mem_divisors h.mem _⟩),
      (d ε e).mono fun n a => ⟨h.ae_left.2 (K h.nonneg a.1 a.2.2.1), h.ae_right.2 (K h.nonneg' a.2.1 a.2.2.2)⟩⟩
  simpa [mul_div_cancel₀, p.ne'] using (this.const_mul (2 * N)).sub (.of_tendsto (l.tendsto_rk.const_mul N))

theorem law_of_stepwise (a : Λ.Tends y y') (b : Λ.Tends z z') (g : L.Place → L.SubspaceFlag → L.SubspaceFlag → ℝ) (g' : L'.Place → L'.SubspaceFlag → L'.SubspaceFlag → ℝ)
    (lip : ∀ᵐ v ∂μ, ∀ y z y' z', |g v y z - g v y' z'| ≤ d2 y y' + d2 z z') (lip' : ∀ᵐ v ∂μ', ∀ y z y' z', |g' v y z - g' v y' z'| ≤ d2 y y' + d2 z z')
    (H : ∀ S y z y' z', Λ.Stepwise S y y' → Λ.Stepwise S z z' → h.joint.Law (fun n v => g v (y n) (z n)) fun v => g' v y' z') :
    h.joint.Law (fun n v => g v (y n) (z n)) fun v => g' v y' z' := .of_near fun ε e => by
  obtain ⟨u, u', s, d, d'⟩ := a.exists_round (half_pos e)
  obtain ⟨w, w', t, k, k'⟩ := b.exists_round (half_pos e)
  obtain ⟨S, s, t⟩ := (s.and t).exists
  exact ⟨_, _, H _ _ _ _ _ s t, (d.and k).mono fun n d => lip.mono fun v l => (l ..).trans (by linarith), lip'.mono fun v l => (l ..).trans (by linarith)⟩

theorem law_flagDist (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => flagDist v (Δ * order V v) (y n) (z n)) fun v => flagDist v (Δ * order V' v) y' z' := by
  have r : ∀ᵐ v ∂μ, RegularPlace v ∧ 0 < Δ * order V v := h.ae_left.2 ((ae_hasOrder h.nonneg).mono fun v o q => ⟨o.regular q, mul_pos p q⟩)
  have r' : ∀ᵐ v ∂μ', RegularPlace v ∧ 0 < Δ * order V' v := h.ae_right.2 ((ae_hasOrder h.nonneg').mono fun v o q => ⟨o.regular q, mul_pos p q⟩)
  have lip {L : Lin} [World L] [Sheaves L] [Places L] {v a} (r : RegularPlace v ∧ 0 < a) (y z y' z' : L.SubspaceFlag) :
      |flagDist v a y z - flagDist v a y' z'| ≤ d2 y y' + d2 z z' := by
    simp only [r.1.flagDist_eq r.2]
    refine (dist_dist_dist_le ..).trans (add_le_add ?_ ?_) <;>
      exact ((isSpec_redMap v a).dist_le ..).trans (le_of_sq_le_sq ((dist_sq_le ..).trans (by simp)) (d2_nonneg ..))
  refine h.law_of_stepwise a b (fun v => flagDist v (Δ * order V v)) (fun v => flagDist v (Δ * order V' v)) (r.mono fun _ => lip) (r'.mono fun _ => lip)
    fun S y z y' z' a b => ?_
  obtain ⟨c, k⟩ := exists_coefficients S fun p => |p.1 - p.2|
  have eq {L : Lin} [World L] [Sheaves L] [Places L] {v a} {y z : L.SubspaceFlag} (s : y.LawSupportedIn S) (t : z.LawSupportedIn S) (r : RegularPlace v ∧ 0 < a) :
      ∑ q ∈ c.support, c q / 2 * (rk (y q.1) + rk (z q.2) - Integers.locDist v a (y q.1) (z q.2)) = flagDist v a y z := by
    rw [r.1.flagDist_eq r.2, Flag.dist_def, k (s.map _) (t.map _)]; congr 1 with q
    simp [r.1.locDist_eq r.2, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]; ring
  exact .congr (.sum fun q _ => ((Joint.Law.of_tendsto ((a.step _).tendsto_rk.add (b.step _).tendsto_rk)).sub (h.law_locDist (a.step _) (b.step _) p)).const_mul _)
    (.of_forall fun n => r.mono fun _ => eq (a.1 n) (b.1 n)) (r'.mono fun _ => eq a.2 b.2)

end GaussianFoundations.Motives.SubspaceLimitRule.Over
