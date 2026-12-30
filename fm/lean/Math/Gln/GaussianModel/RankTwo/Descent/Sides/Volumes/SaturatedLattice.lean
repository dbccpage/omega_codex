import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Samp
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {F M W : Samp K P} {r y d δ ε ρ Λ : ℝ}

theorem hull_mul_le_size (F G : Samp K P) (l : 0 ≤ Λ) : (F * G).hull w Λ ≤ F.hull w Λ * G.size := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair F G
  rw [sampledSystem_mul n a n' a', hull_sampled _ _ _ l, hull_sampled _ _ _ l, size_sampled, ← w.hull_inf_const n a n']
  exact w.hull_mono le_rfl le_rfl fun _ => le_sup_left

theorem hull_sup_mul_le (X R : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] (k : W.RankLE w ρ) (l : 0 ≤ Λ) :
    (sampledSystem₂ (red (X ⊔ R)) (fun z => red (A z)) * W.map red).hull w Λ ≤ (sampledSystem₂ X A * W).hull w Λ + Λ * (w.share A R * ρ) := by
  obtain ⟨S, s, x, r, a⟩ := exists_common_sites₂ X R A
  have h := ((sampledSystem₂ R A * W).hull_le_mul w Λ).trans (mul_le_mul_of_nonneg_left ((congrArg w (rank_mul' ..)).trans_le (k.mean_mul_le (rank_nonneg _))) l)
  obtain ⟨N, B, T, t, d, n, b, i, rfl⟩ := W.exists_off s
  have := HasLim.of_on t b
  have o := Class.sup _ x r
  rw [sampled_mul_of_disjoint d r a n b, hull_sampled _ _ _ l, mean_rank_sampled] at h
  rw [map_sampled_of_le _ i, sampled_mul_of_disjoint d (red.on o) (fun z => red.on (a z)) (red.on n) fun z => red.on (b z), sampled_mul_of_disjoint d x a n b,
    hull_sampled _ _ _ l, hull_sampled _ _ _ l, ← red.map_inf_of_indep (by sites)]
  simp only [fun z => (red.map_sup_of_indep (show Indep (A z) (B z) by sites [a z, b z])).symm]
  refine (w.hull_spec_le red.toSpec _ _).trans ?_
  rw [Indep.sup_inf (by sites) (by sites)]
  linarith [w.hull_sup_le (X ⊓ N) (R ⊓ N) (fun z => A z ⊔ B z) l]

theorem exists_saturated [w.IsMean] [M.HasMeanExchangeableKernel w] (kf : F.RankLE w r) (km : M.HasRank w y) (dim : (F * M).DimLE w d δ) (r0 : 0 ≤ r) (y0 : 0 < y) (e : 0 < ε) :
    ∃ Z G : Samp K.Res P, G.Generates w y ε ∧ (F.map red * G).IsSub Z ∧ Z.IsSub (F.map red * M.map red) ∧
      (∀ Λ ≥ 0, F.size * M.size - Z.size + y * F.hull w Λ ≤ d + Λ * (δ + ε * y * r)) ∧
      ∀ ⦃W ρ⦄, RankLE W w ρ → ∀ Λ ≥ 0, (Z * W.map red).hull w Λ ≤ y * (F * W).hull w Λ + Λ * (δ * ρ) := by
  have mean : w M.rank = y := by simpa using km.mean_eq
  obtain ⟨G', i, size, near⟩ := (M.map red).exists_general w y0.le (by simpa [mean] using w.mono M.rank_le_size) (mul_pos e y0)
  have large : (1 - ε) * y * w.mass ≤ w G'.rank := by
    have h := w.mono (f := fun _ => y) (g := fun z => G'.rank z + (|min y (M.rank z) - G'.rank z| + |M.rank z - y|)) fun z => by grind
    rw [w.map_add, w.map_add, hasRank_iff.1 km] at h
    simp at h near ⊢; linarith
  have gen := ((km.le.map red).sub i).generates large
  obtain ⟨N', A', T, t, -, -, a', l', rfl⟩ := M.exists_off Set.countable_empty
  have := HasLim.of_on t a'
  rw [map_sampled_of_le _ l'] at i ⊢
  obtain ⟨_, j, rfl⟩ := isSub_iff.1 i
  clear i
  obtain ⟨G, i, rfl⟩ := exists_red_le j
  have gen' : (sampledSystem₂ G A').Generates w y ε :=
    (km.le.sub (isSub_sampled_of_le i)).generates (large.trans (by simpa using w.share_spec_le red.toSpec A' G))
  clear a' t T
  obtain ⟨T, t, n', g, a'⟩ := exists_common_sites₂ N' G A'
  obtain ⟨N, A, S, s, o, n, a, l, rfl⟩ := F.exists_off t
  have := HasLim.of_on s a
  have mul {G} (g : On T G) := sampled_mul_of_disjoint o.symm n a g a'
  have mul' {G} (g : On T G) : (sampledSystem₂ N A).map red * sampledSystem₂ (red G) (fun z => red (A' z)) = sampledSystem₂ (red (N ⊓ G)) fun z => red (A z ⊔ A' z) := by
    rw [map_sampled_of_le _ l, sampled_mul_of_disjoint o.symm (red.on n) (fun z => red.on (a z)) (red.on g) fun z => red.on (a' z), red.map_inf_of_indep (by sites)]
    simp only [fun z => red.map_sup_of_indep (show Indep (A z) (A' z) by sites [a z, a' z])]
  obtain ⟨_, sub, corank, share⟩ := dim
  obtain ⟨R, j, rfl⟩ := isSub_iff.1 (mul n' ▸ sub)
  rw [mean_rank_sampled] at share
  refine ⟨sampledSystem₂ (red (N ⊓ G ⊔ R)) fun z => red (A z ⊔ A' z), _, gen, mul' g ▸ isSub_sampled_of_le (red.mono le_sup_left),
    mul' n' ▸ isSub_sampled_of_le (red.mono (sup_le (inf_le_inf_left _ i) j)), fun Λ p => ?_, fun W ρ k Λ p => (hull_sup_mul_le _ _ _ k p).trans ?_⟩
  · have h := gen'.mul_hull_le kf p
    have k := w.hull_le Λ (N ⊓ G) (fun z => A z ⊔ A' z) R
    rw [mul_comm (sampledSystem₂ G A'), mul g, hull_sampled (N ⊓ G) _ _ p] at h
    rw [exc] at k
    simp only [size_mul, size_sampled, red.rk_eq, Weight.IsMean.mass_eq] at corank h ⊢
    linarith [mul_le_mul_of_nonneg_left share p]
  · have ρ0 : 0 ≤ ρ := by simpa using (W.mean_rank_nonneg w).trans k.mean_le
    rw [← mul g, mul_right_comm, mul_comm y, ← size]
    exact add_le_add (by simpa using hull_mul_le_size (sampledSystem₂ N A * W) (sampledSystem₂ G A') p) (by gcongr)

end RankTwoForms.Descent.Volumes
