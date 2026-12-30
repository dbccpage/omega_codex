import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.ConvergentSystems
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Lin.Sub ValuedField Filter Topology MeasureTheory Weight Congruence.Rows
open Lattices hiding move Lat

theorem exists_limit_emb {I : Type} {𝒰 : Ultrafilter I} {L K : I → Lin} [∀ i, Tensor (L i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {t}
    (V : ValuedLimit 𝒰 L t) (V' : ValuedProd 𝒰 K fun _ => 1) (φ : ∀ i, Galois.Point (L i) (K i))
    (h : ∀ᶠ i in 𝒰, ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, test θ m (φ i X) = t i θ m X) :
    ∃ σ : SitedFieldEmbedding V.K V'.K, IsScalingEmbedding σ 1 ∧ ∀ (X : ∀ i, (L i).Sub Unit) [HasLim X], σ (V.lim X) = V'.lim fun i => φ i (X i) := by
  let y := V'.point.comp (Galois.Point.uprod 𝒰 φ)
  have e {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι) [HasLim X] : y (ulim 𝒰 X) = V'.lim fun i => φ i (X i) := by simp [y, ValuedLimit.lim]
  have k {s ι κ} [Finite ι] [Finite κ] (f : Mat ι κ) (X) (p : 0 < s) : test s f (y X) = test s f (V.point X) := by
    obtain ⟨X, _, rfl⟩ := Maass.exists_ultralimit_eq X
    exact e X ▸ V'.test_lim_eq ((V.tendsto_test f X p).congr' (h.mono fun i h => by simp only [mul_one]; exact (h s p f _).symm)) p
  have r ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X) : rk ((y X).map f) = rk ((V.point X).map f) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop _ _) (tendsto_test_atTop _ _) ((eventually_gt_atTop 0).mono fun _ => k f X)
  obtain ⟨z, E⟩ := exists_point_factor V.point y V.surjective fun _ _ _ _ f X => (r f X).le
  refine ⟨z.toSitedFieldEmbedding fun ι _ X Y => ?_, ⟨one_pos, fun f X p => ?_⟩, fun X _ => (E _).trans (e X)⟩
  · obtain ⟨Z, q⟩ := V.surjective (X.prod Y)
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← z.map_prod, ← q, E, r]
  · obtain ⟨X, rfl⟩ := V.surjective X
    rw [mul_one, ← k f X p, ← E]; rfl

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Rules W} {F : Far W} {Q : Type} {𝒰 : F.I → Ultrafilter ℝ}
  {θ : ℝ} {U : Set Lattices.Lat} {A : F.Pt → F.K.Sub Unit} {M : F.K.Mod Unit}

theorem measurable_len (h : F.limit.Definable A) (l : M ≤ ball 0) (p : 0 < θ) : Measurable fun z => len M (ball θ ⊔ sub (A z)) := by
  obtain ⟨X, -, e⟩ := exists_presentation l
  have k (z) := Tests.len_eq .snd 1 X (A z) p
  simp only [e, Lin.Sub.map_one, len_values_eq l p] at k
  simp only [k]
  exact ((((ValuedLimit.Definable.const X).prod h).measurable_test _).sub (h.measurable_test _)).const_mul _

theorem ae_neighbour (h : Passes Y F 𝒰) {w} (l : IsLimit F.𝒰 (fun i => mean (𝒰 i)) w) (u : MeasurableSet U) :
    ∀ᶠ g in w.ae, (∀ᶠ i in F.𝒰, neighbour (F.p i) (g i) ∈ U) → F.plane (F.ofBasis g) ∈ U := by
  refine w.ae_iff.2 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_) (by simp))
  obtain ⟨C, i, c, small⟩ := u.exists_isCompact_sdiff_lt (measure_ne_top volume _) (ENNReal.ofReal_pos.2 e).ne'
  have k (i) : (mean (𝒰 i)).prob {g | neighbour (F.p i) g ∈ U \ C} ≤ ε + 3 / F.p i := by
    have m := u.diff c.measurableSet
    have := le_of_abs_le (abs_mean_classOf (h.le i) (F.p i) (φ := fun z => (U \ C).indicator 1 z.1) ((measurable_one.indicator m).comp measurable_fst)
      fun _ => by unfold Set.indicator; split <;> simp)
    have k : classLaw (F.p i) (fun z => (U \ C).indicator 1 z.1) ≤ ε := by
      simpa [classLaw, ofMeasure_apply ((integrable_const 1).indicator m), Pi.one_def, m, Measure.real] using ENNReal.toReal_le_of_le_ofReal e.le small.le
    exact le_trans (sub_le_iff_le_add'.1 this) (add_le_add k le_rfl)
  refine le_trans (w.prob_mono fun g n => ?_) ((le_of_tendsto_of_tendsto' (l.tendsto_prob _)
    (((tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp F.tendsto).const_add ε) k).trans_eq (add_zero _))
  obtain ⟨m, n⟩ := Classical.not_imp.1 n
  refine m.and (Ultrafilter.eventually_not.2 fun m => n ?_)
  obtain ⟨x, m, t⟩ := c.ultrafilter_le_nhds' (F.𝒰.map fun i => neighbour (F.p i) (g i)) m
  rw [show F.plane (F.ofBasis g) = x from Tendsto.limUnder_eq (Tendsto.congr (fun _ => (mk_fromLine ..).symm) t)]; exact i m

theorem exists_bridge (h : Passes Y F 𝒰) (𝒱 : F.I → Ultrafilter Q) {K : F.I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (φ : ∀ i, Galois.Point L (K i))
    (t : ∀ᶠ i in F.𝒰, ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, test θ m (φ i X) = testAt (power W (F.p i) 1) (F.v i) θ m X)
    {p : F.I → RayPrime} (prime : ∀ᶠ i in F.𝒰, p i = F.p i) :
    ∃ ℬ : Bridge F.𝒰 K (fun i => (mean (𝒰 i)).prod (ultrafilterLimitMean (𝒱 i))) (fun i z => neighbour (p i) z.1) F.K F.w F.plane, ∀ m (B : ∀ i, G × Q → (K i).Sub Unit),
      (∀ i z, On Y.sites (B i z)) → (∀ θ > 0, Tendsto (fun i => mean (𝒰 i) fun g => ultrafilterLimitMean (𝒱 i) fun q =>
        distMod θ (φ i (Y.member ⟨g, (F.p i).leg, 1, 0⟩ m)) (B i (g, q))) F.𝒰 (𝓝 0)) → ℬ.Kernels (F.value Y · m) B Y.sites := by
  obtain ⟨V, -⟩ := exists_valuedProd F.𝒰 K (θ := fun _ => 1) (by simp)
  obtain ⟨σ, s, E⟩ := exists_limit_emb F.limit V φ t
  have l := isLimit_ultralimit F.𝒰 fun i => (mean (𝒰 i)).prod (ultrafilterLimitMean (𝒱 i))
  have l' := l.map fun _ => Prod.fst
  simp only [show ∀ i, ((mean (𝒰 i)).prod (ultrafilterLimitMean (𝒱 i))).map Prod.fst = mean (𝒰 i) from fun _ => by ext; simp] at l'
  refine ⟨⟨V, σ, s, fun z => F.ofBasis (z · |>.1), fun A => F.limit.Definable A ∧ A.FactorsThrough (F.data Y), ⟨.const _, fun _ _ _ => rfl⟩,
    fun a b => ⟨a.1.sup b.1, fun _ _ e => congr($(a.2 e) ⊔ $(b.2 e))⟩, fun g a => ⟨a.1.perm g, a.2.comp_left _⟩, fun R a => ⟨a.1.image R, a.2.comp_left R.relImage⟩,
    fun {A U M θ} a u m p => ?_, fun {U} u => ?_⟩, fun m B o near => ⟨⟨Y.countable, fun _ => F.on_member .., o, ?_⟩,
      ⟨ValuedLimit.IsLim.definable ⟨fun i z => Y.member (far (F.p i) z) m, _, Y.countable, fun _ _ => Y.on _, rfl⟩, fun _ _ e => congr(($e).2 m)⟩,
      fun _ => F.on_member ..⟩⟩
  · have k := (measurable_len a.1 m p).indicator (F.measurable_plane u)
    obtain ⟨A, rfl⟩ := (Function.factorsThrough_iff _).1 a.2
    simp only [Weight.restrict_apply]
    exact (h.isRandom l').apply ((Prod.fst ⁻¹' U).indicator fun d => len M (ball θ ⊔ sub (A d))) k
      ⟨θ, fun _ => by unfold Set.indicator; split; exacts [abs_len_le m p _, by simp [p.le]]⟩
  · have := (ae_neighbour h l' u).and (ae_neighbour h l' u.compl)
    rw [ae_map, eventually_map] at this
    filter_upwards [this] with z ⟨a, b⟩
    obtain k | k := F.𝒰.em fun i => neighbour (F.p i) (z i).1 ∈ U <;> filter_upwards [k, prime] with i m e <;> rw [e]
    exacts [iff_of_true m (a k), iff_of_false m (b k)]
  let q (n : ℕ) (i) (z : G × Q) := distMod (n + 1) (φ i (Y.member ⟨z.1, (F.p i).leg, 1, 0⟩ m)) (B i z) ≤ 1 / (n + 1)
  refine (l.ae_forall (p := fun n z => ∀ᶠ i in F.𝒰, q n i (z i)) (fun n => Loeb.measurableSet F.𝒰 (q n)) fun n => (l.ae_iff (p := q n)).2 ?_).mono fun z k => ?_
  · simp only [q, not_le]
    exact squeeze_zero (by simp) (fun i => Weight.prob_gt_le _ (fun _ => distMod_nonneg ..) Nat.one_div_pos_of_nat
      (by simp (disch := positivity) only [distMod_eq_dist]; fun_prop)) (zero_div (1 / (n + 1) : ℝ) ▸ (near _ n.cast_add_one_pos).div_const _)
  have := HasLim.of_on Y.countable fun i => o i (z i)
  simp only [F.value_fromLine]
  refine ((E _).trans (V.lim_eq_iff.2 fun θ p => (tendsto_zero_iff_le (by simp [Tests.dist_of _ _ p, distMod_eq_dist _ _ p])).2 fun ε e => ?_)).symm
  obtain ⟨n, small, large⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop θ)).exists
  simp only [mul_one, Tests.dist_of _ _ p]
  exact (k n).mono fun i k => (distMod_mono _ _ (by linarith)).trans (le_trans k small)

end RankTwoForms.Leaf.Near
