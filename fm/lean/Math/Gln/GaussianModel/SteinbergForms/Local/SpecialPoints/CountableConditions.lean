import Gln.GaussianModel.SteinbergForms.Theta.Types
import Gln.GaussianModel.SteinbergForms.Theta.Limit
import Gln.GaussianModel.SteinbergForms.Model.Reduction.GeneralPoint
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.GenericPlaces.Main

namespace SteinbergForms.Local.Ranks
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Lin.Sub MeasureTheory
open SteinbergForms.Theta (Family Pattern HaveSameType)

variable {Z I X : Type} [PseudoMetricSpace X] {l : Filter Z} [CountableInterFilter l] {L : Z → Filter I}

theorem isClosed_tendsto {f : I → X → ℝ} {g : Z → X → ℝ} {C : ℝ} (a : ∀ i x y, dist (f i x) (f i y) ≤ C * dist x y) (b : ∀ z, Continuous (g z)) :
    IsClosed {x | ∀ᶠ z in l, Tendsto (f · x) (L z) (𝓝 (g z x))} := IsSeqClosed.isClosed fun _ _ m t => (eventually_countable_forall.2 m).mono fun z h =>
  ((LipschitzWith.uniformEquicontinuous f _ (.of_dist_le' <| a ·)).equicontinuous.isClosed_setOfPred_tendsto (b z)).isSeqClosed h t

omit [CountableInterFilter l] in
theorem tendsto_of_mean {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {u : G → X} (c : Continuous u) {f : Z → G → ℝ} (int : ∀ i, Integrable (f i) μ) (lip : ∀ i g h, f i g ≤ f i h + 2 * dist (u g) (u h))
    (low : ∀ g, ∀ r < 0, ∀ᶠ i in l, r < f i g) (mean : Tendsto (∫ g, f · g ∂μ) l (𝓝 0)) (g) : Tendsto (f · g) l (𝓝 0) := by
  refine tendsto_order.2 ⟨low g, fun ε p => ?_⟩
  let w (h) := max (ε - 2 * dist (u g) (u h)) 0
  have cw : Continuous w := by fun_prop
  have iw : Integrable w μ := cw.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (integral_pos_of_integrable_nonneg_nonzero (x := g) cw iw (fun _ => le_max_right ..) (by simpa [w])) 4
  obtain ⟨S, -, cover⟩ := isCompact_univ.elim_nhds_subcover (fun h => u ⁻¹' Metric.ball (u h) δ) fun h _ => c.tendsto h (Metric.ball_mem_nhds _ q)
  filter_upwards [S.eventually_all.2 fun h _ => low h _ (neg_lt_zero.2 q), mean.eventually_lt_const q] with i a b
  by_contra! no
  have := integral_mono iw ((int i).add (integrable_const (3 * δ))) fun h => by
    obtain ⟨k, m, d⟩ := mem_iUnion₂.1 (@cover h trivial)
    apply max_le <;> rw [Pi.add_apply] <;> linarith [lip i g h, lip i k h, a k m, Metric.mem_ball'.1 d]
  rw [integral_add' (int i) (integrable_const _), integral_const, probReal_univ, one_smul] at this
  linarith

variable {k K Ω : Lin} [Tensor k] [Complete k] [Tensor K] [Tensor Ω] {A Λ α : Type} [Finite α]

theorem eventually_sameType {J : Type} [Countable J] [TopologicalSpace Λ] [TopologicalSpace.SeparableSpace Λ] (small : RankTwoForms.IsPart (⊤ : SubField k)) {a : SitedFieldEmbedding k K} {u : SitedFieldEmbedding k Ω}
    {A : J × Λ → K.Sub Unit} {v : Z → J × Λ → Ω.Sub Unit} (fin : ∀ j, ∃ S : Set Site, S.Finite ∧ ∀ t, On S (A (j, t)) ∧ ∀ z, On S (v z (j, t)))
    (cA : ∀ j, Continuous fun t => A (j, t)) (cv : ∀ᶠ z in l, ∀ j, Continuous fun t => v z (j, t))
    (h : ∀ (n : ℕ) (p : Fin n → Equiv.Perm Site) (q : Fin n → _) Y, ∀ᶠ z in l, rk (.pi (fun i => perm (p i) (v z (q i))) ⊓ u Y) = rk (.pi (fun i => perm (p i) (A (q i))) ⊓ a Y)) :
    ∀ᶠ z in l, SameType (a.transfer u) A (v z) := by
  choose S fin on using fin
  have := (fin · |>.to_subtype)
  obtain ⟨w, inj, -⟩ := Site.exists_new ℕ countable_empty
  choose D count dense using fun n => small.isSeparable_on (countable_range w) (Fin n × Unit)
  choose T count' dense' using fun n => TopologicalSpace.exists_countable_dense (Fin n → Λ)
  have := (count · |>.to_subtype); have := (count' · |>.to_subtype)
  filter_upwards [cv, eventually_countable_forall.2 fun x : Σ (n : ℕ) (q : Fin n → J), (∀ i, S (q i) → ℕ) × T n × D n =>
    h x.1 (fun i => Classical.epsilon fun g => ∀ s : S (x.2.1 i), g s = w (x.2.2.1 i s)) (fun i => (x.2.1 i, x.2.2.2.1.1 i)) x.2.2.2.2] with z cv h
  refine .of_pi ?_
  rintro n p q _ ⟨Y, -, rfl⟩
  obtain ⟨R, r, o⟩ := GaussianFoundations.exists_on Y
  replace r := r.union (countable_iUnion fun i => (fin (q i).1).countable.image (p i))
  obtain ⟨e, m⟩ := countable_iff_exists_injOn.1 r
  obtain ⟨g, eq⟩ := Site.exists_extend r (inj.comp_injOn m)
  let π (i) : Equiv.Perm Site := Classical.epsilon fun g => ∀ s : S (q i).1, g s = w (e (p i s))
  have m (i) (s : S (q i).1) := eq (p i s) (.inr (mem_iUnion.2 ⟨i, s, s.2, rfl⟩))
  have move {K : Lin} [Tensor K] (a : SitedFieldEmbedding k K) {A : J × Λ → K.Sub Unit} (o : ∀ q, On (S q.1) (A q)) :
      rk (.pi (fun i => perm (p i) (A (q i))) ⊓ a Y) = rk (.pi (fun i => perm (π i) (A (q i))) ⊓ a (perm g Y)) := by
    rw [← (perm g).rk_eq]
    simp only [fun i => On.congr (g := π i) (h := g * p i) (o (q i)) fun s k => (Classical.epsilon_spec (p := fun g : Equiv.Perm Site => ∀ s : S (q i).1, g s = w (e (p i s)))
      ⟨g * p i, m i⟩ ⟨s, k⟩).trans (m i ⟨s, k⟩).symm, Hom.map_inf, Lax.map_pi, perm_mul, a.map_perm]
  have cont {K : Lin} [Tensor K] (a : SitedFieldEmbedding k K) {A : J × Λ → K.Sub Unit} (c : ∀ j, Continuous fun t => A (j, t)) :
      Continuous fun x : (Fin n → Λ) × _ => rk (.pi (fun i => perm (π i) (A ((q i).1, x.1 i))) ⊓ a x.2) :=
    have : Continuous (Lin.Sub.pi : (Fin n → K.Sub Unit) → _) := (LipschitzWith.of_dist_le' (K := n) fun X Y => by
      simpa [dist_pi] using Finset.sum_le_card_nsmul .univ _ _ fun a _ => dist_le_pi_dist X Y a).continuous
    continuous_rk.comp ((this.comp (continuous_pi fun i => (perm _).continuous.comp ((c _).comp (by fun_prop)))).inf (a.continuous.comp continuous_snd))
  change rk (_ ⊓ a.transfer u (a Y)) = rk (_ ⊓ a Y)
  rw [SitedFieldEmbedding.transfer_apply, move u fun q => (on q.1 q.2).2 z, move a fun q => (on q.1 q.2).1]
  exact EqOn.closure (s := T n ×ˢ D n) (fun x m => h ⟨n, (q · |>.1), (e <| p · ·), ⟨_, m.1⟩, _, m.2⟩) (cont u cv) (cont a cA) (x := ((q · |>.2), perm g Y))
    (closure_prod_eq.ge ⟨dense' n _, dense n ⟨trivial, On.mono (On.image o g) (image_subset_iff.2 fun s m => ⟨_, (eq s (.inl m)).symm⟩)⟩⟩)

variable [IsRich k] [Complete K] (j : SitedFieldEmbedding k K) (p : α → Pattern k A) (t : α → Λ) (Y : k.Sub (α × Unit))

theorem exists_finite_tests_dist_rank_lt (d : Bool → ℕ) (c : Bool → ℝ) {ε : ℝ} (e : 0 < ε) : ∃ S : Finset (SteinbergForms.Theta.Test k Λ A) × ℕ, ∀ x : Bool → Λ → Family K A,
    (∀ b a, ((p a).map j).Regular (x b (t a)) (d b) (c b)) → (∀ T ∈ S.1, dist (T.count j (x true)) (T.count j (x false)) ≤ 1 / (S.2 + 1)) →
      dist (rk (.pi (fun a => ((p a).map j).value (x true (t a))) ⊓ j Y)) (rk (.pi (fun a => ((p a).map j).value (x false (t a))) ⊓ j Y)) < ε := by
  by_contra! no
  choose x reg near far using no
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le ((atTop : Filter (Finset (SteinbergForms.Theta.Test k Λ A))) ×ˢ (atTop : Filter ℕ))
  have : GaussianFoundations.Unbounded 𝒰.1 := ⟨_, tendsto_snd.mono_left le⟩
  have lim (b t) := Family.isLimit_ultralimit (𝒰 := 𝒰) (x · b t)
  have same : HaveSameType (.ulim 𝒰 fun _ => j) (.ulim 𝒰 fun _ => j) (fun t => .ulim 𝒰 (x · false t)) fun t => .ulim 𝒰 (x · true t) := fun T =>
    tendsto_nhds_unique (T.tendsto_count _ (lim false)) ((T.tendsto_count (fun _ => j) (lim true)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (((tendsto_fst.mono_left le).eventually_ge_atTop {T}).mono fun S m => near S T (by simpa using m)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left le))))
  have eq := same.rk_values p t (fun a => ⟨_, _, (lim false _).regular (.of_forall (reg · false a))⟩) Y
  have v (b a) := (lim b _).value (.of_forall (reg · b a))
  have r (b) := tendsto_rk_ultralimit 𝒰 fun S => .pi (fun a => ((p a).map j).value (x S b (t a))) ⊓ j Y
  exact e.not_ge ((ge_of_tendsto' ((r true).dist (r false)) far).trans (dist_le_zero.2 (by simp only [v] at eq; simpa using eq)))

theorem eventually_tendsto_rk {x : Z → Λ → Family K A} {y : I → Λ → Family K A} {d c d' c'} (h : ∀ T : SteinbergForms.Theta.Test k Λ A, ∀ᶠ z in l, Tendsto (T.count j <| y ·) (L z) (𝓝 (T.count j (x z))))
    (r : ∀ᶠ z in l, ∀ a, ((p a).map j).Regular (x z (t a)) d c) (r' : ∀ i a, ((p a).map j).Regular (y i (t a)) d' c') :
    ∀ᶠ z in l, Tendsto (fun i => rk (.pi (fun a => ((p a).map j).value (y i (t a))) ⊓ j Y)) (L z) (𝓝 (rk (.pi (fun a => ((p a).map j).value (x z (t a))) ⊓ j Y))) := by
  choose S near using fun n => exists_finite_tests_dist_rank_lt j p t Y (cond · d' d) (cond · c' c) (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [r, eventually_countable_forall.2 fun n => (S n).1.eventually_all.2 fun T _ => h T] with z r h
  exact Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun n _ =>
    ((S n).1.eventually_all.2 fun T m => h n T m (Metric.closedBall_mem_nhds _ Nat.one_div_pos_of_nat)).mono fun i => near n (cond · (y i) (x z)) (Bool.forall_bool.2 ⟨r, r' i⟩)

end SteinbergForms.Local.Ranks
