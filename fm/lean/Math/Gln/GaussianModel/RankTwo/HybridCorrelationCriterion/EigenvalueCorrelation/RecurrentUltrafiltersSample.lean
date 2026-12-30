import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.AlgebraicGerms
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Hypotheses

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory

theorem exists_euclidean {G H : Type} [TopologicalSpace G] [CompactSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : G → H} (c : Continuous X)
    {ε : ℝ} (e : 0 < ε) : ∃ (d : ℕ) (T : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H) (F : G → _), Continuous F ∧ ∀ g, ‖F g‖ ≤ ‖X g‖ ∧ dist (X g) (T (F g)) ≤ ε := by
  obtain ⟨s, -, fin, net⟩ := finite_cover_balls_of_compact (isCompact_range c) e
  let V := Submodule.span ℝ s
  have : FiniteDimensional ℝ V := .span_of_finite ℝ fin
  let b := (stdOrthonormalBasis ℝ V).repr
  refine ⟨_, V.subtypeₗᵢ.comp b.symm.toLinearIsometry, fun g => b (V.orthogonalProjectionOnto (X g)), by fun_prop, fun g =>
    ⟨(b.norm_map _).trans_le (V.norm_orthogonalProjectionOnto_apply_le _), ?_⟩⟩
  obtain ⟨x, m, d⟩ := mem_iUnion₂.1 (net ⟨g, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at d
  simpa [dist_eq_norm] using ((V.starProjection_minimal (X g)).trans_le (ciInf_le ⟨0, by simp [lowerBounds]⟩ ⟨x, Submodule.subset_span m⟩)).trans d.le

theorem choice_mem {α β : Type} {l : Filter α} {s : α → Set β} {r : α → β → Prop} (h : ∀ᶠ a in l, ∃ b ∈ s a, r a b) (n : ∀ a, (s a).Nonempty) :
    ∃ f : α → β, (∀ a, f a ∈ s a) ∧ ∀ᶠ a in l, r a (f a) := by
  have (a : α) : ∃ b ∈ s a, (∃ b ∈ s a, r a b) → r a b := by have ⟨b, m⟩ := n a; grind
  choose f m k using this
  exact ⟨f, m, h.mono k⟩

theorem dist_means {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ} {l : Fin K → ℝ} {u v : Fin K → H} {M ε} (pos : 0 < K) (b : ∀ k, |l k| ≤ M)
    (d : ∀ k, dist (u k) (v k) ≤ ε) : dist ((K : ℝ)⁻¹ • ∑ k, l k • u k) ((K : ℝ)⁻¹ • ∑ k, l k • v k) ≤ M * ε := by
  grw [dist_smul₀, dist_sum_sum_le_of_le (d := fun _ => M * ε) _ fun k _ => by grw [dist_smul₀, d, Real.norm_eq_abs, b]; exact dist_nonneg.trans (d k)]
  simp [pos.ne']

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] (G : Data R Q) (C : Arithmetic.Closure Θ) (Λ : Arithmetic.Legs)

structure Sample where
  le : ↑Λ.𝒰 ≤ (atTop : Filter ℕ)
  depth : Λ.D = G.d
  mem (n) : Λ.σ n ∈ Icc (G.t n) (G.t n + 4) ×ˢ Metric.closedBall 0 turnSize
  𝒳 : Ultrafilter (ℕ × PrimePlace L)
  h : ℕ × PrimePlace L → C.G
  g : C.G
  l : ℝ
  heavy : Λ.HasMeasureBoundedBelow (fun n => window Θ.primes 1 (G.t n)) 𝒳
  value : Tendsto (fun z => G.b z.2.1) 𝒳.toFilter (𝓝 l)
  placed : ∀ᶠ z in 𝒳.toFilter, (Λ.σ z.1).1 - Real.log z.2.1 ∈ Icc 0 2
  sound : ∀ᶠ z in 𝒳.toFilter, ∃ c, Sound Q c z.2

variable {G C Λ} [Integers.Large L] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y]

def Sample.Near (P : Sample G C Λ) (B : ℕ → Set (LogLeg × PrimePlace L)) (ξ : LogLeg) (s : Finset C.Test) (ε : ℝ) : Prop := ∀ᶠ z in P.𝒳.toFilter,
  (Λ.σ z.1, z.2) ∉ B z.1 ∧ ‖Λ.σ z.1 - z.2.1.leg.log - ξ‖ ≤ ε ∧
    ∀ T ∈ s, |T.value Q z.2 (Λ.σ z.1) P.g (P.h z) - limUnder (𝒲 Θ) fun y => T.value Q y (y.1.leg.log + ξ) 1 1| ≤ ε

open scoped RankTwoForms.Arithmetic.Values in
theorem exists_samples {M γ K B ξ} (h : C.RecursAtPlaces Q G.b G.t M γ K B ξ) (pos : 0 < K) (gap : 0 < γ) (inside : ξ.1 ∈ Ioo 0 2)
    (sound : ∀ m, ∀ z ∉ B m, ∃ c, Sound Q c z.2) {X} (one : ‖X‖ ≤ 1) (s) {ε} (e : 0 < ε) : ∃ (Λ : _) (P : Fin K → Sample G C Λ),
      ‖(K : ℝ)⁻¹ • ∑ k, (P k).l • (act R Q C (P k).g).prim X‖ + γ / 2 ≤ (∑ k, (P k).l ^ 2) / (2 * K) ∧ ∀ k, |(P k).l| ≤ M ∧ (P k).Near B ξ s ε := by
  classical
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos gap) M
  obtain ⟨_, T, F, cont, near⟩ := exists_euclidean (continuous_act R Q C X) d
  obtain ⟨η, p, tiny⟩ := exists_between (lt_min (half_pos e) (lt_min inside.1 (sub_pos.2 inside.2)))
  simp only [lt_min_iff] at tiny
  obtain ⟨c, q, h⟩ := h (𝒲 Θ) (Ultrafilter.of_le _) s _ F cont (fun g => (near g).1.trans (by simpa)) η p
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 h)
  obtain ⟨le, (h : ∀ᶠ _ in 𝒰.toFilter, _)⟩ := (le_inf_iff.1 le).imp_right le_principal_iff.1
  obtain ⟨σ, mem, h⟩ := choice_mem h fun n => ⟨(G.t n, 0), by simp [turnSize]⟩
  obtain ⟨𝒮, big⟩ := Ultrafilter.exists_le (atTop (α := Finset {S : ℕ → Set (PrimePlace L) // ∀ c > 0, ∀ᶠ m in 𝒰, window Θ.primes 1 (G.t m) (S m) ≤ c}))
  let 𝒜 := uiter 𝒮 fun _ => 𝒰
  have t : Tendsto Prod.snd 𝒜.toFilter 𝒰 := fun s m => (eventually_uiter (p := (·.2 ∈ s))).2 (.of_forall fun _ => m)
  have few : ∀ᶠ a in 𝒜.toFilter, window Θ.primes 1 (G.t a.2) (⋃ S ∈ a.1, S.1 a.2) ≤ c := eventually_uiter.2 <| .of_forall fun s =>
    (s.eventually_all.2 fun S _ => S.2 (c / s.card) (ENNReal.div_pos q.ne' (by simp))).mono fun n few => by
      grw [measure_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ few, nsmul_eq_mul, ENNReal.mul_div_le]
  have := nonempty_of_neBot (𝒲 Θ).toFilter
  obtain ⟨x, h⟩ := (((t.eventually h).and few).mono fun _ h => h.1 _ h.2).choice
  obtain ⟨g, h⟩ := h.choice; obtain ⟨a, h⟩ := h.choice; obtain ⟨g₀, h⟩ := h.choice
  simp only [eventually_and, eventually_all (ι := Fin K)] at h
  obtain ⟨far, h⟩ := h
  choose position avoids good bdd test using h
  choose lim _ tends using fun k => isCompact_univ.ultrafilter_le_nhds' (𝒜.map (g · k)) univ_mem
  change ∀ k, Tendsto (g · k) 𝒜 _ at tends
  choose l bound value using fun k => exists_tendsto ((bdd k).mono fun _ => abs_le.1)
  let Λ : Arithmetic.Legs := ⟨𝒰, σ, G.d, G.depths.tendsto.mono_left le, fun ε p => le ((G.depths.moderate ε p).mono fun n l => l.trans (by grw [(mem n).1.1]))⟩
  let 𝒳 k := 𝒜.map fun s => (s.2, x s k)
  choose w hw using fun k => Eventually.choice (l := (𝒳 k).toFilter)
    (r := fun z w => ∀ T ∈ s, |T.value Q z.2 (σ z.1) (lim k) w - limUnder (𝒲 Θ) fun y => T.value Q y (y.1.leg.log + ξ) 1 1| ≤ ε) <| by
      refine Eventually.mono (f := 𝒜.toFilter) (s.eventually_all.2 fun T m => ?_) fun z h => ⟨a z k, h⟩
      obtain ⟨δ, q, V, v, u⟩ := T.isFunction.uniform (half_pos e)
      filter_upwards [test k, (Λ.tendsto_legs.comp t).eventually u, ((tends k).mul_const (lim k)⁻¹).eventually_mem (s := V) (by simpa)] with z l u v
      refine (dist_triangle_left _ _ (T.value Q (x z k) (σ z.2) (g z k) (a z k))).trans (add_halves ε ▸ add_le_add ((dist_meanAt ..).trans ?_) ((l T m).trans tiny.1.le))
      simpa [PartialRankEmbedding.dist_eq _ (T.mem ..) (T.mem ..)] using u 0 (by simpa) _ v (lim k)
  refine ⟨Λ, fun k => ⟨le, rfl, mem, 𝒳 k, w k, lim k, l k, fun A m => ?_, value k, (position k).mono fun _ h => by
      have := abs_le.1 ((norm_fst_le _).trans h)
      simp only [Prod.fst_sub, RayPrime.log_leg_fst] at this
      constructor <;> linarith,
    (good k).mono fun _ => sound _ _⟩, ?_, fun k => ⟨abs_le.2 (bound k), .and (good k) (.and ((position k).mono fun _ h => h.trans (by linarith)) (hw k))⟩⟩
  · by_contra! n
    obtain ⟨z, l, v, m⟩ := (((tendsto_fst_uiter.mono_right big).eventually_ge_atTop {⟨_, fun c p => Eventually.mono (n c p) fun _ => le_of_lt⟩}).and ((avoids k).and m)).exists
    exact v (mem_biUnion (l (Finset.mem_singleton_self _)) m)
  refine le_of_tendsto_of_tendsto (((tendsto_finsetSum _ fun k _ => (value k).smul (((continuous_act R Q C X).tendsto _).comp (tends k))).const_smul _).norm.add_const _)
    ((tendsto_finsetSum _ fun k _ => (value k).pow 2).div_const _) ?_
  filter_upwards [far, eventually_all.2 bdd] with z far bdd
  have := norm_le_norm_add_const_of_dist_le (dist_means pos bdd fun k => (near (g z k * g₀ z)).2)
  simp only [act_mul, Coeff.Hom.prim_comp, ← (act R Q C (g₀ z)).prim.map_smul, ← T.map_smul, ← map_sum, LinearIsometry.norm_map] at this
  dsimp only [Function.comp]; linarith

end RankTwoForms.Hybrid.EigenvalueCorrelation
