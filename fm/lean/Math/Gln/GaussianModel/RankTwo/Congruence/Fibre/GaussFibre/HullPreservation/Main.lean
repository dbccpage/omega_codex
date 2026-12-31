import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.HullComparison
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.FlatLatticePairs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.FarDimensions
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Statement

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory Keeps
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {e : ℝ}

variable (𝓢) in
theorem Keeps.le_hull_fibre (e0 : 0 < e) (e1 : e ≤ 1) : ∀ᶠ N : ℕ in atTop, ∀ {X : Frame K P} {M : Fin 2 → K.Mod Unit} {m : Fin 2 → Level} {b η θ u F d p},
    X.Valid → X.toSample₂.Steady 𝓢.g → 0 < θ → 0 < u → F ∈ Set.Icc 0 1 → 0 ≤ d → 8 * (N + 1) * d ≤ e → p = 1 - F - d + N * (1 - d) → 0 < p →
    (∀ j, Between 𝓢 X (m j) b 0 η (M j)) → (∀ j, X.hull 𝓢 (b + θ) ((N + 2) * u) (M j) + (N + 2) * u * η ≤ θ * ((1 + d) * u)) →
    (∀ θ > 0, Integers.Frames.Flat 𝓢.g X.kernel (fun j => (1 + d) * (![1, (N : ℝ)] j / (p * (u * X.κ)))) (d * X.rank) θ M) →
    (∃ c : Chart (M 0 ⊔ M 1), ∀ J ≤ c.leads (M 0), cube N (twoHull 𝓢.g (c.kernel X.kernel) (c.leads (M 1)) J (u * X.κ) X.rank) ≤ 3 + 1 / N) →
      ∀ (c : Chart (M 0 ⊔ M 1)) j, (1 - ![F, 0] j - e) * (u * X.κ * X.rank) ≤ (c.fibre X.kernel (M j)).hull 𝓢.g (u * X.κ) := by
  filter_upwards [le_hulls (K := K) (P := P) e0 e1, eventually_gt_atTop 0] with N H n0
  rintro X M m b η θ u F d p x st t0 u0 ⟨f0, f1⟩ d0 de pe p0 h up flat ⟨c, cubes⟩ c' j
  have k0 := x.κ_pos; have r0 := x.rank_pos; have := x.hasLim
  have i := sup_le (h 0).le (h 1).le
  have lim (c : Chart (M 0 ⊔ M 1)) (j) {Λ} (l : 0 ≤ Λ) := c.tendsto_hull (allSteady x c i st) (le_two M j) Λ
  rw [Chart.fibre, Samp.hull_sampled .., tendsto_nhds_unique (lim c' j (by positivity)) (lim c j (by positivity))]
  replace up (j) : 𝓢.g.hull ((N + 2) * (u * X.κ)) (c.leads (M j)) (c.kernel X.kernel) ≤ (1 + d) * (u * X.κ * X.rank) := by
    have a := hull_leads_le 𝓢 x c (le_two M j) i (h j).within b θ ((N + 2) * u)
    rw [mul_assoc] at a
    exact le_of_mul_le_mul_left (by linear_combination a + X.κ * X.rank * (up j + (N + 2) * u * (h j).excess_twist_le x)) t0
  have nd : 0 ≤ N * d := by positivity
  have pn : p ≤ N + 1 := by linarith
  have H := H (by positivity) r0 f1 d0 de (up 0) (up 1) ?_ cubes
  · fin_cases j; exacts [H.1, by simpa using H.2]
  let Λ (j) : ℝ := ![(N : ℝ) + 2, (N + 1) / N] j * (u * X.κ)
  have l : ∀ j, 0 ≤ Λ j := Fin.forall_fin_two.2 (by dsimp [Λ]; constructor <;> positivity)
  have sum : X.rank - d * X.rank ≤ _ := ge_of_tendsto (tendsto_finsetSum .univ fun j _ => (lim c j (l j)).const_mul ((1 + d) * (![1, (N : ℝ)] j / (p * (u * X.κ))))) (by
    filter_upwards [self_mem_nhdsWithin] with t (t0 : 0 < t)
    simp only [← mul_div_assoc _ _ t, ← Finset.sum_div, le_div_iff₀ t0]
    refine le_lenHull x i (h 0).within (flat t t0) t0.le l ?_ ?_ <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> dsimp [Λ] <;>
      first | positivity | field_simp; linarith)
  rw [Fin.sum_univ_two] at sum
  dsimp [Λ] at sum
  generalize 𝓢.g.hull _ (c.leads (M 0)) _ = y, 𝓢.g.hull _ (c.leads (M 1)) _ = z at sum ⊢
  replace sum : (1 - d) * p * (u * X.κ * X.rank) ≤ (1 + d) * (y + N * z) := by field_simp at sum; linarith
  have : (1 + d) * (N + 1 - F - 3 * (N + 1) * d) ≤ (1 - d) * p := by nlinarith [mul_nonneg d0 nd, mul_nonneg d0 d0, mul_le_mul_of_nonneg_left pn d0]
  exact le_of_mul_le_mul_left (a := 1 + d) (by linear_combination sum + u * X.κ * X.rank * this) (by positivity)

variable [Counted 𝓢] {𝓕 : Frames 𝓢}

theorem Cubes.fibres (cubes : Cubes 𝓕) (steady : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ᶠ X in 𝓕.late a b, X.1.Steady 𝓢.g) : Fibres 𝓕 := by
  intro C₀ ε ε0
  obtain ⟨e, e0, eε, e1⟩ : ∃ e > 0, e ≤ ε ∧ e ≤ 1 := ⟨min ε 1, by grind⟩
  obtain ⟨N, main, N0⟩ := ((le_hull_fibre 𝓢 e0 e1).and (eventually_gt_atTop 0)).exists
  obtain ⟨ζ, ζ0, C', cubes⟩ := cubes N N0
  obtain ⟨d, d0, de⟩ := exists_pos_mul_lt e0 (8 * (N + 1))
  have d1 : d ≤ 1 / 8 := by nlinarith [N.cast_nonneg (α := ℝ)]
  filter_upwards [eventually_ge_atTop (32 * C₀ / d), eventually_ge_atTop (2 * C₀), eventually_ge_atTop (2 * (|C'| * C₀)),
    tendsto_inv_atTop_zero.eventually_le_const ζ0] with r count r1 r2 r3 C c n nm f abs mean sq H ℓ ℓ0
  have far : IsFar r C n f := ⟨by linarith, nm, abs, mean⟩
  have fars : ∀ j, IsFar r C n (![f, 0] j) := Fin.forall_fin_two.2 ⟨far, far.zero⟩
  have c1 := far.one_le; have r0 := far.two_le; have ⟨n0, n1⟩ := nm
  obtain ⟨η, η0, cubes⟩ := cubes n nm (n * r ^ 2) (C * r) (fun j => (Kind.far r C n (![f, 0] j)).m) far.valid.a
    (one_le_mul_of_one_le_of_one_le c1 (by linarith)) (calc
      _ ≤ |C'| * (C₀ * r) := by gcongr; exact le_abs_self _
      _ ≤ _ := by linear_combination r / 2 * r2 + r ^ 2 * n0)
    fun j => ⟨(fars j).valid.m, by rw [IsFar.integral_m]; linarith [le_of_abs_le (fars j).abs_mean, one_div r]⟩
  replace count (j) := (fars j).counts 𝓕 d0 (by linarith) (by linarith [(div_le_iff₀ d0).1 count])
  obtain ⟨F, ⟨f0, f1⟩, fe⟩ : ∃ F ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ j, (∫ Λ, ![f, 0] j Λ ^ 2) / n ^ 2 = ![F, 0] j :=
    ⟨(∫ Λ, f Λ ^ 2) / n ^ 2, ⟨by positivity, by grw [sq, ← n0]; norm_num⟩, by simp⟩
  obtain ⟨u, u0, ue⟩ : ∃ u > 0, n ^ 2 * r ^ 2 = u := ⟨_, by positivity, rfl⟩
  simp only [fe, ue, show n * (n * r ^ 2) = u by linarith] at count cubes
  have μ0 : ∀ j, 0 < (1 - ![F, 0] j - d) * u := fun j => mul_pos (by fin_cases j <;> dsimp <;> linarith) u0
  obtain ⟨p, p0, pe⟩ : ∃ p > 0, p = 1 - F - d + N * (1 - d) := ⟨_, add_pos (by linarith) (mul_pos (by positivity) (by linarith)), rfl⟩
  obtain ⟨k, k0, kη, kℓ, kθ⟩ : ∃ k > 0, 3 * k < η ∧ 11 * k < ℓ ∧
      ∀ j, d / 8 * 𝓕.dim (.far r C n (![f, 0] j)) (d / 8) + (2 + 3 * ((N + 2) * u)) * k < d / 8 * ((1 + d) * u) := by
    refine Eventually.exists_gt (.and ?_ (.and ?_ (Filter.eventually_all.2 fun j => ?_))) <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [η0, ℓ0, d0, fun j => (count j).2])
  obtain ⟨s, s0, se, sk⟩ : ∃ s > 0, s = d ^ 2 / 40 * k ∧ s ≤ k := ⟨_, by positivity, rfl, mul_le_of_le_one_left k0.le (by grw [d1]; norm_num)⟩
  have late (j) := have v := (fars j).valid; 𝓕.eventually_complete.1 <| (eventually_between 𝓕 v ((μ0 j).trans_le (count j).1) H s0).and <|
    (𝓕.le_hull' v k0.le (μ0 j) (count j).1 (mul_pos (μ0 j) s0)).and (𝓕.hull_le_dim v (θ := d / 8) (Λ := (N + 2) * u) (by positivity) (by positivity) k0)
  choose t t0 late using late
  refine ⟨min (t 0) (t 1), lt_min (t0 0) (t0 1), ?_⟩
  filter_upwards [(Filter.eventually_all (l := 𝓕.frames (n * r ^ 2) (C * r))).2 late, cubes, eventually_valid,
    tendsto_pair.eventually (steady far.valid.a far.valid.b)] with X late cubes x st Y y
  replace late (j) := late j (Y j) ((y j).1.mono (by fin_cases j <;> simp) (by fin_cases j <;> simp))
  simp only [Kind.far_k] at late
  have hy (j) := (late j).1 (y j).2
  have κ0 := x.κ_pos; have x0 := x.rank_pos
  have ρ0 (j) : 0 < ![1, (N : ℝ)] j / (p * (u * X.κ)) := by fin_cases j <;> dsimp <;> positivity
  refine ⟨_, d ^ 2 / 10 * X.rank, k, d, min (k * X.rank) (k * (X.κ * X.rank)), ρ0, by positivity, k0, ⟨d0, by linarith⟩, by positivity,
    flat x hy (fun j => (mul_sub ..).trans_le (late j).2.1) k0.le (fun j => (μ0 j).le) (fun j => (ρ0 j).le) (by dsimp; field_simp; linarith)
      (by rw [se]; linarith), fun M near semi => ?_⟩
  have hm (j) := ((hy j).deeper x le_rfl sk).near x (near j).1 (near j).2.1 k0.le ((near j).2.2.trans inf_le_left)
  have close (j) : X.len (M j) (Y j) ≤ k := (div_le_iff₀ x.unit_pos).2 (by linarith [(near j).2.2.trans inf_le_right, len_nonneg (twist k (Y j)) (M j)])
  refine ⟨fun j => (hm j).deeper x le_rfl (by linarith), fun j => by linarith [close j], fun j => ?_, fun c j => ?_⟩
  · exact (values_le x hm (hy j) j).trans (by gcongr; linarith)
  rw [show 10 * (d ^ 2 / 10 * X.rank) / d = d * X.rank by field_simp] at semi
  rw [ue]
  refine le_trans ?_ (main x st (θ := d / 8) (by positivity) u0 ⟨f0, by linarith⟩ d0.le de.le pe p0 hm
    (fun j => by linarith [hull_le_add 𝓢 x (hm j).le (hy j).le (hy j).within (C * r + d / 8) ((N + 2) * u), close j, (late j).2.2, kθ j]) semi
    (cubes M fun j => (hm j).deeper x ζ0.le (by linarith)) c j)
  have : e * n ^ 2 ≤ ε := by grw [n1]; simpa
  rw [← fe, ← ue]; field_simp; linarith

end RankTwoForms.Congruence.Fibre
