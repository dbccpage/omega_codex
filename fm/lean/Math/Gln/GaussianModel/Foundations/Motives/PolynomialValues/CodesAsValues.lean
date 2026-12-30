import Gln.GaussianModel.Foundations.Motives.PolynomialValues.LowMembers
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.IntervalWeights

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values GaussianFoundations.Flag
open Integers (placesOver PrimePlace primesIn window)
open Rules (mass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {h ℓ δ δ' H b s : ℝ}

theorem Values.loads_primeWeightsAtThickness (q : 0 ≤ h) (ℓ P) : loads D (primeWeightsAtThickness h (primesIn ℓ P)) = ENNReal.ofReal h • window D ℓ P := by
  ext S m
  rw [loads_eq support_primeWeightsAtThickness, Measure.finsetSum_apply, Measure.smul_apply, Integers.window_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p k => ?_
  rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left m, primeWeightsAtThickness_of_mem k, ← mul_assoc, ← ENNReal.ofReal_mul q]; rfl

theorem Background.Sees.mono {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ l m} (k : S.Sees ξ δ α l m) (le : δ ≤ δ') (small : δ' ≤ 1 / 2) :
    S.Sees ξ δ' α l m := by
  have ⟨p, μ⟩ := And.intro k.pos k.probe.mass_pos
  have e : δ ^ 2 ≤ δ' ^ 2 := by gcongr
  have e' : δ ^ 2 * w ≤ δ' ^ 2 * w := by gcongr
  exact ⟨p.trans_le le, ⟨k.probe.1, by nlinarith, μ, fun q => Icc_subset_Icc_right (by linarith) (k.probe.pos_mem q), fun g z => (k.probe.thin g z).trans e,
    k.probe.energy_le.trans (by gcongr)⟩, k.avg, k.isMark, k.load.trans e', fun g z => (k.thin g z).trans e',
    fun g => (k.crosses g).imp fun _ c => ⟨c.1, c.2.1.trans e', c.2.2⟩⟩

variable [Averages L]

theorem Avg.dist_smul_sq_le {l} {y : L.SubspaceFlag} (A : Avg D l s fun _ => y) (f : y.height ≠ ∞) (p : 0 ≤ b) :
    dist (average D l s fun _ => y) (b • y) ^ 2 ≤ (l.degree - b) ^ 2 * ‖y‖ ^ 2 + 2 * b * (y.height.toReal / s) := by
  have h1 := integral_rampPairing_le A f
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _ : 0 ≤ ‖average D l s fun _ => y‖) A.norm_le 2
  simp only [response_self_eq_norm_sq, integral_const, loads_real_univ A.1, smul_eq_mul] at h1 h2
  grw [dist_sq_le, rk_top, Nat.card_unique, Nat.cast_one, d2_sq, pair_smul_right _ _ p, Flag.norm_smul _ p]
  change ‖average D l s fun _ => y‖ ^ 2 ≤ _ at h2
  linarith [mul_le_mul_of_nonneg_left h1 p]

variable [Averages.Quotients L] [PrimeWeights]

theorem Background.exists_values (S : Background C w) (c : ℝ) (hδ : δ ∈ Ioc 0 (1 / 4)) (p : 0 < H) (cost : S.cost ≤ δ ^ 2 * H) :
    ∃ X : ℝ → L.Sub Unit, Antitone X ∧ (∀ τ, Trimmed H (X τ)) ∧ ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ l m) (y : ι → L.SubspaceFlag), S.Sees ξ δ α l m → -c ≤ ξ →
      (∀ q ∈ l.support, Real.log q ≤ ξ + c) → H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ → (∀ g, (y g).In (On C.sitesᶜ ·)) →
      (∀ g, dist (average D l (Real.exp ξ) (m g)) (y g) ≤ δ * w) →
        ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ X τ) (C.K w (α g) ⊔ y g τ) ≤ 161 * δ * ∑ g, mass (α g) := by
  have ⟨hw, δ0, δ1⟩ := And.intro S.width_pos hδ
  obtain ⟨η, η0, η1⟩ := exists_between (by positivity : 0 < min (δ ^ 2 * w) (δ ^ 2 * H))
  rw [lt_min_iff] at η1
  obtain ⟨Q, anti, b, -, k⟩ := C.exists_zeros (w := w) c (mod_cast hw) η0
  have mem {τ} (t : τ ∈ Icc (-S.top) S.top) : w - S.top + τ ∈ Icc (0 : ℝ) w := by constructor <;> linarith [t.1, t.2, S.two_top_lt]
  have bX τ := Bdl.inf S.isSections.bdl (b (w - S.top + τ)).1
  have aX : Antitone fun τ => trim H (S.sections ⊓ Q (w - S.top + τ)) := fun _ _ l => trim_mono (bX _) (bX _) (inf_le_inf_left _ (anti (by linarith))) H
  refine ⟨_, aX, fun τ => trimmed_trim (bX τ) H, fun ι _ α ξ l m y s c1 c2 far o near => ?_⟩
  have V := (s.mono (δ' := 2 * δ) (by linarith) (by linarith)).values (Q := fun τ => Q (w - S.top + τ))
    ⟨p, by linarith, fun _ _ _ _ l => anti (by linarith), fun τ _ => ⟨(b _).1, (b _).2.1.trans (by linarith)⟩, fun τ t => by linarith [(k _ (mem t)).1]⟩
    (fun τ t g => ((k _ (mem t)).2 ι α ξ _ g s.probe c1).mono (fun p (a : _ < _) => by_contra fun n => a.not_ge (c2 p (Finsupp.mem_support_iff.2 n)))
      (by gcongr ?_ * _; linarith)) (by linarith)
  rw [show 161 * δ = 80 * (2 * δ) + δ by ring, add_mul]
  grw [← V, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have le := neg_le_self S.top_nonneg
  have iD (y : L.SubspaceFlag) := intervalIntegrable_dist le (((antitone_const (c := C.K w (α g))).sup aX).antitoneOn _)
    (((antitone_const (c := C.K w (α g))).sup y.antitone).antitoneOn _)
  obtain ⟨i, e⟩ := (integrates_dist (average D l (Real.exp ξ) (m g)) (y g)).mul (mass (α g) / w)
  have r := div_nonneg (s.probe.mass_nonneg g) hw.le
  refine (intervalIntegral.integral_mono le (iD _) ((iD (average D l (Real.exp ξ) (m g))).add i.intervalIntegrable) fun τ => ?_).trans ?_
  · refine (dist_triangle _ (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) _).trans (add_le_add_right (le_of_eq ?_) _)
    simpa [sup_comm, mul_comm, s.probe.one_sub_rank_eq_mass_div s.mass_lt] using dist_sup_pow (s.indep g τ (α g)).symm (On.indep_compl (C.on_K w (α g)) (o g τ)).symm
  · rw [intervalIntegral.integral_add (iD _) i.intervalIntegrable]
    refine add_le_add_right ?_ _
    grw [intervalIntegral.integral_of_le le, setIntegral_le_integral i (.of_forall fun _ => mul_nonneg r dist_nonneg), e, near g]
    apply le_of_eq; field_simp

theorem Curve.IsAsymptoticallyHeightZero₂.exists_values {x : Z → L.SubspaceFlag} (F : C.IsAsymptoticallyHeightZero₂ x) (q : 0 < h) (hℓ : 0 < ℓ) (hδ : δ ∈ Ioc 0 (1 / 4)) (wide : 2 * (ℓ * h) < w) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ H > 0, ∀ (T : Finset Z) (A : Finset (Z → ℝ)), (∀ α ∈ A, C.IsPoint ε α) → ∀ᶠ t in atTop,
      ∃ b ∈ Icc (ℓ * h - δ ^ 2 * w) (ℓ * h), ∃ X : ℝ → L.Sub Unit, Antitone X ∧ (∀ τ, Trimmed H (X τ)) ∧ ∀ z ∈ T,
        let l := primeWeightsAtThickness h (primesIn ℓ (t + Z.pos z)); let s := Real.exp (-ε / 2 + Z.pos z)
        |l.degree - ℓ * h| ≤ δ ^ 2 * w ∧ ∀ (m) (y : L.SubspaceFlag), C.Matches x z l s (δ ^ 2 * w / 2) m → y.In (On C.sitesᶜ ·) → dist (average D l s m) y ≤ δ * w →
          ∀ α ∈ A, ∫ τ in -b..b, dist (C.K w (Z.shift z α) ⊔ X τ) (C.K w (Z.shift z α) ⊔ y τ) ≤ 161 * δ * mass α := by
  have ⟨δ0, δ1⟩ := hδ
  have hw : (0 : ℝ) < w := lt_trans (by positivity) wide
  have vol : volume.real (Z.pos ⁻¹' Ioo (-ℓ) 0) = ℓ := by simp [Measure.real, Z.volume_preimage_pos, hℓ.le]
  obtain ⟨κ, κ0, k⟩ := F.exists_background (w := w) (isOpen_Ioo.preimage Z.continuous_pos)
    ((Z.isCompact_setOf_pos_mem_Icc (-ℓ) 0).isBounded.subset fun _ => (Ioo_subset_Icc_self ·)) q δ0 (by rwa [vol])
  rw [vol] at k
  filter_upwards [Ioc_mem_nhdsGT κ0, Ioc_mem_nhdsGT (pow_pos δ0 2)] with ε e1 e2 H hH T A P
  obtain ⟨H', far, H0, H1⟩ := ((A.eventually_all.2 fun α m => Ioc_mem_nhdsGT (b := 0) one_pos |> Eventually.and
    (T.eventually_all.2 fun z _ => Ioc_mem_nhdsGT (mul_pos (mul_pos (pow_pos δ0 2) ((P α m).1.shift z).mass_pos) (Real.exp_pos (-ε / 2 + Z.pos z))))).and
    (Ioc_mem_nhdsGT hH)).exists
  filter_upwards [k (δ ^ 2 * H') (by positivity) T, T.eventually_all.2 fun z _ => eventually_abs_sub_lt _ (by positivity : 0 < δ ^ 2 * w / 8) |>
    (((PrimeWeights.tendsto_sum hℓ.le).mul_const h).comp (tendsto_atTop_add_const_right _ (Z.pos z) tendsto_id)).eventually,
    T.eventually_all.2 fun z _ => eventually_ge_atTop (-Z.pos z)] with t ⟨S, cost, top, sees⟩ deg late
  obtain ⟨X, anti, tr, val⟩ := S.exists_values (t + ℓ + ε) hδ H0 cost
  refine ⟨_, top, X, anti, fun τ => (tr τ).mono H1, fun z mz => ?_⟩
  replace deg : |(primeWeightsAtThickness h (primesIn ℓ (t + Z.pos z))).degree - ℓ * h| ≤ δ ^ 2 * w / 8 := by rw [degree_primeWeightsAtThickness, mul_comm]; exact (deg z mz).le
  refine ⟨deg.trans (div_le_self (by positivity) (by norm_num)), fun m y mt o near α mα => ?_⟩
  have p := (P α mα).1.shift z
  have μ := p.mass_pos
  simpa using val Unit _ _ _ _ (fun _ => y) (sees Unit _ (fun _ => z) (-ε / 2 + Z.pos z) _ (fun _ => m)
    ⟨p.1, by nlinarith, μ, fun {g _} q => Icc_subset_Icc_right (by linarith [e2.2]) (p.pos_mem (g := g) q), fun g z => (p.thin g z).trans e2.2,
      p.energy_le.trans (by grw [← e2.2])⟩ (fun _ => mz) (fun g y => (p.thin g y).trans e1.2) (fun _ _ q => ((P α mα).near q).trans e1.2)
    (fun _ ω k => Integers.mem_primesIn.2 (by
      simp only [mem_preimage, Z.pos_mul, Z.pos_inv, Z.pos_real, C.pos_frob, mem_Ioo] at k; constructor <;> linarith))
    (by linarith [le_of_abs_le deg]) fun _ => mt) (by linarith [late z mz, e1.1])
    (fun q k => by linarith [(Integers.mem_primesIn.1 (support_primeWeightsAtThickness k)).2, e1.1]) ((far α mα).1 z mz).2 (fun _ => o) fun _ => near

end GaussianFoundations.Motives
