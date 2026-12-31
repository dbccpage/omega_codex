import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Density
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Clusters
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Subfield
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Main

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set NumberField IsDedekindDomain
open scoped NNReal BigOperators
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover DeRham Window

variable {F F₁ : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field F₁] [NumberField F₁] [IsGalois ℚ F₁] [Algebra F F₁]
  {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {V : FieldDepths P F} {V₁ : FieldDepths P F₁} {X : FiltrationCone F₁}

local instance : PosSMulStrictMono ℝ Λ := PosSMulMono.toPosSMulStrictMono

variable {Q : Form Gal(F/ℚ)} {ℓ : ℕ} {𝔏 : HeightOneSpectrum (𝓞 F₁)} {z : 𝓞 F} {y : Gal(F/ℚ) → RealFiltration G.Sub} {a d δ : ℝ}
  {E B : Bundle Λ} {t : Tensor E G.toBundle B} {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub}

variable (V₁ 𝔏) in
def localDepth : Λ := (𝔏.asIdeal.ramificationIdx ℤ : ℝ) • V₁ 𝔏

variable (𝔏) in
theorem index_pos : (0 : ℝ) < 𝔏.asIdeal.ramificationIdx ℤ :=
  Nat.cast_pos.2 (card_cluster 𝔏 1 ▸ Finset.card_pos.2 ⟨1, (mem_cluster 𝔏).2 rfl⟩)

theorem localDepth_pos : 0 < localDepth V₁ 𝔏 := smul_pos (index_pos 𝔏) <|
  (V₁.nonneg 𝔏).lt_of_ne fun h => 𝔏.normalizedLogNorm_pos.ne (by simpa [← h] using V₁.size_eq 𝔏)

omit [IsGalois ℚ F₁] in
variable (V₁) in
theorem sum_localDepth (hp : ℓ.Prime) : ∑ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), localDepth V₁ 𝔏 = P ℓ :=
  (Finset.sum_congr rfl fun 𝔏 mem => by simp [localDepth, (of_over hp mem).2]).trans (V₁.sum_eq hp)

theorem localDepth_le (hp : ℓ.Prime) (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) : localDepth V₁ 𝔏 ≤ P ℓ :=
  sum_localDepth V₁ hp ▸ Finset.single_le_sum (fun _ _ => localDepth_pos.le) mem

omit [IsGalois ℚ F] [IsGalois ℚ F₁] in
variable (F) in
theorem under_over (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) : 𝔏.under (𝓞 F) ∈ primeSupport (ℓ : 𝓞 F) := by
  have := 𝔏.ord_algebraMap (ℓ : F)
  simp only [mem_primeSupport, map_natCast] at this mem ⊢
  exact right_ne_zero_of_mul (this ▸ mem)

theorem expect_expect_cluster (𝔩 : HeightOneSpectrum (𝓞 F)) (f : Gal(F/ℚ) → ℝ) : 𝔼 γ₀, 𝔼 γ ∈ cluster 𝔩 γ₀, f γ = 𝔼 γ, f γ := by
  simp only [Finset.expect_eq_sum_div_card, card_cluster, ← Finset.sum_div]
  rw [Finset.sum_comm' (t' := .univ) (s' := cluster 𝔩) fun _ _ => by simp [mem_cluster, eq_comm]]
  simp only [Finset.sum_const, card_cluster, nsmul_eq_mul, ← Finset.mul_sum, mul_div_cancel_left₀ _ (index_pos 𝔩).ne']

variable (𝔏 z y δ) in
def clusterContact {n : ℝ} (L : Line G.toBundle V₁ n) (γ₀ : Gal(F/ℚ)) : ℝ := n / (cluster (𝔏.under (𝓞 F)) γ₀).card *
  con (δ • localDepth V₁ 𝔏) (cluster (𝔏.under (𝓞 F)) γ₀) fun γ =>
    Transfer.sections (L.sub (.some (algebraMap (𝓞 F) (𝓞 F₁) (γ • z)))) (y γ)

theorem hasDensity_prime (hp : ℓ.Prime) (hδ : 0 ≤ δ) {x : HeightOneSpectrum (𝓞 F₁) → ℝ}
    (h : ∀ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), HasDensity V.galois.toPlaces Q (δ • localDepth V₁ 𝔏) y (x 𝔏)) :
    HasDensity V.galois.toPlaces Q (δ • P ℓ) y (∑ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), x 𝔏) := by
  rw [← sum_localDepth V₁ hp, Finset.smul_sum]
  exact .sum (fun _ => smul_nonneg hδ localDepth_pos.le) (fun _ _ ne => Depth.smul_inf_smul_eq_zero
    (Depth.smul_inf_smul_eq_zero (V₁.disjoint ne) (index_pos _).le (index_pos _).le) hδ hδ) h

variable [Registers G] {W : ReceivesPaths X G V₁} [prime : Fact ℓ.Prime] {ι : Type} {l : Filter ι} [l.NeBot] {n : ι → ℝ}
  {L : ∀ i, Line G.toBundle V₁ (n i)} (refines : Refines V V₁) (large : Tendsto n l atTop)
include refines large

section Prime
variable (family : ∀ i, Plane.HasFamily W ℓ 𝔏 (L i)) (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁))
  (inj : Function.Injective fun γ : Gal(F/ℚ) => γ • z) (ord : ∀ γ : Gal(F/ℚ), (𝔏.under (𝓞 F)).ord ((γ • z : 𝓞 F) : F) = 1)
  (hδ : 0 < δ) (top : ∀ γ, (y γ).step (-a) = ⊤)
include family mem inj ord hδ top

variable (Q) in
theorem eventually_dist_clusterContact_le {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in Short.filter G V.galois.toPlaces Q ×ˢ l,
    dist (i.1.d / i.1.η * sheetContact G.tensor i.1.S (δ • localDepth V₁ 𝔏) (Ico 0 i.1.η) y)
      (𝔼 γ₀, clusterContact 𝔏 z y δ (L i.2) γ₀) ≤ ε := by
  classical
  have le := localDepth_le (V₁ := V₁) prime.out mem
  have e0 := index_pos (𝔏.under (𝓞 F))
  have e1 := index_pos 𝔏
  have up := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 F₁)
  have curve (z) := Plane.onCurve_subfield W ℓ refines Q z localDepth_pos (le.trans (one_smul ℝ _).ge)
  obtain ⟨C, onto, sum⟩ := exists_clusters (𝔏.under (𝓞 F))
  have card : (0 : ℝ) < Fintype.card Gal(F/ℚ) := by positivity
  have valuation (γ : Gal(F/ℚ)) : (𝔏.ord ((algebraMap (𝓞 F) (𝓞 F₁) (γ • z) : 𝓞 F₁) : F₁) / 𝔏.asIdeal.ramificationIdx ℤ : ℝ) =
      1 / (𝔏.under (𝓞 F)).asIdeal.ramificationIdx ℤ := by
    have tower := 𝔏.ord_algebraMap (ℓ : F)
    rw [map_natCast, (of_over prime.out mem).2, (of_over prime.out (under_over F mem)).2] at tower
    rw [show ((algebraMap (𝓞 F) (𝓞 F₁) (γ • z) : 𝓞 F₁) : F₁) = algebraMap F F₁ (γ • z : 𝓞 F) from rfl, 𝔏.ord_algebraMap, ord,
      div_eq_div_iff e1.ne' e0.ne', one_mul, mul_one]
    exact_mod_cast tower.symm
  filter_upwards [con_short (v := 1 / (𝔏.under (𝓞 F)).asIdeal.ramificationIdx ℤ) localDepth_pos (curve z)
    (onLine large e1 family (up.comp inj)) C
    (fun s hs => by
      obtain ⟨γ, rfl⟩ := onto s hs
      obtain ⟨w, inj, apart⟩ := exists_separating (𝔏.under (𝓞 F)) γ
      exact separated_curve localDepth_pos (curve w) (onLine large e1 family (up.comp inj))
        (separated_line large e1 (up.comp inj) fun γ h γ' h' near =>
          apart γ h γ' h' (Ideal.mem_comap.2 ((map_sub (algebraMap (𝓞 F) (𝓞 F₁)) _ _).symm ▸ near))))
    (B₀ := Plane.B W ℓ 1 (.some 0))
    (fun γ => valuation γ ▸ hasValuation large e1 family
      (Int.cast_pos.1 ((div_pos_iff_of_pos_right e1).1 ((one_div_pos.2 e0).trans_eq (valuation γ).symm))))
    (by rw [mul_one_div, div_le_iff₀' e0]; simpa using (sum 1).le)
    (frequently_red_jets_le prime.out le) (lt_max_of_lt_right one_pos : 0 < max a 1) hδ (mul_pos pos card)] with i h
  have h := h y fun γ => top_unique (top γ ▸ (y γ).antitone_step (by simp))
  rw [← div_le_iff₀ card, ← abs_of_pos card, ← abs_div, sub_div] at h
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_) h
  · simp only [sheetContact, joint_eq_con (smul_pos hδ (localDepth_pos (V₁ := V₁) (𝔏 := 𝔏))), condition, obeying_along,
      Transfer.sections, Short.jets, Short.unit, log_one, zero_add]
    field_simp
  · simp only [clusterContact, card_cluster, Function.comp_apply]
    rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, sum (con _ · _), ← Finset.sum_div]
    field_simp

theorem hasDensity_of_line {x : ℝ} (lim : Tendsto (fun i => 𝔼 γ₀, clusterContact 𝔏 z y δ (L i) γ₀) l (𝓝 x)) :
    HasDensity V.galois.toPlaces Q (δ • localDepth V₁ 𝔏) y x := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ pos =>
  (eventually_dist_clusterContact_le Q refines large family mem inj ord hδ top pos).curry.mono fun _ =>
    le_of_tendsto (tendsto_const_nhds.dist lim)

theorem exists_tendsto_clusterContact (h : G.HasCurve V.galois.toPlaces Q) :
    ∃ x, Tendsto (fun i => 𝔼 γ₀, clusterContact 𝔏 z y δ (L i) γ₀) l (𝓝 x) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε pos => ?_⟩)
  obtain ⟨η, near⟩ := (Short.eventually_iff.1
    (eventually_dist_clusterContact_le Q refines large family mem inj ord hδ top (div_pos pos three_pos)).curry).exists
  obtain ⟨d, near, d0⟩ := (near.and (eventually_gt_atTop 0)).exists
  obtain ⟨S, hS⟩ := h.exists_curve d0
  refine ⟨_, image_mem_map (near S hS), ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  exact (dist_triangle_left ..).trans_lt ((add_le_add hi hj).trans_lt (by linarith))

theorem IsTypical.transfer (h : IsTypical V.galois.toPlaces Q d S t) (curve : G.HasCurve V.galois.toPlaces Q) (ha : 0 ≤ a) :
    ∃ Φ : ℝ → ℝ, (∀ w, Tendsto (fun i => 𝔼 γ₀, clusterContact 𝔏 z ((exp w).toNNReal • y) δ (L i) γ₀) l (𝓝 (Φ w))) ∧
    ∀ u v, u ≤ v → v - u ≤ log ℓ → a * (v - u) < d →
      d * sheetContact t S (δ • localDepth V₁ 𝔏) (Ico u v) y = ∫ w in u..v, Φ w / exp w := by
  have scaled (w γ) : (((exp w).toNNReal • y) γ).step (-(a * exp w)) = ⊤ := by
    simpa [RealFiltration.step_smul, exp_pos, exp_nonneg, neg_div] using top γ
  choose Φ lim using fun w => exists_tendsto_clusterContact refines large family mem inj ord hδ (scaled w) curve
  exact ⟨Φ, lim, fun u v uv short room => h.eq_integral (smul_pos hδ localDepth_pos).le
    (smul_le_smul_of_nonneg_left (localDepth_le prime.out mem) hδ.le) ha top prime.out uv short room
    fun w _ => hasDensity_of_line refines large family mem inj ord hδ (scaled w) (lim w)⟩

end Prime

variable (h : IsTypical V.galois.toPlaces Q d S t) (family : ∀ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), ∀ i, Plane.HasFamily W ℓ 𝔏 (L i))
include h family

theorem IsTypical.isLoss_of_line (inj : Function.Injective fun γ : Gal(F/ℚ) => γ • z)
    (ord : ∀ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), ∀ γ : Gal(F/ℚ), 𝔩.ord ((γ • z : 𝓞 F) : F) = 1) {𝔡 : ℝ} (nonneg : 0 ≤ 𝔡)
    {loss : HeightOneSpectrum (𝓞 F₁) → Gal(F/ℚ) → (Gal(F/ℚ) → RealFiltration G.Sub) → ℝ}
    (lim : ∀ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), ∀ (γ₀) (y : Gal(F/ℚ) → RealFiltration G.Sub) (a δ : ℝ), 0 ≤ a →
      (∀ γ, y γ ∈ Icc (.const (-a)) (.const 0)) → 2 * 𝔡 * a < δ → Tendsto (fun i => clusterContact 𝔏 z y δ (L i) γ₀) l
        (𝓝 (size (localDepth V₁ 𝔏) * (𝔡 / 2 * 𝔼 γ ∈ cluster (𝔏.under (𝓞 F)) γ₀, ‖y γ‖ ^ 2 - loss 𝔏 γ₀ y)))) :
    IsLoss t S d (P ℓ) 𝔡 fun y => (∑ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), size (localDepth V₁ 𝔏) * 𝔼 γ₀, loss 𝔏 γ₀ y) / log ℓ := by
  refine h.isLoss prime.out nonneg fun y a δ ha bounded deep => ?_
  have hδ : 0 < δ := deep.trans_le' (by positivity)
  convert hasDensity_prime (V := V) (V₁ := V₁) (Q := Q) (y := y)
    (x := fun 𝔏 => size (localDepth V₁ 𝔏) * (𝔡 / 2 * 𝔼 γ, ‖y γ‖ ^ 2 - 𝔼 γ₀, loss 𝔏 γ₀ y)) prime.out hδ.le fun 𝔏 mem => ?_ using 1
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← size_sum, sum_localDepth V₁ prime.out, P.size_eq prime.out,
      mul_div_cancel₀ _ prime.out.log_pos.ne']
  refine hasDensity_of_line refines large (family 𝔏 mem) mem inj (ord _ (under_over F mem)) hδ
    (fun κ => step_neg_eq_top (bounded κ).1) ?_
  simpa only [← Finset.expect_eq_sum_div_card, ← Finset.mul_expect, Finset.expect_sub_distrib, expect_expect_cluster] using
    (tendsto_finsetSum .univ fun γ₀ _ => lim 𝔏 mem γ₀ y a δ ha bounded deep).div_const ((Finset.univ : Finset Gal(F/ℚ)).card : ℝ)

theorem IsTypical.isLoss_zero (good : ℓ ∉ Primes.ramified F) : IsLoss t S d (P ℓ) 0 0 := by
  obtain ⟨z, inj, ord⟩ := exists_coordinate F prime.out.ne_zero
  convert h.isLoss_of_line refines large family inj ord le_rfl (loss := 0) fun 𝔏 mem γ₀ y a δ _ _ _ => ?_
  · simp
  obtain ⟨γ, eq⟩ := Finset.card_eq_one.1 ((card_cluster (𝔏.under (𝓞 F)) γ₀).trans
    (Primes.notMem_ramified_iff_ramificationIdx.1 good _ (of_over prime.out (under_over F mem)).1))
  simp [clusterContact, eq, con]

end FontaineMazurTheory.Transfer
