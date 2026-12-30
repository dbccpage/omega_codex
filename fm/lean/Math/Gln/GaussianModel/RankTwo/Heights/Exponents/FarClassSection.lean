import Gln.GaussianModel.RankTwo.Heights.Exponents.InitialAndTerminalSteps

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology Points Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {G : Set MainLog} {C ε η : ℝ}

theorem exists_level (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) (even : 𝓛.Even) (h : 𝓛.Seeded V ε G) (e : 0 < ε) (e' : 0 < η) :
    ∀ᶠ D : ℝ in atTop, ∀ r ≥ D, ∀ b > (0 : ℝ), ∀ ζ > (0 : ℝ), ∀ z > (0 : ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ τ : NeutralLattice 𝓛, Shape 𝓛 r δ (b * D) (b * (D * (1 + log r) ^ 2)) z τ.sys ∧
      𝓛.Likely η fun u => u ∈ G → ∃ φ : Lattices.Lat → ℝ, Measurable φ ∧ (∀ Λ, φ Λ ∈ Icc 0 1) ∧ τ.Tight u (fun z => b * φ (𝓛.Q.plane z)) ζ z ∧
        (𝓛.Q.w fun z => |φ (𝓛.Q.plane z) - V.indicator 1 (𝓛.Q.plane z)|) ≤ 32 * ε := by
  obtain ⟨θ, pos, small⟩ := exists_between (show 0 < min (1 / 2) (min (ε / 2) (η / 3)) by positivity)
  simp only [lt_min_iff] at small
  obtain ⟨ξ, x, _, ξ', _, _, seed, colon⟩ := ((exists_seed sec h).trans (NeutralLattice.exists_opposes_any F B sec)).exists pos small.1.le
  have := sec.one_le
  filter_upwards [eventually_ge_atTop (ξ⁻¹ + C)] with D big r l b _ ζ _ z _
  have l : 1 ≤ ξ * r := (inv_le_iff_one_le_mul₀' x).1 (by linarith)
  obtain ⟨t, p, amplify⟩ := exists_amplify sec even ‹0 < b› ‹0 < ζ› ‹0 < z› pos
  filter_upwards [colon r l t p (t * (z / b)) (by positivity)] with δ colon
  obtain ⟨σ, size, seed⟩ := seed t p
  obtain ⟨ρ, shape, colon⟩ := colon σ size
  obtain ⟨τ, shape, tight⟩ := amplify ρ r δ ξ⁻¹ (ξ⁻¹ * (1 + log r) ^ 2) _ (shape.mono le_rfl (mul_assoc ..).le le_rfl)
  refine ⟨τ, shape.mono (by gcongr; linarith) (by grw [← big, add_mul]; gcongr; nlinarith [log_nonneg (show 1 ≤ r by nlinarith), sq_nonneg (log r)])
    (by field_simp; rfl), (((seed.and colon).and tight).of_le (by linarith)).mono fun u ⟨⟨a, o⟩, φ, meas, mem, tight, near⟩ m => ⟨φ, meas, mem, tight, ?_⟩⟩
  have i (z) : t * V.indicator 1 (𝓛.Q.plane z) ∈ Icc 0 t := by by_cases h : 𝓛.Q.plane z ∈ V <;> simp [h, p.le]
  have bdd : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
  have k := o.gap i ⟨p.le, le_rfl⟩
  simp only [max_eq_left (sub_nonneg.2 (i _).2)] at k
  have : (𝓛.Q.w fun z => gap (σ.law u z) (t - t * V.indicator 1 (𝓛.Q.plane z))) ≤ _ := (𝓛.Q.w.mono fun z => by
    by_cases h : 𝓛.Q.plane z ∈ V <;> simp [h, le_abs_self, (σ.gap_mem u z le_rfl).2.trans]).trans (a m)
  exact le_of_mul_le_mul_left (by linear_combination near _ (bdd.comp _) + k + 3 * this + 4 * a m + t * (4 * ‹ξ' ≤ θ› + 26 * small.2.1.le + 12 * e.le)) p

theorem exists_simple {α : Type*} [MeasurableSpace α] {φ : α → ℝ} (m : Measurable φ) (h : ∀ x, φ x ∈ Icc 0 1) (e : 0 < ε) :
    ∃ ψ : SimpleFunc α ℝ, ∀ x, ψ x ∈ Icc 0 1 ∧ |φ x - ψ x| ≤ ε := by
  refine ⟨.map (fun n : ℕ => n * ε) ⟨fun x => ⌊φ x / ε⌋₊, fun _ => (m.div_const ε).nat_floor (by simp),
    (finite_Iic ⌊1 / ε⌋₊).subset (range_subset_iff.2 fun x => by rw [mem_Iic]; gcongr; exact (h x).2)⟩, fun x => ?_⟩
  have a := (le_div_iff₀ e).1 (Nat.floor_le (div_nonneg (h x).1 e.le)); have b := (div_lt_iff₀ e).1 (Nat.lt_floor_add_one (φ x / ε))
  exact ⟨⟨mul_nonneg (Nat.cast_nonneg _) e.le, a.trans (h x).2⟩, (abs_of_nonneg (sub_nonneg.2 a)).trans_le (by linarith)⟩

theorem sum_levels {x : ℝ} {n : ℕ} (h : x ∈ Icc (0 : ℝ) n) : |(∑ i : Fin n, if i < x then 1 else 0) - x| ≤ 1 := by
  simp only [← Nat.lt_ceil, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (Nat.ceil_le.2 h.2)]
  exact Nat.abs_ceil_sub_le h.1

theorem eventually_log_sq (K : ℝ) (d : ℕ) (e : 0 < ε) : ∀ᶠ b : ℝ in atTop, ∀ r ∈ Icc b (b ^ d), K * (1 + log r) ^ 2 ≤ b ^ ε := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop 2 e).const_mul_left (K * (1 + d) ^ 2)).bound one_pos, eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with b h one big r ⟨lo, hi⟩
  have := log_nonneg (one.trans lo); have l := log_le_log (by linarith) hi
  grw [le_abs_self K, show 1 + log r ≤ (1 + d) * log b by rw [log_pow] at l; linarith]
  simpa [mul_pow, mul_assoc, abs_of_nonneg (rpow_nonneg (zero_le_one.trans one) ε)] using h

theorem hasExponents (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) (seeds : 𝓛.HasSeeds) : 𝓛.HasExponents := fun φ R ε meas bound mean e => by
  classical
  have pos : 0 < R := 𝓛.Q.w.nonempty.elim fun z => (abs_nonneg _).trans_lt (bound (𝓛.Q.plane z))
  obtain ⟨x, meas', mem, eq⟩ : ∃ x : Lattices.Lat → ℝ, Measurable x ∧ (∀ Λ, x Λ ∈ Icc 0 1) ∧ ∀ Λ, φ Λ = 2 * R * x Λ - R :=
    ⟨fun Λ => (φ Λ + R) / (2 * R), by fun_prop, fun Λ => by constructor <;> field_simp <;> linarith [abs_lt.1 (bound Λ)], fun _ => by field_simp; ring⟩
  have bx := Bdd.of_mem mem
  obtain ⟨n, n0, large⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (136 * R ^ 2)).eventually_le_const e)).exists
  choose G nhd seeded using fun u (i : Fin n) => seeds.seeded (ε := 1 / n) (measurableSet_lt (measurable_const (a := (i : ℝ))) (meas'.const_mul n)) (by positivity) u
  obtain ⟨t, -, cover⟩ := (isCompact_legBox 𝓛.lo 𝓛.hi).elim_nhds_subcover _ fun u _ => interior_mem_nhds.2 (iInter_mem.2 (nhd u))
  obtain ⟨w, w0, cover⟩ := lebesgue_number_lemma_of_metric (c := fun u : t => interior (⋂ i, G u i)) (isCompact_legBox 𝓛.lo 𝓛.hi)
    (fun _ => isOpen_interior) (by rwa [iUnion_subtype])
  filter_upwards [Ioo_mem_nhdsGT (half_pos w0)] with ℓ ⟨_, short⟩
  obtain ⟨D, one, level⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun u : t => eventually_all.2 fun i =>
    exists_level (η := ε * ℓ ^ (datum.d + 1) / n) F B sec seeds.even (seeded u i) (by positivity) (by positivity))).exists
  obtain ⟨A, _, sized⟩ := exists_size 𝓛
  refine ⟨2 * R * D, fun d κ k => ?_⟩
  filter_upwards [eventually_log_sq (2 * R * D * (A + 1) + 1) d k, eventually_ge_atTop D] with b slow big r hr ζ z0 v
  have b0 : 0 < b := by linarith
  obtain ⟨a, inside⟩ : ∃ a : t, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ‖u - v‖ ≤ ℓ → u ∈ interior (⋂ i, G a i) := by
    by_cases! h : ∃ c ∈ legBox 𝓛.lo 𝓛.hi, ‖c - v‖ ≤ ℓ
    · exact h.elim fun c k => (cover c k.1).imp fun _ h u _ l => h ((dist_triangle_right u c v).trans_lt (by simp only [dist_eq_norm]; linarith [k.2]))
    · exact (cover _ (corner_mem_legBox 𝓛.lt.le)).imp fun _ _ u m l => absurd l (h u m).not_ge
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = 2 * y := ⟨ζ / 2, by ring⟩
  have : 0 < ζ := by linarith
  obtain ⟨δ, scale, level⟩ := (Eventually.and (Ioc_mem_nhdsGT z0) (eventually_all.2 fun i =>
    level a i r (big.trans hr.1) (2 * R * b / n) (by positivity) ζ this (min b (ζ / 2) / n) (by positivity))).exists
  choose τ shape likely using level
  obtain ⟨ρ, sys_eq, tight⟩ := NeutralLattice.exists_prod τ .univ
  obtain ⟨σ, Z, scalar, sys_eq', rank, close⟩ := ρ.exists_general (ε := ζ / 4) (by positivity)
  replace shape : Shape 𝓛 r δ (2 * R * D * b) (2 * R * D * b * (1 + log r) ^ 2) (min b (ζ / 2)) σ.sys := by
    rw [sys_eq', sys_eq]; refine ((Shape.prod shape _).scalar scalar).mono ?_ ?_ ?_ <;> simp only [Finset.card_fin, add_zero] <;> field_simp <;> rfl
  obtain ⟨Φ, all, net⟩ := σ.exists_net σ (ε := ζ / 8) (by positivity) fun u (ψ : SimpleFunc Lattices.Lat ℝ) => (∀ Λ, ψ Λ ∈ Icc 0 1) ∧
    (𝓛.Q.w fun z => |ψ (𝓛.Q.plane z) - x (𝓛.Q.plane z)|) ≤ 34 / n ∧
    ∃ f, Bdd f ∧ ρ.Tight u f ζ (ζ / 2) ∧ (𝓛.Q.w fun z => |f z - 2 * R * b * ψ (𝓛.Q.plane z)|) / ζ ≤ ζ / 2
  have int {ψ : SimpleFunc Lattices.Lat ℝ} (h : ∀ Λ, ψ Λ ∈ Icc 0 1) : ∫ Λ, ψ Λ ∈ Icc 0 1 := 𝓛.Q.law ψ.measurable (.of_mem h) ▸ 𝓛.Q.w.mem_Icc fun _ => h _
  have r1 := one.trans (big.trans hr.1); have := log_nonneg r1
  have size : A * (2 * R * D * b * (1 + log r)) + 2 * R * D * b * (1 + log r) ^ 2 + min b (ζ / 2) ≤ b ^ (1 + κ) := by
    rw [rpow_add b0, rpow_one]
    linear_combination b * slow r hr + min_le_left b (ζ / 2) + b * (A * 2 * R * D * (1 + log r) + 2 + log r) * this
  refine ⟨σ.toSection rank, Φ.image fun ψ => ψ.map fun y => 2 * R * (y - ∫ Λ, ψ Λ), shape.hasShape scale (fun i => (sized shape r1 scale.1 i).mono size)
    ((le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)).trans size) (min_le_of_right_le (by linarith)) _,
    Finset.forall_mem_image.2 fun ψ m => ?_, ((Legs.Likely.all likely).of_le (by rw [Fintype.card_fin]; field_simp; rfl)).mem.mono fun u ⟨m, h⟩ l => ?_⟩
  · obtain ⟨-, h, near, -⟩ := all ψ m
    have bψ := Bdd.of_mem h; have mψ := ψ.measurable; have i := int h
    rw [← 𝓛.Q.law meas ⟨_, fun _ => (bound _).le⟩] at mean
    have law := 𝓛.Q.law mψ bψ
    generalize ∫ Λ, ψ Λ = μ at *
    simp only [SimpleFunc.map_apply, eq] at mean ⊢
    replace mean : (𝓛.Q.w fun z => x (𝓛.Q.plane z)) = 1 / 2 := mul_left_cancel₀ pos.ne' (by simp at mean; linarith)
    rw [← 𝓛.Q.law (by fun_prop) (by fun_prop), ← 𝓛.Q.law (by fun_prop) (by fun_prop)]
    refine ⟨fun Λ => by have := h Λ; clear * - this i pos; rw [abs_le]; constructor <;> nlinarith [this.1, this.2, i.1, i.2], by simp [law],
      (𝓛.Q.w.mono (g := fun z => 4 * R ^ 2 * (|ψ (𝓛.Q.plane z) - x (𝓛.Q.plane z)| - (2 * μ - 1) * (ψ (𝓛.Q.plane z) - x (𝓛.Q.plane z)) + 2 * (μ - 1 / 2) ^ 2))
        fun z => ?_).trans (by simp [law, mean]; linear_combination 4 * R ^ 2 * near + large)⟩
    generalize 𝓛.Q.plane z = Λ
    have : (ψ Λ - x Λ) ^ 2 ≤ |ψ Λ - x Λ| := sq_abs (ψ Λ - x Λ) ▸ sq_le (abs_nonneg _) (abs_sub_le_of_nonneg_of_le (h Λ).1 (h Λ).2 (mem Λ).1 (mem Λ).2)
    linear_combination 4 * R ^ 2 * (this + sq_nonneg (μ - 1 / 2))
  refine (net u m ?_).elim fun ψ ⟨m, v, ⟨h, _, f, bf, tight, near⟩, dist, _⟩ => ⟨2 * R * b * ∫ Λ, ψ Λ,
    ⟨mul_nonneg (by positivity) (int h).1, mul_le_of_le_one_right (by positivity) (int h).2⟩, _, Finset.mem_image_of_mem _ m, by
      convert close.hasExponent (u := u) tight ‹_› bf ((Bdd.const (2 * R * b)).mul (.of_mem h)) rank (by linarith) using 2; simp; ring⟩
  choose f mf h t near using fun i => h i (mem_iInter.1 (interior_subset (inside u m l)) i)
  have bf (i) := Bdd.of_mem (h i)
  obtain ⟨ψ, k⟩ := exists_simple (φ := fun Λ => (∑ i, f i Λ) / n) (ε := min (1 / n) (ζ ^ 2 / (4 * R * b))) (by fun_prop)
    (fun Λ => ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i Λ).1) n.cast_nonneg,
      div_le_one_of_le₀ ((Finset.sum_le_sum fun i _ => (h i Λ).2).trans (by simp)) n.cast_nonneg⟩) (by positivity)
  simp only [le_min_iff, forall_and] at k
  have bψ := Bdd.of_mem k.1
  refine ⟨ψ, k.1, ?_, _, by fun_prop, (tight u _ _ _ fun i _ => t i).mono (by simp [mul_div_cancel₀, n0.ne']),
    (div_le_iff₀ ‹0 < ζ›).2 (𝓛.Q.w.le_const fun z => ?_)⟩
  · have bdd (V : Set Lattices.Lat) : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
    refine (𝓛.Q.w.mono (g := fun z => (2 + ∑ i, |f i (𝓛.Q.plane z) - {Λ | (i : ℝ) < n * x Λ}.indicator 1 (𝓛.Q.plane z)|) / n) fun z => ?_).trans ?_
    · generalize 𝓛.Q.plane z = Λ
      have a := abs_le.1 (sum_levels ⟨mul_nonneg n.cast_nonneg (mem Λ).1, mul_le_of_le_one_right n.cast_nonneg (mem Λ).2⟩)
      have c := abs_le.1 (k.2.1 Λ)
      grw [← Finset.abs_sum_le_sum_abs]; simp only [Finset.sum_sub_distrib, indicator_apply, mem_ofPred_eq, Pi.one_apply]
      generalize ∑ i, f i Λ = p, (∑ i : Fin n, if (i : ℝ) < n * x Λ then 1 else 0 : ℝ) = q at *
      field_simp at c; rw [abs_le]; constructor <;> field_simp <;> linarith [le_abs_self (p - q), neg_le_abs (p - q)]
    · grw [Weight.div_const, Weight.map_add, Weight.map_sum, Finset.sum_le_sum fun i _ => near i]; simp; field_simp; norm_num
  rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  grw [k.2.2]; field_simp; norm_num

end RankTwoForms.Heights.Exponents
