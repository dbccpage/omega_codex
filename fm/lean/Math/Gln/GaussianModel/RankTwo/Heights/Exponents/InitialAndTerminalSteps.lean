import Gln.GaussianModel.RankTwo.Heights.Exponents.OppositeExponents

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology Points Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {G : Set MainLog} {C H b r z δ ε η : ℝ}

theorem exists_seed (sec : 𝓛.Sections C) (h : 𝓛.Seeded V ε G) : Moderate fun η ξ => ∀ t > (0 : ℝ), ∃ σ : NeutralLattice 𝓛, Small 𝓛 (t / ξ) σ.sys ∧
    𝓛.Likely η fun u => u ∈ G → (𝓛.Q.w fun z => |gap (σ.law u z) t - t * V.indicator 1 (𝓛.Q.plane z)|) ≤ (ε + 3 * η) * t := by
  classical
  obtain ⟨s, a, h⟩ := h
  obtain ⟨b, -, size⟩ := 𝓛.exists_hasSize_prod (s.map (·.g)).toFinset
  obtain ⟨v, one, big⟩ := exists_ge_ge (1 : ℝ) (a * 2 ^ s.card)
  refine (Moderate.all fun i : Fin 2 => (moderate_le (s.map (·.scale i)).sum 0).and ((moderate_le (2 * b * (s.map (·.sizeIn i)).sum) 0).and
    (moderate_le (2 * C * v ^ 2) 4))).mono fun η ξ e _ x _ small t p => ?_
  obtain ⟨A, J, eq, cost, h⟩ := h t p
  replace size (i) := size i (s.map (· * .of t t)) (by simp +contextual; grind)
  have rank : exc ⊤ A = (2 ^ s.card)⁻¹ := by simpa using congr(Sys.rank $eq)
  rw [← (Fun.const E).map_top] at eq; rw [← eq] at size
  obtain ⟨n, f, q, -⟩ := Sizes.hasSize_sys.1 (size 0)
  obtain ⟨ρ, top, -, rfl⟩ := NeutralLattice.exists_of_sys n f q
  replace rank : ρ.rank = (2 ^ s.card)⁻¹ := by rwa [← ρ.excess_const_eq_rank, top, Lax.map_top]
  have pos := ρ.pos
  obtain ⟨U, c, oJ⟩ := exists_on J
  obtain ⟨T, Z, Γ, d, z, -, nΓ, -, oΓ, obeys, fills⟩ := sec.fills (η := η ^ 2 * ρ.rank) (ε := η * ρ.rank) (v := v * t / η ^ 2) n le_top
    (cost.mono (by rw [rank]; field_simp; exact big)) (by simp) oJ subset_union_left (c.union ρ.countable) p (by field_simp; nlinarith) le_rfl
    (by positivity) (by positivity)
  have oZ := z.on_sites; have q := z.pos
  let σ := ρ.extend z (d.mono_left subset_union_right) nΓ (top ▸ le_top)
  have e' : σ.sys = Maass.sys (Fun.const E ⊤) ρ.A * _ := (NeutralLattice.sys_extend ..).trans (by rw [NeutralLattice.sys, top])
  refine ⟨σ, ⟨fun i => e' ▸ ((size i).mul ((Scalar.of z).2 i)).mono ?_, e' ▸ eq ▸ (Scalar.of z).degrees_mul ((Degrees.prod _).mono fun i => ?_)⟩,
    ((fills.mean le_rfl).likely (t := (1 - rk Z) * ρ.rank * η * t) (fun _ => len_nonneg ..) (by positivity) (by linarith)).mono fun u fill m => ?_⟩
  · have this (m : Member) : (m * .of t t).sizeIn i = m.sizeIn i * t := by
      fin_cases i <;> simp [Member.sizeIn, Member.skew, p, mul_div_mul_right _ _ p.ne', mul_right_comm]
    simp only [Multiset.map_map, Function.comp_def, this, Multiset.sum_map_mul_right]
    field_simp; linear_combination η ^ 4 / 2 * (small i).2.1 + (small i).2.2 / 2
  · have : (Member.of t t).scale i = t := by fin_cases i <;> simp [p]
    simp [this, Multiset.sum_map_mul_right]; field_simp; exact (small i).1
  have near := obeys.excess_le_of_bothSizesLe (X := J) (by sites) cost
  rw [excess_self₃, pow_unit, ← (𝓛.emb u).excess_hom_eq, Hom.map_sup] at near
  grw [show a * t / (v * t / η ^ 2) ≤ η * ρ.rank by rw [rank]; field_simp; nlinarith] at near
  simp only [Legs.embeddedLattice, pow_unit] at fill
  suffices ∀ x, |gap (σ.law u x) t - t * V.indicator 1 (𝓛.Q.plane x)| ≤
      3 * η * t + t * |2 ^ s.card * excMod t (𝓛.emb u J) (ρ.B u x) - V.indicator 1 (𝓛.Q.plane x)| by
    have _ : Bdd (V.indicator 1) := (Bdd.const 1).indicator V
    have _ : Bdd fun x => excMod t (𝓛.emb u J) (ρ.B u x) := .of_le (fun _ => excMod_nonneg _ _) fun _ => excMod_le_rk _ _
    grw [𝓛.Q.w.mono this, Weight.map_add, Weight.const, Weight.const_mul, h u m _ (ρ.values u), Weight.IsMean.mass_eq]; linarith
  refine fun x => (abs_sub_le _ (t * (2 ^ s.card * excMod t (𝓛.emb u J) (ρ.B u x))) _).trans (add_le_add ?_ (by rw [← mul_sub, abs_mul, abs_of_pos p]))
  have := ρ.on_sites.2.2.2 u x
  have l : len (lat (𝓛.emb u Γ)) (sub (ρ.B u x) ⊔ ball t ⊔ sub (𝓛.emb u Z)) = ρ.rank * (1 - rk Z) * gap (σ.law u x) t := by
    simpa [σ, top, sup_comm (sub (ρ.B u x)) (ball t), sup_assoc] using σ.len_eq u x t
  have l' : len (lat (𝓛.emb u J)) (sub (ρ.B u x) ⊔ ball t ⊔ sub (𝓛.emb u Z)) =
      ρ.rank * (1 - rk Z) * (t * (2 ^ s.card * excMod t (𝓛.emb u J) (ρ.B u x))) := by rw [len_scalar, Emb.rk_eq, rank, excMod]; field_simp
  have k (X Y : 𝓛.K.Sub Unit) := (len_triangle (lat X) (lat Y ⊔ sub (𝓛.emb u Z) ⊔ ball t) (sub (ρ.B u x) ⊔ ball t ⊔ sub (𝓛.emb u Z))).trans_eq
    (by rw [len_sup_of_le (W := ball t) (by order), len_sup_of_le le_sup_right])
  replace near := (reducedExcess_le_excess _ _ p).trans near
  rw [excMod, div_le_iff₀ p, ← len_inf_of_le (lat_le_ball _), sup_comm, sup_inf_assoc_of_le _ (ball_le_ball p.le), ← lat,
    lat_sup (red.map_sup_of_indep (by sites)), sup_comm] at near
  replace near := (len_mono_right _ (sup_le_sup_right (sup_le_sup_left (lat_le_sub _) _) _)).trans near
  rw [abs_sub_le_iff]; constructor <;> refine le_of_mul_le_mul_left ?_ (mul_pos pos q) <;>
    linarith [k (𝓛.emb u Γ) (𝓛.emb u J), k (𝓛.emb u J) (𝓛.emb u Γ), show 0 < (1 - rk Z) * ρ.rank * η * t by positivity]

theorem exists_scale (p : 0 < b) (d : 0 < δ) (e : 0 < η) : ∃ m : ℕ, ∃ t > (0 : ℝ), m * t = b ∧ t ≤ δ ∧ m * (2 * (t / δ) ^ 2) ≤ η := by
  obtain ⟨m, z, x, y⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat b).eventually_le_const d).and
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * (b / δ) ^ 2)).eventually_le_const e))).exists
  exact ⟨m, b / m, by positivity, by field_simp, x, y.trans_eq' (by field_simp)⟩

theorem exists_amplify (sec : 𝓛.Sections C) (even : 𝓛.Even) (b0 : 0 < b) (d : 0 < δ) (e : 0 < η) (e' : 0 < ε) : ∃ t > (0 : ℝ), ∀ (σ : NeutralLattice 𝓛) r δ' D H z,
    Shape 𝓛 r δ' (t * D) (t * H) (t * z) σ.sys → ∃ τ : NeutralLattice 𝓛, Shape 𝓛 r δ' (b * D) (b * (H + C)) (b * z) τ.sys ∧ 𝓛.Likely ε fun u =>
      ∃ φ : Lattices.Lat → ℝ, Measurable φ ∧ (∀ Λ, φ Λ ∈ Icc 0 1) ∧ τ.Tight u (fun z => b * φ (𝓛.Q.plane z)) δ η ∧
        ∀ f, Bdd f → t * (𝓛.Q.w fun z => |φ (𝓛.Q.plane z) - f z|) ≤ t * ε + 𝓛.Q.w fun z => |gap (σ.law u z) t - (t - t * f z)| := by
  obtain ⟨m, t, p, rfl, l, small⟩ := exists_scale b0 d (half_pos e)
  refine ⟨t, p, fun σ r δ' D H z shape => ?_⟩
  obtain ⟨τ, Z, scalar, eq, h⟩ := σ.exists_pow sec m p l e'
  refine ⟨τ, eq ▸ ((shape.scalar scalar).pow m).mono (by linarith) (by linarith) (by linarith), h.mono fun u ⟨g, _, _, h⟩ => ?_⟩
  have pos := σ.pos
  obtain ⟨κ, _, k⟩ := exists_between (show 0 < min ε (η * δ / (4 * (m * t))) by positivity)
  rw [lt_min_iff] at k
  obtain ⟨ψ, _, _, near⟩ := even u _ _ ((Huge.Values.const σ.N).inf (σ.values u)) (𝓛.emb u σ.Γ) t p (σ.rank * κ) (by positivity)
  obtain ⟨φ, meas, mem, near⟩ : ∃ φ : Lattices.Lat → ℝ, Measurable φ ∧ (∀ Λ, φ Λ ∈ Icc 0 1) ∧
      (𝓛.Q.w fun z => |t - gap (σ.law u z) t - t * φ (𝓛.Q.plane z)|) ≤ t * κ := by
    refine ⟨fun Λ => max 0 (min 1 (1 - ψ Λ / σ.rank)), by fun_prop, by simp, ?_⟩
    simp only [excMod_eq_gap (σ.emb_le u) p, σ.rank_eq] at near
    refine (𝓛.Q.w.mono (g := fun z => |t / σ.rank| * |σ.rank * gap (σ.law u z) t / t - ψ (𝓛.Q.plane z)|) fun z => ?_).trans
      (by rw [Weight.const_mul, abs_of_pos (by positivity)]; unfold NeutralLattice.law; grw [near]; field_simp; rfl)
    rw [← abs_mul, mul_sub, show t / σ.rank * (σ.rank * gap (σ.law u z) t / t) = gap (σ.law u z) t by field_simp, mul_max_of_nonneg _ _ p.le,
      mul_min_of_nonneg _ _ p.le, mul_one_sub, mul_one, mul_comm_div]
    have := σ.gap_mem u z p.le; generalize t * (ψ _ / σ.rank) = x; clear * - this; grind
  have := Bdd.of_mem mem
  refine ⟨φ, meas, mem, ⟨_, ?_, ?_, fun z => (h z).near _⟩, fun f _ => ?_⟩
  · fun_prop
  · simp only [mul_assoc, ← mul_sub, abs_div, abs_mul, Nat.abs_cast, abs_of_pos d, Weight.map_add, Weight.const_mul, Weight.div_const]
    grw [near, ← mul_assoc (m : ℝ), k.2.le, show m * t * (η * δ / (4 * (m * t))) / δ = η / 4 by generalize m * t = b at *; field_simp]; linarith
  grw [← Weight.const_mul, ← k.1.le, ← near, ← Weight.map_add]
  refine 𝓛.Q.w.mono fun z => ?_
  nth_rw 1 [← abs_of_pos p, ← abs_mul, mul_sub]; clear * -; grind

theorem Shape.hasShape {σ : NeutralLattice 𝓛} {H' ζ} (h : Shape 𝓛 r δ b H z σ.sys) (d : δ ∈ Ioc 0 ζ) (s : ∀ i, 𝓛.HasSize i H' σ.sys) (l : H ≤ H') (k : z ≤ ζ) (e) :
    (σ.toSection e).HasShape b H' r ζ :=
  let ⟨n, Z, O, a, z, o, e⟩ := h.mono le_rfl l k
  ⟨s, δ, n, Z, O, d, a, z.1, e, fun i => ⟨z.2 i, o.1 i, fun Λ => (le_total 0 Λ).elim (o.2.2 i Λ) fun n => le_trans (div_nonpos_of_nonpos_of_nonneg
    (Real.iInf_nonpos' ⟨⟨⊥, Class.bot _⟩, add_nonpos (by simp) (mul_nonpos_of_nonpos_of_nonneg n dist_nonneg)⟩) O.rank_nonneg) (d.1.le.trans d.2)⟩⟩

end RankTwoForms.Heights.Exponents
