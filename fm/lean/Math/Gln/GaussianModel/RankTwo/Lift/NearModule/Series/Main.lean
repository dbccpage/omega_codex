import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.Smoothing
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.SubspaceStage

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Square Filter Topology Lin.Sub ValuedField Heights Real MeasureTheory Set

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Smoothing]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Heights.Ground Q R j} {𝓛 : Legs S j} {s : Finset (SubspacePairCondition Ω)} {t : Finset (Pad S)} {c ε e θ : ℝ}

theorem Concrete.exists_passes (h : Concrete 𝒢 𝓛 c) {I α : Type} [Finite I] [Fintype α] [Nonempty α] {F : Frame 𝓛 s} {g : α → _} {a M} (σ : I → F.Sample g a M)
    (oM : ∀ q, On (zone 5) (M q)) (ε0 : 0 < ε) (ε1 : 2 * ε < 1) (θ0 : 0 < θ) (le : 17 * ε ≤ e) (le' : ∀ q ∈ s, 5 * ε + 2 * ε * |q.rank * q.m| ≤ e) (k : ℕ) :
    ∃ C, ∀ᶠ D : ℝ in atTop, ∃ μ, Tight (D ^ (k + 2))⁻¹ μ ∧ ∀ X, ∀ ξ ∈ legBox 0 1, ∀ i, 𝓛.BothSizesLeCost (D ^ k) X → On reservedᶜ X →
      μ.real {u | ¬(σ i).Passes t (4 * ε) θ D (𝓛.emb (ξ + u) X)} ≤ 2 * ε →
        ∃ V, Small 𝒢 C (D ^ (k + 2)) V ∧ On reservedᶜ V ∧ (σ i).Passes t e θ D (𝓛.emb 0 V) := by
  have := F.pos; have := F.r_pos; have c0 := h.pos
  have u0 : 0 < F.κ * F.r := by positivity
  have q0 (q : SubspacePairCondition Ω) : 0 < Fintype.card α * F.r / q.Λ := div_pos (by positivity) q.pos
  obtain ⟨η, η0, η1, η2⟩ := ((eventually_le_nhds (mul_pos u0 ε0)).and (s.eventually_all.2 fun q _ => eventually_le_nhds (mul_pos (q0 q) ε0))).exists_gt
  let T : Option (I × (t ⊕ s)) → Trial E
    | none => ⟨(⊤ : E.Sub Unit), ⊥⟩
    | some (i, .inl Z) => ⟨j Z.1.N, (σ i).R Z⟩
    | some (i, .inr q) => ⟨(F.Γ q ⊓ F.Γ' q).tens (M q), (σ i).target q⟩
  obtain ⟨C, out⟩ := h.exists_smooth T η0
  have top : Tendsto (fun D : ℝ => D ^ (k + 2)) atTop atTop := tendsto_pow_atTop (by simp)
  use C
  filter_upwards [top.eventually out, eventually_ge_atTop 2, eventually_ge_atTop θ, eventually_ge_atTop c⁻¹, top.eventually_ge_atTop (θ / c),
    top.inv_tendsto_atTop.eventually_le_const (div_pos θ0 c0)] with D ⟨ℓ, l, out⟩ two deep big hi lo
  refine ⟨ℓ, l, fun X ξ m i cost o bad => ?_⟩
  have D0 : 0 < D := by linarith
  obtain ⟨V, small, oV, near⟩ := out X ξ m (cost.mono (by rw [pow_add]; nlinarith [pow_pos D0 k, show 3 ≤ D ^ 2 by nlinarith])) o
  have := l.prob
  obtain ⟨u, p⟩ : ∃ u, (σ i).Passes t (4 * ε) θ D (𝓛.emb (ξ + u) X) := by
    by_contra! k; simp [k] at bad; linarith
  have size := p.size; rw [Emb.rk_eq, abs_le] at size
  have cont (T : Trial E) {θ} (p : 0 < θ) : Continuous fun u => T.value 𝓛 θ (𝓛.emb (ξ + u) X) := by
    have := (𝓛.continuous_emb X).comp' (continuous_const_add ξ); unfold Trial.value; fun_prop (disch := assumption)
  have err := mul_le_mul_of_nonneg_left le u0.le; have := mul_pos u0 ε0
  refine ⟨V, small, oV, fun k => (p.rank k).trans (by gcongr; linarith), fun Z z => (p.share Z z).trans (by gcongr; linarith), ?_, fun Z z => ?_, fun q z => ?_⟩
  · have := near none θ (Class.top _) ⟨lo, hi⟩
    simp [T, Trial.value, excMod_bot _ θ0, abs_le] at this ⊢; constructor <;> linarith
  · have x := (abs_le.1 (near (some (i, .inl ⟨Z, z⟩)) D (j.on_iff.2 (On.mono Z.on_N (by intro; simp +contextual)))
      ⟨lo.trans (by gcongr), by grw [div_eq_mul_inv, big, ← sq]; gcongr <;> linarith⟩)).2
    have y := l.integral_le bad (cont (T (some (i, .inl ⟨Z, z⟩))) D0) (m := F.κ * F.r * (Z.rank * Z.v + 4 * ε)) (M := 6 * (F.κ * F.r)) (by positivity)
      (fun u x => by simpa [T, Trial.value] using x.few Z z) fun u => by
        grw [← p.few Z z, ← excMod_nonneg _ _ D0.le, Trial.value, excMod_le_rk _ _ D0, inf_le_left]; simp [T]; nlinarith
    simp only [T, Trial.value, pow_unit] at x y; linarith
  have ⟨_, _, o₁, o₂, _, _⟩ := F.fits q z; have oM := oM q; have := q0 q
  have x := (abs_le.1 (near (some (i, .inr ⟨q, z⟩)) θ (by dsimp only [T]; clear * - o₁ o₂ oM; unfold reserved; sites) ⟨lo, hi⟩)).1
  have y := l.integral_le bad (cont (T (some (i, .inr ⟨q, z⟩))) θ0).fun_neg (M := Fintype.card α * F.r / q.Λ * |q.rank * q.m|) (by positivity)
    (fun u x => neg_le_neg (x.fills q z)) fun u => (neg_nonpos.2 (excMod_nonneg _ _ θ0.le)).trans (by nlinarith [le_abs_self (q.rank * q.m)])
  rw [integral_neg] at y
  change _ ≤ (T (some (i, .inr ⟨q, z⟩))).value 𝓛 θ _
  linarith [η2 q z, mul_le_mul_of_nonneg_left (le' q z) this.le]

theorem HasModules.hasStages [Q.Taylor] [Q.Rationals] (H : HasModules 𝓛 s t) (h : Concrete 𝒢 𝓛 c) : HasStages 𝒢 𝓛 s t := by
  intro e₀ p θ' θ0' 𝒩 a fair val
  obtain ⟨e, e0, fine⟩ := (eventually_fine s t p).exists_gt
  have k {f : ℝ → ℝ} (c : Continuous f) (l : f 0 < e) := (c.tendsto 0).eventually_le_const l
  obtain ⟨ε, ε0, le, le'⟩ := ((k (f := (17 * ·)) (by fun_prop) (by simpa)).and <|
    s.eventually_all.2 fun q _ => k (f := fun ε => 5 * ε + 2 * ε * |q.rank * q.m|) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨θ, ⟨F, k, big, H⟩, θ0, deep⟩ := ((H ε ε0).and (Ioc_mem_nhdsGT θ0')).exists
  have := F.pos; have := F.r_pos; have := fine.lt
  have : 0 < 2 - e := by linarith
  have shifts : HasShifts 𝓛 := fun u _ _ X => let ⟨A, a, e⟩ := 𝒢.exists_germ X; ⟨_, by simpa [e] using h.emb_scale u 0 a⟩
  choose U nhd sample using fun v => F.exists_sample t shifts fair val v θ0 ε0
  obtain ⟨I, -, cover⟩ := (isCompact_legBox 0 1).elim_nhds_subcover (interior <| U ·) fun v _ => interior_mem_nhds.2 (nhd v)
  obtain ⟨δ, δ0, cover⟩ := lebesgue_number_lemma_of_metric (c := fun i : I => interior (U i)) (isCompact_legBox 0 1) (by simp) (cover.trans (by simp [iUnion_subtype]))
  filter_upwards [eventually_all.2 fun i : I => sample i] with c sample
  choose M n oM r test using fun q : SubspacePairCondition Ω => have := q.pos
    exists_matrix 𝓛 (Fin (𝒩.size c + 1)) (ρ := Fintype.card (Fin (𝒩.size c + 1)) / (q.Λ * F.κ)) (ε := Fintype.card (Fin (𝒩.size c + 1)) * F.r / q.Λ * ε)
      (by positivity) (by positivity)
  choose σ pass using fun i => sample i M fun q => ⟨oM q, test q θ θ0⟩
  let 𝒞 : Chart 𝓛 s _ := ⟨(1 + e) / ((2 - e) * F.κ), by positivity, F.Γ, F.Γ', F.fits, M, n, oM, fun q => by have := q.pos; grw [r]; field_simp; linarith⟩
  obtain ⟨C, smooth⟩ := h.exists_passes (t := t) σ oM ε0 (by linarith) θ0 le le' k
  choose G oG small gen using fun i => (σ i).exists_generator (r := F.r * (1 + e)) (by positivity)
  obtain ⟨n, many⟩ := exists_nat_ge (1 / (F.κ * F.r)); rw [div_le_iff₀ (by positivity)] at many
  have passes : ∀ᶠ D : ℝ in atTop, ∃ i V, Small 𝒢 C (D ^ (k + 2)) V ∧ On reservedᶜ V ∧ (σ i).Passes t e θ D (𝓛.emb 0 V) := by
    filter_upwards [H, smooth, eventually_ge_atTop 2, (tendsto_pow_atTop (α := ℝ) (n := k + 2) (by simp)).inv_tendsto_atTop.eventually_lt_const δ0]
      with D ⟨X, a, b, x, o, cost, size, a0, b1, long, bad⟩ ⟨ℓ, l, smooth⟩ one short
    obtain ⟨ξ, m, bad⟩ := l.exists_centre bad a0 (by rw [pow_add]; field_simp; nlinarith [show 3 ≤ D ^ 2 by nlinarith])
    obtain ⟨i, sub⟩ := cover ξ (b1 m)
    exact ⟨i, smooth X ξ (b1 m) i cost o <| (bad fun u m => pass i _ (interior_subset (sub (by simpa using m.trans_lt short))) D (by linarith) X x o size).trans (by linarith)⟩
  refine ⟨𝒞, fun τ d top far slow => ?_⟩
  have far' := far.const_mul_atTop (div_pos two_pos e0)
  obtain ⟨i, passes⟩ := (far'.eventually passes).choice
  obtain ⟨V, passes⟩ := passes.choice
  have stage := (passes.and ((far.eventually_gt_atTop 0).and (far.eventually (eventually_all.2 fun i => gen i _ (mul_pos F.r_pos e0))))).mono
    fun m ⟨⟨_, o, p⟩, d0, gen⟩ => p.exists_stage 𝒞 rfl rfl rfl rfl fine (big.trans (by gcongr; linarith)) many o (oG (i m))
      (fun A _ o => On.mono ((val A o).2 _) sdiff_subset) (small _) (fun k => gen _ k (p.rank k)) θ0 deep d0 (by field_simp)
  obtain ⟨p, stage⟩ := stage.choice; obtain ⟨Ψ, stage⟩ := stage.choice; obtain ⟨N, stage⟩ := stage.choice; obtain ⟨H, stage⟩ := stage.choice
  simp only [eventually_and] at stage
  have v : Moderate 𝒢 τ V := .of_small top (((far'.eventually_ge_atTop 0).and passes).mono fun _ h => ⟨pow_nonneg h.1 _, h.2.1⟩) fun ε p => by
    obtain ⟨δ, δ0, le⟩ := exists_pos_mul_lt p (2 * (k + 2))
    filter_upwards [slow δ δ0, (tendsto_exp_atTop.comp (top.const_mul_atTop δ0)).eventually_ge_atTop (2 / e), top.eventually_ge_atTop 0, far.eventually_ge_atTop 0] with n a b _ _
    grw [a, b, Function.comp_apply, ← exp_add, ← exp_nat_mul, ← le]; exact exp_le_exp.2 (by push_cast; linarith)
  have const (X : I → E.Sub Unit) : Moderate 𝒢 τ fun n => X (i n) := .select (fun i => .const top (X i)) i
  have neutral {ι : Type} [Finite ι] {X : ℕ → E.Sub ι} (x : ∀ᶠ n in atTop, 𝓛.neutral (X n)) : Moderate 𝒢 τ X := .neutral top (by simpa only [h.sizes] using x)
  have key {Z} (z : Moderate 𝒢 τ Z) := (((((v.sup (const G)).inf z).sup (neutral stage.2.1)).left (Fin n)).relPreimage (neutral stage.1)).copy p
  exact ⟨_, _, fun k => key (const (σ · |>.K k)), fun Z _ => key ((v.inf (.const top _)).inf ((const (σ · |>.R Z)).sup (neutral (stage.2.2.1.mono fun _ h => h Z)))), stage.2.2.2⟩

end RankTwoForms.Lift.Near
