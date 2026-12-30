import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.NarrowThetaCombination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.CrossingWeights

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open Grand.Limit (Divisors units)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {c : P → Chain n}

variable (n) in
def thetaUnitProfile (x : ℝ) : ℝ := GraphBandOrders.profile n (-x) * exp x / fdeg n

variable (c) in
def HasUnitProfiles {Y : GaussianFoundations.Flow} (τ : P → (Y → ℝ) →ₗ[ℝ] ℝ) (good : (Y → ℝ) → (P → ℝ) → Prop) : Prop := ∃ 𝒩 : Submodule ℝ ((Y → ℝ) × (P → ℝ)),
  (∀ x ∈ 𝒩, ∀ ψ ≤ x.1 ⊔ 0, good ψ x.2) ∧ (∀ (s : ℚ) (k : ℕ), ∃ θ, IsPeak (k + 10)⁻¹ s θ ∧ ∃ u, (θ, u) ∈ 𝒩 ∧ (∀ p, IsFinite (c p) → τ p θ = u p) ∧
    (∃ ω ∈ mild Y, 0 ≤ ω ∧ ∃ v, (ω, v) ∈ 𝒩 ∧ ∀ p, (c p).z = 0 → u p + v p ≤ τ p (θ + ω)) ∧
    ∃ φ ∈ mild Y, (∀ y, |Y.pos y - s| ≤ 1 / 2 → |φ y - thetaUnitProfile n (Y.pos y)| ≤ (k + 10 : ℝ)⁻¹) ∧ ∃ w, (φ, w) ∈ 𝒩 ∧ ∀ p, IsFinite (c p) → τ p φ = w p) ∧
    ∀ 𝔭, (0, fun p => Cover.leg c 𝔭 p - step 𝔭 / fdeg n * (c p).z) ∈ 𝒩

omit [Divisors P] in
theorem HasUnitProfiles.mono {Y : GaussianFoundations.Flow} {τ} {a b : (Y → ℝ) → (P → ℝ) → Prop} (h : HasUnitProfiles c τ a) (l : ∀ ψ u, a ψ u → b ψ u) : HasUnitProfiles c τ b :=
  h.imp fun _ => .imp_left fun k x m ψ le => l _ _ (k x m ψ le)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {Γ : LanglandsGroupTheory.Labels N (Fld n)} [NeZero n] [IsGauss (Fld n)] [RankOne n]

omit [NeZero n] [IsGauss (Fld n)] [RankOne n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem exists_profileDivisor_mem_span_theta (half : IsHalf Γ.group) {W : ℝ → ℝ} (cont : Continuous W) (W0 : ∀ x, 0 ≤ W x) (s : ℝ) {δ : ℝ} (pos : 0 < δ) : ∃ θ ∈ mild (flow Γ),
    (∀ y, |(flow Γ).pos y - s| ≤ 1 / 2 → |θ y - W ((flow Γ).pos y)| ≤ δ) ∧ profileDivisor Γ θ ∈ Submodule.span ℝ {f | IsTheta R.curve.square f} := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  let 𝒯 := mild (flow Γ) ⊓ (Submodule.span ℝ {f | IsTheta R.curve.square f}).comap (profileDivisor Γ)
  have e (y t) : (flow Γ).pos (y * ((flow Γ).real t)⁻¹) = (flow Γ).pos y - t := by simp [sub_eq_add_neg]
  have shift {θ} (m : θ ∈ 𝒯) (t) : (flow Γ).shift ((flow Γ).real t) θ ∈ 𝒯 := ⟨mild_move m.1 _, (congrArg (· ∈ Submodule.span ℝ {f | IsTheta R.curve.square f}) (profileDivisor_shift (θ := θ) t)).mpr <|
    Submodule.smul_mem _ _ (Submodule.span_induction (p := fun f _ => Z.shift (Z.real t) f ∈ Submodule.span ℝ {f | IsTheta R.curve.square f})
      (fun _ k => Submodule.subset_span (Eqns.isTheta_shift k _)) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a _ _ => Submodule.smul_mem _ a) m.2)⟩
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos 3
  let ψ (y : flow Γ) := W ((flow Γ).pos y + s) * max (min (3 - 4 * |(flow Γ).pos y|) 1) 0
  have sub : tsupport ψ ⊆ {y | |(flow Γ).pos y - 0| ≤ 3 / 4} := closure_minimal (fun y z => show |_ - 0| ≤ (3 / 4 : ℝ) from
    not_lt.1 fun l => z (mul_eq_zero_of_right _ (max_eq_right (min_le_of_left_le (by rw [sub_zero] at l; linarith only [l]))))) (isCompact_abs_pos_sub_le ..).isClosed
  obtain ⟨θ, -, ⟨B, -, -, a, b, -⟩, M, k⟩ := exists_signed (ψ := ψ) (r := 1) (Powers.Bands.exists_spectrum R).choose_spec half
    ⟨fun _ => mul_nonneg (W0 _) (le_max_right ..), by fun_prop, (isCompact_abs_pos_sub_le ..).of_isClosed_subset isClosed_closure sub⟩
    (fun y m => (sub_zero ((flow Γ).pos y) ▸ (sub m).out).trans_lt (by norm_num)) le_rfl ε0
  have near {y} (l : (flow Γ).pos y ≤ 1) : |θ y - ψ y| ≤ ε * 3 := by grw [(k y).2.1, show (flow Γ).pos y / 4 ≤ 1 by linarith, exp_one_lt_three]
  have good : θ ∈ 𝒯 := by
    refine ⟨⟨|M| * exp 4, fun y => ?_⟩, (Submodule.add_mem_iff_left _ (Submodule.subset_span (by assumption))).1 (Submodule.subset_span (by assumption : IsTheta _ (profileDivisor Γ θ + B)))⟩
    obtain l | l := lt_or_ge 1 ((flow Γ).pos y); rw [(k y).1 l, abs_zero]; positivity
    grw [(k _).2.2, mul_assoc, ← exp_add]; gcongr ?_ * exp ?_; exacts [le_abs_self M, by clear * - l; grind]
  refine ⟨_, (shift good s).1, fun y l => ?_, (shift good s).2⟩
  have := near (y := y * ((flow Γ).real s)⁻¹) (by linarith only [e y s, le_of_abs_le l])
  simp only [ψ, e, sub_add_cancel, min_eq_right (show 1 ≤ 3 - 4 * |(flow Γ).pos y - s| by linarith only [l]), max_eq_left (zero_le_one' ℝ), mul_one] at this
  exact this.trans (by linarith only [small])

theorem exists_belts (half : IsHalf Γ.group) {Ω} (tame : Ω ∈ (mild _).map (profileDivisor Γ)) (wide : IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u) :
    ∃ 𝓑 : Set (Z → ℝ), 𝓑.Countable ∧ ∀ 𝔼, (∀ f ∈ 𝓑, IsTheta R.curve.square f → f ∈ trueEquationBands R n 𝔼) →
    ∀ (s : ℚ) (k : ℕ), ∃ θ, IsPeak (k + 10)⁻¹ s θ ∧ profileDivisor Γ θ ∈ trueEquationBands R n 𝔼 ∧ (∃ ω ∈ mild _, 0 ≤ ω ∧ 0 ≤ θ + ω ∧ profileDivisor Γ ω ∈ trueEquationBands R n 𝔼) ∧
      ∃ φ ∈ mild _, (∀ y, |(flow Γ).pos y - s| ≤ 1 / 2 → |φ y - thetaUnitProfile n ((flow Γ).pos y)| ≤ (k + 10 : ℝ)⁻¹) ∧ profileDivisor Γ φ ∈ trueEquationBands R n 𝔼 := by
  choose θ peak m using fun (s : ℚ) (k : ℕ) => exists_peak (w := (k + 10)⁻¹) R half tame wide (by positivity) (mul_inv_le_one_of_le₀ (by norm_cast; omega) (by positivity)) s
  choose T sub m using fun s k => Submodule.mem_span_finite_of_mem_span (m s k)
  have cont := (GraphBandOrders.decays_profile n 0).choose_spec.continuous
  choose φ gentle near o using fun (s : ℚ) (k : ℕ) => exists_profileDivisor_mem_span_theta R half (W := thetaUnitProfile n) (by unfold thetaUnitProfile; fun_prop)
    (fun x => by have := GraphBandOrders.profile_pos (GraphBandOrders.le_two n) (-x); unfold thetaUnitProfile; positivity) s (δ := (k + 10)⁻¹) (by positivity)
  choose U part o using fun s k => Submodule.mem_span_finite_of_mem_span (o s k)
  classical
  refine ⟨insert Ω (⋃ s, ⋃ k, ↑(T s k ∪ U s k)), .insert _ (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _), fun 𝔼 h s k =>
    ⟨_, peak s k, Submodule.span_le.2 (fun f i => h f (.inr (Set.mem_iUnion₂.2 ⟨s, k, Finset.mem_union_left _ i⟩)) (sub s k i)) (m s k), ?_, _, gentle s k, near s k,
      Submodule.span_le.2 (fun f i => h f (.inr (Set.mem_iUnion₂.2 ⟨s, k, Finset.mem_union_right _ i⟩)) (part s k i)) (o s k)⟩⟩
  obtain ⟨⟨ω, mem, rfl⟩, M, M0, top⟩ := And.intro tame (exists_mild (peak s k).mem)
  have low (y) : exp ((flow Γ).pos y / 2 - |(flow Γ).pos y|) ≤ fdeg n * ω y := by
    have l : exp (-(flow Γ).pos y / 2 - 1 * |(flow Γ).pos y|) ≤ _ := (wide.2 (Fast.incl Γ y) y.2).trans (profileDivisor_incl y).le
    refine le_of_mul_le_mul_right ?_ (exp_pos (-(flow Γ).pos y))
    rw [← exp_add]; exact le_of_eq_of_le (congrArg exp (by ring)) (l.trans_eq (mul_right_comm ..))
  have le (y) : |θ s k y| ≤ M * (fdeg n * ω y) := by grw [top, ← low]
  exact ⟨M • (fdeg n : ℝ) • ω, Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem), fun y => (abs_nonneg _).trans (le y), fun y => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (le y)),
    by rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h _ (.inl rfl) wide.1))⟩

variable {R} in
theorem AreOrders.hasBelts {E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z} {τ w 𝒯} {y : P → (ℕ →₀ ℝ) → ℝ} (lin : ∀ p, IsLinearMap ℝ (y p)) (h : AreOrders R Γ E.range c τ w)
    (sharp : Sharp R 𝒯 c (τ · ∘ₗ profileDivisor Γ) (w · ∘ₗ .inr .. ∘ₗ .inl ..)) (thetas : ∀ (s : ℚ) (k : ℕ), ∃ θ, IsPeak (k + 10)⁻¹ s θ ∧ profileDivisor Γ θ ∈ trueEquationBands R n E.range ∧
      (∃ ω ∈ mild _, 0 ≤ ω ∧ 0 ≤ θ + ω ∧ profileDivisor Γ ω ∈ trueEquationBands R n E.range) ∧
      ∃ φ ∈ mild _, (∀ y, |(flow Γ).pos y - s| ≤ 1 / 2 → |φ y - thetaUnitProfile n ((flow Γ).pos y)| ≤ (k + 10 : ℝ)⁻¹) ∧ profileDivisor Γ φ ∈ trueEquationBands R n E.range)
    (firsts : ∀ J ∈ gens R 𝒯, (0, J, 0) ∈ named R n E.range)
    (name : ∀ T ∈ triples R, ∀ χ, E χ = balance R n T → ∀ p, w p T - (T.deg₁ * (c p).z + T.deg₂ * (c p).mirror.z) = y p χ) :
    HasUnitProfiles c (τ · ∘ₗ profileDivisor Γ) fun ψ u => ∃ χ, (((E χ).1, 0, 0) ∈ triples R ∧ profileDivisor Γ ψ ≤ (E χ).1 ⊔ 0) ∧ u = (y · χ) := by
  refine ⟨{ carrier := {x | (profileDivisor Γ x.1, 0, 0) ∈ triples R ∧ ∃ χ, (E χ).1 = profileDivisor Γ x.1 ∧ x.2 = (y · χ)}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ },
    fun x ⟨m, χ, e, k⟩ ψ l => ⟨χ, e ▸ ⟨m, forall_incl Γ (fun v => ?_) fun u o => (profileDivisor_out o).trans_le (le_max_right ..)⟩, k⟩,
    fun s k => (thetas s k).imp fun θ => .imp_right fun m => ?_, fun 𝔭 => ?_⟩
  · rintro _ _ ⟨m, χ, e, k⟩ ⟨m', χ', e', k'⟩; exact ⟨by simpa using add_mem m m', χ + χ', by simp [e, e'], by ext; simp [k, k', (lin _).map_add]⟩
  · exact ⟨by simp [Prod.mk_zero_zero], 0, by simp, by ext; simp [(lin _).map_zero]⟩
  · rintro t _ ⟨m, χ, e, k⟩; exact ⟨by simpa using Submodule.smul_mem _ t m, t • χ, by simp [e], by ext; simp [k, (lin _).map_smul]⟩
  · have := Link.field_degree_pos (n := n)
    rw [Pi.sup_apply, profileDivisor_incl, profileDivisor_incl]; grw [l v]; exact (mul_max_of_nonneg _ _ (by positivity)).trans_le (by simp)
  · obtain ⟨m, ⟨ω, tame, pos, both, o⟩, beam⟩ := m
    obtain ⟨⟨t, χ, e⟩, t', χ', e'⟩ := And.intro m o
    refine ⟨_, ⟨t, χ, by simp [e, balance], rfl⟩, fun p f => ((h.spreads p f.1).2 _ m).trans (by simpa [f.1, f.2] using! name _ t χ e p), ⟨ω, tame, pos, _,
      ⟨t', χ', by simp [e', balance], rfl⟩, fun p z => ?_⟩, beam.imp fun _ => .imp_right (.imp_right fun m => m.2.elim fun χ e =>
        ⟨_, ⟨m.1, χ, by simp [e, balance], rfl⟩, fun p f => ((h.spreads p f.1).2 _ m).trans (by simpa [f.1, f.2] using! name _ m.1 χ e p)⟩)⟩
    have sum := name (LinearMap.inl ℝ _ _ (profileDivisor Γ (θ + ω))) (by rw [map_add, map_add]; exact add_mem t t') (χ + χ') (by
      rw [map_add, e, e', map_add, map_add, balance_add R n t t']) p
    have : 0 ≤ Triple.deg₂ (LinearMap.inl ℝ _ _ (profileDivisor Γ (θ + ω)) : Triple L' Z) := add_nonneg (integral_nonneg fun u => by
      have : 0 ≤ profileDivisor Γ (θ + ω) u := by
        revert u; exact forall_incl Γ (fun v => by have : 0 ≤ (θ + ω) v := both v; rw [profileDivisor_incl]; positivity) fun u o => (profileDivisor_out o).ge
      exact mul_nonneg (Z.exp_pos u).le this) (by simp)
    rw [← (lin p).map_add, ← sum, z, mul_zero, zero_add]
    exact (sub_le_self _ (mul_nonneg this (c p).mirror.z_nonneg)).trans ((h.spreads p z).2 (profileDivisor Γ (θ + ω)) (by rw [map_add]; exact add_mem m o)).ge
  obtain ⟨t, χ, e⟩ := firsts (step 𝔭 • prime R 𝔭) ⟨.of (.inl (.inr 𝔭)), rfl⟩
  refine ⟨by simp [Prod.mk_zero_zero], χ, by simp [e, balance], funext fun p => .trans ?_ (name _ t χ e p)⟩
  have mass : ∫ v, prime R 𝔭 v = (fdeg n : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right ((integral_const_mul ..).symm.trans (Link.integral_spot R (some 𝔭)))
  rw [show w p (0, step 𝔭 • prime R 𝔭, 0) = _ from ((w p ∘ₗ .inr .. ∘ₗ .inl ..).map_smul (step 𝔭) (prime R 𝔭)).trans (congrArg _ ((sharp.rules p).prime 𝔭))]
  simp [Triple.deg₁, Triple.deg₂, integral_const_mul, mass, Cover.leg, mul_comm, div_eq_mul_inv]

end FormsAsCovers.Summit.Cover
