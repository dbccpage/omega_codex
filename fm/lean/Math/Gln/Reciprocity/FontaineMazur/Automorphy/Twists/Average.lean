import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.PoincareTerms

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

section

variable {X Y : Type} [TopologicalSpace Y] {F : X → Y → ℂ}

structure Dominated (F : X → Y → ℂ) : Prop where
  continuous : ∀ i, Continuous (F i)
  bound : ∀ K, IsCompact K → ∃ B : X → ℝ, Summable B ∧ ∀ i, ∀ y ∈ K, ‖F i y‖ ≤ B i

theorem Dominated.continuous_tsum [WeaklyLocallyCompactSpace Y] (h : Dominated F) : Continuous fun y => ∑' i, F i y := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨K, hK, mem⟩ := exists_compact_mem_nhds y
  obtain ⟨B, hB, le⟩ := h.bound K hK
  exact (continuousOn_tsum (fun i => (h.continuous i).continuousOn) hB le).continuousAt mem

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]

theorem Dominated.tsum_integral [Countable X] (h : Dominated F) {K} (hK : IsCompact K) :
    ∑' i, ∫ y in K, F i y ∂μ = ∫ y in K, ∑' i, F i y ∂μ := by
  obtain ⟨B, hB, le⟩ := h.bound K hK
  exact integral_tsum_of_summable_integral_norm (fun i => (h.continuous i).continuousOn.integrableOn_compact hK)
    ((hB.mul_right (μ.real K)).of_norm_bounded fun i =>
      norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (by simpa using le i))

theorem exists_integral_ne_zero [LocallyCompactSpace Y] [μ.IsOpenPosMeasure] {f : Y → ℂ} (hf : Continuous f) {y} (ne : f y ≠ 0)
    {U} (hU : U ∈ 𝓝 y) : ∃ K ⊆ U, IsCompact K ∧ ∫ x in K, f x ∂μ ≠ 0 := by
  have pos := norm_pos_iff.2 ne
  obtain ⟨K, mem, sub, hK⟩ := local_compact_nhds (inter_mem hU (hf.tendsto y (Metric.closedBall_mem_nhds _ (half_pos pos))))
  refine ⟨K, fun x h => (sub h).1, hK, fun zero => ?_⟩
  have vol : 0 < μ.real K := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds mem).ne' hK.measure_ne_top
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => f x - f y) (hK.measure_lt_top (μ := μ))
    fun x h => mem_closedBall_iff_norm.1 (sub h).2
  rw [integral_sub (hf.continuousOn.integrableOn_compact hK) (integrableOn_const hK.measure_ne_top), zero,
    setIntegral_const, zero_sub, norm_neg, norm_smul, norm_of_nonneg vol.le] at h
  nlinarith

end

variable {E : Type} [Field E] [NumberField E] {M r p q q₁ A κ : ℕ} {C : ℝ} {W : G E r → ℂ}

theorem isOpen_integral : IsOpen {x : Adele E | ∀ v, ‖at_ v x‖ ≤ 1} := by
  simpa only [Nat.cast_one, norm_one] using isOpen_multiples (K := E) one_pos

variable (E) in
theorem exists_residues (hp : 0 < p) : ∃ L : ℕ, ∀ c, ∃ s : Finset (Adele E), s.card ≤ L ^ c ∧
    ∀ x, (∀ v, ‖at_ v x‖ ≤ 1) → ∃ d ∈ s, ∀ v, ‖at_ v (x - d)‖ ≤ ‖((p ^ c : ℕ) : v.adicCompletion E)‖ := by
  obtain ⟨t, ht⟩ := ((isCompact_singleton (x := (0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E))).prod (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := E))).elim_finite_subcover
    (fun d : Adele E => (· - d) ⁻¹' {x | ∀ v, ‖at_ v x‖ ≤ ‖(p : v.adicCompletion E)‖})
    (fun d => (isOpen_multiples hp).preimage (continuous_sub_right d)) fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
  refine ⟨t.card, fun c => ?_⟩
  induction c with
  | zero => exact ⟨{0}, le_rfl, fun x h => ⟨0, by simp, by simpa only [sub_zero, pow_zero, Nat.cast_one, norm_one]⟩⟩
  | succ c ih =>
    obtain ⟨s, card, hs⟩ := ih
    refine ⟨Finset.image₂ (fun e d => d + p * e) s t, (Finset.card_image₂_le ..).trans (Nat.mul_le_mul_right _ card), fun x h => ?_⟩
    obtain ⟨d, hd, le⟩ := Set.mem_iUnion₂.1 (ht (a := (0, x.2)) ⟨rfl, h⟩)
    replace le : ∀ v, ‖at_ v (x - d)‖ ≤ ‖(p : v.adicCompletion E)‖ := le
    obtain ⟨y, hy⟩ := (isUnit_natCast (K := E) hp).dvd (a := x - d)
    obtain ⟨e, he, le'⟩ := hs y fun v => (mul_le_iff_le_one_right (norm_natCast_pos v hp)).1
      (by simpa only [hy, map_mul, map_natCast, norm_mul] using le v)
    refine ⟨_, Finset.mem_image₂_of_mem he hd, fun v => ?_⟩
    grw [← sub_sub, hy, ← mul_sub, map_mul, map_natCast, norm_mul, le', pow_succ', Nat.cast_mul, norm_mul]

variable [IsCMField E] {b 𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ}

local instance instCountable_reciprocity : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)

local instance instCountableSubtypeGeneralLinearGroupIGMemSubgroupGG_reciprocity : Countable (GG r E) := Function.Injective.countable (f := fun γ i j => mat γ i j) fun _ _ => UnitaryLift.unitaryGroup_ext_mat

theorem Counts.dominated (h : Counts E r κ C) (hE : UnitaryLift.Unr E) {X Y : Type} [TopologicalSpace Y] {f : X → GG r E}
    (hf : Distinct f) {F : X → Y → ℂ} {φ : Y → UnitaryLift.AdelicOddUnitary E r} (hφ : Continuous φ) (cont : ∀ i, Continuous (F i)) {η : ℝ}
    (le : ∀ i y, ‖F i y‖ ≤ exp (η - κ * modHt (rationalPointsToAdelic₂ (f i) * φ y))) : Dominated F := by
  refine ⟨cont, fun K hK => ?_⟩
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_logHt.comp hφ).continuousOn
  refine ⟨_, h.summable hf (η + κ * B) 1, fun i y hy => (le i y).trans (exp_le_exp.2 ?_)⟩
  rw [mul_one]
  linarith [mul_le_mul_of_nonneg_left ((le_modHt_mul hE (rationalPointsToAdelic₂ (f i)) (φ y)).trans (add_le_add le_rfl (hB ⟨y, hy, rfl⟩)))
    κ.cast_nonneg]

variable (M q₁ b) in
def centralTerm (ε : unitary E) (g : UnitaryLift.AdelicOddUnitary E r) : ℂ := if InLevel M q₁ q₁ (rationalPointsToAdelic₂ (central r ε)) then b (rationalPointsToAdelic₂ (central r ε) * g) else 0

namespace Decays

theorem centralTerm_le (hb : Decays M A b) (hA : κ ≤ A) (q₁) :
    ∃ η, ∀ ε g, ‖centralTerm M q₁ b ε g‖ ≤ exp (η - κ * modHt (rationalPointsToAdelic₂ (central r ε) * innerU M g)) := by
  obtain ⟨B, hB⟩ := hb.le
  refine ⟨B + A * logHt (1 : UnitaryLift.AdelicOddUnitary E r), fun ε g => ?_⟩
  unfold centralTerm
  generalize rationalPointsToAdelic₂ (central r ε) = z
  split_ifs with h
  · have le : modHt (z * innerU M g) ≤ modHt (innerU M (z * g)) + logHt (1 : UnitaryLift.AdelicOddUnitary E r) := by
      grw [show z * innerU M g = innerU M (z * g) * outerU M z from eq_of_unitaryInner_eq_of_unitaryOuter_eq M (by simp) (by simp), modHt_mul_le,
        logHt_outerU_le_of_integral h.integral]
    refine (hB _).trans (exp_le_exp.2 ?_)
    linarith [mul_le_mul (Nat.cast_le.2 hA) le (modHt_nonneg _) A.cast_nonneg]
  · rw [norm_zero]; positivity

theorem dominated (hb : Decays M A b) (hE : UnitaryLift.Unr E) (h : Counts E r κ C) (hA : κ ≤ A) (q₁) {φ : UnitaryLift.AdelicOddUnitary E r → UnitaryLift.AdelicOddUnitary E r}
    (hφ : Continuous φ) : Dominated fun ε g => centralTerm M q₁ b ε (φ g) := by
  obtain ⟨η, le⟩ := hb.centralTerm_le hA q₁
  exact h.dominated hE distinct_central (continuous_innerU.comp hφ)
    (fun ε => .if_const _ (hb.continuous.comp (continuous_const.mul hφ)) continuous_const) fun ε g => le ε (φ g)

theorem centralSum_inner (hb : Decays M A b) (g) : centralSum M q₁ b (innerU M g) = centralSum M q₁ b g :=
  tsum_congr fun _ => if_congr .rfl (hb.congr (by simp)) rfl

theorem centralSum_whittaker (hb : Decays M A b) {u} (hu : u ∈ OddUnitaryBorelRadical r (Adele E)) (g) :
    centralSum M q₁ b (u * g) = psi E ((1 - outerOne E M) * whittakerArgument u) * centralSum M q₁ b g := by
  simp only [centralSum, ← tsum_mul_left, (rationalPoint_central_commute _ u).left_comm, hb.whittaker u hu, mul_ite, mul_zero]

theorem centralSum_le (hb : Decays M A b) (hE : UnitaryLift.Unr E) (h : Counts E r κ (exp C)) {l : ℕ} (hA : κ + 2 * l ≤ A) (q₁) :
    ∃ η, ∀ y, ‖centralSum M q₁ b (mG y)‖ ≤ exp (η - l * modHt (mG (innerPart M y))) := by
  obtain ⟨η, le⟩ := hb.centralTerm_le hA q₁
  obtain ⟨B, hB⟩ := exists_logHt_le_of_entries E r
  have key (ε) (y : G E r) : modHt (mG y) ≤ 2 * modHt (rationalPointsToAdelic₂ (central r ε) * mG y) + (B + 1) := by
    obtain ⟨z, -, e⟩ := exists_rationalPoint_central (r := r) ε
    obtain ⟨u, hu, lt⟩ := exists_modHt (central r z * mG y)
    have mid : mat (u * (central r z * mG y)) (.inr ()) (.inr ()) = z.1 := by
      rw [← mul_assoc]; exact (middle_mul_leviElement ..).trans (middle_mul_central hu z)
    have := hB (u * (central r z * mG y)) (central r z) 0 le_rfl
      (fun i j => ⟨.inr (), .inr (), by rw [mid, mat_central, smul_one_eq_diagonal, diagonal_apply]; split_ifs <;> simp⟩)
      fun v i j => ⟨.inr (), .inr (), by rw [mid, mat_central, smul_one_eq_diagonal, diagonal_apply]; split_ifs <;> simp⟩
    rw [e]
    linarith [(central_comm z (mG y)).eq ▸ le_modHt_mul hE (mG y) (central r z)]
  refine ⟨η + l * (B + 1) + C, fun y => ?_⟩
  rw [add_sub_right_comm]
  refine h.norm_tsum_le (g := mG (innerPart M y)) distinct_central fun ε => (le ε (mG y)).trans (exp_le_exp.2 ?_)
  rw [unitaryInner_leviElement]; push_cast
  linarith [mul_le_mul_of_nonneg_left (key ε (innerPart M y)) l.cast_nonneg]

end Decays

variable {m : UnitaryLift.BorelRadicalQuotientMeasure E r} {Ω : Set (UnitaryLift.AdelicOddUnitary E r)} {g₀ : UnitaryLift.AdelicOddUnitary E r}

local instance instIsHaarMeasureSubtypeGeneralLinearGroupIGAKMemSubgroupGAμ : m.μ.IsHaarMeasure := m.haar

variable (M m Ω g₀) in
def mean (F : UnitaryLift.AdelicOddUnitary E r → ℂ) (g : UnitaryLift.AdelicOddUnitary E r) : ℂ := ∫ x in Ω, F (g * innerU M (g₀ * x)) ∂m.μ

protected theorem Decays.mean (hb : Decays M A b) (hE : UnitaryLift.Unr E) (hΩ : IsCompact Ω) : Decays M A (mean M m Ω g₀ b) := by
  have cont := hb.continuous
  have : FirstCountableTopology (UnitaryLift.AdelicOddUnitary E r) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  refine ⟨continuous_parametric_integral_of_continuous (by fun_prop) hΩ,
    fun g => integral_congr_ae (.of_forall fun x => hb.congr (by simp)), fun u hu g => ?_, ?_⟩
  · simp only [mean, mul_assoc, hb.whittaker u hu, integral_const_mul]
  obtain ⟨C, hC⟩ := hb.le
  obtain ⟨B, hB⟩ := hΩ.bddAbove_image (f := fun x => logHt (innerU M (g₀ * x))) (Continuous.continuousOn (by fun_prop))
  refine ⟨C + A * B + m.μ.real Ω, fun g => ?_⟩
  rw [add_sub_right_comm, exp_add]
  refine (norm_setIntegral_le_of_norm_le_const hΩ.measure_lt_top fun x hx => (hC _).trans (exp_le_exp.2 ?_)).trans
    (mul_le_mul_of_nonneg_left (le_exp_self _) (exp_pos _).le)
  rw [map_mul _ g, innerU_innerU]
  linarith [mul_le_mul_of_nonneg_left ((le_modHt_mul hE (innerU M g) (innerU M (g₀ * x))).trans
    (add_le_add le_rfl (hB ⟨x, hx, rfl⟩))) A.cast_nonneg]

protected theorem IsExtension.mean (h : IsExtension M q₁ q b W 𝒲) : IsExtension M q₁ q (mean M m Ω g₀ b) W (mean M m Ω g₀ 𝒲) where
  whittaker u hu g := by simp only [mean, mul_assoc, h.whittaker u hu, integral_const_mul]
  eq y k hk := by simp only [mean, mul_assoc, h.eq y _ (hk.mul_inner _), integral_mul_const]
  support g ne := let ⟨_, hx⟩ := exists_ne_zero_of_integral_ne_zero ne; h.support_inner hx

theorem Decays.exists_mean (hb : Decays M A b) (hE : UnitaryLift.Unr E) (h : Counts E r κ C) (hA : κ ≤ A) (ne : centralSum M q₁ b g₀ ≠ 0)
    (m : UnitaryLift.BorelRadicalQuotientMeasure E r) {U} (hU : U ∈ 𝓝 1) : ∃ Ω ⊆ U, IsCompact Ω ∧ centralSum M q₁ (mean M m Ω g₀ b) 1 ≠ 0 := by
  have dom := hb.dominated hE h hA q₁ (φ := fun x => innerU M (g₀ * x)) (by fun_prop)
  obtain ⟨Ω, sub, hΩ, int⟩ := exists_integral_ne_zero m.μ dom.continuous_tsum (y := 1)
    (by rwa [← hb.centralSum_inner, ← mul_one g₀] at ne) hU
  refine ⟨Ω, sub, hΩ, ne_of_eq_of_ne ((tsum_congr fun ε => ?_).trans (dom.tsum_integral m.μ hΩ)) int⟩
  unfold centralTerm
  split_ifs
  exacts [by rw [mul_one]; rfl, (integral_zero ..).symm]

theorem IsExtension.poincare_mean (h : IsExtension M q₁ q b W 𝒲) (hb : Continuous b) (hE : UnitaryLift.Unr E) (counts : Counts E r κ C)
    {η} (le : ∀ g, ‖𝒲 g‖ ≤ exp (η - κ * modHt g)) (hΩ : IsCompact Ω) (g) :
    poincare (mean M m Ω g₀ 𝒲) g = ∫ x in Ω, poincare 𝒲 (g * innerU M g₀ * innerU M x) ∂m.μ := by
  have : Countable (GG r E ⧸ OddUnitaryBorelRadical r E) := Quotient.countable
  refine Eq.trans ?_ ((counts.dominated hE distinct_out (φ := fun x => g * innerU M g₀ * innerU M x)
    (F := fun γ x => 𝒲 (rationalPointsToAdelic₂ γ.out⁻¹ * (g * innerU M g₀ * innerU M x))) (by fun_prop)
    (fun γ => by simp only [← mul_assoc]; exact h.continuous_inner hb _) fun _ _ => le _).tsum_integral m.μ hΩ)
  simp only [poincare, mean, map_mul, mul_assoc]

variable (E r) in
def integralPoints : Set (UnitaryLift.AdelicOddUnitary E r) := {g | ∀ i j, (∀ v, ‖at_ v (mat g i j)‖ ≤ 1) ∧ ∀ v, ‖at_ v (mat g⁻¹ i j)‖ ≤ 1}

theorem integralPoints_mem_nhds : integralPoints E r ∈ 𝓝 1 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have h : ∀ᶠ g : UnitaryLift.AdelicOddUnitary E r in 𝓝 1, ∀ v, ‖at_ v (mat g i j)‖ ≤ 1 :=
    (isOpen_integral.preimage (UnitaryLift.mat_entry_cont i j)).mem_nhds fun v => by
      simp only [UnitaryLift.mat_one, Matrix.one_apply]; split_ifs <;> simp
  exact h.and ((continuous_inv.tendsto' 1 1 inv_one).eventually h)

variable (E M r) in
theorem exists_representatives (hp : 0 < p) : ∃ L : ℕ, ∀ c : ℕ, ∃ s : Finset (UnitaryLift.AdelicOddUnitary E r), s.card ≤ exp (c * L) ∧
    ↑s ⊆ integralPoints E r ∧ ∀ x ∈ integralPoints E r, ∃ k ∈ s, Congruent M (p ^ c) x k := by
  obtain ⟨L, hL⟩ := exists_residues E hp
  refine ⟨L ^ Fintype.card (UnitaryLift.OddUnitaryIndex r × UnitaryLift.OddUnitaryIndex r), fun c => ?_⟩
  obtain ⟨t, card, ht⟩ := hL c
  choose d mem le using fun (x : integralPoints E r) (i : UnitaryLift.OddUnitaryIndex r × UnitaryLift.OddUnitaryIndex r) => ht _ (x.2 i.1 i.2).1
  have : Nonempty (integralPoints E r) := ⟨1, mem_of_mem_nhds integralPoints_mem_nhds⟩
  refine ⟨(Fintype.piFinset fun _ => t).image fun e => (Function.invFun d e).1, ?_, ?_, fun x hx =>
    ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 (mem ⟨x, hx⟩)), fun v _ i j => ?_⟩⟩
  · grw [Finset.card_image_le, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card, pow_right_comm, Nat.cast_pow,
      exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (le_exp_self _) c
  · rw [Finset.coe_image]; rintro _ ⟨e, -, rfl⟩; exact Subtype.prop _
  · have h := le (Function.invFun d (d ⟨x, hx⟩)) (i, j) v
    rw [Function.apply_invFun_apply (f := d), ← norm_neg, ← map_neg, neg_sub] at h
    rw [Matrix.sub_apply, ← sub_add_sub_cancel _ (d ⟨x, hx⟩ (i, j)), map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (le ⟨x, hx⟩ (i, j) v) h)

theorem exists_local_bound (hE : UnitaryLift.Unr E) (m : UnitaryLift.BorelRadicalQuotientMeasure E r) {K : Set (UnitaryLift.AdelicOddUnitary E r)} (hK : IsCompact K) :
    ∃ C : ℕ, ∀ P : UnitaryLift.AdelicOddUnitary E r → ℂ, Continuous P → (∀ γ g, P (rationalPointsToAdelic₂ γ * g) = P g) → ∀ η,
      eLpNorm P 2 (m.μ.restrict m.D) ≤ .ofReal (exp η) → ∀ g, ∫ x in K, ‖P (g * x)‖ ∂m.μ ≤ exp (C + η + C * logHt g) := by
  obtain ⟨B, ρ, pos, h⟩ := (UnitaryWhittaker.tDec' E _ _ (UnitaryWhittaker.unitaryDatumG E r) hE m.μ m.haar).2.1 m.D (UnitaryWhittaker.Pl.ΓG_eq (E := E) (n := r) ▸ m.fd) K hK
  obtain ⟨C, hC⟩ := exists_nat_ge (max B ρ)
  rw [max_le_iff] at hC
  refine ⟨C, fun P cont aut η le g => ?_⟩
  rw [integral_norm_eq_lintegral_enorm (f := fun x => P (g * x)) (Continuous.measurable (by fun_prop)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ((h P ⟨cont, ?_⟩
    (memLp_iff.2 (le.trans_lt ENNReal.ofReal_lt_top)) g).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← UnitaryWhittaker.Pl.ΓG_eq]; rintro _ ⟨γ, rfl⟩; exact aut γ
  · have := logHt_nonneg g
    rw [← exp_logHt, ← exp_mul, mul_comm _ ρ, exp_add, exp_add]
    gcongr
    exacts [hC.1.trans (le_exp_self _), ENNReal.toReal_le_of_le_ofReal (exp_pos _).le le, hC.2]

theorem exists_mean_le (hE : UnitaryLift.Unr E) (m : UnitaryLift.BorelRadicalQuotientMeasure E r) (M : ℕ) (hp : 0 < p) : ∃ U ∈ 𝓝 1, ∃ (B : ℝ) (L C : ℕ),
    ∀ Ω ⊆ U, ∀ P : UnitaryLift.AdelicOddUnitary E r → ℂ, Continuous P → (∀ γ g, P (rationalPointsToAdelic₂ γ * g) = P g) → ∀ c : ℕ,
      (∀ k, Congruent M (p ^ c) k 1 → Congruent M (p ^ c) k⁻¹ 1 → ∀ g, P (g * outerU M k) = P g) → ∀ η,
      eLpNorm P 2 (m.μ.restrict m.D) ≤ .ofReal (exp η) → ∀ g,
      ‖∫ x in Ω, P (g * innerU M x) ∂m.μ‖ ≤ exp (B + η + c * L + C * logHt g) := by
  obtain ⟨K, mem, int, hK⟩ := local_compact_nhds (integralPoints_mem_nhds (E := E) (r := r))
  obtain ⟨C, hC⟩ := exists_local_bound hE m hK
  obtain ⟨L, hL⟩ := exists_representatives E M r hp
  refine ⟨K, mem, C + C * logHt (1 : UnitaryLift.AdelicOddUnitary E r), L, C, fun Ω sub P cont aut c level η le g => ?_⟩
  obtain ⟨s, card, hs, cover⟩ := hL c
  have on {f : UnitaryLift.AdelicOddUnitary E r → ℝ} (hf : Continuous f) : IntegrableOn f K m.μ := hf.continuousOn.integrableOn_compact hK
  calc _ ≤ ∫ x in K, ‖P (g * innerU M x)‖ ∂m.μ := (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set (on (by fun_prop)) (.of_forall fun _ => norm_nonneg _) sub.eventuallyLE)
    _ ≤ ∫ x in K, ∑ k ∈ s, ‖P (g * outerU M k⁻¹ * x)‖ ∂m.μ := by
      refine setIntegral_mono_on (on (by fun_prop)) (on (by fun_prop)) hK.measurableSet fun x hx => ?_
      obtain ⟨k, hk, cong⟩ := cover x (int hx)
      rw [← level (k⁻¹ * x) (by simpa using cong.mul_left (g := k⁻¹) fun v _ i j => (hs hk i j).2 v)
        (by simpa using cong.symm.mul_left (g := x⁻¹) fun v _ i j => (int hx i j).2 v),
        show g * innerU M x * outerU M (k⁻¹ * x) = g * outerU M k⁻¹ * x from eq_of_unitaryInner_eq_of_unitaryOuter_eq M (by simp) (by simp [mul_assoc])]
      exact Finset.single_le_sum (f := fun k => ‖P (g * outerU M k⁻¹ * x)‖) (fun _ _ => norm_nonneg _) hk
    _ ≤ s.card • exp (C + η + C * (logHt g + logHt (1 : UnitaryLift.AdelicOddUnitary E r))) := by
      rw [integral_finsetSum _ fun k _ => on (by fun_prop)]
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk => (hC P cont aut η le _).trans ?_
      grw [logHt_mul_le, logHt_outerU_le_of_integral fun v _ i j => (hs hk i j).2 v]
    _ ≤ _ := by grw [nsmul_eq_mul, card, ← exp_add, exp_le_exp]; linarith

theorem exists_eLpNorm_le (hE : UnitaryLift.Unr E) (m : UnitaryLift.BorelRadicalQuotientMeasure E r) : ∃ C, ∀ (P : UnitaryLift.AdelicOddUnitary E r → ℂ) η, (∀ g, ‖P g‖ ≤ exp η) →
    AEStronglyMeasurable P (m.μ.restrict m.D) → eLpNorm P 2 (m.μ.restrict m.D) ≤ .ofReal (exp (C + η)) := by
  have fin := ((UnitaryWhittaker.tMeas' E _ _ (UnitaryWhittaker.unitaryDatumG E r) hE).2.2.2.1 m.μ m.haar).2.2 m.D (UnitaryWhittaker.Pl.ΓG_eq (E := E) (n := r) ▸ m.fd)
  refine ⟨(m.μ m.D ^ (2 : ENNReal).toReal⁻¹).toReal, fun P η h hP => (eLpNorm_le_of_ae_bound hP (.of_forall h)).trans ?_⟩
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le, Measure.restrict_apply_univ]
  gcongr ?_ * _
  exact (ENNReal.le_ofReal_iff_toReal_le (ENNReal.rpow_ne_top_of_nonneg (by positivity) fin.ne) (exp_pos _).le).2 (le_exp_self _)

end FontaineMazurTheory.Automorphy.Twists
