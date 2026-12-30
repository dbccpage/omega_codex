import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.AllVectors
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false

open Filter MeasureTheory Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
namespace WeakContainment
open GeneralLinearForms.KunzeStein.AllVectorsIntegrability (Rep ex adj all_vec sq_pow)
variable {Γ : Type} [Group Γ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Near (U : Γ →* H ≃ₗᵢ[ℂ] H) (V : Γ →* K ≃ₗᵢ[ℂ] K) (ζ : H) (ψ : K) (η : H) (φ : K) (b : ℝ) : Prop :=
  ∀ s, ‖⟪η, U s ζ⟫_ℂ - ⟪φ, V s ψ⟫_ℂ‖ ≤ b

theorem bdd (U : Γ →* H ≃ₗᵢ[ℂ] H) (η ξ : H) (s : Γ) : ‖⟪η, U s ξ⟫_ℂ‖ ≤ ‖η‖ * ‖ξ‖ := (norm_inner_le_norm _ _).trans_eq (by simp)

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] {m : Measure Γ}
  [CompleteSpace H] [CompleteSpace K] {U : Γ →* H ≃ₗᵢ[ℂ] H} {V : Γ →* K ≃ₗᵢ[ℂ] K} {F : Γ → ℂ} {A : H →L[ℂ] H} {B : K →L[ℂ] K}

omit [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [CompleteSpace H] in
theorem int (hU : ∀ ξ, Continuous fun s => U s ξ) (hF : Integrable F m) (η ξ : H) : Integrable (fun s => F s * ⟪η, U s ξ⟫_ℂ) m :=
  hF.mul_bdd (continuous_const.inner (hU ξ)).aestronglyMeasurable (.of_forall (bdd U η ξ))

omit [IsTopologicalGroup Γ] in
theorem step (hU : ∀ ξ, Continuous fun s => U s ξ) (hV : ∀ ξ, Continuous fun s => V s ξ) (hF : Integrable F m) (hA : Rep m U F A) (hB : Rep m V F B)
    {ζ η : H} {ψ φ : K} {b : ℝ} (h : Near U V ζ ψ η φ b) : Near U V ζ ψ (adjoint A η) (adjoint B φ) ((∫ s, ‖F s‖ ∂m) * b) := fun s => by
  rw [adjoint_inner_left, adjoint_inner_left, hA, hB, ← integral_sub (int hU hF _ _) (int hV hF _ _), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hF.norm.mul_const b) (.of_forall fun t => ?_)
  have := h (t * s)
  rw [map_mul, map_mul] at this
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

theorem steps [m.IsInvInvariant] (hU : ∀ ξ, Continuous fun s => U s ξ) (hV : ∀ ξ, Continuous fun s => V s ξ) (hF : Integrable F m) (hA : Rep m U F A) (hB : Rep m V F B)
    {ζ η : H} {ψ φ : K} {b : ℝ} (h : Near U V ζ ψ η φ b) (k : ℕ) :
    Near U V ζ ψ (((adjoint A * A) ^ k) η) (((adjoint B * B) ^ k) φ) (((∫ s, ‖F s‖ ∂m) ^ 2) ^ k * b) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hF' : Integrable (fun s => conj (F s⁻¹)) m :=
      hF.comp_inv.mono (Complex.continuous_conj.comp_aestronglyMeasurable hF.comp_inv.1) (.of_forall fun s => by simp)
    have h1 := step hU hV hF' (adj hA) (adj hB) ih
    simp only [Complex.norm_conj, adjoint_adjoint] at h1
    rw [integral_inv_eq_self (fun s => ‖F s‖) m] at h1
    have h2 := step hU hV hF hA hB h1
    rw [pow_succ' (adjoint A * A), pow_succ' (adjoint B * B)]
    intro s
    exact (h2 s).trans_eq (by ring)

theorem norm_le [m.IsInvInvariant] (hU : ∀ ξ, Continuous fun s => U s ξ) (hV : ∀ ξ, Continuous fun s => V s ξ) (hF : Integrable F m) (hA : Rep m U F A) (hB : Rep m V F B)
    {S : Set H} (hS : Dense (Submodule.span ℂ S : Set H))
    (h : ∀ ζ ∈ S, ∀ r > (1 : ℝ), ∀ ρ > (0 : ℝ), ∃ (ψ : K) (M N : ℝ), 0 ≤ M ∧ 0 ≤ N ∧ ∀ k : ℕ, ∃ φ, ‖φ‖ ≤ r ^ k * M ∧ Near U V ζ ψ ζ φ (N * ρ ^ k)) : ‖A‖ ≤ ‖B‖ := by
  have hT : IsSelfAdjoint (adjoint A * A) := IsSelfAdjoint.star_mul_self A
  have eA : ‖adjoint A * A‖ = ‖A‖ * ‖A‖ := norm_adjoint_comp_self A
  have eB : ‖adjoint B * B‖ = ‖B‖ * ‖B‖ := norm_adjoint_comp_self B
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [← eA, ← eB]
  refine le_of_forall_gt_imp_ge_of_dense fun Λ hΛ => ?_
  have st := fun (ζ : H) (ψ φ : K) (b : ℝ) (h : Near U V ζ ψ ζ φ b) => steps hU hV hF hA hB h
  have hL : 0 ≤ (∫ s, ‖F s‖ ∂m) ^ 2 := sq_nonneg _
  generalize (∫ s, ‖F s‖ ∂m) ^ 2 = L at st hL
  generalize adjoint B * B = W at st hΛ
  have hc := norm_nonneg W
  have hΛ0 : 0 < Λ := hc.trans_lt hΛ
  refine opNorm_le_bound _ hΛ0.le (all_vec hT hΛ0 hS fun ζ hζ => ?_)
  have hr : 1 < 2 * Λ / (Λ + ‖W‖) := by rw [one_lt_div (by positivity)]; linarith
  have hr' : ‖W‖ * (2 * Λ / (Λ + ‖W‖)) ≤ Λ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have hρ : 0 < Λ / (L + 1) := by positivity
  have hρ' : L * (Λ / (L + 1)) ≤ Λ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨ψ, M, N, hM, hN, h⟩ := h ζ hζ _ hr _ hρ
  generalize 2 * Λ / (Λ + ‖W‖) = r at h hr hr'
  generalize Λ / (L + 1) = ρ at h hρ hρ'
  have hr0 : 0 < r := one_pos.trans hr
  have h3 : ∀ k, 0 < k → ‖⟪((adjoint A * A) ^ k) ζ, ζ⟫_ℂ‖ ≤ (N + M * ‖ψ‖) * Λ ^ k := fun k hk => by
    obtain ⟨φ, h1, h2⟩ := h k
    have h4 := st _ _ _ _ h2 k 1
    simp only [map_one, LinearIsometryEquiv.coe_one, id] at h4
    have h5 : ‖⟪(W ^ k) φ, ψ⟫_ℂ‖ ≤ ‖W‖ ^ k * (r ^ k * M) * ‖ψ‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((W ^ k).le_opNorm φ).trans (mul_le_mul (norm_pow_le' W hk) h1 (norm_nonneg _) (by positivity))) (norm_nonneg _))
    have h6 : (‖W‖ * r) ^ k ≤ Λ ^ k := pow_le_pow_left₀ (by positivity) hr' k
    have h7 : (L * ρ) ^ k ≤ Λ ^ k := pow_le_pow_left₀ (by positivity) hρ' k
    have h8 := norm_sub_norm_le ⟪((adjoint A * A) ^ k) ζ, ζ⟫_ℂ ⟪(W ^ k) φ, ψ⟫_ℂ
    have h9 := mul_le_mul_of_nonneg_left h7 hN
    have h10 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hM (norm_nonneg ψ))
    rw [mul_pow] at h9 h10
    calc _ ≤ L ^ k * (N * ρ ^ k) + ‖W‖ ^ k * (r ^ k * M) * ‖ψ‖ := by linarith
      _ = N * (L ^ k * ρ ^ k) + M * ‖ψ‖ * (‖W‖ ^ k * r ^ k) := by ring
      _ ≤ N * Λ ^ k + M * ‖ψ‖ * Λ ^ k := add_le_add h9 h10
      _ = _ := by ring
  refine ⟨√(N + M * ‖ψ‖), fun k hk => ?_⟩
  refine abs_le_of_sq_le_sq' (h := ?_) (hb := by positivity) |>.2
  rw [sq_pow hT, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  exact h3 _ (by omega)

section
omit [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [BorelSpace Γ]
theorem pw {c : Γ → ℂ} (hc : ∀ q > (2 : ℝ), MemLp c (.ofReal q) m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 2 < b * a) : MemLp (fun x => ‖c x‖ ^ a) (.ofReal b) m := by
  have := (hc _ h).norm_rpow_div (.ofReal a)
  rwa [ENNReal.toReal_ofReal ha.le, ENNReal.ofReal_mul hb.le, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top, mul_one] at this

theorem split {c : Γ → ℂ} (hm : Measurable c) (hc : ∀ q > (2 : ℝ), MemLp c (.ofReal q) m) {r ρ : ℝ} (hr : 1 < r) (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∃ φ : Lp ℂ 2 m, ‖φ‖ ≤ r ^ k * M ∧ ∀ᵐ x ∂m, ‖c x - star (φ x)‖ ≤ ρ ^ k := by
  obtain ⟨e, he, he0⟩ : ∃ e : ℝ, ρ ^ e < r ∧ e < 0 := by
    have h1 : ∀ᶠ e : ℝ in 𝓝 0, ρ ^ e < r := ((Real.continuous_const_rpow hρ.ne').tendsto 0).eventually (gt_mem_nhds (by simpa using hr))
    exact ((h1.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and self_mem_nhdsWithin).exists
  have hd : MemLp (fun x => ‖c x‖ ^ (1 - e)) 2 m := by
    simpa using pw hc (a := 1 - e) (b := 2) (by linarith) two_pos (by linarith)
  refine ⟨‖hd.toLp _‖, norm_nonneg _, fun k => ?_⟩
  have hδ : 0 < ρ ^ k := pow_pos hρ k
  let g : Γ → ℂ := fun x => if ρ ^ k < ‖c x‖ then conj (c x) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const hm.norm) (Complex.continuous_conj.measurable.comp hm) measurable_const
  have hb : ∀ x, ‖g x‖ ≤ r ^ k * ‖‖c x‖ ^ (1 - e)‖ := fun x => by
    have hr0 : 0 < r := one_pos.trans hr
    simp only [g]
    split_ifs with h
    · have h0 := hδ.trans h
      have h1 : ‖c x‖ ^ e ≤ r ^ k := by
        refine (Real.rpow_le_rpow_of_nonpos hδ h.le he0.le).trans ?_
        rw [← Real.rpow_pow_comm hρ.le]
        exact pow_le_pow_left₀ (by positivity) he.le k
      have h2 : ‖c x‖ = ‖c x‖ ^ e * ‖c x‖ ^ (1 - e) := by rw [← Real.rpow_add h0]; simp
      rw [Complex.norm_conj, Real.norm_of_nonneg (by positivity)]
      exact h2.trans_le (mul_le_mul_of_nonneg_right h1 (by positivity))
    · rw [norm_zero]; positivity
  have hg2 : MemLp g 2 m := hd.of_le_mul hg.aestronglyMeasurable (.of_forall hb)
  refine ⟨hg2.toLp _, Lp.norm_le_mul_norm_of_ae_le_mul ?_, ?_⟩
  · filter_upwards [hg2.coeFn_toLp, hd.coeFn_toLp] with x h1 h2
    rw [h1, h2]; exact hb x
  · filter_upwards [hg2.coeFn_toLp] with x h1
    rw [h1]
    simp only [g]
    split_ifs with h
    · simpa using hδ.le
    · simpa using h
end

variable [m.IsHaarMeasure]

variable (m) in
def leftRegularRepresentation : Γ →* Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 m := MonoidHom.mk' (fun s =>
    { toFun := fun φ => (DomMulAct.mk s)⁻¹ • φ
      invFun := fun φ => DomMulAct.mk s • φ
      map_add' := fun φ ψ => smul_add _ φ ψ
      map_smul' := fun a φ => smul_comm _ a φ
      left_inv := fun φ => smul_inv_smul _ φ
      right_inv := fun φ => inv_smul_smul _ φ
      norm_map' := fun φ => DomMulAct.norm_smul_Lp _ φ })
  fun s t => LinearIsometryEquiv.ext fun φ => by
    change (DomMulAct.mk (s * t))⁻¹ • φ = (DomMulAct.mk s)⁻¹ • (DomMulAct.mk t)⁻¹ • φ
    rw [DomMulAct.mk_mul, mul_inv_rev]
    exact (smul_smul (DomMulAct.mk s)⁻¹ (DomMulAct.mk t)⁻¹ φ).symm

omit [SecondCountableTopology Γ] in
theorem reg_inner (φ ψ : Lp ℂ 2 m) (s : Γ) : ⟪ψ, leftRegularRepresentation m s φ⟫_ℂ = ∫ x, φ (s⁻¹ * x) * star (ψ x) ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [DomMulAct.smul_Lp_ae_eq (DomMulAct.mk s)⁻¹ φ] with x hx
  have hx' : (leftRegularRepresentation m s φ) x = φ (s⁻¹ * x) := hx
  rw [hx', RCLike.inner_apply]
  rfl

theorem reg_cont [LocallyCompactSpace Γ] [T2Space Γ] (φ : Lp ℂ 2 m) : Continuous fun s => leftRegularRepresentation m s φ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have h : Continuous fun s : Γ => DomMulAct.mk s⁻¹ • φ := (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
  exact h

omit [CompleteSpace H] in
theorem near (hU : ∀ ξ, Continuous fun s => U s ξ) {φ ψ : Lp ℂ 2 m} (hψ : Integrable ψ m) (hA : Rep m U ψ A) (η ξ : H) {δ : ℝ}
    (h : ∀ᵐ x ∂m, ‖⟪η, U x ξ⟫_ℂ - star (φ x)‖ ≤ δ) : Near U (leftRegularRepresentation m) (A ξ) ψ η φ ((∫ x, ‖ψ x‖ ∂m) * δ) := fun s => by
  have e1 : ∀ ζ, ⟪η, U s ζ⟫_ℂ = ⟪U s⁻¹ η, ζ⟫_ℂ := fun ζ => by
    rw [← (U s).inner_map_map (U s⁻¹ η), map_inv]; simp
  have e2 : ⟪η, U s (A ξ)⟫_ℂ = ∫ x, ψ (s⁻¹ * x) * ⟪η, U x ξ⟫_ℂ ∂m := by
    rw [e1, hA, ← integral_mul_left_eq_self (fun x => ψ (s⁻¹ * x) * ⟪η, U x ξ⟫_ℂ) s]
    simp only [← e1, inv_mul_cancel_left, map_mul]
    rfl
  have i0 := hψ.comp_mul_left s⁻¹
  have i1 := int hU i0 η ξ
  have i2 : Integrable (fun x => ψ (s⁻¹ * x) * (⟪η, U x ξ⟫_ℂ - star (φ x))) m :=
    i0.mul_bdd ((continuous_const.inner (hU ξ)).aestronglyMeasurable.sub (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ))) h
  have i3 : Integrable (fun x => ψ (s⁻¹ * x) * star (φ x)) m := (i1.sub i2).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  rw [e2, reg_inner, ← integral_sub i1 i3, ← integral_mul_left_eq_self (fun x => ‖ψ x‖) s⁻¹, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i0.norm.mul_const δ) (h.mono fun x hx => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem total (hU : ∀ ξ, Continuous fun s => U s ξ) (hq : ∀ u v, ∀ q > (2 : ℝ), MemLp (fun s => ⟪v, U s u⟫_ℂ) (.ofReal q) m) :
    Dense (Submodule.span ℂ {ζ | ∃ (ψ : Lp ℂ 2 m) (G : H →L[ℂ] H) (ξ : H), Integrable ψ m ∧ Rep m U ψ G ∧ ζ = G ξ} : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro η hη
  by_contra h0
  have hc : Continuous fun s => ⟪η, U s η⟫_ℂ := continuous_const.inner (hU η)
  have hp := hq η η
  have h1 : ⟪η, U 1 η⟫_ℂ ≠ 0 := by simpa using h0
  generalize hce : (fun s => ⟪η, U s η⟫_ℂ) = c at hc hp
  have hce' : ∀ s, ⟪η, U s η⟫_ℂ = c s := congrFun hce
  rw [hce'] at h1
  let g : Γ → ℂ := fun x => ((‖c x‖ ^ 2 : ℝ) : ℂ) * conj (c x)
  have hg : Continuous g := (Complex.continuous_ofReal.comp (hc.norm.pow 2)).mul (Complex.continuous_conj.comp hc)
  have hb : ∀ x, ‖g x‖ ≤ ‖c x‖ ^ 3 := fun x => by
    simp only [g, norm_mul, Complex.norm_real, Complex.norm_conj, norm_pow, norm_norm]
    exact (pow_succ _ _).ge
  have p1 : MemLp (fun x => ‖c x‖ ^ 3) 1 m := by simpa using pw hp (a := 3) (b := 1) (by norm_num) one_pos (by norm_num)
  have p2 : MemLp (fun x => ‖c x‖ ^ 3) 2 m := by simpa using pw hp (a := 3) (b := 2) (by norm_num) two_pos (by norm_num)
  have p4 : MemLp (fun x => ‖c x‖ ^ 4) 1 m := by simpa using pw hp (a := 4) (b := 1) (by norm_num) one_pos (by norm_num)
  have g2 : MemLp g 2 m := p2.mono' hg.aestronglyMeasurable (.of_forall hb)
  have g1 : Integrable (g2.toLp g) m := (memLp_one_iff_integrable.1 (p1.mono' hg.aestronglyMeasurable (.of_forall hb))).congr g2.coeFn_toLp.symm
  obtain ⟨G, hG⟩ := ex hU g1
  have hz : ⟪η, G η⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ η).1 hη _ (Submodule.subset_span ⟨_, G, η, g1, hG, rfl⟩)
  have e : ⟪η, G η⟫_ℂ = ((∫ x, ‖c x‖ ^ 4 ∂m : ℝ) : ℂ) := by
    rw [hG, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [g2.coeFn_toLp] with x hx
    rw [hx, hce']
    simp only [g]
    rw [mul_assoc, Complex.conj_mul']
    push_cast; ring
  have hpos := integral_pos_of_integrable_nonneg_nonzero (f := fun x => ‖c x‖ ^ 4) (x := 1) (hc.norm.pow 4) (memLp_one_iff_integrable.1 p4) (fun x => pow_nonneg (norm_nonneg (c x)) 4)
    (pow_ne_zero 4 (norm_ne_zero_iff.2 h1))
  rw [e, Complex.ofReal_eq_zero] at hz
  exact hpos.ne' hz
end WeakContainment

open GeneralLinearForms.KunzeStein.AllVectorsIntegrability (ex) in
theorem s_weak : St_weak := by
  intro Γ _ _ _ _ _ _ _ _ m _ _ _ H _ _ _ U hU hq f hf C hC u v
  obtain ⟨A, hA⟩ := ex hU hf
  obtain ⟨B, hB⟩ := ex (U := WeakContainment.leftRegularRepresentation m) WeakContainment.reg_cont hf
  have hC' : ∀ φ ψ : Lp ℂ 2 m, ‖⟪ψ, B φ⟫_ℂ‖ ≤ C * ‖φ‖ * ‖ψ‖ := fun φ ψ => by
    rw [hB]; simp only [WeakContainment.reg_inner]; exact hC φ ψ
  have h0 : 0 ≤ C := by
    obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : Γ)
    have hφ : 0 < ‖indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top (μ := m)).ne (1 : ℂ)‖ := by
      rw [norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (m.measure_pos_of_mem_nhds h1).ne' hK.measure_lt_top.ne) _
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC' _ _)) hφ) hφ
  have hBC : ‖B‖ ≤ C := opNorm_le_bound _ h0 fun φ => by
    have h1 := hC' φ (B φ)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
    rcases (norm_nonneg (B φ)).eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right h1 h
  have hAB : ‖A‖ ≤ ‖B‖ := WeakContainment.norm_le hU WeakContainment.reg_cont hf hA hB (WeakContainment.total hU hq) (by
    rintro _ ⟨ψ, G, ξ, hψ, hG, rfl⟩ r hr ρ hρ
    obtain ⟨M, hM, h⟩ := WeakContainment.split (continuous_const.inner (hU ξ)).measurable (hq ξ (G ξ)) hr hρ
    refine ⟨ψ, M, ∫ x, ‖ψ x‖ ∂m, hM, integral_nonneg fun x => norm_nonneg _, fun k => ?_⟩
    obtain ⟨φ, h1, h2⟩ := h k
    exact ⟨φ, h1, WeakContainment.near hU hψ hG _ _ h2⟩)
  rw [← hA, mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le (hAB.trans hBC) u) (norm_nonneg _))

end MainClauses.ArithmeticGeometry.Infinity
