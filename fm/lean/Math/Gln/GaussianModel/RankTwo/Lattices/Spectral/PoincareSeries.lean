import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices
import Gln.GaussianModel.RankTwo.Lattices.Spectral.BigCellSum
import Gln.GaussianModel.RankTwo.Lattices.Spectral.FourierCoefficientBound

noncomputable section
namespace RankTwoForms.Lattices.Spectral
open Function MeasureTheory Set Angle
open scoped MatrixGroups Pointwise
variable {H : Subgroup G} {M k : FldInt} {σ : G}

structure Seed {E : Type} [NormedAddCommGroup E] (φ : G → E) : Prop where
  continuous : Continuous φ
  compact : HasCompactSupport φ

def cusp (σ : G) (M : FldInt) (z : Angle) : G ⧸ H := (lower (M * lift z) * σ : G)
def base (M : FldInt) : Angle → G ⧸ H := cusp 1 M

def Closes (H : Subgroup G) (M : FldInt) (σ : G) : Prop := ∀ a : FldInt, σ⁻¹ * lower (toAdele M * a) * σ ∈ H

namespace Closes
variable (P : Closes H M σ)
include P
theorem cusp_coe (θ : Adele) : (cusp σ M θ : G ⧸ H) = (lower (M * θ) * σ : G) := by
  rw [cusp, lift_coe, sub_eq_add_neg, mul_add, lower_add]
  exact (QuotientGroup.eq.2 (by simpa [mul_assoc] using P (-Adele.floor θ))).symm
theorem cusp_ofArch (x) : (cusp σ M (ofArch x) : G ⧸ H) = (lowerUnipotentAtInfinity M x * σ : G) := by rw [ofArch_apply, P.cusp_coe, lowerUnipotentAtInfinity]; congr 3; ext <;> simp
theorem continuous : Continuous (cusp (H := H) σ M) := isOpenQuotientMap_coe.continuous_comp_iff.1 (by simp only [comp_def, P.cusp_coe]; fun_prop)
end Closes

namespace Period
variable (P : Period H M)
include P
theorem inf_eq : Adele.inf (toArch M) = M := Prod.ext rfl (toModN_eq_zero.2 P.mem).symm
theorem closes : Closes H M 1 := fun a => by simpa using P.lower_mem a
theorem base_ofArch (x) : (base M (ofArch x) : G ⧸ H) = lowerUnipotentAtInfinity M x := by rw [base, P.closes.cusp_ofArch, mul_one]
theorem continuous_base : Continuous (base (H := H) M) := P.closes.continuous
end Period

def twist (M k : FldInt) (φ : G → ℝ) (g : G) : ℂ := ∫ y in dom, φ (g * lowerUnipotentAtInfinity M y) * angleCharacter k (ofArch y)
def smear (φ : G → ℝ) (f : G ⧸ H → ℝ) (x : G ⧸ H) : ℝ := ∫ g, φ g * f (g • x)
theorem smear_smul (φ) (f : G ⧸ H → ℝ) (r : G) (x) : smear φ f (r • x) = smear (φ <| · * r⁻¹) f x := by
  rw [smear, ← integral_mul_right_eq_self _ r⁻¹]; simp [smear, smul_smul]
theorem smear_mk (φ) (f : G ⧸ H → ℝ) (r : G) : smear φ f r = ∫ g, φ (g * r⁻¹) * f g := by simpa [smear] using smear_smul φ f r (1 : G)

def Decays (σ : G) (f : G ⧸ H → ℂ) (C : ℝ) : Prop := ∀ r : G, Bohr (fun x => f (r * lower (Adele.inf x) * σ : G)) (C * markNorm r ^ (-1 / 20 : ℝ))
theorem Decays.mono {f : G ⧸ H → ℂ} {C D} (h : Decays σ f C) (l : C ≤ D) : Decays σ f D := fun r =>
  (h r).congr (fun _ => rfl) (by have := markNorm_pos r; gcongr)

variable [IsLattice H]

theorem locallyIntegrable {f : G ⧸ H → ℝ} (h : Integrable f) : LocallyIntegrable fun g : G => f g := fun g => by
  obtain ⟨s, n, t⟩ := Maass.Adelic.AdelicHaarMeasure.exists_transversal_nhds H g
  have := h.smul_measure (IsLattice.finite (Λ := H))
  rw [← quotientMeasure_eq_smul, quotientMeasure_eq (t.fundamental _)] at this
  exact ⟨s, n, this.comp_measurable measurable_mk⟩

namespace Seed
section
variable {f : G → ℂ} (h : Seed f)
include h

variable (H) in
theorem exists_terms {K} (c : IsCompact K) : ∃ t : Finset H, ∀ g ∈ K, ∀ γ ∉ t, f (g * γ.1) = 0 :=
  have : DiscreteTopology {x // x ∈ (H : Set G)} := inferInstanceAs (DiscreteTopology H)
  ⟨((Subgroup.isClosed_of_discreteTopology (U := H)).isClosedEmbedding_subtypeVal.isCompact_preimage (c.inv.mul h.compact)).finite_of_discrete.toFinset,
    fun g m γ n => by_contra fun e => n ((Finite.mem_toFinset _).2 ⟨g⁻¹, by simpa, _, subset_tsupport _ e, by simp⟩)⟩

variable (H) in
theorem continuous_fold : Continuous (fold H f) := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 <| continuous_iff_continuousAt.2 fun g => by
  have := h.continuous
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds g
  obtain ⟨t, h⟩ := h.exists_terms H k
  exact .congr (f := fun g => ∑ γ ∈ t, f (g * γ)) (by fun_prop) (Filter.mem_of_superset n fun x m => ((fold_mk ..).trans (tsum_eq_sum (h x m))).symm)

variable (H) in
theorem bounded : ∃ B > 0, ∀ x, ‖fold H f x‖ ≤ B := by
  obtain ⟨B, p, b⟩ := (h.compact.image ((h.continuous_fold H).comp QuotientGroup.continuous_mk)).isBounded.exists_pos_norm_le
  refine ⟨B, p, fun x => ?_⟩
  by_cases! h : ∀ γ : H, f (x.out * γ) = 0
  · simp [fold, h, p.le]
  · exact h.elim fun γ e => b _ ⟨_, subset_tsupport _ e, by simp⟩

theorem unfold {F : G ⧸ H → ℝ} (i : Integrable F) : (covol H).toReal • ∫ x, fold H f x * F x = ∫ g, f g * F g := by
  rw [← (integral_fold H (f := fun g => f g * F g) (by simpa [mul_comm] using
    (locallyIntegrable i).integrable_smul_right_of_hasCompactSupport h.continuous h.compact)).2]
  simp [fold, tsum_mul_right]
end

variable {φ : G → ℝ} (h : Seed φ) {f : G ⧸ H → ℝ}
include h

theorem translate (r) : Seed fun g => φ (g * r) := ⟨h.continuous.comp (by fun_prop), h.compact.comp_homeomorph (.mulRight _)⟩

theorem exists_compact (M) : ∃ K, IsCompact K ∧ ∀ g ∉ K, ∀ y ∈ dom, φ (g * lowerUnipotentAtInfinity M y) = 0 :=
  ⟨_, h.compact.isCompact.mul (isCompact_dom.image (continuous_bigCellMatrix M).inv),
    fun g n y m => by_contra fun e => n ⟨_, subset_tsupport _ e, _, ⟨y, subset_closure m, rfl⟩, mul_inv_cancel_right ..⟩⟩

theorem twisted (M k) : Seed (twist M k φ) := by
  obtain ⟨K, c, z⟩ := h.exists_compact M
  obtain ⟨B, b⟩ := h.compact.exists_bound_of_continuous h.continuous
  have := h.continuous
  exact ⟨continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun _ => .of_forall fun _ => by simpa using b _)
    (integrable_const B) (.of_forall fun _ => by fun_prop), .intro c fun g n => setIntegral_eq_zero_of_forall_eq_zero fun y m => by simp [z g n y m]⟩

theorem coeff_eq (P : Closes H M σ) (m k r) : ({g | σ⁻¹ * g ∈ H} ∩ support (term M φ m k r)).Finite ∧
    ∑' γ : {g | σ⁻¹ * g ∈ H}, term M φ m k r γ = domVol * ∫ z, fold H (twist M k φ) (r • cusp σ M z) * angleCharacter m z := by
  have := h.continuous; have := (h.twisted M k).continuous; have := (h.twisted M k).continuous_fold H; have := P.continuous
  obtain ⟨t, z⟩ := (h.twisted M k).exists_terms H (isCompact_dom.image (f := fun x => r * (lowerUnipotentAtInfinity M x * σ)) (by fun_prop))
  replace z x (m : x ∈ dom) := z _ ⟨x, subset_closure m, rfl⟩
  have e γ : term M φ m k r (σ * γ) = ∫ x in dom, twist M k φ (r * (lowerUnipotentAtInfinity M x * σ) * γ) * angleCharacter m (ofArch x) := by
    simp only [term, glide]
    rw [Measure.volume_eq_prod, setIntegral_prod _ ((ContinuousOn.integrableOn_compact (isCompact_dom.prod isCompact_dom)
      (by fun_prop)).mono_set (prod_mono subset_closure subset_closure))]
    simp only [twist, waves, ← integral_mul_const, mul_assoc, mul_comm (angleCharacter k _)]
  have o (γ : H) (n : γ ∉ t) := (e γ).trans (setIntegral_eq_zero_of_forall_eq_zero fun x m => mul_eq_zero_of_left (z x m γ n) _)
  refine ⟨(t.finite_toSet.image (σ * ·.1)).subset fun g m => ⟨⟨_, m.1⟩, by_contra fun n => m.2 (by simpa using o _ n), by simp⟩, ?_⟩
  refine (((Equiv.mulLeft σ).subtypeEquiv (p := (· ∈ H)) (by simp)).tsum_eq _).symm.trans ((tsum_eq_sum o).trans ?_)
  rw [← integral_dom (by fun_prop)]
  simp only [e, P.cusp_ofArch]
  rw [← integral_finsetSum _ fun _ _ => (ContinuousOn.integrableOn_compact isCompact_dom (by fun_prop)).mono_set subset_closure]
  exact setIntegral_congr_fun measurableSet_dom fun x m => by simp [fold_mk, tsum_eq_sum (z x m), Finset.sum_mul]

theorem decays (o : M ≠ 0) (P : Closes H M σ) (S : Saves M {g | σ⁻¹ * g ∈ H}) (n : k ≠ 0) : ∃ C, Decays σ (fold H (twist M k φ)) C := by
  have := (h.twisted M k).continuous_fold H; have := P.continuous
  obtain ⟨B, _, b⟩ := (h.twisted M k).bounded H
  obtain ⟨C, L, c⟩ := S φ k h.continuous h.compact n
  obtain ⟨R, _, w⟩ : ∃ R > 0, L ≤ R := ⟨max L 1, by simp⟩
  refine ⟨max (C / domVol) (B / R ^ (-1 / 20 : ℝ)), fun r =>
    ⟨M, o, fun z => fold H (twist M k φ) (r • cusp σ M z), ⟨by fun_prop, fun m => ?_⟩, fun x => by simp [P.cusp_ofArch, lowerUnipotentAtInfinity, mul_assoc]⟩⟩
  have p := markNorm_pos r
  obtain l | l := le_or_gt (markNorm r) R
  · grw [norm_integral_le_of_norm_le_const (C := B) (.of_forall fun x => by simpa using b _), ← le_max_right, ← Real.rpow_le_rpow_of_nonpos p l (by norm_num)]
    field_simp; simp
  · have e := h.coeff_eq P m k r; have := domVol_pos
    grw [← le_max_left, div_mul_eq_mul_div, ← c r m (w.trans_lt l) e.1, e.2]
    simp [abs_of_pos domVol_pos, domVol_pos.ne']

theorem continuous_smear (i : Integrable f) : Continuous (smear φ f) := by
  refine (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 (continuous_iff_continuousAt.2 fun x => ?_)
  simp only [comp_def, smear_mk]
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds x
  have c := h.compact.isCompact.mul k; have := h.continuous
  exact (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support (ContinuousLinearMap.mul ℝ ℝ).flip
    (f := fun x g => φ (g * x⁻¹)) c (by fun_prop) (fun x g m n => by_contra fun e => n ⟨_, subset_tsupport _ e, x, m, by simp⟩)
    ((locallyIntegrable i).integrableOn_isCompact c)).continuousAt n

theorem integral_twist (P : Period H M) (i : Integrable f) (k) : ∫ g, twist M (-k) φ g * f g = domVol * ∫ z, smear φ f (base M z) * angleCharacter k z := by
  obtain ⟨K, c, z⟩ := h.exists_compact M
  obtain ⟨B, b⟩ := h.compact.exists_bound_of_continuous h.continuous
  have j := locallyIntegrable i; have := h.continuous; have := h.continuous_smear i; have := P.continuous_base
  rw [← integral_neg_eq_self (G := Angle), ← integral_dom (by fun_prop)]
  simp only [angleCharacter_apply_neg, ← torusCharacter_neg]
  simp only [← map_neg, P.base_ofArch, smear_mk, bigCellMatrix_inv, neg_neg, twist, ← integral_complex_ofReal, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr! 4; push_cast; ring
  refine ((((j.integrableOn_isCompact c).integrable_indicator c.measurableSet).norm.const_mul B).comp_fst _).mono'
    (.mul (Continuous.aestronglyMeasurable (by fun_prop)) (Complex.continuous_ofReal.comp_aestronglyMeasurable j.aestronglyMeasurable.comp_fst)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_dom)] with ⟨g, y⟩ m
  by_cases l : g ∈ K
  · simpa [l] using mul_le_mul_of_nonneg_right (b _) (norm_nonneg (f g))
  · simp [l, z g l y m]

theorem integral_twist_le (P : Period H M) (k) :
    ∃ K, ∀ (f : G ⧸ H → ℝ) C, Continuous f → (∃ B, ∀ x, ‖f x‖ ≤ B) → Decays 1 (f ·) C → ‖∫ g, twist M (-k) φ g * f g‖ ≤ K * C := by
  have := h.continuous
  have j : Integrable fun g => ‖φ g‖ * markNorm g ^ (-1 / 20 : ℝ) :=
    (this.norm.mul (continuous_markNorm.rpow_const fun r => .inl (markNorm_pos r).ne')).integrable_of_hasCompactSupport h.compact.norm.mul_right
  refine ⟨‖(domVol : ℂ)‖ * ∫ g, ‖φ g‖ * markNorm g ^ (-1 / 20 : ℝ), fun f C c ⟨B, b⟩ d => ?_⟩
  have i : Integrable φ := h.continuous.integrable_of_hasCompactSupport h.compact
  have := P.continuous_base
  rw [h.integral_twist P (.of_bound c.aestronglyMeasurable B (.of_forall b)), mul_assoc]
  refine norm_mul_le_of_le le_rfl ?_
  simp only [smear, ← integral_complex_ofReal, ← integral_mul_const]
  rw [← integral_integral_swap (((i.norm.mul_const B).comp_fst _).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun (g, y) => by simpa using mul_le_mul_of_nonneg_left (b _) (norm_nonneg (φ g))))]
  refine norm_integral_le_of_norm_le (j.mul_const C) (.of_forall fun g => ?_)
  simpa [mul_comm C, mul_assoc] using (((d g).coeffLe P.ne (w := fun z => f (g • base M z)) (by fun_prop)
    fun x => by simp [P.base_ofArch, lowerUnipotentAtInfinity]).mul (φ g)).2 k
end Seed

def IsSteady (w : G ⧸ H → ℝ) : Prop := ∀ g ∈ IdentityComponent, ∀ x, w (g • x) = w x

theorem Period.isSteady (P : Period H M) {f : G ⧸ H → ℝ} (i : Integrable f) (o : ∀ φ, Seed φ → ∀ k ≠ 0, ∫ g, twist M (-k) φ g * f g = 0) {φ} (h : Seed φ) :
    IsSteady (smear φ f) := by
  let S : Submonoid G :=
    { carrier := {r | ∀ φ : G → ℝ, Seed φ → smear φ f r = smear φ f (1 : G)}, one_mem' := by simp
      mul_mem' {r s} a b φ h := .trans (by simpa [← smear_smul] using b _ (h.translate r⁻¹)) (a φ h) }
  have u x : lowerUnipotentAtInfinity M x ∈ S := fun φ h => by
    have := eq_of_coeff (Complex.continuous_ofReal.comp ((h.continuous_smear i).comp P.continuous_base))
      fun k n => by simpa [h.integral_twist P i, domVol_pos.ne'] using o φ h k n
    simpa only [comp_apply, P.base_ofArch, lowerUnipotentAtInfinity_zero, Complex.ofReal_inj] using (this (ofArch x)).trans (this (ofArch 0)).symm
  obtain ⟨t, e⟩ : ∃ t, toArch M * t = 1 := ⟨(toArch M)⁻¹, ArchOf.ext fun v => mul_inv_cancel₀ (toArch_ne P.ne v)⟩
  have l x : lower (Adele.inf x) ∈ S := by simpa only [lowerUnipotentAtInfinity, ← mul_assoc, e, one_mul] using u (t * x)
  have n (a : FldInt) : upper (Adele.inf (toArch M) * a) ∈ S := fun φ _ => congrArg _
    (QuotientGroup.eq.2 (by rw [P.inf_eq]; simpa using P.upper_mem a)).symm
  have a {g} := mem_of_inf (g := g) (S := S) (fun x => by
    convert mul_mem (mul_mem (mul_mem (mul_mem (l (-t)) (n 1)) (l (-(t * t * x)))) (n (-1))) (l t) using 1
    generalize toArch M = m at e
    apply ext_entries <;> simp only [mul_entry] <;> refine Prod.ext ?_ ?_ <;> simp <;> grind only) l
  refine fun g m => QuotientGroup.mk_surjective.forall.2 fun r => ?_
  simpa [← smear_smul, mul_assoc] using a (Subgroup.Normal.conj_mem' inferInstance g m r) _ (h.translate r⁻¹)

end RankTwoForms.Lattices.Spectral
