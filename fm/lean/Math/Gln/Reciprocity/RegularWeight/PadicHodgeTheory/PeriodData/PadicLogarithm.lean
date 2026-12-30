import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
section

open Filter Topology

namespace PhiModuleTheory.X.PadicLogarithmLimit
noncomputable section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem pow_expand (z : K) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ∃ q : K, ‖q‖ ≤ 1 ∧ (1 + z) ^ n = 1 + n * z + q * z ^ 2 := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, e⟩ := ih
    refine ⟨n + q + q * z, ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (IsUltrametricDist.norm_natCast_le_one K n) hq)
      · rw [norm_mul]; exact mul_le_one₀ hq (norm_nonneg _) hz
    · rw [pow_succ, e]; push_cast; ring

variable (p : ℕ)

def wn (u : K) (n : ℕ) : K := (u ^ p ^ n - 1) / (p : K) ^ n

variable {p}
variable (hp0 : (p : K) ≠ 0) (hp1 : ‖(p : K)‖ < 1)
include hp1

theorem z_bound {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) (n : ℕ) :
    ‖u ^ p ^ n - 1‖ ≤ ‖(p : K)‖ ^ n * ‖u - 1‖ := by
  have hc0 := norm_nonneg (p : K)
  induction n with
  | zero => simp
  | succ n ih =>
    set c := ‖(p : K)‖
    set z := u ^ p ^ n - 1 with hzd
    have h1 : ‖z‖ ≤ c := by
      refine ih.trans ?_
      calc c ^ n * ‖u - 1‖ ≤ 1 * c ^ 2 := by
            gcongr
            exact pow_le_one₀ hc0 hp1.le
        _ ≤ c := by nlinarith
    obtain ⟨q, hq, e⟩ := pow_expand z (h1.trans hp1.le) p
    have h2 : u ^ p ^ (n + 1) - 1 = p * z + q * z ^ 2 := by
      rw [pow_succ, pow_mul, show u ^ p ^ n = 1 + z by rw [hzd]; ring, e]; ring
    rw [h2]
    have h3 : ‖z‖ ^ 2 ≤ c * ‖z‖ := by nlinarith [norm_nonneg z]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, pow_succ']
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hc0
    · rw [norm_mul, norm_pow]
      calc ‖q‖ * ‖z‖ ^ 2 ≤ 1 * (c * ‖z‖) := by gcongr
        _ = c * ‖z‖ := one_mul _
        _ ≤ c * (c ^ n * ‖u - 1‖) := by gcongr
        _ = c ^ (n + 1) * ‖u - 1‖ := by ring

include hp0
theorem norm_wn_succ_sub_le {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) (n : ℕ) :
    ‖wn p u (n + 1) - wn p u n‖ ≤ ‖(p : K)‖ ^ (n + 1) * ‖u - 1‖ := by
  have hc0 : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  set c := ‖(p : K)‖ with hc
  set z := u ^ p ^ n - 1 with hzd
  have ih := z_bound hp1 hu n
  have h1 : ‖z‖ ≤ c := by
    refine ih.trans ?_
    calc c ^ n * ‖u - 1‖ ≤ 1 * c ^ 2 := by
          gcongr
          exact pow_le_one₀ hc0.le hp1.le
      _ ≤ c := by nlinarith
  obtain ⟨q, hq, e⟩ := pow_expand z (h1.trans hp1.le) p
  have h2 : u ^ p ^ (n + 1) - 1 = p * z + q * z ^ 2 := by
    rw [pow_succ, pow_mul, show u ^ p ^ n = 1 + z by rw [hzd]; ring, e]; ring
  have h3 : wn p u (n + 1) - wn p u n = q * z ^ 2 / (p : K) ^ (n + 1) := by
    simp only [wn]
    rw [h2, ← hzd]
    field_simp
    ring
  rw [h3, norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  calc ‖q‖ * ‖z‖ ^ 2 ≤ 1 * (c ^ n * ‖u - 1‖) ^ 2 := by gcongr
    _ = c ^ n * ‖u - 1‖ * (c ^ n * ‖u - 1‖) := by ring
    _ ≤ c ^ n * c ^ 2 * (c ^ n * ‖u - 1‖) := by gcongr
    _ = c ^ (n + 1) * ‖u - 1‖ * c ^ (n + 1) := by ring

theorem norm_wn_sub_sub_one_le {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) (n : ℕ) :
    ‖wn p u n - (u - 1)‖ ≤ ‖(p : K)‖ * ‖u - 1‖ := by
  have hc0 : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  induction n with
  | zero => simp [wn]; positivity
  | succ n ih =>
    rw [show wn p u (n + 1) - (u - 1) = (wn p u (n + 1) - wn p u n) + (wn p u n - (u - 1)) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    refine (norm_wn_succ_sub_le hp0 hp1 hu n).trans ?_
    rw [pow_succ']
    have : ‖(p : K)‖ ^ n ≤ 1 := pow_le_one₀ hc0.le hp1.le
    have h0 := norm_nonneg (u - 1)
    gcongr
    nlinarith [mul_nonneg h0 (sub_nonneg.2 this)]

theorem cauchySeq_wn {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) : CauchySeq (wn p u) := by
  have hc0 : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  refine cauchySeq_of_le_geometric ‖(p : K)‖ (‖(p : K)‖ * ‖u - 1‖) hp1 fun n => ?_
  rw [dist_comm, dist_eq_norm]
  refine (norm_wn_succ_sub_le hp0 hp1 hu n).trans (le_of_eq ?_)
  ring

variable [CompleteSpace K]

omit hp0 hp1 in
variable (p) in
def lg (u : K) : K := limUnder atTop (wn p u)

theorem tendsto_padicLog₂ {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) :
    Tendsto (wn p u) atTop (𝓝 (lg p u)) :=
  (cauchySeq_wn hp0 hp1 hu).tendsto_limUnder

theorem norm_padicLog_sub_le₂ {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) :
    ‖lg p u - (u - 1)‖ ≤ ‖(p : K)‖ * ‖u - 1‖ :=
  le_of_tendsto (((tendsto_padicLog₂ hp0 hp1 hu).sub_const _).norm) (Eventually.of_forall
    fun n => norm_wn_sub_sub_one_le hp0 hp1 hu n)

theorem norm_padicLog₂ {u : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) : ‖lg p u‖ = ‖u - 1‖ := by
  by_cases h0 : u - 1 = 0
  · have h := norm_padicLog_sub_le₂ hp0 hp1 hu
    simpa [h0] using h
  have hn : 0 < ‖u - 1‖ := norm_pos_iff.2 h0
  have h := norm_padicLog_sub_le₂ hp0 hp1 hu
  have h1 : ‖lg p u - (u - 1)‖ < ‖u - 1‖ := by nlinarith
  have h2 : ‖lg p u‖ = ‖(u - 1) + (lg p u - (u - 1))‖ := by congr 1; ring
  rw [h2]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne' |>.trans (max_eq_left h1.le)

theorem padicLog_mul₂ {u v : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) (hv : ‖v - 1‖ ≤ ‖(p : K)‖ ^ 2)
    (huv : ‖u * v - 1‖ ≤ ‖(p : K)‖ ^ 2) : lg p (u * v) = lg p u + lg p v := by
  have h1 : Tendsto (fun n => (p : K) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1
  have h2 := ((tendsto_padicLog₂ hp0 hp1 hu).add (tendsto_padicLog₂ hp0 hp1 hv)).add
    ((h1.mul (tendsto_padicLog₂ hp0 hp1 hu)).mul (tendsto_padicLog₂ hp0 hp1 hv))
  simp only [zero_mul, add_zero] at h2
  refine tendsto_nhds_unique (tendsto_padicLog₂ hp0 hp1 huv) (h2.congr fun n => ?_)
  simp only [wn, mul_pow]
  have := pow_ne_zero n hp0
  field_simp
  ring

end
end PhiModuleTheory.X.PadicLogarithmLimit
end
section

open Filter Topology

namespace PhiModuleTheory.X.PadicLogarithmEquiv
open PadicLogarithmLimit
noncomputable section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem nrm_one {u : K} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have h2 : u = 1 + (u - 1) := by ring
  rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne'), norm_one]
  exact max_eq_left h.le

theorem sub_mul' {u v : K} {r : ℝ} (hr : r < 1) (hu : ‖u - 1‖ ≤ r) (hv : ‖v - 1‖ ≤ r) :
    ‖u * v - 1‖ ≤ r := by
  have h1 := nrm_one (hv.trans_lt hr)
  rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hv)
  rwa [norm_mul, h1, mul_one]

theorem sub_inv' {u : K} {r : ℝ} (hr : r < 1) (hu : ‖u - 1‖ ≤ r) : ‖u⁻¹ - 1‖ ≤ r := by
  have h1 := nrm_one (hu.trans_lt hr)
  have h0 : u ≠ 0 := by rintro rfl; simp at h1
  rw [show u⁻¹ - 1 = -(u - 1) * u⁻¹ by field_simp; ring, norm_mul, norm_inv, h1, norm_neg]
  simpa using hu

variable {p : ℕ} (hp0 : (p : K) ≠ 0) (hp1 : ‖(p : K)‖ < 1)

omit [IsUltrametricDist K] in
include hp1 in
theorem rad_lt : ‖(p : K)‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hp1 (by norm_num)

def principalUnitsModPrimeSq : Subgroup Kˣ where
  carrier := {u | ‖(u : K) - 1‖ ≤ ‖(p : K)‖ ^ 2}
  one_mem' := by simp
  mul_mem' ha hb := by
    simpa using sub_mul' (rad_lt hp1) ha hb
  inv_mem' ha := by
    simpa using sub_inv' (rad_lt hp1) ha

def bal (r : ℝ) (hr : 0 ≤ r) : AddSubgroup K where
  carrier := {y | ‖y‖ ≤ r}
  zero_mem' := by simpa using hr
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  neg_mem' ha := by simpa using ha

variable [CompleteSpace K]
include hp0 hp1

theorem norm_padicLog_sub_padicLog {u v : K} (hu : ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2) (hv : ‖v - 1‖ ≤ ‖(p : K)‖ ^ 2) :
    ‖lg p u - lg p v‖ = ‖u - v‖ := by
  have hr := rad_lt hp1
  have h1 := nrm_one (hv.trans_lt hr)
  have h0 : v ≠ 0 := by rintro rfl; simp at h1
  have hw : ‖u * v⁻¹ - 1‖ ≤ ‖(p : K)‖ ^ 2 := sub_mul' hr hu (sub_inv' hr hv)
  have h2 := padicLog_mul₂ hp0 hp1 hw hv (by rwa [inv_mul_cancel_right₀ h0])
  rw [inv_mul_cancel_right₀ h0] at h2
  rw [h2, add_sub_cancel_right, norm_padicLog₂ hp0 hp1 hw,
    show u * v⁻¹ - 1 = (u - v) * v⁻¹ by field_simp, norm_mul, norm_inv, h1]
  simp

theorem exists_norm_sub_padicLog_le {y : K} (hy : ‖y‖ ≤ ‖(p : K)‖ ^ 2) (n : ℕ) :
    ∃ u : K, ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2 ∧ ‖y - lg p u‖ ≤ ‖(p : K)‖ ^ n * ‖y‖ := by
  have hc0 := norm_nonneg (p : K)
  have hr := rad_lt hp1
  have one1 : ‖(1 : K) - 1‖ ≤ ‖(p : K)‖ ^ 2 := by simp
  induction n with
  | zero =>
    refine ⟨1, one1, ?_⟩
    have := norm_padicLog₂ hp0 hp1 one1
    have h0 : lg p (1 : K) = 0 := by simpa using this
    simp [h0]
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := ih
    set y' := y - lg p u with hy'
    have h1 : ‖y'‖ ≤ ‖(p : K)‖ ^ 2 := h.trans (by
      calc ‖(p : K)‖ ^ n * ‖y‖ ≤ 1 * ‖y‖ := by
            gcongr
            exact pow_le_one₀ hc0 hp1.le
        _ ≤ _ := by simpa using hy)
    have hv : ‖(1 + y') - 1‖ ≤ ‖(p : K)‖ ^ 2 := by simpa using h1
    refine ⟨u * (1 + y'), sub_mul' hr hu hv, ?_⟩
    rw [padicLog_mul₂ hp0 hp1 hu hv (sub_mul' hr hu hv)]
    have h2 := norm_padicLog_sub_le₂ hp0 hp1 hv
    rw [add_sub_cancel_left] at h2
    rw [show y - (lg p u + lg p (1 + y')) = -(lg p (1 + y') - y') by rw [hy']; ring, norm_neg]
    refine h2.trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h hc0

theorem exists_padicLog_eq {y : K} (hy : ‖y‖ ≤ ‖(p : K)‖ ^ 2) :
    ∃ u : K, ‖u - 1‖ ≤ ‖(p : K)‖ ^ 2 ∧ lg p u = y := by
  have hc0 := norm_nonneg (p : K)
  choose a ha hb using exists_norm_sub_padicLog_le hp0 hp1 hy
  have hc : CauchySeq a := by
    refine cauchySeq_of_le_geometric ‖(p : K)‖ ‖y‖ hp1 fun n => ?_
    rw [dist_eq_norm, ← norm_padicLog_sub_padicLog hp0 hp1 (ha n) (ha (n + 1)),
      show lg p (a n) - lg p (a (n + 1)) = (y - lg p (a (n + 1))) + -(y - lg p (a n)) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (hb (n + 1)).trans ?_
      rw [pow_succ]
      have : ‖(p : K)‖ ^ n * ‖(p : K)‖ ≤ ‖(p : K)‖ ^ n * 1 :=
        mul_le_mul_of_nonneg_left hp1.le (by positivity)
      nlinarith [norm_nonneg y]
    · rw [norm_neg]; exact (hb n).trans (by rw [mul_comm])
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  have hl1 : ‖l - 1‖ ≤ ‖(p : K)‖ ^ 2 :=
    le_of_tendsto ((hl.sub_const 1).norm) (Eventually.of_forall ha)
  refine ⟨l, hl1, ?_⟩
  have h1 : Tendsto (fun n => lg p (a n)) atTop (𝓝 (lg p l)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun n => ‖a n - l‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hl
    exact h2.congr fun n => (norm_padicLog_sub_padicLog hp0 hp1 (ha n) hl1).symm
  have h2 : Tendsto (fun n => lg p (a n)) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun n => ‖(p : K)‖ ^ n * ‖y‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hp1).mul_const ‖y‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
    rw [norm_sub_rev]
    exact hb n
  exact tendsto_nhds_unique h1 h2

theorem nonempty_log_equiv_pU : Nonempty (Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1) ≃+
    bal (K := K) (‖(p : K)‖ ^ 2) (by positivity)) := by
  have hr := rad_lt hp1
  have hm : ∀ x : Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1),
      ‖((x.1.toMul : Kˣ) : K) - 1‖ ≤ ‖(p : K)‖ ^ 2 := fun x => x.2
  let f : Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1) →+ bal (K := K) (‖(p : K)‖ ^ 2) (by positivity) :=
    AddMonoidHom.mk' (fun x => ⟨lg p ((x.1.toMul : Kˣ) : K), by
      change ‖_‖ ≤ _
      rw [norm_padicLog₂ hp0 hp1 (hm x)]; exact hm x⟩) fun a b => Subtype.ext (by
        have := padicLog_mul₂ hp0 hp1 (hm a) (hm b) (by simpa using hm (a + b))
        simpa using this)
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩⟩
  · have h1 : lg p ((x.1.toMul : Kˣ) : K) = 0 := congrArg Subtype.val hx
    have h2 := norm_padicLog₂ hp0 hp1 (hm x)
    rw [h1, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h2
    exact Subtype.ext (Additive.toMul.injective (Units.ext (by simpa using h2)))
  · obtain ⟨u, hu, e⟩ := exists_padicLog_eq hp0 hp1 y.2
    have h1 := nrm_one (hu.trans_lt hr)
    have h0 : u ≠ 0 := by rintro rfl; simp at h1
    exact ⟨⟨Additive.ofMul (Units.mk0 u h0), show ‖((Units.mk0 u h0 : Kˣ) : K) - 1‖ ≤ _ from hu⟩,
      Subtype.ext (show lg p ((Units.mk0 u h0 : Kˣ) : K) = y.1 from e)⟩

end
end PhiModuleTheory.X.PadicLogarithmEquiv
end
section

open Filter Topology

namespace PhiModuleTheory.X.UnitQuotientRank
open PadicLogarithmEquiv
noncomputable section

theorem rank_one {M : Type} [AddCommGroup M] (x : M) (hx : ∀ n : ℤ, n • x = 0 → n = 0)
    (hf : Finite (M ⧸ AddSubgroup.zmultiples x)) :
    Module.Finite ℤ M ∧ Module.finrank ℤ M = 1 := by
  let P : Submodule ℤ M := Submodule.span ℤ {x}
  have hP : P.toAddSubgroup = AddSubgroup.zmultiples x := by
    ext y
    simp [P, Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
  have fq : Finite (M ⧸ P) := by
    have e : (M ⧸ AddSubgroup.zmultiples x) ≃ (M ⧸ P) :=
      Quotient.congrRight fun a b => by
        rw [← hP]; rfl
    exact Finite.of_equiv _ e
  have fP : Module.Finite ℤ P := Module.Finite.span_singleton ℤ x
  have fM : Module.Finite ℤ M := Module.Finite.of_submodule_quotient P
  refine ⟨fM, ?_⟩
  have h1 := Submodule.finrank_quotient_add_finrank P
  have h2 : Module.finrank ℤ (M ⧸ P) = 0 := Module.finrank_eq_zero_of_rank_eq_zero
    (rank_eq_zero_iff.2 fun a => ⟨(Nat.card (M ⧸ P) : ℤ), by
      have := Nat.card_pos (α := M ⧸ P)
      omega, by
        rw [natCast_zsmul]; exact card_nsmul_eq_zero'⟩)
  have h3 : Module.finrank ℤ P = 1 := by
    have hφ : Function.Injective (LinearMap.toSpanSingleton ℤ M x) :=
      (injective_iff_map_eq_zero _).2 fun n hn => hx n (by simpa using hn)
    have e := LinearEquiv.ofInjective _ hφ
    rw [LinearMap.range_toSpanSingleton] at e
    simpa using e.finrank_eq.symm
  omega

theorem quot_gen {G : Type} [AddCommGroup G] (U : AddSubgroup G) (x : G)
    (hx : ∀ n : ℤ, n • x ∈ U → n = 0)
    (hf : ∀ (Q : Type) [AddCommGroup Q] (π : G →+ Q), Function.Surjective π → (∀ a ∈ U, π a = 0) →
      π x = 0 → Finite Q) :
    Module.Finite ℤ (G ⧸ U) ∧ Module.finrank ℤ (G ⧸ U) = 1 := by
  refine rank_one (QuotientAddGroup.mk x : G ⧸ U) (fun n h => hx n ?_) ?_
  · rwa [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at h
  · refine hf _ ((QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _))
      ((QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)) (fun a ha => ?_) ?_
    · have : (QuotientAddGroup.mk a : G ⧸ U) = 0 := (QuotientAddGroup.eq_zero_iff a).2 ha
      simp [this]
    · exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)

variable {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ} (hp0 : (p : K) ≠ 0)
  (hp1 : ‖(p : K)‖ < 1)

include hp0 in
theorem p_tors (n : ℤ) (h : n • Additive.ofMul (Units.mk0 (p : K) hp0) ∈
    Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1)) : n = 0 := by
  have hc0 : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  have h1 : ‖(((Units.mk0 (p : K) hp0) ^ n : Kˣ) : K) - 1‖ ≤ ‖(p : K)‖ ^ 2 := h
  have h2 := nrm_one (h1.trans_lt (rad_lt hp1))
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow] at h2
  exact zpow_right_injective₀ hc0 hp1.ne (by simpa using h2)

variable [ProperSpace K]

theorem fin_quot (Q : Type) [AddCommGroup Q] (π : Additive Kˣ →+ Q) (hs : Function.Surjective π)
    (π0 : ∀ a ∈ Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1), π a = 0)
    (πp : π (Additive.ofMul (Units.mk0 (p : K) hp0)) = 0) : Finite Q := by
  classical
  have hc0 : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  set c := ‖(p : K)‖ with hc
  have hC : IsCompact {x : K | c ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
    (isCompact_closedBall (0 : K) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun x hx => by simpa using hx.2
  obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover (fun x => Metric.ball x (c ^ 3))
    fun x _ => Metric.ball_mem_nhds x (by positivity)
  let g : K → Q := fun y => if h : y ≠ 0 then π (Additive.ofMul (Units.mk0 y h)) else 0
  have key : (Set.univ : Set Q) ⊆ g '' (t : Set K) := by
    intro q _
    obtain ⟨a, rfl⟩ := hs q
    have ha : 0 < ‖((a.toMul : Kˣ) : K)‖ := norm_pos_iff.2 (Units.ne_zero _)
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow ha (one_lt_inv₀ hc0 |>.2 hp1)
    let b : Kˣ := a.toMul * (Units.mk0 (p : K) hp0) ^ (n + 1)
    have hb : ‖(b : K)‖ = ‖((a.toMul : Kˣ) : K)‖ * c ^ (n + 1) := by
      simp [b, Units.val_zpow_eq_zpow_val, norm_zpow, hc]
    have hz : 0 ≤ c ^ (n + 1) := zpow_nonneg hc0.le _
    have e1 : (c⁻¹) ^ (n + 1) * c ^ (n + 1) = 1 := by
      rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hc0.ne')]
    have e2 : (c⁻¹) ^ n * c ^ (n + 1) = c := by
      rw [inv_zpow, zpow_add_one₀ hc0.ne', ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hc0.ne'), one_mul]
    have hbC : (b : K) ∈ {x : K | c ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
      refine ⟨?_, ?_⟩
      · rw [hb]
        exact e2.symm.le.trans (mul_le_mul_of_nonneg_right hn1.le hz)
      · rw [hb]
        exact (mul_le_mul_of_nonneg_right hn2 hz).trans e1.le
    obtain ⟨y, hy, hby⟩ := Set.mem_iUnion₂.1 (hcov hbC)
    have hyC := ht y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      have := hyC.1
      simp at this
      linarith
    refine ⟨y, hy, ?_⟩
    rw [show g y = π (Additive.ofMul (Units.mk0 y hy0)) from dif_pos hy0]
    let w : Kˣ := b * (Units.mk0 y hy0)⁻¹
    have hw : ‖(w : K) - 1‖ ≤ c ^ 2 := by
      have h1 : (w : K) - 1 = ((b : K) - y) / y := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp
      rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 hy0)]
      have h2 : ‖(b : K) - y‖ < c ^ 3 := by simpa [dist_eq_norm] using hby
      have h3 : c ^ 2 * c ≤ c ^ 2 * ‖y‖ := mul_le_mul_of_nonneg_left hyC.1 (by positivity)
      nlinarith
    have e3 : Additive.ofMul b = a + (n + 1) • Additive.ofMul (Units.mk0 (p : K) hp0) := by
      simp [b]
    have e4 : Additive.ofMul b = Additive.ofMul w + Additive.ofMul (Units.mk0 y hy0) := by
      rw [← ofMul_mul]
      simp [w]
    have e5 := congrArg π e3
    have e6 := congrArg π e4
    rw [map_add, map_zsmul, πp, smul_zero, add_zero] at e5
    rw [map_add, π0 (Additive.ofMul w) hw, zero_add] at e6
    rw [← e6, e5]
  exact Set.finite_univ_iff.1 ((t.finite_toSet.image g).subset key)

include hp0 in
theorem quot_rank : Module.Finite ℤ (Additive Kˣ ⧸ Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1)) ∧
    Module.finrank ℤ (Additive Kˣ ⧸ Subgroup.toAddSubgroup (principalUnitsModPrimeSq (p := p) hp1)) = 1 :=
  quot_gen _ (Additive.ofMul (Units.mk0 (p : K) hp0)) (p_tors hp0 hp1)
    fun Q _ π hs h0 hp => fin_quot hp0 hp1 Q π hs h0 hp

end
end PhiModuleTheory.X.UnitQuotientRank
end
section

namespace PhiModuleTheory.X
namespace UnitGroupBall
open PadicHodge PadicLogarithmLimit PadicLogarithmEquiv UnitQuotientRank
noncomputable section

theorem exists_addSubgroup_equiv_finrank_quotient_one {A B T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T] (e : A ≃+ B)
    (U : AddSubgroup A) (h1 : Nonempty (U ≃+ T)) (h2 : Module.Finite ℤ (A ⧸ U))
    (h3 : Module.finrank ℤ (A ⧸ U) = 1) :
    ∃ V : AddSubgroup B, Nonempty (V ≃+ T) ∧ Module.Finite ℤ (B ⧸ V) ∧
      Module.finrank ℤ (B ⧸ V) = 1 := by
  obtain ⟨f⟩ := h1
  let g : (A ⧸ U) ≃ₗ[ℤ] (B ⧸ U.map e.toAddMonoidHom) :=
    (QuotientAddGroup.congr U _ e rfl).toIntLinearEquiv
  exact ⟨U.map e.toAddMonoidHom, ⟨(e.addSubgroupMap U).symm.trans f⟩, Module.Finite.equiv g,
    by rw [← g.finrank_eq, h3]⟩

variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_algClosure_lt_one : ‖(p : Qp p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem prime_algClosure_ne_zero : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

variable (E : PadicCoeffField p)

def toE : OE E →ₗ[ℤ_[p]] E where
  toFun a := ⟨a.1, a.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem integersToField_injective₂ : Function.Injective (toE E) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : E => (z : Qp p)) h)

theorem clr (x : E) : ∃ (n : ℕ) (a : OE E), toE E a = (p : ℚ_[p]) ^ n • x := by
  have h2 := norm_nonneg (x : Qp p)
  have h0 : 0 < (‖(x : Qp p)‖ + 1)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (norm_prime_algClosure_lt_one (p := p))
  have e : (((p : ℚ_[p]) ^ n • x : E) : Qp p) = (p : Qp p) ^ n * x := by
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    simp
  refine ⟨n, ⟨(((p : ℚ_[p]) ^ n • x : E) : Qp p), Subtype.property _, ?_⟩, rfl⟩
  rw [e, norm_mul, norm_pow]
  calc ‖(p : Qp p)‖ ^ n * ‖(x : Qp p)‖ ≤ (‖(x : Qp p)‖ + 1)⁻¹ * (‖(x : Qp p)‖ + 1) := by
        gcongr
        linarith
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem finrank_integers_eq_finrank [FiniteDimensional ℚ_[p] E] : Module.finrank ℤ_[p] (OE E) = Module.finrank ℚ_[p] E := by
  let b := Module.finBasis ℤ_[p] (OE E)
  let v : Fin (Module.finrank ℤ_[p] (OE E)) → E := fun i => toE E (b i)
  have hli : LinearIndependent ℚ_[p] v := by
    have h1 : LinearIndependent ℤ_[p] v := b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.2 (integersToField_injective₂ E))
    exact (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 h1
  have hsp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range v) := by
    intro x _
    obtain ⟨n, a, e⟩ := clr E x
    have h0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [← Submodule.smul_mem_iff _ h0, ← e, ← b.sum_repr a, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul ℚ_[p]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  simpa using (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).symm

theorem fix_range (x : (Qp p)ˣ) (hx : x ∈ fixedFieldUnits E.fixingSubgroup) :
    ∃ y : Eˣ, Units.map E.val.toRingHom.toMonoidHom y = x := by
  have h1 : (x : Qp p) ∈ E := by
    have := InfiniteGalois.fixedField_fixingSubgroup E
    rw [← this, IntermediateField.mem_fixedField_iff]
    exact fun g hg => hx g hg
  have h0 : (⟨x, h1⟩ : E) ≠ 0 := fun h => x.ne_zero (congrArg Subtype.val h)
  exact ⟨Units.mk0 _ h0, Units.ext rfl⟩

def fixEq : Eˣ ≃* fixedFieldUnits E.fixingSubgroup :=
  (MonoidHom.ofInjective (f := Units.map E.val.toRingHom.toMonoidHom) (Units.map_injective
    E.val.injective)).trans (MulEquiv.subgroupCongr (Subgroup.ext fun x =>
      ⟨by
        rintro ⟨y, rfl⟩ g hg
        exact hg ⟨_, y.1.2⟩, fun h => fix_range E x h⟩))

omit [Fact p.Prime] in
theorem mem_bal_iff_norm_le {K : Type} [NormedField K] [IsUltrametricDist K] {r : ℝ} {hr : 0 ≤ r} {y : K} :
    y ∈ bal r hr ↔ ‖y‖ ≤ r := Iff.rfl

theorem nE (x : E) : ‖x‖ = ‖(x : Qp p)‖ := rfl

theorem ball_eq : Nonempty (bal (K := E) (‖(p : E)‖ ^ 2) (by positivity) ≃+ OE E) := by
  have hp0 : (p : Qp p) ≠ 0 := prime_algClosure_ne_zero
  have hc : ‖(p : E)‖ ^ 2 = ‖(p : Qp p)‖ ^ 2 := by
    rw [nE]
    simp
  have hq : (0 : ℝ) < ‖(p : Qp p)‖ ^ 2 := by
    have := norm_pos_iff.2 hp0
    positivity
  have hpE : (p : Qp p) ∈ E := natCast_mem E p
  have h1 : ∀ y : bal (K := E) (‖(p : E)‖ ^ 2) (by positivity), ‖(y.1 : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ 2 :=
    fun y => (mem_bal_iff_norm_le.1 y.2).trans_eq hc
  have h2 : ∀ a : OE E, (⟨(p : Qp p) ^ 2 * a.1, mul_mem (pow_mem hpE 2) a.2.1⟩ : E) ∈
      bal (K := E) (‖(p : E)‖ ^ 2) (by positivity) := fun a => by
    refine mem_bal_iff_norm_le.2 ?_
    rw [hc, nE]
    change ‖(p : Qp p) ^ 2 * a.1‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right hq.le a.2.2
  refine ⟨{
    toFun := fun y => ⟨(y.1 : Qp p) / (p : Qp p) ^ 2, div_mem y.1.2 (pow_mem hpE 2), ?_⟩
    invFun := fun a => ⟨⟨(p : Qp p) ^ 2 * a.1, mul_mem (pow_mem hpE 2) a.2.1⟩, h2 a⟩
    left_inv := fun y => Subtype.ext (Subtype.ext ?_)
    right_inv := fun a => Subtype.ext ?_
    map_add' := fun a b => Subtype.ext ?_ }⟩
  · rw [norm_div, norm_pow, div_le_one hq]
    exact h1 y
  · change (p : Qp p) ^ 2 * ((y.1 : Qp p) / (p : Qp p) ^ 2) = y.1
    field_simp
  · change (p : Qp p) ^ 2 * (a : Qp p) / (p : Qp p) ^ 2 = a
    field_simp
  · change (((a.1 + b.1 : E) : Qp p)) / (p : Qp p) ^ 2 = (a.1 : Qp p) / (p : Qp p) ^ 2 + (b.1 : Qp p) / (p : Qp p) ^ 2
    rw [IntermediateField.coe_add, add_div]

end
end UnitGroupBall

open PadicLogarithmEquiv UnitQuotientRank UnitGroupBall in
theorem untAll (p : ℕ) [Fact p.Prime] : Unt p := by
  intro N hN
  obtain ⟨E, fd, rfl⟩ := (PadicHodge.trans p).fixed N hN
  have := FiniteDimensional.complete ℚ_[p] E
  have := FiniteDimensional.proper ℚ_[p] E
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : E)‖ < 1 := by
    have : ‖(p : E)‖ = ‖(p : PadicHodge.Qp p)‖ := by
      change ‖((p : E) : PadicHodge.Qp p)‖ = _
      simp
    rw [this]
    exact norm_prime_algClosure_lt_one
  obtain ⟨e1⟩ := nonempty_log_equiv_pU hp0 hp1
  obtain ⟨e2⟩ := ball_eq E
  have hr : Module.finrank ℤ_[p] (PadicHodge.OE E) = E.fixingSubgroup.index := by
    rw [finrank_integers_eq_finrank, IntermediateField.finrank_eq_fixingSubgroup_index]
  let e3 := (Module.finBasisOfFinrankEq ℤ_[p] (PadicHodge.OE E) hr).equivFun.toAddEquiv
  exact exists_addSubgroup_equiv_finrank_quotient_one (MulEquiv.toAdditive (fixEq E)) _ ⟨e1.trans (e2.trans e3)⟩
    (quot_rank hp0 hp1).1 (quot_rank hp0 hp1).2

end PhiModuleTheory.X
end
section

open scoped Classical

namespace PhiModuleTheory.X
namespace CyclicResidueFieldAction
open PadicHodge V
noncomputable section

theorem cyc_aut (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [IsDomain K] [Finite K] [CharP K p] {Q : Type} [Group Q]
    (ψ : Q →* RingAut K) : ∃ F, ∀ g, ∃ m : ℕ, ψ g = ψ F ^ m := by
  obtain ⟨_⟩ := nonempty_fintype K
  let _ : Field K := Fintype.fieldOfDomain K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let θ : RingAut K →* (K ≃ₐ[ZMod p] K) :=
    { toFun := fun f => AlgEquiv.ofRingEquiv (f := f) fun r => by
        have : (f : K →+* K).comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K := Subsingleton.elim _ _
        exact DFunLike.congr_fun this r
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective θ := fun a b e => RingEquiv.ext fun x => DFunLike.congr_fun e x
  have c1 : IsCyclic (RingAut K) := isCyclic_of_injective θ inj
  have c2 : Finite (RingAut K) := Finite.of_injective (fun f : RingAut K => (f : K → K)) DFunLike.coe_injective
  obtain ⟨⟨x, F, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  refine ⟨F, fun g => ?_⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨ψ g, g, rfl⟩)
  have e : ψ F ^ z = ψ g := congrArg Subtype.val hz
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.2 (Subgroup.mem_zpowers_iff.2 ⟨z, e⟩)
  exact ⟨m, hm.symm⟩

variable {p : ℕ} [Fact p.Prime]

theorem lvl (H : Subgroup (Γ p)) (n : ℕ) : ∃ F ∈ H, ∀ g ∈ H, ∃ m : ℕ, g * (F ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n := by
  let K : Subring (Fl p) := (iterateFrobenius (Fl p) p n.factorial).eqLocus (RingHom.id _)
  have mK : ∀ (g : Γ p) (β : K), σF g β.1 ∈ K := fun g β =>
    show σF g β.1 ^ _ = σF g β.1 by rw [← map_pow]; exact congrArg _ β.2
  have f1 : Finite K := (O.fin_fix (R := Fl p) (q_gt (p := p) n)).to_subtype
  have f2 : CharP K p := (RingHom.charP_iff K.subtype K.subtype_injective p).2 inferInstance
  let rs : Γ p → (K →+* K) := fun g => ((σF g).comp K.subtype).codRestrict K (mK g)
  have r1 : ∀ (g h : Γ p) (x : K), rs (g * h) x = rs g (rs h x) := fun g h x => Subtype.ext (σF_mul g h x.1)
  have r0 : ∀ x : K, rs 1 x = x := fun x => Subtype.ext (σF_one x.1)
  let ψ : H →* RingAut K :=
    { toFun := fun g => RingEquiv.ofRingHom (rs g.1) (rs g.1⁻¹)
        (RingHom.ext fun x => by simp [← r1, r0]) (RingHom.ext fun x => by simp [← r1, r0])
      map_one' := RingEquiv.ext fun x => r0 x
      map_mul' := fun a b => RingEquiv.ext fun x => r1 a.1 b.1 x }
  obtain ⟨F, hF⟩ := cyc_aut p ψ
  refine ⟨F.1, F.2, fun g hg => ?_⟩
  obtain ⟨m, hm⟩ := hF ⟨g, hg⟩
  refine ⟨m, fun β hβ => ?_⟩
  have e : ψ (⟨g, hg⟩ * (F ^ m)⁻¹) = 1 := by rw [map_mul, map_inv, map_pow, hm, mul_inv_cancel]
  exact congrArg Subtype.val (DFunLike.congr_fun e (⟨β, hβ⟩ : K))

end
end CyclicResidueFieldAction
end PhiModuleTheory.X
end
section

open scoped Matrix Classical Pointwise

namespace PhiModuleTheory.X
namespace CyclotomicLevelSubgroups
open PadicHodge V CyclicResidueFieldAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def CyclicGeneratorsModulo (H : Subgroup (Γ p)) (n : ℕ) : Set (Γ p) := {F | F ∈ H ∧ ∀ g ∈ H, ∃ m : ℕ, g * (F ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n}

theorem generator_mul_of_mem {H : Subgroup (Γ p)} {n : ℕ} {F z : Γ p} (hz : z ∈ FiniteFieldFixingSubgroup p n)
    (h : ∀ g ∈ H, ∃ m : ℕ, g * (F ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n) : ∀ g ∈ H, ∃ m : ℕ, g * ((F * z) ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n := fun g hg => by
  obtain ⟨m, hm⟩ := h g hg
  refine ⟨m, ?_⟩
  let π := QuotientGroup.mk' (FiniteFieldFixingSubgroup p n)
  have e1 : π z = 1 := (QuotientGroup.eq_one_iff z).2 hz
  have e2 : π g * (π F ^ m)⁻¹ = 1 := by
    rw [← map_pow, ← map_inv, ← map_mul]; exact (QuotientGroup.eq_one_iff _).2 hm
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change π (g * ((F * z) ^ m)⁻¹) = 1
  rw [map_mul, map_inv, map_pow, map_mul, e1, mul_one, e2]

theorem isClosed_generators {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (n : ℕ) : IsClosed (CyclicGeneratorsModulo H n) := by
  have c1 : IsClosed {F : Γ p | ∀ g ∈ H, ∃ m : ℕ, g * (F ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.1 hx _ (isOpenMap_mul_left x _ (isOpen_Zf n))
      ⟨1, (FiniteFieldFixingSubgroup p n).one_mem, mul_one x⟩
    have := generator_mul_of_mem ((FiniteFieldFixingSubgroup p n).inv_mem hz) hy
    simpa using this
  exact (H.isClosed_of_isOpen ho).inter c1

theorem gen_ex {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    ∃ F ∈ H, ∀ n, ∀ g ∈ H, ∃ m : ℕ, g * (F ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n := by
  obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (CyclicGeneratorsModulo H)
    (fun n F h => ⟨h.1, fun g hg => let ⟨m, hm⟩ := h.2 g hg; ⟨m, Zf_antitone n.le_succ hm⟩⟩)
    (fun n => let ⟨F, h1, h2⟩ := lvl H n; ⟨F, h1, h2⟩)
    (isClosed_generators ho 0).isCompact (isClosed_generators ho)
  rw [Set.mem_iInter] at hF
  exact ⟨F, (hF 0).1, fun n => (hF n).2⟩

section
variable {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fix_pow {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} (hr : IsContinuousRepOn H W) {F : Γ p} (hF : F ∈ H) {a : ι → E}
    (ha : W F *ᵥ a = a) (m : ℕ) : W (F ^ m) *ᵥ a = a := by
  induction m with
  | zero => rw [pow_zero, hr.one, Matrix.one_mulVec]
  | succ m ih => rw [pow_succ, hr.mul _ (H.pow_mem hF m) _ hF, ← Matrix.mulVec_mulVec, ha, ih]

theorem near {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} (hr : IsContinuousRepOn H W) (hu : IsUnramifiedOn H W) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ h ∈ H, h ∈ FiniteFieldFixingSubgroup p n → ∀ i j, ‖((W h - 1) i j : Qp p)‖ ≤ ε := by
  obtain ⟨V, hV, c⟩ := hr.ct ε hε
  have oU : IsOpen (((H ⊓ V : Subgroup (Γ p)) : Set (Γ p)) * {i | i ∈ H ∧ Deg i 0 0}) :=
    IsOpen.mul_right (hr.op.inter hV)
  obtain ⟨n, hn⟩ := exists_Zf_inter_subset_of_isOpen hr.op oU fun g hg hd =>
    Set.mem_mul.2 ⟨1, (H ⊓ V).one_mem, g, ⟨hg, hd⟩, one_mul g⟩
  refine ⟨n, fun h hH hZ i j => ?_⟩
  obtain ⟨v, hv, k, ⟨hk, hd⟩, rfl⟩ := Set.mem_mul.1 (hn h hH hZ)
  have e : W (v * k) = W v := by rw [hr.mul v hv.1 k hk, hu k hk hd, mul_one]
  rw [e]
  exact c v hv.1 hv.2 (i, j)

theorem coe_dot (u v : ι → E) : ((∑ j, u j * v j : E) : Qp p) = ∑ j, (u j : Qp p) * (v j : Qp p) :=
  map_sum E.val (fun j => u j * v j) Finset.univ

theorem zero_of_le {x : E} {C : ℝ} (C0 : 0 ≤ C) (key : ∀ ε > 0, ‖(x : Qp p)‖ ≤ ε * C) : x = 0 := by
  by_contra hne
  have x0 : 0 < ‖(x : Qp p)‖ := norm_pos_iff.2 fun h => hne (Subtype.ext h)
  have := key (‖(x : Qp p)‖ / (C + 1)) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

theorem fix_all {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} (hr : IsContinuousRepOn H W) (hu : IsUnramifiedOn H W) {F : Γ p} (hF : F ∈ H)
    (hg : ∀ n, ∀ g ∈ H, ∃ m : ℕ, g * (F ^ m)⁻¹ ∈ FiniteFieldFixingSubgroup p n) {a : ι → E} (ha : W F *ᵥ a = a) : a ∈ rInv H W := by
  intro g hgH
  funext i
  set C : ℝ := ∑ j, ‖(a j : Qp p)‖ with hC
  have C0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have key : ∀ ε > 0, ‖(((W g *ᵥ a) i - a i : E) : Qp p)‖ ≤ ε * C := fun ε hε => by
    obtain ⟨n, hn⟩ := near hr hu hε
    obtain ⟨m, hm⟩ := hg n g hgH
    have hh : g * (F ^ m)⁻¹ ∈ H := H.mul_mem hgH (H.inv_mem (H.pow_mem hF m))
    have e1 : W g = W (g * (F ^ m)⁻¹) * W (F ^ m) := by
      rw [← hr.mul _ hh _ (H.pow_mem hF m), inv_mul_cancel_right]
    have e2 : (W g *ᵥ a) i - a i = ∑ j, (W (g * (F ^ m)⁻¹) - 1) i j * a j := by
      rw [e1, ← Matrix.mulVec_mulVec, fix_pow hr hF ha]
      have : (W (g * (F ^ m)⁻¹) - 1) *ᵥ a = W (g * (F ^ m)⁻¹) *ᵥ a - a := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact (congrFun this i).symm
    rw [e2]
    rw [coe_dot, hC, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hn _ hh hm i j) (norm_nonneg _)
  exact sub_eq_zero.1 (zero_of_le C0 key)
end

end
end CyclotomicLevelSubgroups

theorem frob (p : ℕ) [Fact p.Prime] : Frob p := fun _ ho =>
  let ⟨F, hF, hg⟩ := CyclotomicLevelSubgroups.gen_ex ho
  ⟨F, hF, fun _ _ _ _ _ hr hu _ ha => CyclotomicLevelSubgroups.fix_all hr hu hF hg ha⟩

end PhiModuleTheory.X
end
