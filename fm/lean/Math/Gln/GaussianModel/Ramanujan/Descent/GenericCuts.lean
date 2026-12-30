import Gln.GaussianModel.Ramanujan.Descent.Cone
import Gln.GaussianModel.Ramanujan.Stability.Mass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set MeasureTheory Slicing

def IntegralLE (g : ℝ → ℝ) (c : ℝ) : Prop := ∃ h : ℝ → ℝ, Integrable h ∧ ∫ t, h t ≤ c ∧ ∀ t, g t ≤ h t

theorem IntegralLE.sum {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} {c w : ι → ℝ} (p : ∀ i, 0 ≤ w i) (H : ∀ i, IntegralLE (g i) (c i)) :
    IntegralLE (fun t => ∑ i, w i * g i t) (∑ i, w i * c i) := by
  choose h i l b using H
  refine ⟨fun t => ∑ j, w j * h j t, integrable_finsetSum _ fun j _ => (i j).const_mul _, ?_, fun t => ?_⟩
  · rw [integral_finsetSum _ fun j _ => (i j).const_mul _]
    exact Finset.sum_le_sum fun j _ => (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left (l j) (p j))
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (b j t) (p j)

theorem IntegralLE.exists_grid {g : ℝ → ℝ} {c w : ℝ} (H : IntegralLE g c) (p : ∀ t, 0 ≤ g t) (hw : 0 < w) (a : ℝ) (N : ℕ) :
    ∃ t ∈ Ioc a (a + w), ∑ k ∈ .range N, g (t + k * w) ≤ c / w := by
  obtain ⟨h, i, l, b⟩ := H
  have I : Integrable fun t => ∑ k ∈ .range N, h (t + (k : ℕ) * w) := integrable_finsetSum _ fun k _ => i.comp_add_right _
  obtain ⟨t, m, e⟩ := exists_le_setAverage (s := Ioc a (a + w)) (by simpa using hw) (by simp) I.integrableOn
  refine ⟨t, m, (Finset.sum_le_sum fun k _ => b _).trans (e.trans ?_)⟩
  rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_finsetSum fun k _ => (i.comp_add_right _).intervalIntegrable]
  gcongr
  calc _ = ∑ k ∈ .range N, ∫ t in a + (k : ℕ) * w..a + (k + 1 : ℕ) * w, h t :=
        Finset.sum_congr rfl fun k _ => by rw [intervalIntegral.integral_comp_add_right]; congr 1; push_cast; ring
    _ = _ := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => a + k * w) fun _ _ => i.intervalIntegrable
    _ ≤ c := by
      rw [intervalIntegral.integral_of_le (by simp; positivity)]
      exact (setIntegral_le_integral i (.of_forall fun t => (p t).trans (b t))).trans l

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] (σ : Stability D) {A B C E : D} {θ a b : ℝ}

theorem proj_sub_pi (θ : ℝ) (E : D) : σ.proj (θ - π) E = -σ.proj θ E := by
  simp only [Stability.proj, cos_sub_pi, sin_sub_pi]; ring

theorem mass_le_quadrant (h : σ.Between a b E) (e : b = a + π / 2) : σ.mass E ≤ σ.proj a E + σ.proj b E := by
  have i (c : ℝ) : Integrable (fun t => cos (t - c)) (σ.meas E) := σ.integrable (by fun_prop) E
  rw [σ.proj_eq_integral, σ.proj_eq_integral, ← integral_add (i _) (i _)]
  refine le_trans (by simp) (integral_mono_ae (integrable_const (1 : ℝ)) ((i _).add (i _)) ((σ.ae_of_between h).mono fun t m => ?_))
  have c : 0 ≤ cos (t - a) := cos_nonneg_of_mem_Icc ⟨by linarith [m.1, pi_pos], by linarith [m.2]⟩
  have s : 0 ≤ sin (t - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith [m.1]) (by linarith [m.2, pi_pos])
  simp only [Pi.add_apply, e, ← sub_sub, cos_sub_pi_div_two]
  nlinarith [sin_sq_add_cos_sq (t - a), mul_nonneg c s]

theorem integral_proj_lo (h : σ.Between a b E) (l : a ≤ b) : IntervalIntegrable (fun θ => σ.proj θ (σ.lo θ E)) volume a b ∧
    ∫ θ in a..b, σ.proj θ (σ.lo θ E) = σ.proj (b - π / 2) E := by
  let F (θ t : ℝ) := if t ≤ θ then cos (t - θ) else 0
  have I : Integrable F.uncurry ((volume.restrict (Ioc a b)).prod (σ.meas E)) :=
    .of_bound (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) measurable_const).aestronglyMeasurable 1
      (.of_forall fun ⟨θ, t⟩ => by simp only [Function.uncurry, F]; split <;> simp [abs_cos_le_one])
  have e : (fun θ => ∫ t, F θ t ∂σ.meas E) =ᵐ[volume.restrict (Ioc a b)] fun θ => σ.proj θ (σ.lo θ E) :=
    ae_restrict_of_ae ((σ.ae_no_atom E).mono fun θ n => by
      simp only [σ.proj_eq_integral, σ.meas_lo n, ← integral_indicator measurableSet_Iic, indicator_apply, mem_Iic, F])
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le l).2 (I.integral_prod_left.congr e), ?_⟩
  rw [intervalIntegral.integral_of_le l, ← integral_congr_ae e, integral_integral_swap I, σ.proj_eq_integral]
  refine integral_congr_ae ((σ.ae_of_between h).mono fun t m => ?_)
  have s : Icc a b ∩ Ici t = Icc t b := by grind
  calc _ = ∫ θ in Icc a b, (Ici t).indicator (fun θ => cos (t - θ)) θ := by simp only [integral_Icc_eq_integral_Ioc, indicator_apply, mem_Ici, F]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ici, s, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le m.2]
      simp [← sub_add, cos_add_pi_div_two]

theorem isIso_loMap {σ : Slicing D} {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (h : σ.above θ C) : IsIso (σ.loMap θ f) := by
  have c : σ.IsCut θ (σ.loι θ A ≫ f) _ := ⟨tri_cone _, σ.below_lo .., (ext_comp rfl).above₂
    ((σ.above_hi θ A).of_iso (σ.isTri θ A).coneIso.symm) (h.of_iso t.coneIso.symm)⟩
  obtain ⟨e, he⟩ := c.unique_lo (σ.isCut θ B)
  rw [(σ.below_lo θ A).hom_ext (u := σ.loMap θ f) (v := e.hom) (by simp [he])]; infer_instance

variable (f : A ⟶ B) (θ)

theorem ext_cut : IsExt (cone (σ.loMap θ f)) (cone f) (cone (σ.hiMap θ f)) := by
  obtain ⟨c, e, t⟩ := nine (σ.isTri θ A) (σ.isTri θ B) (σ.loMap_ι θ f).symm
  rwa [(σ.above_hi θ B).hom_ext (u := σ.hiMap θ f) (v := c) (by simp [e])]

theorem ext_defect : IsExt (σ.hi (θ - π) (cone (σ.loMap θ f))) (σ.hi (θ - π) (cone f)) (cone (σ.hiMap θ f)) ∧
    Nonempty (σ.lo (θ - π) (cone f) ≅ σ.lo (θ - π) (cone (σ.loMap θ f))) :=
  (ext_cut σ θ f).hi_of_above ((ext_cone _).above₃ (σ.above_hi θ A) (σ.above_hi θ B).mono)

def defect : ℝ := σ.mass (σ.hi (θ - π) (cone (σ.loMap θ f)))

@[simp] theorem defect_nonneg : 0 ≤ defect σ θ f := σ.mass_nonneg _

theorem mass_cone_lo : σ.mass (cone (σ.loMap θ f)) = σ.mass (σ.lo (θ - π) (cone f)) + defect σ θ f := by
  rw [σ.mass_iso (ext_defect σ θ f).2.some, defect, σ.mass_lo_add_hi]

theorem mass_cone_hi : σ.mass (cone (σ.hiMap θ f)) ≤ defect σ θ f + σ.mass (σ.hi (θ - π) (cone f)) :=
  σ.isNorm.le₃ (ext_defect σ θ f).1

theorem mass_cone_slice (l : a ≤ b) : σ.mass (cone (σ.sliceMap a b f)) ≤
    defect σ a f + defect σ b f + (σ.mass (σ.lo (b - π) (cone f)) - σ.mass (σ.lo (a - π) (cone f))) := by
  have (E : D) := isIso_loMap (σ.isTri b E) ((σ.above_hi b E).mono l)
  have e : defect σ a f = defect σ a (σ.loMap b f) := σ.mass_iso ((σ.hiFunctor _).mapIso
    (coneCongr (asIso (σ.loMap a (σ.loι b A))) (asIso (σ.loMap a (σ.loι b B))) (by simp only [asIso_hom, ← loMap_comp, loMap_ι])))
  have l' : a - π ≤ b - π := by linarith
  have m := σ.mass_iso ((σ.loLoIso l' _).symm ≪≫ (σ.loFunctor _).mapIso (ext_defect σ b f).2.some ≪≫ σ.loLoIso l' _)
  linarith [mass_cone_hi σ a (σ.loMap b f), mass_cone_lo σ b f, σ.mass_lo_add_hi (a - π) (cone (σ.loMap b f))]

theorem defect_le : defect σ θ f ≤ σ.proj θ (σ.lo θ B) - σ.proj θ (σ.lo θ A) + σ.proj (θ - π) (σ.lo (θ - π) (cone f)) +
    (σ.rk (θ - π / 2) (cone f) + 2 * σ.rk (θ - π) (cone f)) := by
  obtain ⟨t, ⟨e⟩⟩ := ext_defect σ θ f
  have k := ((ext_cone (σ.loMap θ f)).below₃ (σ.below_lo θ A) (σ.below_lo θ B)).between_hi (θ - π)
  have z := σ.proj_additive θ (σ.isExt (θ - π) (cone (σ.loMap θ f)))
  unfold defect
  generalize σ.hi (θ - π) (cone (σ.loMap θ f)) = K at *
  have r (c) (l : c + π / 2 ≤ θ) : σ.rk c K ≤ σ.rk c (cone f) := by
    have : σ.above (θ - π) (cone (σ.hiMap θ f)) := (ext_cone _).above₃ (σ.above_hi θ A) (σ.above_hi θ B).mono
    linarith [σ.rk_le₁ t c, σ.rk_of_above (θ := c - π) this, σ.rk_cuts (θ := c) (σ.cuts (θ - π) (cone f)),
      σ.rk_nonneg c (σ.lo (θ - π) (cone f))]
  have k₁ := k.above.between_lo (θ - π / 2)
  linarith [mass_le_quadrant σ k₁ (by ring), mass_le_quadrant σ (k.below.between_hi (θ - π / 2)) (by ring),
    σ.mass_lo_add_hi (θ - π / 2) K, σ.proj_additive θ (σ.isExt (θ - π / 2) K), σ.proj_additive (θ - π / 2) (σ.isExt (θ - π / 2) K),
    proj_sub_pi σ θ (σ.lo (θ - π / 2) K), σ.rk_eq_proj (θ := θ - π) k₁.mono, σ.rk_eq_proj (θ := θ - π / 2) k.mono,
    σ.rk_lo (θ := θ - π) (a := θ - π / 2) K, r (θ - π) (by angles), r (θ - π / 2) (by angles), (σ.proj_additive θ).iso e,
    proj_sub_pi σ θ (σ.lo (θ - π) (cone f)), σ.proj_additive θ (ext_cone (σ.loMap θ f))]

theorem integral_defect : IntegralLE (defect σ · f) (6 * σ.mass (cone f)) := by
  obtain ⟨R, p, hA, hB⟩ := ((Filter.eventually_ge_atTop 0).and ((σ.eventually_between A).and (σ.eventually_between B))).exists
  have hD : σ.Between (-R - π) R (cone f) := ⟨(ext_cone f).above₃ hA.above hB.above.mono, (ext_cone f).below₃ hA.below hB.below⟩
  have l : -R ≤ R + π := by angles
  obtain ⟨iA, eA⟩ := integral_proj_lo σ hA.mono l
  obtain ⟨iB, eB⟩ := integral_proj_lo σ hB.mono l
  obtain ⟨iD, eD⟩ := integral_proj_lo σ hD (by angles)
  replace iD := iD.comp_sub_right π
  rw [sub_add_cancel] at iD
  let k (θ : ℝ) := σ.proj θ (σ.lo θ B) - σ.proj θ (σ.lo θ A) + σ.proj (θ - π) (σ.lo (θ - π) (cone f))
  have z (θ) (n : θ ∉ Ioc (-R) (R + π)) : k θ = 0 := by
    obtain n | n : θ ≤ -R ∨ R + π < θ := by grind
    · have z {a θ E} (h : σ.above a E) (l : θ ≤ a) : σ.proj θ (σ.lo θ E) = 0 := (σ.proj_additive θ).zero (isZero_lo.2 h.mono)
      simp only [k, z hA.above n, z hB.above n, z hD.above (sub_le_sub_right n π)]; ring
    · have z {a θ E} (h : σ.below a E) (l : a ≤ θ) : σ.proj θ (σ.lo θ E) = σ.proj θ E := (σ.proj_additive θ).iso (h.mono l).loIso
      simp only [k]
      rw [z hA.below (by angles), z hB.below (by angles), z hD.below (by angles), proj_sub_pi, σ.proj_additive θ (ext_cone f)]; ring
  have ik : Integrable k := ((iB.sub iA).add iD).1.integrable_of_forall_notMem_eq_zero z
  have ek : ∫ θ, k θ = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z, ← intervalIntegral.integral_of_le l, intervalIntegral.integral_add (iB.sub iA) iD,
      intervalIntegral.integral_sub iB iA, intervalIntegral.integral_comp_sub_right fun θ => σ.proj θ (σ.lo θ (cone f)), add_sub_cancel_right,
      eA, eB, eD, show R - π / 2 = R + π - π / 2 - π by ring, proj_sub_pi, σ.proj_additive _ (ext_cone f)]; ring
  have ir := (σ.integrable_rk (cone f)).comp_sub_right
  have i : Integrable fun θ => σ.rk (θ - π / 2) (cone f) + 2 * σ.rk (θ - π) (cone f) := (ir _).add ((ir _).const_mul 2)
  refine ⟨_, ik.add i, ?_, fun θ => defect_le σ θ f⟩
  rw [integral_add' ik i, ek, integral_add (ir _) ((ir _).const_mul 2), integral_const_mul]
  simp only [integral_sub_right_eq_self (σ.rk · (cone f)), σ.integral_rk]; linarith

theorem exists_grid {ι : Type*} [Fintype ι] {A B : ι → D} (f : ∀ i, A i ⟶ B i) {c : ι → ℝ} (p : ∀ i, 0 ≤ c i) {w : ℝ} (hw : 0 < w)
    (a : ℝ) (N : ℕ) : ∃ t ∈ Ioc a (a + w), ∑ k ∈ .range N, ∑ i, c i * defect σ (t + k * w) (f i) ≤
      6 / w * ∑ i, c i * σ.mass (cone (f i)) := by
  obtain ⟨t, m, l⟩ := (IntegralLE.sum p fun i => integral_defect σ (f i)).exists_grid
    (fun t => Finset.sum_nonneg fun i _ => mul_nonneg (p i) (by simp)) hw a N
  exact ⟨t, m, l.trans_eq (by rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)⟩

theorem exists_slices {ι : Type*} [Fintype ι] {A B : ι → D} (f : ∀ i, A i ⟶ B i) {c : ι → ℝ} (p : ∀ i, 0 ≤ c i) {w : ℝ} (hw : 0 < w)
    (a : ℝ) (N : ℕ) : ∃ t ∈ Ioc a (a + w), ∑ k ∈ .range N, ∑ i, c i * σ.mass (cone (σ.sliceMap (t + k * w) (t + (k + 1 : ℕ) * w) (f i))) ≤
      (1 + 12 / w) * ∑ i, c i * σ.mass (cone (f i)) := by
  obtain ⟨t, m, l⟩ := exists_grid σ f p hw a (N + 1)
  let d (k : ℕ) := ∑ i, c i * defect σ (t + k * w) (f i)
  let M (k : ℕ) := ∑ i, c i * σ.mass (σ.lo (t + k * w - π) (cone (f i)))
  have pd k : 0 ≤ d k := Finset.sum_nonneg fun i _ => mul_nonneg (p i) (by simp)
  have p0 : 0 ≤ M 0 := Finset.sum_nonneg fun i _ => mul_nonneg (p i) (by simp)
  have lN : M N ≤ ∑ i, c i * σ.mass (cone (f i)) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (σ.mass_lo_le ..) (p i)
  refine ⟨t, m, (Finset.sum_le_sum (g := fun k => d k + d (k + 1) + (M (k + 1) - M k)) fun k _ => ?_).trans ?_⟩
  · simp only [d, M, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mass_cone_slice σ _ (by angles)) (p i)
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub, show 12 / w = 2 * (6 / w) by ring]
    change ∑ k ∈ .range (N + 1), d k ≤ _ at l
    linarith [Finset.sum_range_succ d N, Finset.sum_range_succ' d N, pd 0, pd N]

end RamanujanBound.Descent
