import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.IdeleHaarMeasure
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology Filter Set Function GaussianFoundations.Ideles
variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {y : Idele F} {𝔫 : Ideal (𝓞 F)} {v : Place F}

variable (S) in
def unitsOff : Subgroup (Idele F) where
  carrier := {y | ∀ v ∉ S, ‖ev v y.1‖ = 1}
  one_mem' := by simp
  mul_mem' p q v n := by simp [p v n, q v n]
  inv_mem' p v n := by simp [p v n]

theorem mem_unitsOff : y ∈ unitsOff S ↔ ∀ v ∉ S, ‖ev v y.1‖ = 1 := .rfl
theorem isOpen_unitsOff : IsOpen (unitsOff S : Set (Idele F)) := Subgroup.isOpen_of_mem_nhds _ (units_nhds.mono fun _ h v _ => h v)
theorem measurableSet_unitsOff : MeasurableSet (unitsOff S : Set (Idele F)) := isOpen_unitsOff.measurableSet

def ideleOf (𝔫 : Ideal (𝓞 F)) : Idele F := ∏ v ∈ primeFactors 𝔫, primeIdele v ^ multiplicity v.asIdeal 𝔫

@[simp] theorem arch_ideleOf : arch (ideleOf 𝔫).1 = 1 := by simp [ideleOf]

theorem ev_ideleOf (n : 𝔫 ≠ ⊥) : ev v (ideleOf 𝔫).1 = ev v (primeIdele v).1 ^ multiplicity v.asIdeal 𝔫 := by
  rw [ideleOf, Units.coe_prod, map_prod, Finset.prod_eq_single v (fun w _ n => by simp [ev_primeIdele_ne n.symm])
    fun m => by simp [mult_eq_zero (mt (mem_primeFactors n).2 m)]]; simp

theorem ev_ideleOf_eq_one (n : ¬v.asIdeal ∣ 𝔫) : ev v (ideleOf 𝔫).1 = 1 := by rw [ev_ideleOf (ne_bot_of_not_dvd n), mult_eq_zero n, pow_zero]
theorem norm_ideleOf (n : 𝔫 ≠ ⊥) (v) : ‖ev v (ideleOf 𝔫).1‖ = absAt v 𝔫 := by simp [ev_ideleOf n, absAt]

theorem inorm_ideleOf (n : 𝔫 ≠ ⊥) : inorm (ideleOf 𝔫) = (𝔫.absNorm : ℝ)⁻¹ := by
  conv_rhs => rw [← prod_primeFactors n]
  simp [ideleOf]

theorem exists_ideal_off (h : ∀ v ∉ S, ‖ev v y.1‖ ≤ 1) : ∃ 𝔫, (𝔫 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔫) ∧ ∀ v ∉ S, ‖ev v y.1‖ = absAt v 𝔫 := by
  classical
  obtain ⟨T, u⟩ := (eventually_outside (eventually_unit y)).exists
  suffices ∀ T : Finset (Place F), (∀ v ∈ T, v ∉ S) → ∃ 𝔫 ≠ ⊥, ∀ v, absAt v 𝔫 = if v ∈ T then ‖ev v y.1‖ else 1 by
    obtain ⟨𝔫, n, e⟩ := this (T \ S) (by simp)
    exact ⟨𝔫, ⟨n, fun v m => (absAt_eq_one_iff n).1 (by simp [e, m])⟩, fun v m => by simpa [e, m, fin_eq_ev] using u v⟩
  refine Finset.induction (fun _ => ⟨⊤, by simp⟩) fun v T n ih s => ?_
  obtain ⟨𝔫, z, e⟩ := ih fun w m => s w (by simp [m])
  obtain ⟨k, o⟩ := Int.eq_ofNat_of_zero_le (neg_nonpos.1 ((zpow_le_one_iff_right₀ (one_lt_pnorm' v)).1 (norm_ev v y ▸ h v (s v (by simp)))))
  refine ⟨v.asIdeal ^ k * 𝔫, mul_ne_zero (pow_ne_zero _ v.ne_bot) z, fun w => ?_⟩
  rw [absAt_mul (pow_ne_zero _ v.ne_bot) z, e]
  obtain rfl | ne := eq_or_ne w v
  · simp [n, absAt, norm_ev, o]
  · simp [ne, absAt_eq_one (mt (eq_of_dvd_pow (k := k)) ne)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Idele F → E}

theorem integral_unitsOff_mul (H : Idele F → E) {t} (m : t ∈ unitsOff S) : ∫ y in unitsOff S, H (y * t) = ∫ y in unitsOff S, H y := by
  rw [← (measurePreserving_mul_right volume t).setIntegral_preimage_emb (MeasurableEquiv.mulRight t).measurableEmbedding H]
  congr with y; exact (mul_mem_cancel_right m).symm

theorem hasSum_split (i : Integrable H) (s : ∀ y, H y ≠ 0 → ∀ v ∉ S, ‖ev v y.1‖ ≤ 1) :
    HasSum (fun 𝔫 : {𝔫 // 𝔫 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔫} => ∫ y in unitsOff S, H (y * ideleOf 𝔫.1)) (∫ y, H y) := by
  have : Countable (𝓞 F) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  have : Countable (Ideal (𝓞 F)) := Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span s) IsNoetherian.noetherian
  let A (𝔫 : {𝔫 // 𝔫 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔫}) := {y : Idele F | ∀ v ∉ S, ‖ev v y.1‖ = absAt v 𝔫.1}
  have e 𝔫 : (· * ideleOf 𝔫.1) ⁻¹' A 𝔫 = unitsOff S := by ext; simp [A, mem_unitsOff, norm_ideleOf 𝔫.2.1, (absAt_pos ..).ne']
  convert hasSum_integral_iUnion (s := A) (fun 𝔫 => (MeasurableEquiv.mulRight (ideleOf 𝔫.1)).measurableSet_preimage.1 (e 𝔫 ▸ measurableSet_unitsOff (S := S) :))
    (fun 𝔫 𝔪 n => disjoint_left.2 fun y p q => n (Subtype.ext (Ideal.ext fun a => ?_))) i.integrableOn using 1
  · ext 𝔫; rw [← e 𝔫]; exact (measurePreserving_mul_right volume (ideleOf 𝔫.1)).setIntegral_preimage_emb (MeasurableEquiv.mulRight _).measurableEmbedding H _
  · symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y => not_imp_comm.1 fun n => ?_
    obtain ⟨𝔫, p, e⟩ := exists_ideal_off (s y n)
    exact mem_iUnion.2 ⟨⟨𝔫, p⟩, e⟩
  have this (v : Place F) : absAt v 𝔫.1 = absAt v 𝔪.1 := (em _).elim (fun m => by rw [absAt_eq_one (𝔫.2.2 v m), absAt_eq_one (𝔪.2.2 v m)]) fun m => p v m ▸ q v m
  simp only [mem_iff_absAt 𝔫.2.1, mem_iff_absAt 𝔪.2.1, this]

theorem hasSum_factor {H : Idele F → ℂ} {c : Ideal (𝓞 F) → ℂ} (i : Integrable H) (s : ∀ y, H y ≠ 0 → ∀ v ∉ S, ‖ev v y.1‖ ≤ 1)
    (z : ∀ 𝔫, c 𝔫 ≠ 0 → 𝔫 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔫) (e : ∀ 𝔫 ≠ ⊥, (∀ v ∈ S, ¬v.asIdeal ∣ 𝔫) → ∀ y ∈ unitsOff S, H (y * ideleOf 𝔫) = c 𝔫 * H y) :
    HasSum (fun 𝔫 => c 𝔫 * ∫ y in unitsOff S, H y) (∫ y, H y) :=
  (hasSum_subtype_iff_of_support_subset (s := {𝔫 | 𝔫 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔫}) fun 𝔫 n => z 𝔫 (left_ne_zero_of_mul n)).1 <|
    (hasSum_split i s).congr_fun fun 𝔫 => ((setIntegral_congr_fun measurableSet_unitsOff (e _ 𝔫.2.1 𝔫.2.2)).trans (integral_const_mul ..)).symm

end Automorphic
