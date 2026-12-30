import Gln.GaussianModel.RankTwo.Lattices.AngleTorus
import Gln.GaussianModel.RankTwo.Lattices.Spectral.Kloosterman
import Gln.GaussianModel.RankTwo.Lattices.Spectral.DivisorCounts

noncomputable section
namespace RankTwoForms.Lattices.Spectral
open Function MeasureTheory Set Angle

theorem exists_domain : ∃ D : Set Arch, MeasurableSet D ∧ Bornology.IsBounded D ∧ (∀ x, ∃! n : datum.N, x - toArch n.1 ∈ D) ∧
    ∃ c > (0 : NNReal), (volume.restrict D).map ofArch = c • volume := by
  let e := periods.equivFunL
  refine ⟨e ⁻¹' univ.pi fun _ => Ioc 0 1, e.continuous.measurable (.univ_pi fun _ => measurableSet_Ioc), ?_, fun x => ?_, ?_⟩
  · exact e.antilipschitz.isBounded_preimage (.pi fun _ => Metric.isBounded_Ioc ..)
  · have k (n : Fin fldDeg → ℤ) : e (toArch (levelBasis.equivFun.symm n).1) = fun i => (n i : ℝ) :=
      periods.equivFun.eq_symm_apply.1 (by simp [periods_apply, Int.cast_smul_eq_zsmul])
    refine levelBasis.equivFun.toEquiv.existsUnique_congr_left.2 ?_
    convert existsUnique_eq' (a' := fun i => ⌈e x i⌉ - 1) with n
    rw [mem_preimage, map_sub]; erw [k]
    simp [funext_iff, sub_eq_iff_eq_add, Int.ceil_eq_iff, add_comm]
  · refine ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map e) volume, ?_⟩
    have a := measurePreserving_pi _ _ fun _ : Fin fldDeg => UnitAddCircle.measurePreserving_mk 0
    rw [← Measure.restrict_pi_pi, zero_add] at a
    have b := (MeasurePreserving.symm torus.toHomeomorph.toMeasurableEquiv preserving_torus).comp a
    have c := MeasurePreserving.restrict_preimage (s := univ.pi fun _ => Ioc 0 1) ⟨e.continuous.measurable, (volume.map e).isAddLeftInvariant_eq_smul volume⟩ (.univ_pi fun _ => measurableSet_Ioc)
    rw [Measure.restrict_smul] at c
    exact .trans (congrArg (Measure.map · _) (funext fun x => torus.eq_symm_apply.2 (funext (torus_ofArch x)))) ((b.smul_measure _).comp c).map_eq

def dom : Set Arch := exists_domain.choose
theorem measurableSet_dom : MeasurableSet dom := exists_domain.choose_spec.1
theorem isCompact_dom : IsCompact (closure dom) := exists_domain.choose_spec.2.1.isCompact_closure
instance : IsFiniteMeasure (volume.restrict dom) := isFiniteMeasure_restrict.2 exists_domain.choose_spec.2.1.measure_lt_top.ne
def domVol : ℝ := exists_domain.choose_spec.2.2.2.choose
theorem domVol_pos : 0 < domVol := exists_domain.choose_spec.2.2.2.choose_spec.1
theorem integral_dom {f : Angle → ℂ} (c : Continuous f) : ∫ x in dom, f (ofArch x) = domVol * ∫ z, f z := by
  rw [← integral_map (by fun_prop) c.aestronglyMeasurable]
  exact (congrArg (integral · f) exists_domain.choose_spec.2.2.2.choose_spec.2).trans (integral_smul_nnreal_measure ..)

instance : (volume : Measure (Arch × Arch)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..

def toPair : Fld × Fld →+* Arch × Arch := toArch.prodMap toArch
@[simp] theorem toPair_apply (x) : toPair x = (toArch x.1, toArch x.2) := rfl
variable {h : Arch × Arch → ℂ} {Δ M c q k : FldInt} {T : Set (FldInt × FldInt)}

theorem hasSum_square (i : Integrable h) : HasSum (fun n : datum.N × datum.N => ∫ z in dom ×ˢ dom, h (z + toPair (n.1.1, n.2.1))) (∫ z, h z) := by
  have u : ∀ x, ∃! n : datum.N, x - toArch n.1 ∈ dom := exists_domain.choose_spec.2.2.1
  have k := hasSum_integral_iUnion (s := fun n : datum.N × datum.N => (· - toPair (n.1.1, n.2.1)) ⁻¹' dom ×ˢ dom)
    (fun n => (measurableSet_dom.prod measurableSet_dom).preimage (by fun_prop))
    (fun m n d => disjoint_left.2 fun z a b => d (Prod.ext ((u z.1).unique a.1 b.1) ((u z.2).unique a.2 b.2))) i.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (.of_forall fun z => by exact mem_iUnion.2 ⟨(_, _), (u z.1).choose_spec.1, (u z.2).choose_spec.1⟩)] at k
  refine k.congr_fun fun n => ?_
  rw [← (measurePreserving_add_right _ (toPair (n.1.1, n.2.1))).setIntegral_preimage_emb (measurableEmbedding_addRight _) h]
  congr 2; ext z; simp

abbrev Res (q : FldInt) := FldInt ⧸ Ideal.span {q} * datum.N
abbrev red (q : FldInt) : FldInt →+* Res q := Ideal.Quotient.mk _
theorem red_eq_zero {a} : red q a = 0 ↔ ∃ n ∈ datum.N, q * n = a := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton_mul
theorem red_eq {a b} : red q a = red q b ↔ ∃ n ∈ datum.N, q * n + b = a := by
  rw [← sub_eq_zero, ← map_sub, red_eq_zero]; simp only [eq_sub_iff_add_eq]

theorem hasSum_weights (i : Integrable h) (z : q ≠ 0) (s : Finset _) (K : _ → ℂ) :
    HasSum ((Prod.map (red q) (red q) ⁻¹' s).indicator fun n => K (red q n.1, red q n.2) * ∫ z in dom ×ˢ dom, h (z + toPair (n.1 / q, n.2 / q))) ((∑ p ∈ s, K p) * ∫ z, h z) := by
  classical
  have k p : HasSum (fun n : FldInt × FldInt => if (red q n.1, red q n.2) = p then ∫ z in dom ×ˢ dom, h (z + toPair (n.1 / q, n.2 / q)) else 0) (∫ z, h z) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.Quotient.mk_surjective.prodMap Ideal.Quotient.mk_surjective p
    have j : Injective fun n : datum.N × datum.N => (q * n.1 + a, q * n.2 + b) := fun _ _ => by simp [Prod.ext_iff, z]
    simp only [Prod.map_apply, Prod.mk.injEq, red_eq]
    refine (j.hasSum_iff fun n m => ite_eq_right_iff.2 fun ⟨⟨x, a, e⟩, y, b, f⟩ => m.elim ⟨(⟨x, a⟩, ⟨y, b⟩), Prod.ext e f⟩).1 ?_
    rw [← integral_add_right_eq_self h (toPair (a / q, b / q))]
    refine (hasSum_square (i.comp_add_right _)).congr_fun fun n => ?_
    simp [add_div, z, add_assoc]
  rw [Finset.sum_mul]
  exact (hasSum_sum (s := s) fun p _ => (k p).mul_left (K p)).congr_fun fun n => by simp [indicator, Prod.map]

theorem exists_primitive (z : q ≠ 0) : ∃ ψ : AddChar _ ℂ, ψ.IsPrimitive ∧ ∀ m a, ψ (red q m * red q a) = angleCharacter m (frac (a / q)) := by
  let f : FldInt →+ Angle := .mk' (fun a => frac (a / q)) (by simp [add_div])
  have k a : f a = 0 ↔ red q a = 0 := by
    refine frac_eq_zero.trans (.trans ?_ red_eq_zero.symm)
    simp only [eq_div_iff (NumberField.RingOfIntegers.coe_ne_zero_iff.2 z), mul_comm q]; norm_cast
  have s (m a : FldInt) : f (m * a) = m • f a := .trans (by simp [f, Algebra.smul_def, mul_div_assoc]) (frac.map_smul m _)
  refine ⟨Circle.coeHom.compAddChar (AddCircle.toCircle_addChar.compAddMonoidHom
    (char.comp (QuotientAddGroup.lift _ f fun a m => (k a).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)))), fun a n e => n ?_, fun m a => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (k a).1 (eq_zero_of_char fun m => AddCircle.injective_toCircle one_ne_zero (Circle.ext ?_))
    rw [← s, mul_comm, AddCircle.toCircle_zero]; exact congr($e (red q m))
  · exact congrArg (fun z => ((char z).toCircle : ℂ)) (s m a)

structure Hyper (Δ M c : FldInt) (T : Set (FldInt × FldInt)) : Prop where
  dvd : ∀ x ∈ T, c ∣ x.1 * x.2 - Δ
  mem : ∀ x ∈ T, ∀ y : _ × _, M ∣ y.1 - x.1 → M ∣ y.2 - x.2 → c * M ∣ y.1 * y.2 - x.1 * x.2 → y ∈ T

theorem killed_le {I : Ideal FldInt} [Fintype (FldInt ⧸ I)] [DecidableEq (FldInt ⧸ I)] (n : k ≠ 0) : killed (Ideal.Quotient.mk I k) ≤ intNorm k := by
  have := Nat.finite_of_card_ne_zero (intNorm_eq_card k ▸ mt intNorm_eq_zero.1 n)
  rw [killed_eq, intNorm_eq_card]
  exact Nat.card_le_card_of_surjective _ (Ideal.quotientMap_surjective (H := by simp [Ideal.span_singleton_le_iff_mem]) Ideal.Quotient.mk_surjective)

theorem kloostermanSum_le (y : Δ ≠ 0) (z : M ≠ 0) (l : M ∈ datum.N) (n : k ≠ 0) : ∃ C ≥ (0 : ℝ), ∀ c ≠ 0, ∀ s : Finset _, Hyper Δ M c (Prod.map (red (c * M)) (red (c * M)) ⁻¹' s) →
    ∀ ψ : AddChar _ ℂ, ψ.IsPrimitive → ∀ m, ‖kloostermanSum s ψ m (red (c * M) k)‖ ≤ C * (intNorm c * intNorm c ^ (-1 / 20 : ℝ)) := by
  classical
  obtain ⟨C, b⟩ := card_ideals_le
  have := Nat.finite_of_card_ne_zero (intNorm_eq_card M ▸ mt intNorm_eq_zero.1 z)
  let A := Nat.card (FldInt ⧸ Ideal.span {M})ˣ * intNorm k * intNorm (M * M * Δ) ^ 3 * intNorm (2 * (M * M * Δ))
  refine ⟨(A ^ 4 * C ^ 3 * (intNorm M * datum.N.absNorm) ^ 15 : ℕ), by positivity, fun c o s h ψ p m => ?_⟩
  have I : Ideal.span {c * M} * datum.N ≠ ⊥ := by simp [z, o, datum.N_ne_bot]
  have := Ideal.finiteQuotientOfFreeOfNeBot _ I
  have := Fintype.ofFinite (Res (c * M))
  let π := Units.map (Ideal.Quotient.factor (S := .span {c * M} * datum.N) (T := .span {M})
    (Ideal.mul_le_inf.trans (inf_le_left.trans (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_left ..))))).toMonoidHom
  have e := kloostermanSum_pow_le (t := red _ (M * M * Δ)) (t' := red _ (M * M)) (s := s) (U := π.ker) p (fun x m => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.prodMap Ideal.Quotient.mk_surjective x
    obtain ⟨b, e⟩ := h.dvd x m
    exact red_eq (a := M * M * (x.1 * x.2)) |>.2 ⟨b * M, Ideal.mul_mem_left _ _ l, by linear_combination -M * M * e⟩) (fun u i x m => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.prodMap Ideal.Quotient.mk_surjective x
    have k {u} (i : u ∈ π.ker) : ∃ a, red _ a = u.1 ∧ M ∣ a - 1 := (Ideal.Quotient.mk_surjective u.1).imp fun a e =>
      ⟨e, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [π, Units.ext_iff, ← e] using i))⟩
    obtain ⟨a, e, f⟩ := k i
    obtain ⟨b, e', f'⟩ := k (inv_mem i)
    obtain ⟨n, -, g⟩ := (red_eq (q := c * M) (a := a * b) (b := 1)).1 (by simp only [map_mul, e, e', Units.mul_inv, map_one])
    rw [← e, ← e']
    exact h.mem x m (b * x.1, a * x.2) (sub_one_mul b _ ▸ f'.mul_right _) (sub_one_mul a _ ▸ f.mul_right _) ⟨n * x.1 * x.2, by linear_combination -x.1 * x.2 * g⟩) m (red _ k)
  have N : (Ideal.span {c * M} * datum.N).absNorm = intNorm c * (intNorm M * datum.N.absNorm) := by rw [map_mul, ← mul_assoc, ← map_mul intNorm]; rfl
  have d := b _ I
  grw [show 2 * red (c * M) (M * M * Δ) = red _ (2 * (M * M * Δ)) by simp [map_ofNat], killed_le n, killed_le (by simp [y, z]), killed_le (by simp [y, z]), Subgroup.index_ker,
    Subgroup.card_le_card_group, show Fintype.card (Res (c * M)) = _ from Nat.card_eq_fintype_card.symm.trans N] at e
  rw [N] at d
  generalize Nat.card (Ideal (Res (c * M))) = D at d e
  have one : (1 : ℝ) ≤ intNorm c := Nat.one_le_cast_iff_ne_zero.2 (by simpa)
  have r : (intNorm c : ℝ) ^ 15 ≤ (intNorm c * intNorm c ^ (-1 / 20 : ℝ) : ℝ) ^ (4 * 4) := by
    rw [← Real.rpow_one_add' (by simp) (by norm_num), ← Real.rpow_mul_natCast (by simp), ← Real.rpow_natCast]; gcongr; norm_num
  refine le_of_pow_le_pow_left₀ (n := 4 * 4) (by simp) (by positivity) ?_
  grw [mul_pow _ _ (4 * 4), ← r, pow_mul, e]
  norm_cast
  calc _ = A ^ 4 * (D ^ 4) ^ 3 * (intNorm c * (intNorm M * datum.N.absNorm)) ^ 12 := by unfold A; ring
    _ ≤ A ^ 4 * C ^ 3 * (intNorm M * datum.N.absNorm) ^ 15 * intNorm c ^ 15 := by grw [d]; apply le_of_eq; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _)

def waves (m k : FldInt) (z : Arch × Arch) : ℂ := angleCharacter m (ofArch z.1) * angleCharacter k (ofArch z.2)
@[simp] theorem norm_waves (m k z) : ‖waves m k z‖ = 1 := by simp [waves]
@[fun_prop] theorem continuous_waves (m k) : Continuous (waves m k) := by unfold waves; fun_prop

theorem sum_hyper_le (y : Δ ≠ 0) (z : M ≠ 0) (l : M ∈ datum.N) (n : k ≠ 0) : ∃ C ≥ (0 : ℝ), ∀ c ≠ 0, ∀ T, Hyper Δ M c T → ∀ m (h : _ → ℂ), Integrable h →
    ‖∑' n : T, ∫ z in dom ×ˢ dom, h (z + toPair (n.1.1 / ↑(c * M), n.1.2 / ↑(c * M))) * waves m k z‖ ≤ C * (intNorm c * intNorm c ^ (-1 / 20 : ℝ)) * ∫ z, ‖h z‖ := by
  obtain ⟨C, p, b⟩ := kloostermanSum_le y z l (neg_ne_zero.2 n)
  refine ⟨C, p, fun c o T H m h i => ?_⟩
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {c * M} * datum.N) (by simp [z, o, datum.N_ne_bot])
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Res (c * M) × Res (c * M)), Prod.map (red (c * M)) (red (c * M)) ⁻¹' s = T := by
    refine ⟨(toFinite (Prod.map (red (c * M)) (red (c * M)) '' T)).toFinset, ?_⟩
    rw [Finite.coe_toFinset]
    refine (subset_preimage_image ..).antisymm' fun y ⟨x, m, e⟩ => ?_
    obtain ⟨a, -, f⟩ := red_eq.1 (congrArg Prod.fst e.symm)
    obtain ⟨b, -, g⟩ := red_eq.1 (congrArg Prod.snd e.symm)
    exact H.mem x m y ⟨c * a, by rw [← f]; ring⟩ ⟨c * b, by rw [← g]; ring⟩ ⟨a * y.2 + x.1 * b, by rw [← f, ← g]; ring⟩
  obtain ⟨ψ, P, e⟩ := exists_primitive (mul_ne_zero o z)
  have t := hasSum_weights (h := fun z => h z * waves m k z) (i.mul_bdd (c := 1) (by fun_prop) (by simp)) (mul_ne_zero o z) s
    fun x => ψ (red _ (-m) * x.1 + red _ (-k) * x.2)
  refine (congrArg norm (.trans (tsum_congr fun x => ?_) (hasSum_subtype_iff_indicator.2 t).tsum_eq)).trans_le
    (norm_mul_le_of_le (b c o s H ψ P _) ((norm_integral_le_integral_norm _).trans_eq (b := ∫ z, ‖h z * waves m k z‖) (c := ∫ z, ‖h z‖) (by simp)))
  have u m x y : angleCharacter m (ofArch x) = angleCharacter (-m) (frac y) * angleCharacter m (ofArch (x + toArch y)) := by
    rw [map_add, angleCharacter_apply_add, mul_left_comm, frac_apply, ← angleCharacter_add]; simp
  simp only [comp_apply, ← integral_const_mul, AddChar.map_add_eq_mul, e, waves]
  refine congrArg _ (funext fun w => ?_)
  rw [u m w.1 (x.1.1 / ↑(c * M)), u k w.2 (x.1.2 / ↑(c * M))]
  simp only [toPair_apply, Prod.fst_add, Prod.snd_add]; ring

end RankTwoForms.Lattices.Spectral
