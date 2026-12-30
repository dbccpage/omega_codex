import Gln.GaussianModel.RankTwo.Square.Kernels.Energy

noncomputable section
namespace RankTwoForms.Integers.Theta.Over
open GaussianFoundations Filter Topology MeasureTheory Set RankTwoForms.Square
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (O : Θ.Over) {φ ψ : Posn → ℝ} {z u : O.Z} {c : ℝ}

open Classical in
def proj (z : O.Z) : Posn := if m : z ∈ O.part.S then O.posn ⟨z, m⟩ else 0

@[simp] theorem proj_coe (u : O.part.S) : O.proj u = O.posn u := dite_eq_left u.2
theorem proj_fst (m : z ∈ O.part.S) : (O.proj z).1 = O.Z.pos z := by simp [proj, m, O.toLogPosition_fst]
theorem act_proj (m : z ∈ O.part.S) (t) : O.N.act z (Θ.A t) = Θ.A (t + O.proj z) := O.proj_coe ⟨z, m⟩ ▸ O.act_theta ⟨z, m⟩ t
theorem proj_mul (m : z ∈ O.part.S) (n : u ∈ O.part.S) : O.proj (z * u) = O.proj z + O.proj u := Θ.injective <| by
  simpa only [O.act_proj m, O.act_proj n, O.act_proj (mul_mem m n), zero_add] using (O.N.act.apply_apply z u (O.le (Θ.mem 0))).symm

def projHom : O.part.S →* posFlow := .mk' (fun u => posFlow.of (O.proj u)) fun z u => O.proj_mul z.2 u.2
@[simp] theorem proj_one : O.proj 1 = 0 := map_one O.projHom
theorem proj_inv (m : z ∈ O.part.S) : O.proj z⁻¹ = -O.proj z := map_inv O.projHom ⟨z, m⟩
theorem proj_zpow (m : z ∈ O.part.S) (n : ℤ) : O.proj (z ^ n) = n • O.proj z := map_zpow O.projHom ⟨z, m⟩ n
theorem exists_proj (t) : ∃ u ∈ O.part.S, O.proj u = t := let ⟨u, e⟩ := O.position_surjective t; ⟨u, u.2, by simpa⟩

theorem isClopen_S : IsClopen (O.part.S : Set O.Z) := ⟨O.part.S.isClosed_of_isOpen O.part.isOpen, O.part.isOpen⟩
theorem real_mem_S (t) : O.Z.real t ∈ O.part.S := eq_univ_iff_forall.1 ((O.isClopen_S.preimage O.Z.continuous_real).eq_univ ⟨0, by simp⟩) t

@[fun_prop] theorem continuous_proj : Continuous O.proj := by
  rw [← continuousOn_univ, ← union_compl_self (O.part.S : Set O.Z)]
  exact .union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 (O.continuous_toLogPosition.congr fun u => (O.proj_coe u).symm))
    (continuousOn_const.congr fun _ m => dite_eq_right m) O.part.isOpen O.isClopen_S.compl.2

theorem volume_inter_S {B : Set ℝ} (m : MeasurableSet B) : classDeg * volume (O.Z.pos ⁻¹' B ∩ O.part.S) = volume B := by
  have : O.part.S.FiniteIndex := ⟨O.part.index ▸ Module.finrank_pos.ne'⟩
  let := Fintype.ofFinite (O.Z ⧸ O.part.S)
  have := QuotientGroup.discreteTopology O.part.isOpen
  have o (q : O.Z ⧸ O.part.S) : MeasurableSet (QuotientGroup.mk ⁻¹' {q}) := ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet
  have e (q : O.Z ⧸ O.part.S) : volume.restrict (O.Z.pos ⁻¹' B) (QuotientGroup.mk ⁻¹' {q}) = volume (O.Z.pos ⁻¹' B ∩ O.part.S) := by
    induction q using QuotientGroup.induction_on with | H g
    rw [Measure.restrict_apply (o _), ← measure_preimage_mul volume (g * O.Z.real (-O.Z.pos g))]
    congr 1; ext z; simp [QuotientGroup.eq, mul_assoc, mul_mem_cancel_right, O.real_mem_S, and_comm]
  have := sum_measure_preimage_singleton (μ := volume.restrict (O.Z.pos ⁻¹' B)) .univ fun q _ => o q
  simpa [e, O.Z.volume_preimage_pos m, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, O.part.index] using this

theorem measurePreserving_proj : MeasurePreserving O.proj ((classDeg : ENNReal) • volume.restrict O.part.S) := by
  have m : Measurable (posFlow.of ∘ O.proj) := by fun_prop
  let μ := ((classDeg : ENNReal) • volume.restrict (O.part.S : Set O.Z)).map (posFlow.of ∘ O.proj)
  have e {B} (b : MeasurableSet B) : μ B = classDeg * volume (posFlow.of ∘ O.proj ⁻¹' B ∩ O.part.S) := by
    rw [Measure.map_apply m b, Measure.smul_apply, Measure.restrict_apply (m b)]; rfl
  have : μ.IsMulLeftInvariant := (forall_measure_preimage_mul_iff _).1 fun g B b => by
    obtain ⟨u, s, h⟩ := O.exists_proj (posFlow.out g)
    rw [e b, e (measurable_const_mul g b), ← measure_preimage_mul volume u (_ ⁻¹' B ∩ _)]
    congr 2; ext z; simp +contextual [mul_mem_cancel_left s, O.proj_mul s, h, posFlow.of_add]
  exact posFlow.measurePreserving_out.comp (f := posFlow.of ∘ O.proj) ⟨m, posFlow.eq_volume μ ⟨posFlow.measurable_pos, Measure.ext fun B b => by
    rw [Measure.map_apply posFlow.measurable_pos b, e (posFlow.measurable_pos b), ← O.volume_inter_S b]
    congr 2; ext z; simp +contextual [O.proj_fst]⟩⟩

theorem pull_of_mem (m : z ∈ O.part.S) : O.pull φ z = classDeg * φ (O.proj z) := by simp [pull, proj, m]
theorem pull_of_notMem (m : z ∉ O.part.S) : O.pull φ z = 0 := dite_eq_right m
theorem pull_eq : O.pull φ = (O.part.S : Set O.Z).indicator fun z => classDeg * φ (O.proj z) := by
  ext z; by_cases m : z ∈ O.part.S <;> simp [pull, proj, m]
theorem pull_ne_zero : O.pull φ z ≠ 0 ↔ z ∈ O.part.S ∧ φ (O.proj z) ≠ 0 := by simp [pull_eq, (Module.finrank_pos : 0 < classDeg).ne']

@[simp] theorem pull_zero : O.pull 0 = 0 := by ext; simp [pull]
theorem pull_add : O.pull (φ + ψ) = O.pull φ + O.pull ψ := by ext; simp only [pull, Pi.add_apply]; grind
theorem pull_sub : O.pull (φ - ψ) = O.pull φ - O.pull ψ := by ext; simp only [pull, Pi.sub_apply]; grind
theorem pull_smul : O.pull (c • φ) = c • O.pull φ := by ext; simp only [pull, Pi.smul_apply, smul_eq_mul]; grind
theorem pull_sup : O.pull (φ ⊔ ψ) = O.pull φ ⊔ O.pull ψ := by ext z; by_cases m : z ∈ O.part.S <;> simp [pull, m, mul_max_of_nonneg]
theorem pull_inf : O.pull (φ ⊓ ψ) = O.pull φ ⊓ O.pull ψ := by ext z; by_cases m : z ∈ O.part.S <;> simp [pull, m, mul_min_of_nonneg]
@[gcongr] theorem pull_mono (l : φ ≤ ψ) : O.pull φ ≤ O.pull ψ := by rw [← inf_eq_left, ← pull_inf, inf_eq_left.2 l]
theorem pull_nonneg (n : 0 ≤ φ) : 0 ≤ O.pull φ := O.pull_zero ▸ O.pull_mono n

theorem pull_shift (m : u ∈ O.part.S) : O.pull (shift (O.proj u) φ) = O.Z.shift u (O.pull φ) := by
  ext z; by_cases n : z ∈ O.part.S <;>
    simp [pull_eq, Flow.shift, shift, mul_mem_cancel_right (inv_mem m), n, m, O.proj_mul, O.proj_inv, sub_eq_add_neg]
theorem pull_adj : O.pull (adj φ) = O.Z.adj (O.pull φ) := by
  ext z; by_cases n : z ∈ O.part.S <;> simp [pull_eq, Flow.adj, adj, n, O.proj_inv, O.proj_fst, Flow.exp, Real.exp_neg, mul_left_comm]

theorem continuous_pull (c : Continuous φ) : Continuous (O.pull φ) := O.pull_eq ▸ O.isClopen_S.continuous_indicator (by fun_prop)
theorem tsupport_pull : tsupport (O.pull φ) ⊆ O.part.S ∩ O.proj ⁻¹' tsupport φ :=
  closure_minimal (fun _ n => (O.pull_ne_zero.1 n).imp_right (subset_tsupport φ ·)) (O.isClopen_S.1.inter (isClosed_closure.preimage O.continuous_proj))
theorem hasCompactSupport_pull (k : HasCompactSupport φ) : HasCompactSupport (O.pull φ) :=
  (O.Z.isCompact_preimage_pos (k.image continuous_fst)).of_isClosed_subset isClosed_closure fun _ m =>
    ⟨_, (O.tsupport_pull m).2, O.proj_fst (O.tsupport_pull m).1⟩

theorem integrable_pull (i : Integrable φ) : Integrable (O.pull φ) := by
  rw [pull_eq, integrable_indicator_iff O.part.isOpen.measurableSet]
  exact ((integrable_smul_measure (by simpa using (Module.finrank_pos : 0 < classDeg).ne') (by simp)).1
    (O.measurePreserving_proj.integrable_comp_of_integrable i)).const_mul _

theorem integral_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Posn → E} (m : AEStronglyMeasurable f) :
    (classDeg : ℝ) • ∫ z in O.part.S, f (O.proj z) = ∫ σ, f σ := by
  have h := O.measurePreserving_proj
  rw [← h.map_eq, integral_map h.aemeasurable (by rwa [h.map_eq])]; simp

theorem integral_pull (m : AEStronglyMeasurable φ) : ∫ z, O.pull φ z = ∫ σ, φ σ := by
  rw [pull_eq, integral_indicator O.part.isOpen.measurableSet, integral_const_mul]; exact O.integral_proj m

theorem isProfile_pull (p : Profile φ) : IsProfile (O.pull φ) := ⟨O.pull_nonneg p.1, O.integrable_pull p.2, O.hasCompactSupport_pull p.3⟩
theorem mass_pull (p : Profile φ) : Rules.mass (O.pull φ) = mass φ := O.integral_pull p.2.1
theorem comass_pull (p : Profile φ) : Rules.comass (O.pull φ) = comass φ := by rw [← Rules.mass_adj, ← pull_adj, O.mass_pull p.adj, mass_adj]

theorem isOpenProfile_pull (o : OpenProfile φ) : Rules.IsOpenProfile (O.pull φ) := by
  obtain ⟨n, l, ⟨b, h⟩, -⟩ := openProfile_iff.1 (o.smul classDeg.cast_nonneg)
  refine ⟨O.pull_nonneg o.profile.1, fun z y k => ?_, ⟨b, forall_mem_range.2 fun z => ?_⟩, O.hasCompactSupport_pull o.profile.3⟩
  · by_cases m : z ∈ O.part.S
    · filter_upwards [O.part.isOpen.mem_nhds m, l.comp O.continuous_proj z y (k.trans_eq (O.pull_of_mem m))] with x m h using h.trans_eq (O.pull_of_mem m).symm
    · exact .of_forall fun x => (k.trans_eq (O.pull_of_notMem m)).trans_le (O.pull_nonneg o.profile.1 x)
  · exact O.pull_eq ▸ (indicator_le_self' (fun _ _ => n _) z).trans (h ⟨O.proj z, rfl⟩)

end Integers.Theta.Over

namespace Square
open GaussianFoundations Lin.Sub Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Θ : Integers.Theta L} (Q : Square Θ) {φ : Posn → ℝ}

theorem energy_of_K (c : Curve L Z) {ψ} (o : Rules.IsOpenProfile ψ) {k : ℕ} (l : Rules.mass ψ < k) : (c.square.Fin ψ ↔ Bdl (c.K k ψ)) ∧
    (c.square.Fin ψ → ht (c.K k ψ) = (k - Rules.mass ψ) * Rules.comass ψ + c.square.E ψ) := by
  obtain ⟨f, rfl, -⟩ := Rules.exists_frame c (Nat.cast_pos.1 ((Rules.mass_nonneg o.profile).trans_lt l)) countable_empty
  have i := f.indep (f.off (c.on_K f.k ψ)); have n := c.C.neutral f.const
  have b (h : c.square.Fin ψ) := f.packing.bundle_of_bundle_pack n i (f.factor.bundle_kernel_of_finite h)
  refine ⟨⟨b, fun b => f.factor.finite_of_bundle₂ o (w := f.factor.width) l le_rfl ?_⟩, fun h => .trans ?_ (f.factor.ht_K_T h (w := f.factor.width) l le_rfl)⟩ <;>
    rw [f.factor.T_width, inf_top_eq]
  · exact Class.pack _ n.1 b
  · change _ = (f.k : ℝ) * ht (pack f.Φ (c.K _ _))
    rw [f.packing.ht_pack n (b h) i, Nat.card_fin]; have := f.pos; field_simp

theorem tame_iff_big (o : OpenProfile φ) : Q.Tame φ ↔ Q.normal.big.square.Fin (Q.O.pull φ) := by
  obtain ⟨k, l⟩ := exists_nat_gt (mass φ)
  rw [Tame, (energy_of_K Q.curve o (mass_comp_out.trans_lt l)).1, (energy_of_K _ (Q.O.isOpenProfile_pull o) ((Q.O.mass_pull o.profile).trans_lt l)).1,
    Q.normal.K_eq k o.profile.raw]

variable {Q} in
theorem Tame.big (f : Q.Tame φ) : Q.normal.big.square.Fin (Q.O.pull φ) := (Q.tame_iff_big f.isOpen).1 f

variable {Q} in
theorem Tame.E_eq_big (f : Q.Tame φ) : Q.E φ = Q.normal.big.square.E (Q.O.pull φ) := by
  obtain ⟨k, l⟩ := exists_nat_gt (mass φ)
  have a := (energy_of_K Q.curve f.isOpen (mass_comp_out.trans_lt l)).2 f
  rw [Q.normal.K_eq k f.profile.raw, (energy_of_K _ f.big.1 ((Q.O.mass_pull f.profile).trans_lt l)).2 f.big] at a
  simpa [Q.O.mass_pull f.profile, Q.O.comass_pull f.profile, E] using a.symm

end RankTwoForms.Square
