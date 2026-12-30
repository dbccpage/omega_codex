import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.LocalGenerator
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Profinite
import Gln.GaussianModel.QuaternionForms.Ramification.Herbrand

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations.Motives NumberField Set Polynomial MeasureTheory WeilGroup MulAction
open scoped Finset ENNReal IntermediateField

theorem sum_depths {N : ℝ → ℕ} (anti : Antitone N) (ne : ∀ r, N r ≠ 0) {Y : Type} (s : Finset Y) {d : Y → ℝ} (pos : ∀ y ∈ s, 0 ≤ d y)
    (count : ∀ t > 0, 0 < ∫ r in 0..t, (N r : ℝ)⁻¹ → N t = #{y ∈ s | ∫ r in 0..t, (N r : ℝ)⁻¹ ≤ d y} + 1) :
    .ofReal (∑ y ∈ s, d y) = ∫⁻ r in Ioi 0, 1 - (N r : ℝ≥0∞)⁻¹ := by
  have p r : (0 : ℝ) < N r := mod_cast (ne r).bot_lt
  have mono : Monotone fun r => (N r : ℝ)⁻¹ := fun a b l => inv_anti₀ (p b) (mod_cast anti l)
  have strict : StrictMono fun t => ∫ r in 0..t, (N r : ℝ)⁻¹ := fun a b l => sub_pos.1 <| by
    rw [intervalIntegral.integral_interval_sub_left mono.intervalIntegrable mono.intervalIntegrable]
    exact intervalIntegral.intervalIntegral_pos_of_pos mono.intervalIntegrable (fun r => inv_pos.2 (p r)) l
  choose! b l e using fun y m => intermediate_value_Icc (mul_nonneg (pos y m) (p 0).le)
    (intervalIntegral.continuous_primitive (μ := volume) (fun _ _ => mono.intervalIntegrable) 0).continuousOn (show d y ∈ _ from ⟨by simpa using pos y m,
      le_trans (by simp [ne]) (intervalIntegral.integral_mono_on (mul_nonneg (pos y m) (p 0).le) intervalIntegrable_const mono.intervalIntegrable fun r m => mono m.1)⟩)
  have each y (m : y ∈ s) : .ofReal (d y) = ∫⁻ r in Ioi 0, (Iic (b y)).indicator (fun r => (N r : ℝ≥0∞)⁻¹) r := by
    rw [setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi, ← e y m]
    beta_reduce
    rw [intervalIntegral.integral_of_le (l y m).1, ofReal_integral_eq_lintegral_ofReal mono.intervalIntegrable.1 (.of_forall fun _ => by simp)]
    simp [ENNReal.ofReal_inv_of_pos (p _)]
  rw [ENNReal.ofReal_sum_of_nonneg pos, Finset.sum_congr rfl each, ← lintegral_finsetSum _ fun _ _ => .indicator (by have := anti.measurable; fun_prop) measurableSet_Iic]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t k => ENNReal.eq_sub_of_add_eq (by simp [ne]) ?_
  replace count := count t k (by simpa using strict k)
  rw [Finset.filter_congr fun y m => (congrArg (_ ≤ ·) (e y m)).symm.to_iff.trans (strict.le_iff_le (a := t) (b := b y))] at count
  simp only [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, ← succ_nsmul, mem_Iic, ← count]
  simp [ENNReal.mul_inv_cancel, ne]

variable {p : ℕ} [hp : Fact p.Prime] (ι : Qbar →ₐ[ℚ] PadicAlgCl p) {F : IntermediateField ℚ Qbar} [NumberField F]

theorem relIndex_ram {U : Subgroup (WeilGroup p)} (o : IsOpen (U : Set (WeilGroup p))) : Antitone fun r => U.relIndex (ramificationGroup p r) :=
  fun _ _ l => Subgroup.relIndex_le_of_le_right ((Local.isFiltration_ram p).anti l) ((Local.isFiltration_ram p).index_ne o _)

section
variable {ι} {θ c : 𝓞 F} (unit : c ∉ place (ι.comp F.val)) (m : c ∈ conductor ℤ θ)
include unit m

omit [NumberField F] in
theorem norm_sub_le (g : GalQ) (x : 𝓞 F) : ‖ι (g x) - ι x‖ ≤ ‖ι (g θ) - ι θ‖ := by
  obtain ⟨a, e⟩ := sub_dvd_of_conductor m ((MulSemiringAction.toRingHom _ (𝓞 Qbar) g).comp (algebraMap ..)) (algebraMap ..) x
  replace e : (c : Qbar) * (g x - x) = (g θ - θ) * a := congrArg Subtype.val e
  have := congr(‖ι $e‖)
  simp only [map_mul, map_sub, norm_mul, show ‖ι c‖ = 1 from (norm_eq_one unit :), one_mul] at this
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one ι a))

theorem fixing_eq : F.fixingSubgroup = stabilizer GalQ (θ : Qbar) := le_antisymm (fun _ h => h θ) fun g e =>
  AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top (adjoin_of_conductor m (by rintro rfl; simp at unit)) (φ₁ := g.toAlgHom.comp F.val) (φ₂ := F.val) (eqOn_singleton.2 e))

theorem mem_orbit_iff (g : GalQ) {t ψ : ℝ} (pos : 0 < t) (e : ψ = ∫ r in 0..t, ((F.fixingSubgroup.comap (res ι)).relIndex (ramificationGroup p r) : ℝ)⁻¹) (l : 0 < ψ) :
    (∃ w ∈ ramificationGroup p t, res ι w θ = g θ) ↔ ‖ι (g θ) - ι θ‖ ≤ (p : ℝ) ^ (-ψ) := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (ι θ))
  have self := IntermediateField.mem_adjoin_simple_self ℚ_[p] (ι θ)
  have lip (σ : PadicAbsoluteGaloisGroup p) x (k : x ∈ ℚ_[p]⟮ι θ⟯) (l : ‖x‖ ≤ 1) : ‖σ x - x‖ ≤ ‖σ (ι θ) - ι θ‖ := by
    have := (AddMonoidHomClass.isometry_of_norm σ σ.norm_apply).continuous
    refine closure_minimal (t := {x | ‖σ x - x‖ ≤ ‖σ (ι θ) - ι θ‖}) (range_subset_iff.2 fun x => by simpa using norm_sub_le unit m (PadicAbsoluteGaloisGroup.restrict ι σ) x)
      (isClosed_le (by fun_prop) continuous_const) (mem_closure_int (τ := ι.comp F.val) ?_ l)
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra] at k
    exact Algebra.adjoin_le (S := ⟨(ι.comp F.val).range.toSubsemiring.topologicalClosure, fun r => map_mem_closure (continuous_algebraMap ..)
      (Padic.denseRange_ratCast p r) (forall_mem_range.2 fun r => by simpa using (ι.comp F.val).range.algebraMap_mem r)⟩)
      (singleton_subset_iff.2 (subset_closure ⟨θ, rfl⟩)) k
  have eq : ℚ_[p]⟮ι θ⟯.fixingSubgroup.comap gal = F.fixingSubgroup.comap (res ι) := Subgroup.ext fun w => by
    simpa [fixing_eq unit m, ← ι.injective.eq_iff] using IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ_[p] (S := {ι θ}) (gal w)
  have key σ := Local.exists_ram_iff ℚ_[p]⟮ι θ⟯ σ pos
  rw [eq, ← e] at key
  refine ⟨fun ⟨w, k, e⟩ => by simpa [← e] using (key (gal w)).1 ⟨w, k, by simp⟩ _ self (norm_le_one (ι.comp F.val) θ), fun near => ?_⟩
  obtain ⟨u, fix, e⟩ := Arithmetic.exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed F) (φ := (Ideal.Quotient.mk (place ι)).comp (MulSemiringAction.toRingHom _ _ g))
    (Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)) Ideal.Quotient.mk_surjective fun x f => Ideal.Quotient.eq.2 (by
      simpa [mem_place] using! ((norm_sub_le unit m g ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup F).le fun g => congrArg Subtype.val (f g g.2)⟩,
        (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩).trans near).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.out.one_lt) (neg_neg_of_pos l)))
  obtain ⟨w, -, e⟩ := (exists_res_iff ι (g := g * u) (j := 0)).2 fun x => by simpa [mul_smul, ← Ideal.Quotient.eq] using e x
  replace e : gal w (ι θ) = ι (g θ) := by rw [← res_apply, e]; exact congr(ι (g $(fix θ)))
  obtain ⟨v, k, f⟩ := (key (gal w)).2 fun x a b => (lip _ x a b).trans (e ▸ near)
  exact ⟨v, k, ι.injective (by simpa [e] using f _ self)⟩

theorem different_eq : .ofReal (-Real.logb p ‖ι (aeval θ (derivative (minpoly ℤ θ)) : 𝓞 F)‖) =
    ∫⁻ r in Ioi 0, 1 - ((F.fixingSubgroup.comap (res ι)).relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ := by
  classical
  have int := Algebra.IsIntegral.isIntegral (R := ℚ) (θ : Qbar)
  let s : Finset Qbar := ⟨(minpoly ℚ (θ : Qbar)).aroots Qbar, nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ..))⟩
  have mem {y} : y ∈ s ↔ ∃ g : GalQ, g θ = y := (isConjRoot_iff_mem_minpoly_aroots int).symm.trans (eq_comm.trans isConjRoot_iff_exists_algEquiv)
  have prod : ((aeval θ (derivative (minpoly ℤ θ)) : 𝓞 F) : Qbar) = ∏ y ∈ s.erase θ, ((θ : Qbar) - y) := by
    refine .trans ?_ ((IsAlgClosed.splits _).eval_root_derivative ((minpoly.monic int).map (algebraMap ℚ Qbar)) (mem.2 ⟨1, rfl⟩ : (θ : Qbar) ∈ s))
    rw [derivative_map, eval_map_algebraMap]
    let f := (F.val.toRingHom.comp (algebraMap (𝓞 F) F)).toIntAlgHom
    change f _ = aeval (f θ) (derivative (minpoly ℚ (f θ)))
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (θ.isIntegral.map f), derivative_map, aeval_map_algebraMap, aeval_algHom_apply]
    congr 3; exact (minpoly.algHom_eq f (fun _ _ e => RingOfIntegers.ext (Subtype.ext e)) θ).symm
  have ne {y} (n : y ≠ (θ : Qbar)) : 0 < ‖ι y - ι θ‖ := norm_sub_pos_iff.2 (ι.injective.ne n)
  have one : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have o : IsOpen (F.fixingSubgroup.comap (res ι) : Set (WeilGroup p)) := F.fixingSubgroup_isOpen.preimage (continuous_res ι)
  simp only [prod, map_prod, norm_prod, map_sub, norm_sub_rev (ι θ)]
  rw [Real.logb_prod _ _ fun y k => (ne (Finset.ne_of_mem_erase k)).ne', ← Finset.sum_neg_distrib]
  refine sum_depths (relIndex_ram o) ((Local.isFiltration_ram p).index_ne o) _ (fun y k => ?_) fun t pos l => ?_
  · obtain ⟨g, rfl⟩ := mem.1 (Finset.mem_of_mem_erase k)
    exact neg_nonneg.2 (Real.logb_nonpos one (norm_nonneg _) (by simpa using! norm_le_one ι (g • algebraMap _ (𝓞 Qbar) θ - algebraMap _ _ θ)))
  have key g := mem_orbit_iff unit m g pos rfl l
  generalize (∫ r in 0..t, _ : ℝ) = ψ at key ⊢
  rw [Subgroup.relIndex_comap, fixing_eq unit m, ← Finset.card_insert_of_notMem (a := (θ : Qbar)) (by simp), ← ncard_coe_finset]
  refine (index_stabilizer ((ramificationGroup p t).map (res ι)) (θ : Qbar)).trans (congrArg _ (Set.ext fun y => ?_))
  obtain rfl | n := eq_or_ne y θ
  · simp
  suffices (∃ w ∈ ramificationGroup p t, res ι w θ = y) ↔ y ∈ s ∧ ‖ι y - ι θ‖ ≤ (p : ℝ) ^ (-ψ) by
    simpa [n, le_neg (a := ψ), Real.logb_le_iff_le_rpow one (ne n), MulAction.mem_orbit_iff, and_assoc, Subgroup.smul_def]
  exact ⟨fun ⟨w, k, e⟩ => e ▸ ⟨mem.2 ⟨_, rfl⟩, (key _).1 ⟨w, k, rfl⟩⟩, fun ⟨k, l⟩ => by obtain ⟨g, rfl⟩ := mem.1 k; exact (key g).2 l⟩

end

variable (F) in
theorem discr_eq [Fintype (GalQ ⧸ F.fixingSubgroup)] : (discr F).natAbs.factorization p =
    ∑ x : GalQ ⧸ F.fixingSubgroup, ∫⁻ r in Ioi 0, 1 - (((stabilizer GalQ x).comap (res ι)).relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ := by
  have norm := absNorm_differentIdeal F (𝓞 F)
  obtain ⟨h, pos, δ, e⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∃ δ, differentIdeal ℤ (𝓞 F) ^ h = .span {δ} := ⟨Fintype.card (ClassGroup (𝓞 F)), Fintype.card_ne_zero,
    ((ClassGroup.mk0_eq_one_iff _).1 ((map_pow ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero differentIdeal_ne_bot⟩ _).trans pow_card_eq_one)).1⟩
  have each (ι : Qbar →ₐ[ℚ] PadicAlgCl p) : .ofReal (-Real.logb p ‖ι δ‖ / h) = ∫⁻ r in Ioi 0, 1 - ((F.fixingSubgroup.comap (res ι)).relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ := by
    obtain ⟨θ, c, unit, m⟩ := exists_generator _ hp.out.ne_zero (prime_mem (ι.comp F.val))
    have f := congr($(conductor_mul_differentIdeal ℤ ℚ F θ (adjoin_of_conductor m (by rintro rfl; simp at unit))) ^ h)
    rw [← different_eq unit m]
    generalize aeval θ (derivative (minpoly ℤ θ)) = a at f
    rw [mul_pow, e, Ideal.span_singleton_pow] at f
    have le {a b : 𝓞 F} (k : a ∈ Ideal.span {b}) : ‖ι a‖ ≤ ‖ι b‖ := by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 k
      simpa using mul_le_of_le_one_right (norm_nonneg (ι b)) (norm_le_one (ι.comp F.val) a)
    have : ‖ι δ‖ = ‖ι a‖ ^ h := le_antisymm
      (by simpa [show ‖ι c‖ = 1 from (norm_eq_one unit :)] using le (f.le (Ideal.mul_mem_mul (Ideal.pow_mem_pow m h) (Ideal.mem_span_singleton_self δ))))
      (by simpa using le (Ideal.le_of_dvd (Dvd.intro_left _ f) (Ideal.mem_span_singleton_self _)))
    simp [this, Real.logb_pow, neg_div, pos]
  have bij : Function.Bijective fun x : GalQ ⧸ F.fixingSubgroup => x.out.toAlgHom.comp F.val := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y e => by simpa using QuotientGroup.eq (s := F.fixingSubgroup) (a := x.out) (b := y.out).2 fun z => x.out.symm_apply_eq.2 congr($e z).symm,
      by rw [AlgHom.card, F.finrank_eq_fixingSubgroup_index, ← Nat.card_eq_fintype_card]; rfl⟩
  have prod : ∏ x : GalQ ⧸ F.fixingSubgroup, ‖ι (x.out δ)‖ = ‖((discr F).natAbs : ℚ_[p])‖ ^ h := by
    rw [← norm_pow, ← Nat.cast_pow, ← norm, ← map_pow, e, Ideal.absNorm_span_singleton, norm_natAbs, ← norm_algebraMap' (PadicAlgCl p), ← norm_prod, ← map_prod]
    simpa [← Algebra.coe_norm_int] using congr(‖ι $((bij.prod_comp (· δ)).trans (Algebra.norm_eq_prod_embeddings ℚ Qbar (δ : F)).symm)‖)
  have one : (1 : ℝ) < p := mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 (by simp [discr_ne_zero])), Padic.valuation_natCast, ← Nat.factorization_def _ hp.out] at prod
  trans ∑ x : GalQ ⧸ F.fixingSubgroup, .ofReal (-Real.logb p ‖ι (x.out δ)‖ / h)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun (x : GalQ ⧸ _) _ => div_nonneg (neg_nonneg.2 (Real.logb_nonpos one (norm_nonneg _) (by
      exact norm_le_one ((ι.comp x.out.toAlgHom).comp F.val) δ))) h.cast_nonneg, ← Finset.sum_div, Finset.sum_neg_distrib,
      ← Real.logb_prod _ _ (Finset.prod_ne_zero_iff.1 (prod.trans_ne (by positivity))), prod]
    simp [Real.logb_pow, Real.logb_self_eq_one one, pos]
  refine Finset.sum_congr rfl fun x _ => (each (ι.comp x.out.toAlgHom)).trans ?_
  congr! 6; ext w
  refine .trans ?_ (eq_comm.trans (Quotient.mk_smul_out _ (res ι w) x).congr_left)
  conv_rhs => lhs; rw [← x.out_eq']
  simp [QuotientGroup.eq, res, restrict_comp, -Quotient.out_eq]

end QuaternionForms.Weil.Numbers
