import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Basic
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.IrreducibleElements

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Matrix Filter Topology MeasureTheory
open scoped MatrixGroups Pointwise

variable {p : ℕ} [Fact p.Prime] {b m n : M3 ℚ_[p]}

def Stiff (m : M3 ℚ_[p]) : Prop := ∀ v, ‖(powers m v).det‖ = ‖v‖ ^ 3

def Scales (b : M3 ℚ_[p]) : Prop := ∀ v, ‖b *ᵥ v‖ ^ 3 = ‖b.det‖ * ‖v‖ ^ 3

theorem exists_norm_eq (v : Fin 3 → ℚ_[p]) : ∃ i, ‖v‖ = ‖v i‖ :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => ‖v i‖₊).imp fun _ e => congrArg NNReal.toReal e.2

theorem Scales.dvd (h : Scales b) : 3 ∣ b.det.valuation := by
  obtain z | z := eq_or_ne b.det 0
  · simp [z]
  obtain ⟨i, e⟩ := exists_norm_eq (b *ᵥ 1)
  have k := h 1
  rw [e, norm_one, one_pow, mul_one, ← norm_pow] at k
  have n := norm_ne_zero_iff.1 (k ▸ norm_ne_zero_iff.2 z)
  have P : p.Prime := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation z, zpow_right_inj₀ (mod_cast P.pos) (mod_cast P.ne_one), neg_inj] at k
  simp [← k]

theorem Scales.mem {g : SL(3, ℚ_[p])} (h : Scales g.1) : g ∈ integers p := mem_integers.2 fun i j => by
  have := h (Pi.single j 1)
  simp only [g.2, Pi.norm_single, norm_one, one_mul] at this
  simpa using (norm_le_pi_norm _ i).trans (le_of_pow_le_pow_left₀ three_ne_zero zero_le_one this.le)

theorem Stiff.scales (h : Stiff m) (c : Commute b m) : Scales b := fun v => by rw [← h, ← h, ← mul_powers c, det_mul, norm_mul]

theorem Stiff.le_norm (h : Stiff m) (d : m.det = 1) (k : Stiff n) {g : GL (Fin 3) ℚ_[p]} (c : Commute (g.1 * m * g⁻¹.1) n) (v) :
    ‖g.1.det‖ * ‖v‖ ^ 3 ≤ ‖g.1 *ᵥ v‖ ^ 3 := by
  have s := k.scales c
  simp only [Scales, det_units_conj, d, norm_one, one_mul] at s
  rw [← h, ← norm_mul, ← det_mul, mul_powers (Units.mk_semiconjBy g m), det_apply]
  generalize g.1 * m * g⁻¹.1 = b, g.1 *ᵥ v = w at s
  have l (j : ℕ) : ‖b ^ j *ᵥ w‖ ^ 3 = ‖w‖ ^ 3 := by
    induction j with
    | zero => simp
    | succ j e => rw [pow_succ' b, ← mulVec_mulVec, s, e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  rw [norm_units_zsmul, norm_prod, ← Fin.prod_const]
  gcongr with j
  exact (norm_le_pi_norm (b ^ j.1 *ᵥ w) _).trans (le_of_pow_le_pow_left₀ three_ne_zero (norm_nonneg _) (l j).le)

theorem Stiff.scales_conj {m n : SL(3, ℚ_[p])} (h : Stiff m.1) (k : Stiff n.1) {g : GL (Fin 3) ℚ_[p]} (c : Commute (g * m.toGL * g⁻¹) n.toGL) :
    Scales g.1 := fun v => by
  have d : Commute (g⁻¹ * n.toGL * g⁻¹⁻¹) m.toGL := by simpa [mul_assoc] using c.symm.conj g⁻¹
  refine le_antisymm ?_ (h.le_norm m.2 k c.units_val v)
  have := mul_le_mul_of_nonneg_left (k.le_norm n.2 h d.units_val (g.1 *ᵥ v)) (norm_nonneg g.1.det)
  rwa [← mul_assoc, ← norm_mul, ← det_mul, mulVec_mulVec, g.mul_inv, g.inv_mul, det_one, norm_one, one_mul, one_mulVec] at this

theorem toZMod_eq_zero {a : ℤ_[p]} : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.not_isUnit_iff

def lifts (S : Set SL(3, ZMod p)) : Set SL(3, ℚ_[p]) :=
  Matrix.SpecialLinearGroup.map PadicInt.Coe.ringHom '' (Matrix.SpecialLinearGroup.map PadicInt.toZMod ⁻¹' S)

theorem stiff_of_mem {g} (h : g ∈ lifts {m : SL(3, ZMod p) | Cyclic m.1}) : Stiff g.1 := fun v => by
  obtain ⟨m, h, rfl⟩ := h
  obtain ⟨i, e⟩ := exists_norm_eq v
  obtain ⟨w, o, k⟩ : ∃ w : Fin 3 → ℤ_[p], w i = 1 ∧ (v i • 1 : M3 ℚ_[p]) *ᵥ (PadicInt.Coe.ringHom ∘ w) = v := by
    obtain z | z := eq_or_ne (v i) 0
    · exact ⟨1, rfl, by simp [show v = 0 by simpa [z] using e]⟩
    · exact ⟨fun j => ⟨v j / v i, by simpa [div_le_one, z, e] using norm_le_pi_norm v j⟩, Subtype.ext (div_self z), by
        rw [smul_mulVec, one_mulVec]; exact funext fun j => mul_div_cancel₀ _ z⟩
  have u : ‖PadicInt.Coe.ringHom (powers m.1 w).det‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun l => by
    simpa [o] using congrFun (h _ ((map_det_powers ..).symm.trans (toZMod_eq_zero.2 l))) i
  rw [map_det_powers] at u
  conv_lhs => rw [← k, ← mul_powers ((Commute.one_left (_ : M3 ℚ_[p])).smul_left (v i)), det_mul, norm_mul]
  exact (congrArg _ u).trans (by simp [e])

theorem surjective_reduce : Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 3) (PadicInt.toZMod (p := p))) := fun r => by
  obtain ⟨m, e⟩ : ∃ m : M3 ℤ_[p], PadicInt.toZMod.mapMatrix m = r.1 := ⟨r.1.map fun a => a.val, by ext; simp⟩
  have d : PadicInt.toZMod m.det = 1 := by rw [RingHom.map_det, e, r.2]
  obtain ⟨u, i⟩ := (PadicInt.isUnit_iff.2 (m.det.norm_le_one.eq_of_not_lt (by simp [← toZMod_eq_zero, d]))).exists_right_inv
  have o : PadicInt.toZMod u = 1 := by simpa [d] using congrArg PadicInt.toZMod i
  refine ⟨⟨m * diagonal (Pi.mulSingle 0 u), by simpa⟩, Subtype.ext (.trans ?_ e)⟩
  ext i j
  show PadicInt.toZMod ((m * diagonal (Pi.mulSingle 0 u) : M3 ℤ_[p]) i j) = _
  simp [Pi.mulSingle_apply, apply_ite, o]

theorem lifts_spec [MeasurableSpace SL(3, ℚ_[p])] [BorelSpace SL(3, ℚ_[p])] (μ : Measure SL(3, ℚ_[p])) [μ.IsHaarMeasure] :
    ∃ c > 0, ∀ S, IsCompact (lifts (p := p) S) ∧ IsOpen (lifts S) ∧ μ.real (lifts S) = S.ncard * c := by
  let N := (Matrix.SpecialLinearGroup.map (n := Fin 3) (PadicInt.toZMod (p := p))).ker.map (Matrix.SpecialLinearGroup.map PadicInt.Coe.ringHom)
  have o : IsOpen (N : Set SL(3, ℚ_[p])) := N.isOpen_of_mem_nhds (g := 1) (by
    have near (i j) : ∀ᶠ g : SL(3, ℚ_[p]) in 𝓝 1, dist (g.1 i j) ((1 : M3 ℚ_[p]) i j) < 1 :=
      Metric.tendsto_nhds.1 (Continuous.tendsto (f := fun g : SL(3, ℚ_[p]) => g.1 i j) (continuous_subtype_val.matrix_elem i j) 1) 1 one_pos
    filter_upwards [isOpen_integers.mem_nhds (integers p).one_mem, eventually_all.2 fun i => eventually_all.2 (near i)]
    rintro _ ⟨k, rfl⟩ h
    refine ⟨k, Subtype.ext (.trans ?_ (map_one PadicInt.toZMod.mapMatrix)), rfl⟩
    rw [← map_one PadicInt.Coe.ringHom.mapMatrix] at h
    ext i j
    exact sub_eq_zero.1 ((map_sub PadicInt.toZMod ..).symm.trans (toZMod_eq_zero.2 ((dist_eq_norm _ _).symm.trans_lt (h i j)))))
  have c : IsCompact (N : Set SL(3, ℚ_[p])) := isCompact_integers.of_isClosed_subset (N.isClosed_of_isOpen o) (Set.image_subset_range ..)
  have e (r : SL(3, ZMod p)) : ∃ g : SL(3, ℚ_[p]), lifts {r} = g • (N : Set SL(3, ℚ_[p])) := by
    obtain ⟨k, rfl⟩ := surjective_reduce r
    refine ⟨_, .trans (congrArg (Set.image _) (Set.ext fun m => ?_)) (Set.image_smul_distrib (Matrix.SpecialLinearGroup.map PadicInt.Coe.ringHom) k _)⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]; exact MonoidHom.eq_iff _
  choose g e using e
  refine ⟨μ.real N, ENNReal.toReal_pos (o.measure_ne_zero μ ⟨1, N.one_mem⟩) c.measure_ne_top, fun S => ?_⟩
  lift S to Finset SL(3, ZMod p) using S.toFinite
  rw [show lifts (S : Set SL(3, ZMod p)) = ⋃ r ∈ S, lifts {r} by simp only [lifts, ← Set.image_iUnion₂, Finset.set_biUnion_preimage_singleton]]
  refine ⟨S.isCompact_biUnion fun r _ => e r ▸ c.smul _, isOpen_biUnion fun r _ => e r ▸ o.smul _, ?_⟩
  rw [measureReal_biUnion_finset (fun r _ r' _ n => ?_) (fun r _ => e r ▸ (o.smul _).measurableSet) fun r _ => e r ▸ (c.smul _).measure_ne_top]
  · simp [e, Measure.real]
  refine (Set.disjoint_image_iff fun a b e => ?_).2 ((Set.disjoint_singleton.2 n).preimage _)
  ext i j : 1; exact Subtype.ext (congrArg (·.1 i j) e)

def conjSL (c : GL (Fin 3) ℚ_[p]) : SL(3, ℚ_[p]) ≃ₜ* SL(3, ℚ_[p]) where
  toFun g := ⟨c.1 * g.1 * c⁻¹.1, (det_units_conj ..).trans g.2⟩
  invFun g := ⟨c⁻¹.1 * g.1 * c.1, (det_units_conj' ..).trans g.2⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (show c.1 * (a.1 * b.1) * c⁻¹.1 = c.1 * a.1 * c⁻¹.1 * (c.1 * b.1 * c⁻¹.1) by simp [mul_assoc])
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem toGL_conjSL (c : GL (Fin 3) ℚ_[p]) (g) : (conjSL c g).toGL = c * g.toGL * c⁻¹ := Units.ext rfl

variable [Datum]

theorem exists_vertices : ∃ (K : Fin 3 → OpenSubgroup SL(3, ℚ_[ℓ])) (I : Fin 3 → Set SL(3, ℚ_[ℓ])),
    (∀ i, IsCompact (K i : Set SL(3, ℚ_[ℓ])) ∧ IsInertCompactOpen (I i) ∧ volume.real (K i : Set SL(3, ℚ_[ℓ])) < 4 * volume.real (I i)) ∧
    ∀ i j, ∀ m ∈ I i, ∀ n ∈ I j, ∀ g, Commute (g * m * g⁻¹) n → i = j ∧ g ∈ K i := by
  obtain ⟨c, d⟩ := GeneralLinearGroup.det_surjective (n := Fin 3) (Units.mk0 (ℓ : ℚ_[ℓ]) (NeZero.ne _))
  let e (i : Fin 3) := conjSL (c ^ i.1)
  refine ⟨fun i => .comap (e i).toMonoidHom (e i).continuous ⟨integers ℓ, isOpen_integers⟩, fun i => e i ⁻¹' lifts {m | Cyclic m.1},
    fun i => ?_, fun i j m a n b g k => ?_⟩
  · obtain ⟨r, p, h⟩ := lifts_spec (volume.map (e i))
    have v (S) := (map_measureReal_apply (μ := volume) (map_continuous (e i)).measurable (h S).2.1.measurableSet).symm.trans (h S).2.2
    refine ⟨(e i).toHomeomorph.isCompact_preimage.2 isCompact_integers,
      ⟨(e i).toHomeomorph.isCompact_preimage.2 (h _).1, (h _).2.1.preimage (e i).continuous, fun {δ} m => ?_⟩, ?_⟩
    · let f := (MulSemiringAction.toRingHom _ (M3 ℚ_[ℓ]) (ConjAct.toConjAct (c ^ i.1)))
      have s {b} (k : Commute b (matL δ.1.1)) : 3 ∣ b.det.valuation :=
        det_units_conj (c ^ i.1) b ▸ ((stiff_of_mem m).scales (k.map f)).dvd
      refine ⟨fun z => ?_, fun a k => det_matL a ▸ s (k.map matL)⟩
      obtain ⟨a, z⟩ := Algebra.mem_bot.1 z
      have := s (b := c.1) (by rw [← z, matL_algebraMap]; exact (Algebra.commutes ..).symm)
      simp [show c.1.det = ℓ from congrArg Units.val d] at this
    · show volume.real (e i ⁻¹' integers ℓ) < _
      rw [show (integers ℓ : Set SL(3, ℚ_[ℓ])) = lifts .univ from Set.image_univ.symm, v, v, ← mul_assoc, Set.ncard_univ]
      exact mul_lt_mul_of_pos_right (mod_cast card_cyclic ℓ) p
  · have s := (stiff_of_mem a).scales_conj (stiff_of_mem b) (g := c ^ j.1 * g.toGL * (c ^ i.1)⁻¹) (by
      simpa [e, toGL_conjSL, mul_assoc] using (k.map Matrix.SpecialLinearGroup.toGL).conj (c ^ j.1))
    obtain rfl : i = j := by
      have := s.dvd
      rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv, map_pow, map_pow, d, Matrix.SpecialLinearGroup.coeToGL_det, mul_one,
        ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_sub] at this
      simp at this; omega
    exact ⟨rfl, Scales.mem (g := e i g) s⟩

end SteinbergRankThree.Gauss.Count.Points
