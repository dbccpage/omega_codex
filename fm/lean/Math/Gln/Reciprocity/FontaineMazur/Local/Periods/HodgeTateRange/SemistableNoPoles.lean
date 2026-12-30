import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Action
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Induced
import Gln.Reciprocity.FontaineMazur.Local.Periods.NoPoles
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Main
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity
import Gln.Reciprocity.FontaineMazur.Character.Means

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix FontaineMazurTheory.Character FontaineMazurTheory.Character.Linear Science.ChevalleyTensorSemisimple

namespace FontaineMazurTheory.Local.Periods.Range

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]
  (e : Ω →+* PadicAlgCl ℓ)

local notation "𝕜" => PadicAlgCl ℓ

theorem denseRange_embedding : DenseRange e := Metric.denseRange_iff.2 fun a r pos => by
  have int := Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) a
  have deg := minpoly.natDegree_pos int
  have lim : Tendsto (fun ε : ℝ => (((minpoly ℚ_[ℓ] a).natDegree + 1) * ε) ^ ((minpoly ℚ_[ℓ] a).natDegree : ℝ)⁻¹ *
      max ‖a‖ 1) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop (disch := positivity)) _ _ (by simp [deg.ne'])
  obtain ⟨ε, ε0, hε⟩ := (lim.eventually_lt_const pos).exists_gt
  obtain ⟨f, monic, same, near⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast ℓ) (minpoly.monic int) ε0
  obtain ⟨b, root, lt⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt ε0 (minpoly.aeval ℚ_[ℓ] a)
    (minpoly.monic int) (monic.map _) (by simp [same]) near (IsAlgClosed.splits _)
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (f.map (algebraMap ℚ Ω))).mem_range_of_isRoot (monic.map _).ne_zero
    (i := e) (x := b) <| by
    convert isRoot_of_mem_roots root using 1
    simp only [Polynomial.map_map]
    congr 1
    exact Subsingleton.elim ..
  exact ⟨y, by rw [dist_eq_norm]; exact lt.trans hε⟩

theorem isInducing_restrict : IsInducing (restrict e) := by
  refine (Continuous.isClosedEmbedding (continuous_of_continuousAt_one _ fun s hs => ?_) fun g h eq => ?_).isInducing
  · obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ℚ Ω s).1 (by simpa using hs)
    obtain ⟨S, rfl⟩ := IntermediateField.essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType ℚ E)
    rw [Filter.mem_map]
    filter_upwards [S.eventually_all.2 fun x _ =>
      (stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) (e x)).eventually_mem (one_mem _)] with g hg
    exact le fun x => (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (restrict e g)).2
      (fun x hx => e.injective ((restrict_apply e g x).trans (hg x hx))) x x.2
  · have cont (g : GalK ℚ_[ℓ]) : Continuous g :=
      (AddMonoidHomClass.isometry_of_norm g fun x => (spectralNorm_eq_of_equiv g x).symm).continuous
    exact DFunLike.coe_injective <| (denseRange_embedding e).equalizer (cont g) (cont h) <| funext fun x => by
      simp only [Function.comp, ← restrict_apply, eq]

theorem inverseCyclotomic_restrict (g : GalK ℚ_[ℓ]) :
    inverseCyclotomic Ω ℓ (restrict e g) = algebraMap ℚ_[ℓ] 𝕜 (chi g)⁻¹ := by
  rw [← map_inv chi, chi_apply, ← IsScalarTower.algebraMap_apply, ← cyclo_restrict e, map_inv, map_inv]
  rfl

variable {W : Type} [AddCommGroup W] [Module (PadicAlgCl ℓ) W] [Module ℚ_[ℓ] W] [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) W]
  [FiniteDimensional (PadicAlgCl ℓ) W] {ρ : Representation (PadicAlgCl ℓ) Gal(Ω/ℚ) W} {bad bad' : Finset ℕ} {w w' d : ℕ}

theorem dvd_of_isSimple [Nontrivial W] (N : ℕ) (simple : IsSimple ρ) (ar : IsArithmetic bad ⊤ w ρ.character)
    (D : W →ₗ[ℚ_[ℓ]] Bmax ℓ) (hD : ∀ g x, g • D x = chi g ^ (N + w) • D (ρ (restrict e g) x)) (x : W) :
    twoPiI ℓ ^ N ∣ D x := by
  let b := Module.finBasis 𝕜 W
  let R := Monodromy.dual ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ) (inverseCyclotomic Ω ℓ ^ w)
  have hR g : R g = inverseCyclotomic Ω ℓ g ^ w • (LinearMap.toMatrix b b (ρ g⁻¹))ᵀ := rfl
  have span : Submodule.span 𝕜 (Set.range R) = ⊤ := by
    let t := (LinearMap.toMatrix b b).trans (transposeLinearEquiv _ _ 𝕜 𝕜)
    rw [eq_top_iff, ← t.range, ← Submodule.map_top, ← simple.span_eq_top, Submodule.map_span_le]
    rintro _ ⟨g, rfl⟩
    refine (Submodule.smul_mem_iff _ (((Group.isUnit g⁻¹).map (inverseCyclotomic Ω ℓ)).pow w).ne_zero).1
      (Submodule.subset_span ⟨g⁻¹, by rw [hR, inv_inv]; rfl⟩)
  have ar' : IsArithmetic bad ⊤ w fun g => (R g).trace := by
    simpa only [hR, trace_smul, trace_transpose, ← LinearMap.trace_eq_matrix_trace, smul_eq_mul,
      Representation.character] using ar.dual (isTate_inverseCyclotomic Ω ℓ)
  obtain ⟨x, rfl⟩ := b.equivFun.symm.surjective x
  refine twoPiI_pow_dvd e R (Monodromy.continuous_of_trace span ar'.continuous) span ar'
    (D ∘ₗ b.equivFun.symm.toLinearMap.restrictScalars ℚ_[ℓ]) (fun g x => ?_) x
  obtain ⟨x, rfl⟩ := b.equivFun.surjective x
  have : b.equivFun x ᵥ* R (restrict e g) = (chi g)⁻¹ ^ w • b.equivFun (ρ (restrict e g)⁻¹ x) := by
    rw [hR, inverseCyclotomic_restrict, ← map_pow, algebraMap_smul, vecMul_smul, vecMul_transpose]
    exact congrArg _ (LinearMap.toMatrix_mulVec_repr ..)
  rw [this, LinearMap.map_smul, smul_comm g]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [hD, ρ.self_inv_apply, smul_smul, ← algebraMap_smul ℚ_[ℓ] ((cyclo ℓ g : ℤ_[ℓ]) ^ N), map_pow, ← chi_apply]
  congr 1
  have := chi_ne_zero g
  rw [inv_pow, pow_add]; field_simp

def Divides (l : Filter (GalK ℚ_[ℓ])) (d : ℕ) : Prop :=
  ∀ ⦃W : Type⦄ [AddCommGroup W] [Module 𝕜 W] [Module ℚ_[ℓ] W] [IsScalarTower ℚ_[ℓ] 𝕜 W] [FiniteDimensional 𝕜 W]
    {ρ : Representation 𝕜 Gal(Ω/ℚ) W} {bad w} (N : ℕ), ρ.IsSemisimpleRepresentation →
    IsArithmetic bad ⊤ w ρ.character → ∀ D : W →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X], (∀ x, (D x).natDegree ≤ d) →
    (∀ᶠ g in l, ∀ x, polynomialGaloisAction g (D x) = chi g ^ (N + w) • D (ρ (restrict e g) x)) → ∀ x, C (twoPiI ℓ ^ N) ∣ D x

theorem divides_top : Divides e ⊤ 0 := by
  intro W _ _ _ _ _ ρ bad w N ss ar D deg hD
  refine semisimple_induction ss (by simp) (fun x y hx hy => map_add D x y ▸ hx.add hy) fun U min x hx => ?_
  have := Submodule.nontrivial_iff_ne_bot.2 min.1.2
  rw [eq_C_of_natDegree_le_zero (deg x)]
  refine _root_.map_dvd C <| dvd_of_isSimple e N min.isSimple (ar.of_isSummand (isSummand_character _))
    ((lcoeff (Bmax ℓ) 0).restrictScalars ℚ_[ℓ] ∘ₗ D ∘ₗ U.subtype.restrictScalars ℚ_[ℓ]) (fun g x => ?_) ⟨x, hx⟩
  have := congrArg (coeff · 0) (eventually_top.1 hD g x)
  rwa [eq_C_of_natDegree_le_zero (deg x), polynomialGaloisAction_C, coeff_C_zero, coeff_smul] at this

variable {e} in
theorem Divides.family {l} (h : Divides e l d) {m : Type} [Fintype m] [DecidableEq m]
    {σ : Representation 𝕜 Gal(Ω/ℚ) (m → 𝕜)} (N : ℕ) (ss : ρ.IsSemisimpleRepresentation)
    (ar : IsArithmetic bad ⊤ w ρ.character) (ss' : σ.IsSemisimpleRepresentation)
    (ar' : IsArithmetic bad' ⊤ w' σ.character) (D : m → W →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X]) (deg : ∀ a x, (D a x).natDegree ≤ d)
    (hD : ∀ᶠ g in l, ∀ b x, polynomialGaloisAction g (D b x) =
      chi g ^ (N + (w + w')) • ∑ a, D a (σ (restrict e g) (Pi.single b 1) a • ρ (restrict e g) x)) (a : m) (x : W) :
    C (twoPiI ℓ ^ N) ∣ D a x := by
  let D' := ∑ a, D a ∘ₗ (LinearMap.proj a ∘ₗ TensorProduct.piScalarRightHom 𝕜 𝕜 W m).restrictScalars ℚ_[ℓ]
  have hD' x v : D' (x ⊗ₜ v) = ∑ a, D a (v a • x) := by simp [D']
  have := h N (Semisimple.tprod ss ss') (Representation.char_tensor ρ σ ▸
    (ar.mono Finset.subset_union_left).mul (ar'.mono Finset.subset_union_right)) D'
    (fun z => by rw [LinearMap.sum_apply]; exact natDegree_sum_le_of_forall_le _ _ fun a _ => deg a _)
    (hD.mono fun g hg z => ?_) (x ⊗ₜ Pi.single a 1)
  · rwa [hD', Fintype.sum_eq_single a fun b ne => by simp [ne], Pi.single_eq_same, one_smul] at this
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  | tmul x v =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, hD', hD']
    conv_rhs => rw [← LinearMap.toMatrix'_mulVec (σ _)]
    simp only [map_sum, hg, ← Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, LinearMap.map_smul, smul_smul,
      LinearMap.toMatrix'_apply]
    rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
theorem divides_zero : Divides e (𝓝 1) 0 := by
  classical
  intro W _ _ _ _ _ ρ bad w N ss ar D deg hD x
  rw [(isInducing_restrict e).nhds_eq_comap, map_one, eventually_comap, eventually_nhds_iff] at hD
  obtain ⟨s, hs, isOpen, one⟩ := hD
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  let Q := Gal(Ω/ℚ) ⧸ U.toSubgroup
  let _ := Fintype.ofFinite Q
  let π : Gal(Ω/ℚ) →* Q := QuotientGroup.mk' _
  let σ : Representation 𝕜 Q (Q → 𝕜) :=
    ⟨⟨fun q => LinearMap.funLeft _ _ (q⁻¹ * ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  have hσ q b a : σ q (Pi.single b 1) a = if a = q * b then 1 else 0 := by
    simp [σ, Pi.single_apply, inv_mul_eq_iff_eq_mul]
  obtain ⟨bad', le, sub⟩ := ((eventually_inertiaOutside_le U.isOpen).and (eventually_ge_atTop bad)).exists
  have ar' : IsArithmetic bad' ⊤ 0 (Representation.character (σ.comp π)) := by
    suffices Representation.character (σ.comp π) = ind U.toSubgroup (res U.toSubgroup 1) from
      this ▸ ((isArithmetic_trivial (Ω := Ω) (sub ar.ell_mem)).restrict le_top U.isOpen le).induce
    ext g
    rw [Representation.character, LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ..), ind, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : q.out⁻¹ * g * q.out ∈ U.toSubgroup ↔ π g = 1 := by
      rw [U.isNormal'.mem_comm_iff, mul_inv_cancel_left]; exact (QuotientGroup.eq_one_iff g).symm
    simp only [res, Set.indicator_apply, SetLike.mem_coe, this]
    simp [hσ]
  let star g : W →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X] :=
    (chi g ^ (N + w))⁻¹ • (polynomialGaloisAction g).toLinearMap ∘ₗ D ∘ₗ (ρ (restrict e g)⁻¹).restrictScalars ℚ_[ℓ]
  have hstar g x : star g x = (chi g ^ (N + w))⁻¹ • polynomialGaloisAction g (D (ρ (restrict e g)⁻¹ x)) := rfl
  have ne (g : GalK ℚ_[ℓ]) := pow_ne_zero (N + w) (chi_ne_zero g)
  have mul g h x : star (g * h) (ρ (restrict e g) x) = (chi g ^ (N + w))⁻¹ • polynomialGaloisAction g (star h x) := by
    simp [hstar, polynomialGaloisAction_mul, smul_smul, mul_pow, mul_comm (chi h ^ _)⁻¹]
  let q := π.comp (restrict e)
  have fixed {g} (h : q g = 1) : star g = D := LinearMap.ext fun x => by
    rw [hstar, hs _ (hU ((QuotientGroup.eq_one_iff _).1 h)) g rfl, ρ.self_inv_apply, inv_smul_smul₀ (ne g)]
  have fac : star.FactorsThrough q := fun g h eq => LinearMap.ext fun x => by
    have := mul g (g⁻¹ * h) (ρ (restrict e g)⁻¹ x)
    rw [mul_inv_cancel_left, ρ.self_inv_apply, fixed (g := g⁻¹ * h) (by simp [eq])] at this
    exact this.symm
  have := (divides_top e).family (σ := σ.comp π) N ss ar (semisimple_of_equiv (ρ := σ) inferInstance (.refl _ _)
    (f := π) (QuotientGroup.mk'_surjective _) 1 (by simp)) ar' (Function.extend q star 0) (fun a x => ?_)
    (.of_forall fun g b x => ?_) (q 1) x
  · rwa [fac.extend_apply, fixed q.map_one] at this
  · rw [Function.extend_def]
    split_ifs
    · rw [hstar]; exact (natDegree_smul_le ..).trans ((natDegree_polynomialGaloisAction_le ..).trans (deg _))
    · simp
  · simp only [MonoidHom.comp_apply, hσ, show π (restrict e g) = q g from rfl]
    rw [Fintype.sum_eq_single (q g * b) fun a ne => by simp [ne], if_pos rfl, one_smul, add_zero]
    by_cases h : ∃ h, q h = b
    · obtain ⟨h, rfl⟩ := h
      rw [← map_mul, fac.extend_apply, fac.extend_apply, mul, smul_inv_smul₀ (ne g)]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h ⟨g⁻¹ * a, by simp [ha]⟩]
      simp

theorem natDegree_transvectant {R : Type} [CommRing R] {f : R[X]} (h : f.natDegree ≤ d + 1) (y : R) :
    ((d + 1) • f - derivative f * (X + C y)).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  rintro (_ | m) lt
  · omega
  rw [mul_add, coeff_sub, coeff_add, coeff_mul_X, coeff_mul_C, coeff_smul, coeff_derivative, coeff_derivative,
    h (m + 1 + 1) (by omega)]
  obtain rfl | ne := eq_or_ne m d
  · simp [mul_comm]
  · simp [h (m + 1) (by omega)]

theorem map_transvectant {k R V : Type} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
    (α : R →ₐ[k] R) {D D' : V →ₗ[k] R} {x y : V} {a χ c : k} {s F : R} (h : α (D x) = a • D y)
    (h' : α (D' x) = a • D' y) (hs : α s = χ • s) (hF : α F = F + c • s) (n : ℕ) (b : Fin 2) :
    α (![LinearMap.mulRight k (-s) ∘ₗ D', n • D - LinearMap.mulRight k F ∘ₗ D'] b x) = a • ∑ i, !![χ, c; 0, 1] i b •
      ![LinearMap.mulRight k (-s) ∘ₗ D', n • D - LinearMap.mulRight k F ∘ₗ D'] i y := by
  fin_cases b <;> simp [h, h', hs, hF, Algebra.smul_def (R := k)] <;> ring

variable [Inputs.EllipticCurves]

set_option maxHeartbeats 800000 in
theorem divides (d : ℕ) : Divides e (𝓝 1) d := by
  induction d with
  | zero => exact divides_zero e
  | succ d ih =>
  intro W _ _ _ _ _ ρ bad w N ss ar D deg hD x
  obtain ⟨T, hT⟩ := exists_isTateCurve ℓ e
  obtain ⟨bad', ar'⟩ := hT.isArithmetic
  obtain ⟨c, H, hc, isOpen, local_eq⟩ := hT.kummer
  obtain ⟨s, y, hs⟩ := exists_kummer_periods hc
  obtain ⟨D', eq⟩ : ∃ D' : W →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X], ∀ x, D' x = derivative (D x) :=
    ⟨(derivative (R := Bmax ℓ)).restrictScalars ℚ_[ℓ] ∘ₗ D, fun _ => rfl⟩
  have deg' x : (D' x).natDegree ≤ d := by
    rw [eq]; exact (natDegree_derivative_le (D x)).trans (Nat.sub_le_of_le_add (deg x))
  have hD' : ∀ᶠ g in 𝓝 1, ∀ x, polynomialGaloisAction g (D' x) = chi g ^ (N + w) • D' (ρ (restrict e g) x) :=
    hD.mono fun g hg x => by rw [eq, eq, ← derivative_polynomialGaloisAction₂, hg, derivative_smul]
  let T' := (algebraMap ℤ_[ℓ] 𝕜).mapMatrix.toMonoidHom.comp T
  have := ih.family (σ := ofMatrix T') (bad' := bad') (w' := 1) N ss ar
    (semisimple_of_isSimple (isSimple_of_span (span_range_comp (ρ := T') hT.span_eq toLinAlgEquiv')))
    (by simpa [character_ofMatrix, T', trace_fin_two] using ar')
    ![LinearMap.mulRight ℚ_[ℓ] (C (-s)) ∘ₗ D', (d + 1) • D - LinearMap.mulRight ℚ_[ℓ] (X + C y) ∘ₗ D']
    (Fin.forall_fin_two.2 ⟨fun x => by
        rw [cons_val_zero, LinearMap.comp_apply, LinearMap.mulRight_apply]
        exact (natDegree_mul_C_le (D' x) (-s)).trans (deg' x),
      fun x => by
        rw [cons_val_one, cons_val_zero, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
          LinearMap.smul_apply, eq]
        exact natDegree_transvectant (deg x) y⟩) ?_ 1 x
  · have h := this.add ((ih N ss ar D' deg' hD' x).mul_right (X + C y))
    rw [cons_val_one, cons_val_zero, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      sub_add_cancel, LinearMap.smul_apply] at h
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Algebra.smul_def,
      ((NeZero.ne ((d + 1 : ℕ) : ℚ_[ℓ])).isUnit.map (algebraMap ℚ_[ℓ] (Bmax ℓ)[X])).dvd_mul_left] at h
  filter_upwards [hD, hD', isOpen.mem_nhds H.one_mem] with g h h' mem b x
  have entry a (z : W) : ofMatrix T' (restrict e g) (Pi.single b 1) a • z = (T (restrict e g) a b : ℚ_[ℓ]) • z := by
    simp [T', IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] 𝕜]
  have twist a : chi g * (T (restrict e g) a b : ℚ_[ℓ]) = !![chi g, (c g : ℚ_[ℓ]); 0, 1] a b :=
    (congrArg (fun M : Matrix _ _ ℤ_[ℓ] => (M a b : ℚ_[ℓ])) (local_eq g mem)).trans (by fin_cases a <;> fin_cases b <;> rfl)
  rw [← add_assoc, pow_succ, mul_smul, Finset.smul_sum]
  simp only [entry, LinearMap.map_smul, smul_smul, twist]
  have hy : polynomialGaloisAction g (X + C y) = X + C y + (c g : ℚ_[ℓ]) • C s := by
    rw [map_add, polynomialGaloisAction_X, polynomialGaloisAction_C, add_assoc, ← C_add, (hs g).2, C_add, smul_C, add_assoc]
  rw [C_neg]
  exact map_transvectant (polynomialGaloisAction g) (h x) (h' x) (by rw [polynomialGaloisAction_C, (hs g).1, smul_C]) hy (d + 1) b

theorem dvd_of_isArithmeticRep {A n : Type} [Group A] [Fintype n] [DecidableEq n] {i : A →* Gal(Ω/ℚ)}
    (inj : Function.Injective i) {ρ : A →* Matrix n n 𝕜} (ss : (ofMatrix ρ).IsSemisimpleRepresentation)
    (ar : Monodromy.IsArithmeticRep i w ρ) (N : ℕ) (D : (n → 𝕜) →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X]) (deg : ∀ x, (D x).natDegree ≤ d)
    (hD : ∀ᶠ g in 𝓝 1, ∃ a, i a = restrict e g ∧ ∀ x, polynomialGaloisAction g (D x) = chi g ^ (N + w) • D (ρ a *ᵥ x)) :
    ∀ x, C (twoPiI ℓ ^ N) ∣ D x := by
  obtain ⟨bad, τ, ar, trace⟩ := ar
  have := ar.finiteIndex
  obtain ⟨m, y, hy⟩ := exists_isTransversal (le_top (a := i.range))
  let j := MonoidHom.ofInjective inj
  let ρ' := ρ.comp j.symm.toMonoidHom
  have hρ a : ρ' (j a) = ρ a := by simp [ρ']
  have ar' : IsArithmetic bad ⊤ w (ofMatrix (up ρ' hy)).character := by
    convert ar.induce
    ext g
    have eq g : (Linear.extend ρ' g).trace = τ g := by
      by_cases h : g ∈ i.range
      · obtain ⟨a, rfl⟩ := h
        rw [trace, ← hρ, ← extend_coe ρ']; rfl
      · rw [extend_of_notMem _ h, ar.isTrace.zero g h, trace_zero]
    simp [character_ofMatrix, hy.ind_eq ar.isTrace.conj, up, trace_inducedMatrix, eq]
  refine semisimple_induction (ρ := ofMatrix ρ') (semisimple_of_equiv ss (.refl _ _) j.symm.surjective 1 (by simp [ρ']))
    (by simp) (fun x y hx hy => map_add D x y ▸ hx.add hy) fun U min x hx => ?_
  obtain ⟨Y, hY, le⟩ := min.exists_onto ρ' hy
  obtain ⟨F, hF, rfl⟩ := le hx
  refine divides e d N (semisimple_of_isSimple hY.isSimple) (ar'.of_isSummand (isSummand_character _))
    (D ∘ₗ ((value ρ' y 1).mulVecLin ∘ₗ Y.subtype).restrictScalars ℚ_[ℓ]) (fun _ => deg _)
    (hD.mono fun g ⟨a, ha, h⟩ F => (h _).trans (congrArg (_ • D ·) ?_)) ⟨F, hF⟩
  rw [← ha]
  change ρ a *ᵥ value ρ' y 1 *ᵥ F.1 = value ρ' y 1 *ᵥ up ρ' hy (j a) *ᵥ F.1
  simp only [mulVec_mulVec, value_one_mul, hρ]

end FontaineMazurTheory.Local.Periods.Range
