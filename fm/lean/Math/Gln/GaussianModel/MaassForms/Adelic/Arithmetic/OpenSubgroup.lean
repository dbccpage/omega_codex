import Gln.GaussianModel.MaassForms.Adelic.AdelicGroup
import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.StrongApproximation

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {M M' B C p : ℕ}

def IsCls (g : G ℓ) (r : Matrix (Fin 2) (Fin 2) ℝ) (m : Matrix (Fin 2) (Fin 2) (Af ℓ)) : Prop := ∃ x : AdelicGLRationalDet ℓ, x.1.1 = pairMat (r, m) ∧ cls x = g

theorem exists_isCls (g : G ℓ) : ∃ r m, IsCls g r m := have ⟨x, e⟩ := cls_surjective g; ⟨x.1.1.map (·.1), x.1.1.map (·.2), x, rfl, e⟩
theorem isCls_one : IsCls (1 : G ℓ) 1 1 := ⟨1, pairMat.map_one.symm, map_one _⟩
theorem isCls_real (r) : IsCls (real (ℓ := ℓ) r) r.1 1 := ⟨slToAdelicGL (pairSL (r, 1)), rfl, rfl⟩
theorem isCls_fin (u : SL(2, Af ℓ)) : IsCls (fin u) 1 u.1 := ⟨slToAdelicGL (pairSL (1, u)), rfl, rfl⟩
theorem isCls_real_mul_fin (r) (u : SL(2, Af ℓ)) : IsCls (real r * fin u) r.1 u.1 := ⟨slToAdelicGL (pairSL (r, u)), rfl, (real_mul_fin r u).symm⟩
theorem isCls_rat (γ : RationalGLUnitDet ℓ) : IsCls (rat γ) (γ.1.1.map (↑)) (γ.1.1.map (algebraMap ℚ _)) := ⟨rationalToAdelicGL γ, rfl, rfl⟩

theorem IsCls.mul {g g' : G ℓ} {r r' m m'} : IsCls g r m → IsCls g' r' m' → IsCls (g * g') (r * r') (m * m') := by
  rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
  exact ⟨x * y, by rw [← Prod.mk_mul_mk, map_mul, ← a, ← b]; rfl, map_mul ..⟩

theorem IsCls.eq_iff {g g' : G ℓ} {r r' m m'} : IsCls g r m → IsCls g' r' m' → (g = g' ↔ (∃ c : ℝ, r' = c • r) ∧ ∃ z : Af ℓ, m' = z • m) := by
  rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
  simp only [cls_eq_cls, a, b, ← Matrix.ext_iff, Prod.exists, Matrix.smul_apply, pairMat_apply, smul_eq_mul, Prod.mk_mul_mk, Prod.mk.injEq,
    forall_and, exists_and_left, exists_and_right]

theorem IsCls.eq {g g' : G ℓ} {r r' m m'} (h : IsCls g r m) (k : IsCls g' r' m') (a : r = r') (b : m = m') : g = g' :=
  (h.eq_iff k).2 ⟨⟨1, by simp [a]⟩, 1, by simp [b]⟩

theorem IsCls.conj {g : G ℓ} {r m} (h : GL (Fin 2) (Af ℓ)) : IsCls g r m → IsCls (conj (finiteAdelicGL h) g) r (h.1 * m * h⁻¹.1) := by
  rintro ⟨x, a, rfl⟩
  refine ⟨_, ?_, (conj_cls ..).symm⟩
  rw [MulAut.conjNormal_apply, ← map_inv]
  simp only [Units.val_mul, coe_finiteAdelicGL, a, ← pairMat.map_mul, Prod.mk_mul_mk, one_mul, mul_one]

theorem sq_eq_one_of_SL {R : Type} [CommRing R] {g h : SL(2, R)} {z : R} (e : g.1 = z • h.1) : z ^ 2 = 1 := by simpa using (congrArg det e).symm
theorem mem_Zhat_of_sq {z : Af ℓ} (h : z ^ 2 = 1) : z ∈ Zhat ℓ :=
  mem_box_one.2 fun p => (sq_le_one_iff₀ (norm_nonneg _)).1 (by rw [← norm_pow, ← map_pow, h, map_one, norm_one])

theorem exists_real_fin (s : SL(2, 𝔸 ℓ)) : ∃ r u, ofSL s = real r * fin u := ⟨_, _, by rw [real_mul_fin, pairSL_map s]⟩

theorem real_eq_one {r} : real (ℓ := ℓ) r = 1 ↔ r = 1 ∨ r = -1 := by
  rw [eq_comm, isCls_one.eq_iff (isCls_real r), and_iff_left ⟨1, by simp⟩]
  constructor
  · rintro ⟨c, e⟩
    refine (sq_eq_one_iff.1 (sq_eq_one_of_SL (h := 1) e)).imp ?_ ?_ <;> exact fun h => Subtype.ext (by simp [e, h])
  · rintro (rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]

theorem real_mul_fin_eq_one {r} {u : SL(2, Af ℓ)} : real r * fin u = 1 ↔ real (ℓ := ℓ) r = 1 ∧ fin u = 1 := by
  rw [(isCls_real_mul_fin r u).eq_iff isCls_one, (isCls_real r).eq_iff isCls_one, (isCls_fin u).eq_iff isCls_one]
  exact ⟨fun h => ⟨⟨h.1, 1, by simp⟩, ⟨1, by simp⟩, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩

theorem rat_eq_one {γ : RationalGLUnitDet ℓ} : rat γ = 1 ↔ ∃ q : ℚ, γ.1.1 = q • 1 := by
  rw [eq_comm, isCls_one.eq_iff (isCls_rat γ)]
  constructor
  · rintro ⟨⟨c, e⟩, -⟩
    obtain rfl : γ.1.1 0 0 = c := by simpa using congrFun₂ e 0 0
    exact ⟨γ.1.1 0 0, by simpa [← Matrix.ext_iff, Fin.forall_fin_two] using e⟩
  · rintro ⟨q, e⟩
    refine ⟨⟨q, ?_⟩, algebraMap ℚ _ q, ?_⟩ <;> simp [e, ← Matrix.ext_iff, Fin.forall_fin_two, Algebra.algebraMap_eq_smul_one]

theorem rat_eq_rat {γ δ : RationalGLUnitDet ℓ} : rat γ = rat δ ↔ ∃ q : ℚ, γ.1.1 = q • δ.1.1 := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, rat_eq_one]
  exact exists_congr fun q => (Units.mul_inv_eq_iff_eq_mul δ.1).trans (by simp)

theorem rat_slToRationalGL (γ : SL(2, ℚ)) : rat (slToRationalGL γ) = real (γ.map (algebraMap ℚ ℝ)) * fin (γ.map (algebraMap ℚ (Af ℓ))) :=
  (isCls_rat _).eq (isCls_real_mul_fin ..) rfl rfl

theorem rat_int (γ : SL(2, ℤ)) : rat (intSLToRationalGL γ) = real (γ.map (Int.castRingHom ℝ)) * fin (γ.map (Int.castRingHom (Af ℓ))) :=
  (isCls_rat _).eq (isCls_real_mul_fin ..) (by ext; simp) (by ext; simp)

theorem rat_mem_range {γ : RationalGLUnitDet ℓ} : rat γ ∈ range ofSL ↔ ∃ δ, rat γ = rat (slToRationalGL δ) := by
  refine ⟨fun ⟨s, e⟩ => ?_, fun ⟨δ, e⟩ => by rw [e, rat_slToRationalGL, real_mul_fin]; exact mem_range_self _⟩
  obtain ⟨r, u, h⟩ := exists_real_fin s
  obtain ⟨-, z, k⟩ := ((isCls_real_mul_fin r u).eq_iff (isCls_rat γ)).1 (h ▸ e)
  obtain ⟨q, d⟩ := isSquare_of_finite (q := γ.1.1.det) ⟨z, by simp [RingHom.map_det, k, sq]⟩
  have n : q ≠ 0 := by simpa [d] using γ.1.det_ne_zero
  exact ⟨⟨q⁻¹ • γ.1.1, by simp [d, field]⟩, rat_eq_rat.2 ⟨q, (smul_inv_smul₀ n _).symm⟩⟩

theorem isOpenMap_ofSpecialLinear : IsOpenMap (ofSL (ℓ := ℓ)) := isOpenQuotientMap_cls.isOpenMap.comp <|
  IsInducing.isOpenMap (f := slToAdelicGL) (IsInducing.subtypeVal.of_comp_iff.1 SpecialLinearGroup.isInducing_toGL) <|
    slToAdelicGL.range.isOpen_of_mem_nhds (g := 1) <| ((continuous_subtype_val.tendsto (1 : AdelicGLRationalDet ℓ)).eventually eventually_det_eq_one).mono
      fun g h => ⟨⟨_, h g.2⟩, Subtype.ext (Units.ext rfl)⟩

theorem isCompact_ker_ofSpecialLinear : IsCompact ((ofSL (ℓ := ℓ)).ker : Set SL(2, 𝔸 ℓ)) := by
  refine (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (((isCompact_closedBall (0 : ℝ) 1).prod isCompact_Zhat).image
    (f := fun z : 𝔸 ℓ => z • (1 : Matrix (Fin 2) (Fin 2) (𝔸 ℓ))) (by fun_prop))).of_isClosed_subset (isClosed_singleton.preimage continuous_ofSpecialLinear) fun s h => ?_
  obtain ⟨z, e⟩ := cls_eq_cls.1 (cls.map_one.trans (Eq.symm h))
  have := Prod.ext_iff.1 (sq_eq_one_of_SL (g := s) (h := 1) e)
  exact ⟨z, ⟨mem_closedBall_zero_iff.2 ((sq_le_one_iff_abs_le_one _).1 this.1.le), mem_Zhat_of_sq this.2⟩, e.symm⟩

theorem isProperMap_ofSpecialLinear : IsProperMap (ofSL (ℓ := ℓ)) := by
  have e (C : Set SL(2, 𝔸 ℓ)) : ofSL ⁻¹' (ofSL '' C) = C * (ofSL (ℓ := ℓ)).ker := Set.ext fun z =>
    ⟨fun ⟨x, m, e⟩ => ⟨x, m, x⁻¹ * z, by simp [e], by simp⟩, fun ⟨x, m, g, (k : ofSL g = 1), e⟩ => ⟨x, m, by simp [← e, k]⟩⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_ofSpecialLinear, fun C h => ?_, fun g => ?_⟩
  · convert (ofSL.range.isClosed_of_isOpen isOpenMap_ofSpecialLinear.isOpen_range).sdiff
      (isOpenMap_ofSpecialLinear _ (h.mul_right_of_isCompact isCompact_ker_ofSpecialLinear).isOpen_compl) using 1
    rw [← e, image_compl_preimage, MonoidHom.coe_range, sdiff_sdiff_eq_self (image_subset_range ..)]
  · obtain h | ⟨s, rfl : _ = g⟩ := (ofSL ⁻¹' {g}).eq_empty_or_nonempty
    · simp [h]
    · rw [← image_singleton, e]; exact isCompact_singleton.mul isCompact_ker_ofSpecialLinear

theorem isProperMap_real : IsProperMap (real (ℓ := ℓ)) := isProperMap_ofSpecialLinear.comp (f := fun r => pairSL (r, 1))
  (Function.LeftInverse.isClosedEmbedding (f := SpecialLinearGroup.map (RingHom.fst _ _)) (fun _ => rfl)
    (.specialLinearGroup_map continuous_fst) (by fun_prop)).isProperMap

theorem isOpenMap_real_mul_fin : IsOpenMap fun g : SL(2, ℝ) × SL(2, Af ℓ) => real g.1 * fin g.2 := by
  simp only [real_mul_fin]
  exact isOpenMap_ofSpecialLinear.comp (.of_inverse (f' := fun g : SL(2, 𝔸 ℓ) => (g.map (RingHom.fst _ _), g.map (RingHom.snd _ _)))
    (.prodMk (.specialLinearGroup_map continuous_fst) (.specialLinearGroup_map continuous_snd)) (fun _ => rfl) fun _ => rfl)

theorem exists_compact_lift {K : Set (G ℓ)} (h : IsCompact K) : ∃ K', IsCompact K' ∧ K ⊆ cls '' K' := by
  refine h.induction_on ⟨∅, by simp⟩ (fun _ _ l ⟨s, a, b⟩ => ⟨s, a, l.trans b⟩)
    (fun _ _ ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨_, a.union c, image_union .. ▸ union_subset_union b d⟩) (cls_surjective.forall.2 fun x _ => ?_)
  obtain ⟨s, a, b⟩ := exists_compact_mem_nhds x
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpenQuotientMap_cls.isOpenMap.image_mem_nhds b), s, a, le_rfl⟩

@[instance] theorem noncompact : NoncompactSpace (G ℓ) := ⟨fun h => ((isProperMap_real.isCompact_preimage h).image
  (continuous_subtype_val.matrix_elem 0 1)).ne_univ (eq_univ_of_forall fun x => ⟨upper x, trivial, rfl⟩)⟩

theorem exists_ofSpecialLinear_mul (g : G ℓ) : ∃ s, ∃ γ ∈ Γe ℓ, g = ofSL s * γ := by
  obtain ⟨x, rfl⟩ := cls_surjective g
  obtain ⟨q, a, b⟩ := x.2
  let γ : RationalGLUnitDet ℓ := RationalGLUnitDet.mk !![1, 0; 0, q] (by simpa)
  have d : x.1.1.det = (rationalToAdelicGL γ).1.1.det := b.trans (.trans (congrArg _ (by simp [γ])) (RingHom.map_det _ γ.1.1))
  refine ⟨⟨x.1.1 * (rationalToAdelicGL γ).1⁻¹.1, by rw [det_mul, d, ← det_mul, Units.mul_inv, det_one]⟩, rat γ,
    ⟨γ, by simp [stab, γ, a], rfl⟩, .trans (congrArg cls (Subtype.ext (Units.ext ?_))) (cls.map_mul (slToAdelicGL _) _)⟩
  exact (Units.inv_mul_cancel_right ..).symm

theorem dense_Γ : Dense (Γ ℓ : Set (G ℓ)) := fun g => by
  obtain ⟨s, _, ⟨γ, -, rfl⟩, rfl⟩ := exists_ofSpecialLinear_mul g
  exact map_mem_closure (f := fun s => ofSL s * rat γ) (by fun_prop) (denseRange_SL s)
    (forall_mem_range.2 fun δ => ⟨slToRationalGL δ * γ, by rw [map_mul, rat_slToRationalGL, real_mul_fin]; rfl⟩)

@[instance] theorem countable_Γ : Countable (Γ ℓ) :=
  have : Countable (RationalGLUnitDet ℓ) := Function.Injective.countable (β := Fin 2 → Fin 2 → ℚ) (f := fun γ => γ.1.1) fun _ _ h => Subtype.ext (Units.ext h)
  (countable_range rat).to_subtype

end Maass.Adelic
