import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace EpsteinSumBound

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem mult_two (w : InfinitePlace F) : w.mult = 2 := by
  rw [mult, if_neg (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w))]

theorem finrank_eq : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
  rw [← sum_mult_eq]
  simp [mult_two, mul_comm, Finset.sum_const]

def ptOf (x : InfinitePlace F → ℝ) : mixedSpace F :=
  (fun w => x w.1, fun w => (x w.1 : ℂ))

theorem normAt_ptOf (x : InfinitePlace F → ℝ) (hx : ∀ w, 0 < x w) (w : InfinitePlace F) :
    normAtPlace w (ptOf x) = x w := by
  have hw := IsTotallyComplex.isComplex w
  rw [normAtPlace_apply_of_isComplex hw]
  simp [ptOf, abs_of_pos (hx w)]

theorem normAt_unit (u : (𝓞 F)ˣ) (y : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w (u • y) = w ((u : 𝓞 F) : F) * normAtPlace w y := by
  rw [unitSMul_smul, map_mul, normAtPlace_apply]

theorem unit_prod (u : (𝓞 F)ˣ) : ∏ w : InfinitePlace F, w ((u : 𝓞 F) : F) = 1 := by
  have h := norm_unit (K := F) u
  rw [mixedEmbedding.norm_apply] at h
  simp only [normAtPlace_apply, mult_two, Finset.prod_pow] at h
  exact (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun w _ => apply_nonneg w _) two_ne_zero).mp h

theorem normAt_le_norm (w : InfinitePlace F) (y : mixedSpace F) : normAtPlace w y ≤ ‖y‖ := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w y) (Finset.mem_univ w)

theorem balance : ∃ B > 0, ∀ x : InfinitePlace F → ℝ, (∀ w, 0 < x w) →
    ∃ u : (𝓞 F)ˣ, ∀ w, w ((u : 𝓞 F) : F) * x w ≤
      B * (∏ w, x w) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹) := by
  obtain ⟨B, hB⟩ := (fundamentalCone.isBounded_normLeOne F).exists_norm_le
  refine ⟨max B 1, by positivity, fun x hx => ?_⟩
  set d := Fintype.card (InfinitePlace F) with hd
  have hd0 : d ≠ 0 := Fintype.card_ne_zero
  set N := ∏ w, x w with hN
  have hNp : 0 < N := Finset.prod_pos fun w _ => hx w
  set t := N ^ ((d : ℝ)⁻¹) with ht
  have htp : 0 < t := Real.rpow_pos_of_pos hNp _
  have htd : t ^ d = N := Real.rpow_inv_natCast_pow hNp.le hd0
  have hnorm : mixedEmbedding.norm (ptOf x) = N ^ 2 := by
    rw [mixedEmbedding.norm_apply]
    simp only [normAt_ptOf x hx, mult_two, Finset.prod_pow, hN]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (x := ptOf x)
    (by rw [hnorm]; positivity)
  refine ⟨u, fun w => ?_⟩
  have hy : t⁻¹ • (u • ptOf x) ∈ fundamentalCone F :=
    fundamentalCone.smul_mem_of_mem hu (inv_ne_zero htp.ne')
  have hn1 : mixedEmbedding.norm (t⁻¹ • (u • ptOf x)) = 1 := by
    rw [mixedEmbedding.norm_smul, norm_unit_smul, hnorm, finrank_eq,
      abs_of_pos (inv_pos.mpr htp), ← hd, pow_mul', ← htd, inv_pow, inv_pow]
    field_simp
  have hmem : t⁻¹ • (u • ptOf x) ∈ fundamentalCone.normLeOne F :=
    fundamentalCone.mem_normLeOne.mpr ⟨hy, hn1.le⟩
  have h1 := (normAt_le_norm w _).trans (hB _ hmem)
  rw [normAtPlace_smul, normAt_unit, normAt_ptOf x hx, abs_of_pos (inv_pos.mpr htp)] at h1
  have h2 : w ((u : 𝓞 F) : F) * x w ≤ B * t := by
    rw [inv_mul_le_iff₀ htp] at h1
    linarith
  calc _ ≤ B * t := h2
    _ ≤ max B 1 * t := by gcongr; exact le_max_left _ _

end EpsteinSumBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace EpsteinSumBound

variable (F : Type) [Field F] [NumberField F] (J : Type) [Fintype J]

abbrev MixedSpacePower : Type := J → mixedSpace F

def bas : Module.Basis (Σ _ : J, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (MixedSpacePower F J) :=
  Pi.basis fun _ => latticeBasis F

abbrev lat : Submodule ℤ (MixedSpacePower F J) := Submodule.span ℤ (Set.range (bas F J))

theorem lat_rank : Module.finrank ℤ (lat F J) = Fintype.card J * Module.finrank ℚ F := by
  rw [ZLattice.rank ℝ (lat F J), Module.finrank_pi_fintype]
  simp only [mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {F J}

theorem single_mem (j : J) {y : mixedSpace F}
    (hy : y ∈ Submodule.span ℤ (Set.range (latticeBasis F))) :
    (Pi.single j y : MixedSpacePower F J) ∈ lat F J := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine Submodule.subset_span ⟨⟨j, i⟩, ?_⟩
    simp [bas, Pi.basis_apply]
  | zero => simp
  | add a b _ _ ha hb => rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Pi.single_smul]; exact Submodule.smul_mem _ c ha

def vectorEmbedding (v : J → 𝓞 F) : MixedSpacePower F J := fun j => mixedEmbedding F (v j : F)

theorem vectorEmbedding_mem_lattice (v : J → 𝓞 F) : vectorEmbedding v ∈ lat F J := by
  have e : vectorEmbedding v = ∑ j, (Pi.single j (vectorEmbedding v j) : MixedSpacePower F J) := (Finset.univ_sum_single _).symm
  rw [e]
  refine Submodule.sum_mem _ fun j _ => single_mem j ?_
  rw [mem_span_latticeBasis]
  exact ⟨v j, rfl⟩

theorem vectorEmbedding_injective : Function.Injective (vectorEmbedding (F := F) (J := J)) := fun a b h => by
  funext j
  have := congrFun h j
  exact RingOfIntegers.ext (mixedEmbedding_injective F this)

theorem lat_sum (r : ℝ) (hr : r < -(Fintype.card J * Module.finrank ℚ F : ℝ)) :
    Summable fun v : J → 𝓞 F => ‖vectorEmbedding v‖ ^ r := by
  have hr' : r < -(Module.finrank ℤ (lat F J) : ℝ) := by rw [lat_rank]; push_cast; exact hr
  have h : Summable fun z : lat F J => ‖z‖ ^ r := ZLattice.summable_norm_rpow (lat F J) r hr'
  have hi : Function.Injective (fun v : J → 𝓞 F => (⟨vectorEmbedding v, vectorEmbedding_mem_lattice v⟩ : lat F J)) :=
    fun a b e => vectorEmbedding_injective (congrArg Subtype.val e)
  have h2 := h.comp_injective hi
  refine h2.congr fun v => ?_
  simp only [Function.comp_apply, Submodule.coe_norm]

end EpsteinSumBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GramDeterminantEstimate

abbrev PluckerRowChoice : Type := Fin IwahoriModel.Rank.r → BlockIndex₅

theorem card_pluckerRowChoice : Fintype.card PluckerRowChoice = (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r := by
  simp [Fintype.card_sum, two_mul]

def pl {K : Type} [CommRing K] (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K) (s : PluckerRowChoice) : K := (l.submatrix s id).det

theorem minor_mul {K : Type} [CommRing K] (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K)
    (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) K) (s : PluckerRowChoice) :
    (l * M).submatrix s id = l.submatrix s id * M := by
  ext i j; simp [Matrix.mul_apply]

theorem plucker_mul₂ {K : Type} [CommRing K] (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K)
    (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) K) (s : PluckerRowChoice) : pl (l * M) s = pl l s * M.det := by
  rw [pl, minor_mul, det_mul, pl]

theorem pl_update_eq_entry {K : Type} [CommRing K] {N : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K} {s : PluckerRowChoice}
    (h : N.submatrix s id = 1) (a : Fin IwahoriModel.Rank.r) (k : BlockIndex₅) : pl N (Function.update s a k) = N k a := by
  have e : N.submatrix (Function.update s a k) id = (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) K).updateRow a (N k) := by
    rw [← h]
    ext i j
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi, updateRow_ne]
  rw [pl, e, ← cramer_transpose_apply, transpose_one, cramer_one]
  rfl

section Fld
variable {K : Type} [Field K]

theorem exists_plucker_ne_zero₂ (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K) (hl : Function.Injective l.mulVec) : ∃ s, pl l s ≠ 0 := by
  have hrank : l.rank = IwahoriModel.Rank.r := by
    have := LinearMap.finrank_range_of_inj (f := l.mulVecLin) hl
    simpa [Matrix.rank] using this
  rw [Matrix.rank_eq_finrank_span_row] at hrank
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range l.row)
  have hfin : b.Finite := (Set.finite_range _).subset hb
  let _ : Fintype b := hfin.fintype
  have hcard : Fintype.card b = IwahoriModel.Rank.r := by
    have h1 := finrank_span_set_eq_card hli
    rw [hspan, hrank, Set.toFinset_card] at h1
    exact h1.symm
  let e : Fin IwahoriModel.Rank.r ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hrow : ∀ i, ∃ j, l.row j = (e i).1 := fun i => hb (e i).2
  choose s hs using hrow
  refine ⟨s, ?_⟩
  have hli' : LinearIndependent K (l.submatrix s id).row := by
    have e1 : (l.submatrix s id).row = Subtype.val ∘ e := funext hs
    rw [e1]
    exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli')).ne_zero

theorem plucker_ne_zero (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K) (hl : Function.Injective l.mulVec) : pl l ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_plucker_ne_zero₂ l hl
  exact fun h => hs (congrFun h s)

theorem col_span {A B : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K} {t : K} (ht : t ≠ 0) (hB : Function.Injective B.mulVec)
    (h : ∀ j, pl A j = t * pl B j) (x : Fin IwahoriModel.Rank.r → K) : ∃ y, A *ᵥ x = B *ᵥ y := by
  obtain ⟨s, hs⟩ := exists_plucker_ne_zero₂ B hB
  obtain ⟨P, hP⟩ : ∃ P, P = A.submatrix s id := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B.submatrix s id := ⟨_, rfl⟩
  have hdQ : Q.det ≠ 0 := by rw [hQ]; exact hs
  have hdet : P.det = t * Q.det := by rw [hP, hQ]; exact h s
  have hdP : P.det ≠ 0 := by rw [hdet]; exact mul_ne_zero ht hdQ
  have uP : IsUnit P.det := isUnit_iff_ne_zero.mpr hdP
  have uQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdQ
  have hA0 : (A * P⁻¹).submatrix s id = 1 := by rw [minor_mul, ← hP, Matrix.mul_nonsing_inv _ uP]
  have hB0 : (B * Q⁻¹).submatrix s id = 1 := by rw [minor_mul, ← hQ, Matrix.mul_nonsing_inv _ uQ]
  have key : A * P⁻¹ = B * Q⁻¹ := by
    ext k a
    rw [← pl_update_eq_entry hA0 a k, ← pl_update_eq_entry hB0 a k, plucker_mul₂, plucker_mul₂, h, det_nonsing_inv, det_nonsing_inv,
      Ring.inverse_eq_inv', hdet]
    field_simp
  have hA : A = B * (Q⁻¹ * P) := by
    rw [← Matrix.mul_assoc, ← key, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uP, Matrix.mul_one]
  refine ⟨(Q⁻¹ * P) *ᵥ x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← hA]

end Fld

end GramDeterminantEstimate
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GramDeterminantEstimate

theorem majorantNormSq_real_smul (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℝ) (u : BlockIndex₅ → ℂ) :
    majorantNormSq z ((c : ℂ) • u) = c ^ 2 * majorantNormSq z u := by
  simp only [majorantNormSq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring

theorem exists_mul_norm_sq_le_majorantNormSq (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ μ > 0, ∀ v : BlockIndex₅ → ℂ, μ * ‖v‖ ^ 2 ≤ majorantNormSq z v := by
  haveI : Nonempty BlockIndex₅ := ⟨Sum.inl ⟨0, IwahoriModel.Rank.pos⟩⟩
  have hc : Continuous (majorantNormSq z) := by unfold majorantNormSq; fun_prop
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : BlockIndex₅ → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hne : v₀ ≠ 0 := by
    intro h; simp [h] at hv₀
  refine ⟨majorantNormSq z v₀, MajorantFreeAction.majorantNormSq_pos z hz hne, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, majorantNormSq]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu_def
    have hu : u ∈ Metric.sphere (0 : BlockIndex₅ → ℂ) 1 := by
      simp [u, norm_smul, hn.ne']
    have h1 : majorantNormSq z v₀ ≤ majorantNormSq z u := hmin hu
    have hv' : v = ((‖v‖ : ℝ) : ℂ) • u := by
      rw [hu_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    clear_value u
    calc majorantNormSq z v₀ * ‖v‖ ^ 2 ≤ majorantNormSq z u * ‖v‖ ^ 2 := by gcongr
      _ = majorantNormSq z v := by
        conv_rhs => rw [hv']
        rw [majorantNormSq_real_smul]; ring

theorem euclid_le (v : BlockIndex₅ → ℂ) : (star v ⬝ᵥ v).re ≤ 2 * IwahoriModel.Rank.r * ‖v‖ ^ 2 := by
  have h : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  rw [h]
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : BlockIndex₅, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = 2 * IwahoriModel.Rank.r * ‖v‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

theorem dotProduct_gram_mulVec (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    star x ⬝ᵥ ((lᴴ * l) *ᵥ x) = star (l *ᵥ x) ⬝ᵥ (l *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

theorem norm_pl_sq_le_det_re (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : ‖pl l‖ ^ 2 ≤ (lᴴ * l).det.re := by
  have h0 : 0 ≤ (lᴴ * l).det.re := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self l).det_nonneg).1
  have hs : ‖pl l‖ ≤ √((lᴴ * l).det.re) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    fun s => Real.le_sqrt_of_sq_le (ComplexMatrixInequalities.minor_le_gram l s)
  calc ‖pl l‖ ^ 2 ≤ (√((lᴴ * l).det.re)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = _ := Real.sq_sqrt h0

theorem gram_low (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ μ > 0, ∀ l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ, μ * ‖pl l‖ ^ 2 ≤ (lᴴ * majorantMatrix z * l).det.re := by
  obtain ⟨μ, hμ, h⟩ := exists_mul_norm_sq_le_majorantNormSq z hz
  have hr0 : (0 : ℝ) < IwahoriModel.Rank.r := by exact_mod_cast IwahoriModel.Rank.pos
  have hne : (IwahoriModel.Rank.r : ℝ) ≠ 0 := hr0.ne'
  obtain ⟨c, hc, hq⟩ : ∃ c > (0 : ℝ), ∀ v, c * (star v ⬝ᵥ v).re ≤ majorantNormSq z v := by
    refine ⟨μ / (2 * IwahoriModel.Rank.r), by positivity, fun v => le_trans ?_ (h v)⟩
    calc μ / (2 * IwahoriModel.Rank.r) * (star v ⬝ᵥ v).re ≤ μ / (2 * IwahoriModel.Rank.r) * (2 * IwahoriModel.Rank.r * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (euclid_le v) (by positivity)
      _ = μ * ‖v‖ ^ 2 := by field_simp
  refine ⟨c ^ IwahoriModel.Rank.r, by positivity, fun l => ?_⟩
  have hA : ((c : ℂ) • (lᴴ * l)).PosSemidef :=
    (posSemidef_conjTranspose_mul_self l).smul (by exact_mod_cast hc.le)
  have hD : (lᴴ * majorantMatrix z * l - (c : ℂ) • (lᴴ * l)).PosSemidef := by
    refine posSemidef_of_re_nonneg ((gram_majorantMatrix_posSemidef z hz l).1.sub hA.1) fun x => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, quad_gram, dotProduct_gram_mulVec]
    have := hq (l *ᵥ x)
    simp only [majorantNormSq] at this
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  have hm := det_mono hA (by simpa using hD)
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (norm_pl_sq_le_det_re l) (by positivity)) hm

theorem plucker_map {F : Type} [Field F] (σ : F →+* ℂ) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) :
    pl (L.map σ) = fun j => σ (pl L j) := by
  funext j
  rw [pl, pl, RingHom.map_det]
  rfl

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem exists_plucker_norm_le_gramDet (Z₀ : InfiniteFrame F) (hZ : IsNeg Z₀) : ∃ c > 0, ∀ L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F,
    c * ∏ w : InfinitePlace F, ‖fun j => w.embedding (pl L j)‖ ^ 2 ≤ gdet Z₀ L := by
  choose μ hμ hl using fun w => gram_low (Z₀ w) (hZ w)
  refine ⟨∏ w, μ w, Finset.prod_pos fun w _ => hμ w, fun L => ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => by have := hμ w; positivity) (fun w _ => ?_)
  have := hl w (L.map w.embedding)
  rwa [plucker_map] at this

end GramDeterminantEstimate
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GramDeterminantEstimate

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem den_exists (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    (v : BlockIndex₅ → F) : ∃ d : 𝓞 F, d ≠ 0 ∧ d • v ∈ Λ := by
  have hv : v ∈ Submodule.span F (Λ : Set (BlockIndex₅ → F)) := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have e : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, ← mul_smul, ← mul_smul, mul_comm b a]
    rw [e]
    exact Λ.add_mem (Λ.smul_mem b hax) (Λ.smul_mem a hby)
  | smul c x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    have hq0 : algebraMap (𝓞 F) F q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q * a, mul_ne_zero (nonZeroDivisors.ne_zero hq) ha, ?_⟩
    have e : (q * a) • (c • x) = p • (a • x) := by
      rw [← hpq]
      funext i
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul, Pi.mul_apply, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
    rw [e]
    exact Λ.smul_mem p hax

theorem gam_pres {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) {v : BlockIndex₅ → F} (hv : v ∈ Λ) : γ.val *ᵥ v ∈ Λ := by
  obtain ⟨v', hv', e⟩ := hA.lev γ hγ v hv
  have : γ.val *ᵥ v = v + n • v' := by rw [← e]; abel
  rw [this]
  exact Λ.add_mem hv (Λ.nsmul_mem hv' n)

theorem col_mul (g : Matrix BlockIndex₅ BlockIndex₅ F) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (c : Fin IwahoriModel.Rank.r) :
    (fun r => (g * L) r c) = g *ᵥ (fun r => L r c) := by
  funext r; simp [mul_apply, mulVec, dotProduct]

theorem gl_inj (g : GL BlockIndex₅ F) : Function.Injective g.val.mulVec := fun a b h => by
  have := congrArg ((g⁻¹).val.mulVec) h
  simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this

theorem coset_eq {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (q q' : Γ ⧸ subspaceStabiliser Γ (spanL L))
    (h1 : ∀ x, ∃ y, (q.out.1.val * L) *ᵥ x = (q'.out.1.val * L) *ᵥ y)
    (h2 : ∀ y, ∃ x, (q'.out.1.val * L) *ᵥ y = (q.out.1.val * L) *ᵥ x) : q = q' := by
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
  set a := q.out
  set b := q'.out
  intro v
  have hval : (a⁻¹ * b).1.val = (a.1⁻¹).val * b.1.val := by simp
  have hinv : ∀ u, (a.1⁻¹).val *ᵥ (a.1.val *ᵥ u) = u := fun u => by
    simp [Matrix.mulVec_mulVec, ← Units.val_mul]
  have hinv' : ∀ u, a.1.val *ᵥ ((a.1⁻¹).val *ᵥ u) = u := fun u => by
    simp [Matrix.mulVec_mulVec, ← Units.val_mul]
  simp only [spanL, LinearMap.mem_range, Matrix.mulVecLin_apply, hval]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h1 x
    refine ⟨y, gl_inj b.1 ?_⟩
    calc b.1.val *ᵥ (L *ᵥ y) = (b.1.val * L) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = (a.1.val * L) *ᵥ x := hy.symm
      _ = a.1.val *ᵥ (L *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = a.1.val *ᵥ (((a.1⁻¹).val * b.1.val) *ᵥ v) := by rw [hx]
      _ = b.1.val *ᵥ v := by rw [← Matrix.mulVec_mulVec, hinv']
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h2 y
    refine ⟨x, ?_⟩
    calc L *ᵥ x = (a.1⁻¹).val *ᵥ (a.1.val *ᵥ (L *ᵥ x)) := (hinv _).symm
      _ = (a.1⁻¹).val *ᵥ ((a.1.val * L) *ᵥ x) := by rw [Matrix.mulVec_mulVec x a.1.val L]
      _ = (a.1⁻¹).val *ᵥ ((b.1.val * L) *ᵥ y) := by rw [hx]
      _ = (a.1⁻¹).val *ᵥ (b.1.val *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hy]
      _ = ((a.1⁻¹).val * b.1.val) *ᵥ v := by rw [Matrix.mulVec_mulVec]

end GramDeterminantEstimate
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GramDeterminantEstimate

def EpsteinPluckerBound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)), Λ.FG → ∀ {ι : Type} (A : ι → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F),
    (∀ i c, (fun r => A i r c) ∈ Λ) → (∀ i, pl (A i) ≠ 0) →
    (∀ i i' (t : F), pl (A i) = t • pl (A i') → i = i') → ∀ k : ℕ, 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r < k →
    Summable fun i => ((∏ w : InfinitePlace F, ‖fun j => w.embedding (pl (A i) j)‖) ^ k)⁻¹

theorem plucker_smul {K : Type} [CommRing K] (m : K) (X : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) K) :
    pl (m • X) = m ^ IwahoriModel.Rank.r • pl X := by
  funext j
  simp [pl, submatrix_smul]

theorem emb_norm {F J : Type} [Fintype J] [Field F] (σ : F →+* ℂ) (m : F) (e : ℕ) (P : J → F) :
    ‖fun j => σ ((m ^ e • P) j)‖ = ‖σ m‖ ^ e * ‖fun j => σ (P j)‖ := by
  have : (fun j => σ ((m ^ e • P) j)) = (σ m) ^ e • fun j => σ (P j) := by
    funext j; simp
  rw [this, norm_smul, norm_pow]

theorem emb_pos {F J : Type} [Fintype J] [Field F] (σ : F →+* ℂ) {P : J → F} (hP : P ≠ 0) :
    0 < ‖fun j => σ (P j)‖ := by
  refine norm_pos_iff.mpr fun h => hP (funext fun j => ?_)
  have := congrFun h j
  simpa using this

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem epsteinOrbitSummability_of_epstein_bound (hE : EpsteinPluckerBound F) : EpsteinOrbitSummability F := by
  intro Γ Λ n hA L hL k hk Z₀ hZ
  obtain ⟨c, hc, hlow⟩ := exists_plucker_norm_le_gramDet Z₀ hZ
  choose dn hdn hdL using fun c' => den_exists Λ hA.span (fun r => L r c')
  set m : F := algebraMap (𝓞 F) F (∏ c', dn c') with hm_def
  have hm : m ≠ 0 := by
    rw [hm_def]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr (Finset.prod_ne_zero_iff.mpr fun c' _ => hdn c')
  have hmL : ∀ c', (fun r => (m • L) r c') ∈ Λ := by
    intro c'
    have e : (fun r => (m • L) r c') = (∏ c'', dn c'') • (fun r => L r c') := by
      funext r; simp [hm_def, Algebra.smul_def]
    rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c'), mul_comm, mul_smul]
    exact Λ.smul_mem _ (hdL c')
  set A : Γ ⧸ subspaceStabiliser Γ (spanL L) → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F := fun q => q.out.1.val * (m • L) with hA_def
  have hAΛ : ∀ q c', (fun r => A q r c') ∈ Λ := fun q c' => by
    rw [hA_def]; simp only
    rw [col_mul]; exact gam_pres hA q.out.2 (hmL c')
  have hinjL : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), Function.Injective (q.out.1.val * L).mulVec :=
    fun q a b h => hL.1 (gl_inj _ (by simpa [Matrix.mulVec_mulVec] using h))
  have hpA : ∀ q, pl (A q) = m ^ IwahoriModel.Rank.r • pl (q.out.1.val * L) := fun q => by
    rw [hA_def]; simp only; rw [Matrix.mul_smul, plucker_smul]
  have hP0 : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), pl (q.out.1.val * L) ≠ 0 := fun q => plucker_ne_zero _ (hinjL q)
  have hne : ∀ q, pl (A q) ≠ 0 := fun q => by
    rw [hpA]; exact smul_ne_zero (pow_ne_zero _ hm) (hP0 q)
  have hprop : ∀ q q' (t : F), pl (A q) = t • pl (A q') → q = q' := by
    intro q q' t h
    rw [hpA, hpA, smul_comm] at h
    have h' : pl (q.out.1.val * L) = t • pl (q'.out.1.val * L) :=
      smul_right_injective _ (pow_ne_zero _ hm) h
    have ht : t ≠ 0 := by rintro rfl; exact hP0 q (by simpa using h')
    refine coset_eq q q' (col_span ht (hinjL q') fun j => ?_) (col_span (inv_ne_zero ht) (hinjL q) fun j => ?_)
    · simpa using congrFun h' j
    · rw [congrFun h' j]; simp [ht]
  have hS := hE Λ hA.fg A hAΛ hne hprop k hk.2
  set N0 : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ := fun q =>
    ∏ w : InfinitePlace F, ‖fun j => w.embedding (pl (q.out.1.val * L) j)‖ with hN0
  have hN0p : ∀ q, 0 < N0 q := fun q => Finset.prod_pos fun w _ => emb_pos _ (hP0 q)
  set K : ℝ := ∏ w : InfinitePlace F, ‖w.embedding m‖ ^ IwahoriModel.Rank.r with hK
  have hKp : 0 < K := Finset.prod_pos fun w _ => by
    have : w.embedding m ≠ 0 := (map_ne_zero _).mpr hm
    positivity
  have hN : ∀ q, ∏ w : InfinitePlace F, ‖fun j => w.embedding (pl (A q) j)‖ = K * N0 q := fun q => by
    simp only [hpA, emb_norm, Finset.prod_mul_distrib, hK, hN0]
  have hg : ∀ q, c * N0 q ^ 2 ≤ gdet Z₀ (q.out.1.val * L) := fun q => by
    have := hlow (q.out.1.val * L)
    rw [hN0]; simp only; rw [← Finset.prod_pow]; exact this
  refine ⟨fun q => lt_of_lt_of_le (by have := hN0p q; positivity) (hg q), ?_⟩
  obtain ⟨h, hh⟩ := hk.1
  have hk2 : k / 2 = h := by omega
  rw [hk2]
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hS.mul_left ((c ^ h)⁻¹ * K ^ k))
  · have := hN0p q; have := hg q
    exact inv_nonneg.mpr (pow_nonneg (by nlinarith) h)
  · have h1 := hN0p q
    have h2 : (gdet Z₀ (q.out.1.val * L) ^ h)⁻¹ ≤ ((c * N0 q ^ 2) ^ h)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hg q) h)
    refine h2.trans (le_of_eq ?_)
    rw [hN q, hh]
    field_simp
    ring

end GramDeterminantEstimate
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace EpsteinSumBound

section Sum
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] {J : Type} [Fintype J]

def vectorPlaceNorm (P : J → F) : ℝ := ∏ w : InfinitePlace F, ‖fun j => w.embedding (P j)‖

theorem sup_unit (w : InfinitePlace F) (a : F) (P : J → F) :
    ‖fun j => w.embedding (a * P j)‖ = w a * ‖fun j => w.embedding (P j)‖ := by
  have : (fun j => w.embedding (a * P j)) = w.embedding a • fun j => w.embedding (P j) := by
    funext j; simp
  rw [this, _root_.norm_smul, norm_embedding_eq]

theorem vectorPlaceNorm_unit_mul (u : (𝓞 F)ˣ) (P : J → F) : vectorPlaceNorm (fun j => ((u : 𝓞 F) : F) * P j) = vectorPlaceNorm P := by
  simp only [vectorPlaceNorm, sup_unit, Finset.prod_mul_distrib, EpsteinSumBound.unit_prod, one_mul]

theorem sup_pos (w : InfinitePlace F) {P : J → F} (hP : P ≠ 0) :
    0 < ‖fun j => w.embedding (P j)‖ := GramDeterminantEstimate.emb_pos w.embedding hP

theorem sum_int {ι : Type} (R : ι → J → 𝓞 F) (hne : ∀ i, R i ≠ 0)
    (hinj : ∀ i i' (u u' : (𝓞 F)ˣ), (fun j => (u : 𝓞 F) * R i j) = (fun j => (u' : 𝓞 F) * R i' j) → i = i')
    (k : ℕ) (hk : 2 * Fintype.card J < k) :
    Summable fun i => ((vectorPlaceNorm fun j => (R i j : F)) ^ k)⁻¹ := by
  obtain ⟨B, hB, hbal⟩ := balance (F := F)
  set d := Fintype.card (InfinitePlace F) with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hP : ∀ i, (fun j => (R i j : F)) ≠ 0 := fun i h => hne i (funext fun j => by
    have := congrFun h j
    exact RingOfIntegers.ext (by simpa using this))
  choose u hu using fun i => hbal (fun w => ‖fun j => w.embedding ((R i j : 𝓞 F) : F)‖)
    (fun w => sup_pos w (hP i))
  set N : ι → ℝ := fun i => vectorPlaceNorm fun j => (R i j : F) with hN
  have hNp : ∀ i, 0 < N i := fun i => Finset.prod_pos fun w _ => sup_pos w (hP i)
  set V : ι → J → 𝓞 F := fun i j => (u i : 𝓞 F) * R i j with hV
  have hVinj : Function.Injective V := fun a b h => hinj a b (u a) (u b) h
  have hle : ∀ i, ‖vectorEmbedding (V i)‖ ≤ B * N i ^ ((d : ℝ)⁻¹) := fun i => by
    refine (pi_norm_le_iff_of_nonneg (by have := hNp i; positivity)).mpr fun j => ?_
    rw [norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ => ?_
    rw [show vectorEmbedding (V i) j = mixedEmbedding F (((u i : 𝓞 F) : F) * (R i j : F)) by simp [vectorEmbedding, hV],
      normAtPlace_apply, map_mul]
    refine le_trans ?_ (hu i w)
    gcongr
    rw [← norm_embedding_eq w]
    exact norm_le_pi_norm (fun j => w.embedding ((R i j : 𝓞 F) : F)) j
  have hS := (lat_sum (F := F) (-(d * k : ℝ)) (by
    rw [finrank_eq]
    push_cast
    have hk' : (2 * Fintype.card J : ℝ) < k := by exact_mod_cast hk
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    nlinarith [mul_lt_mul_of_pos_left hk' hdr])).comp_injective hVinj
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hS.mul_left (B ^ (d * k)))
  · have := hNp i; positivity
  · have hz : 0 < ‖vectorEmbedding (V i)‖ := by
      refine norm_pos_iff.mpr fun h0 => hne i (funext fun j => ?_)
      have h1 := congrFun h0 j
      have h2 : ((V i j : 𝓞 F) : F) = 0 := by
        exact (map_eq_zero_iff _ (mixedEmbedding_injective F)).mp h1
      have h3 : V i j = 0 := RingOfIntegers.ext (by simpa using h2)
      simpa [hV] using h3
    have h1 : ‖vectorEmbedding (V i)‖ ^ (d * k) ≤ B ^ (d * k) * N i ^ k := by
      calc ‖vectorEmbedding (V i)‖ ^ (d * k) ≤ (B * N i ^ ((d : ℝ)⁻¹)) ^ (d * k) :=
            pow_le_pow_left₀ hz.le (hle i) _
        _ = B ^ (d * k) * ((N i ^ ((d : ℝ)⁻¹)) ^ d) ^ k := by rw [mul_pow, pow_mul (N i ^ ((d : ℝ)⁻¹)) d k]
        _ = B ^ (d * k) * N i ^ k := by
            rw [Real.rpow_inv_natCast_pow (hNp i).le hd0.ne']
    have h2 : ‖vectorEmbedding (V i)‖ ^ (-(d * k : ℝ)) = (‖vectorEmbedding (V i)‖ ^ (d * k))⁻¹ := by
      rw [Real.rpow_neg hz.le]
      congr 1
      exact_mod_cast Real.rpow_natCast _ (d * k)
    simp only [Function.comp]
    rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (pow_pos (hNp i) k)]
    linarith [h1, mul_comm (N i ^ k) (B ^ (d * k))]

end Sum

section Den
variable {F : Type} [Field F] [NumberField F]

theorem den_fg (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (hfg : Λ.FG) : ∃ D : 𝓞 F, D ≠ 0 ∧
    ∀ v ∈ Λ, ∀ r, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = algebraMap (𝓞 F) F D * v r := by
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 F))
    (S.biUnion fun g => Finset.univ.image g)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, fun v hv => ?_⟩
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    intro r
    have hm : x r ∈ S.biUnion fun g => Finset.univ.image g :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    obtain ⟨a, ha⟩ := hb _ hm
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  | zero => exact fun r => ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro r
    obtain ⟨a, ha⟩ := hx r
    obtain ⟨c, hc⟩ := hy r
    exact ⟨a + c, by rw [map_add, ha, hc, Pi.add_apply, mul_add]⟩
  | smul c x _ hx =>
    intro r
    obtain ⟨a, ha⟩ := hx r
    refine ⟨c * a, ?_⟩
    rw [map_mul, ha, Pi.smul_apply, Algebra.smul_def]
    ring

end Den

end EpsteinSumBound

open EpsteinSumBound in
variable {F : Type} [Field F] [NumberField F] [IsCMField F] in
theorem epsA : GramDeterminantEstimate.EpsteinPluckerBound F := by
  intro Λ hfg ι A hA hne hprop k hk
  obtain ⟨D, hD0, hD⟩ := den_fg Λ hfg
  set δ : F := algebraMap (𝓞 F) F D with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr hD0
  have hint : ∀ i j, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = δ ^ IwahoriModel.Rank.r * GramDeterminantEstimate.pl (A i) j := fun i j => by
    choose B hB using fun a c => hD _ (hA i c) (j a)
    refine ⟨(Matrix.of B).det, ?_⟩
    have e : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of B) = δ • (A i).submatrix j id := by
      ext a c
      simp [hB, hδ]
    rw [RingHom.map_det, e, Matrix.det_smul, Fintype.card_fin]
    rfl
  choose R hR using hint
  have hR' : ∀ i j, ((R i j : 𝓞 F) : F) = δ ^ IwahoriModel.Rank.r * GramDeterminantEstimate.pl (A i) j := hR
  have hne' : ∀ i, R i ≠ 0 := fun i h0 => hne i (funext fun j => by
    have h1 := hR' i j
    rw [h0] at h1
    have h2 : δ ^ IwahoriModel.Rank.r * GramDeterminantEstimate.pl (A i) j = 0 := by simpa using h1.symm
    simpa [hδ0] using h2)
  have hinj : ∀ i i' (u u' : (𝓞 F)ˣ),
      (fun j => (u : 𝓞 F) * R i j) = (fun j => (u' : 𝓞 F) * R i' j) → i = i' := by
    intro i i' u u' h
    have hu0 : ((u : 𝓞 F) : F) ≠ 0 := by simp
    refine hprop i i' (((u' : 𝓞 F) : F) / ((u : 𝓞 F) : F)) (funext fun j => ?_)
    have h1 : ((u : 𝓞 F) : F) * ((R i j : 𝓞 F) : F) = ((u' : 𝓞 F) : F) * ((R i' j : 𝓞 F) : F) := by
      simpa using congrArg (fun a : 𝓞 F => (a : F)) (congrFun h j)
    rw [hR', hR'] at h1
    have h2 : δ ^ IwahoriModel.Rank.r ≠ 0 := pow_ne_zero _ hδ0
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    apply mul_left_cancel₀ h2
    linear_combination h1
  have hS := sum_int R hne' hinj k (by rw [GramDeterminantEstimate.card_pluckerRowChoice]; exact hk)
  set K : ℝ := ∏ w : InfinitePlace F, w (δ ^ IwahoriModel.Rank.r) with hK
  have hKp : 0 < K := Finset.prod_pos fun w _ => by
    have : δ ^ IwahoriModel.Rank.r ≠ 0 := pow_ne_zero _ hδ0
    exact w.pos_iff.mpr this
  have hN : ∀ i, vectorPlaceNorm (fun j => ((R i j : 𝓞 F) : F)) = K * vectorPlaceNorm (GramDeterminantEstimate.pl (A i)) := fun i => by
    simp only [hR', vectorPlaceNorm, sup_unit, Finset.prod_mul_distrib, hK]
  refine (hS.mul_left (K ^ k)).congr fun i => ?_
  rw [hN, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem epsteinOrbitSummability_holds {F : Type} [Field F] [NumberField F] [IsCMField F] : EpsteinOrbitSummability F := GramDeterminantEstimate.epsteinOrbitSummability_of_epstein_bound epsA

end UnitaryCusps
end
end
