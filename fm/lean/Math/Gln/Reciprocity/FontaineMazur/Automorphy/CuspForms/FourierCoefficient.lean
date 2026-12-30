import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.BoundedOscillation

open NumberField MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (jG tG jG_tG_eq_self)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk emb_val upperLeftEmbedMatrix_apply LeadingInclusionMatrix)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psK jH AdelicColumnRadical)
open LocalHarmonicAnalysis.Four (row row_eq row_le)
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp)

namespace FontaineMazurTheory.Automorphy.Bridges

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {φ : RankinSelbergTheory.G K n → ℂ}

noncomputable def coeff (k : ℕ) (φ : RankinSelbergTheory.G K n → ℂ) (g : G K n) : ℂ := RankinSelbergTheory.PartialWhittakerCoefficient (psi K) k φ (tG g)

theorem hasSum_coeff (hφ : RankinSelbergTheory.Cu φ) (hk : k < n) {ι : Type} (r : ι → GL (Fin n) K) (mem : ∀ i, r i ∈ rowGrp n k K)
    (reps : ∀ p ∈ rowGrp n k K, ∃! i, p * (r i)⁻¹ ∈ rowGrp n 0 K) (g : G K n)
    (sum : Summable fun i => coeff 1 φ (rat K (r i) * g)) :
    HasSum (fun i => coeff 1 φ (rat K (r i) * g)) (coeff (k + 1) φ g) := by
  have pa := RankinSelbergTheory.C2.pa_of_au hφ.toAu
  have eq (k γ g) : coeff k φ (rat K γ * g) = RankinSelbergTheory.PartialWhittakerCoefficient (psi K) k φ ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG γ).1 * tG g) := by
    rw [coeff, modelTransfer_mul, modelTransfer_rat]; rfl
  induction k generalizing ι g with
  | zero =>
    obtain ⟨i, -, uniq⟩ := reps 1 (one_mem _)
    have := hasSum_single (f := fun i => coeff 1 φ (rat K (r i) * g)) i fun j e => absurd (uniq j (by simpa using mem j)) e
    rwa [(eq 1 (r i) g).trans (RankinSelbergTheory.C2.W_row psK pa hk (mem i) _)] at this
  | succ k ih =>
    let b : Fin n := ⟨k, by omega⟩
    let c : Fin n := ⟨k + 1, hk⟩
    have hbc : (c : ℕ) = b + 1 := rfl
    have fibre (ξ) : HasSum (fun i : {i // row b c (r i) = ξ} => coeff 1 φ (rat K (r i) * g))
        (RankinSelbergTheory.C2.cf (psi K) φ b c (tG g) ξ) := by
      rcases eq_or_ne ξ 0 with rfl | ne
      · have : IsEmpty {i // row b c (r i) = 0} := ⟨fun i => LocalHarmonicAnalysis.Four.row_ne hbc (mem i) i.2⟩
        rw [RankinSelbergTheory.C2.fourierCoeff_zero_of_isMirabolicCuspidal psK pa (RankinSelbergTheory.C2.mirabolicCuspidal_of_cusp psK hφ) hbc]
        exact hasSum_empty
      obtain ⟨a, ha, rfl⟩ := LocalHarmonicAnalysis.Four.row_surj hbc ne
      have H := ih (by omega) (fun i : {i // row b c (r i) = row b c a} => r i * a⁻¹)
        (fun i => (row_eq hbc (mem i) ha).1 i.2) (fun p hp => by
          obtain ⟨i, hi, uniq⟩ := reps (p * a) (mul_mem (row_le k.le_succ hp) ha)
          refine ⟨⟨i, (row_eq hbc (mem i) ha).2 ?_⟩, by simpa [mul_assoc] using hi,
            fun j hj => Subtype.ext (uniq j (by simpa [mul_assoc] using hj))⟩
          rw [show r i * a⁻¹ = (p * a * (r i)⁻¹)⁻¹ * p by group]
          exact mul_mem (inv_mem (row_le (Nat.zero_le _) hi)) hp) (rat K a * g)
      simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at H
      rw [RankinSelbergTheory.C2.fourierCoeff_row_eq_partialWhittakerCoefficient psK pa hbc ha, ← eq]
      exact H (sum.comp_injective Subtype.val_injective)
    have s1 := ((Equiv.sigmaFiberEquiv fun i => row b c (r i)).hasSum_iff.2 sum.hasSum).sigma fibre
    have s2 := RankinSelbergTheory.C2.inversion psK (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV c) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isRationalAdditiveSurjection_columnCoord hbc) (RankinSelbergTheory.C2.periodic_whittakerCoefficientTranslate psK pa hbc (tG g)) s1.summable
    rw [RankinSelbergTheory.C2.whittakerCoefficientTranslate_zero] at s2
    exact sum.hasSum_iff.2 (s1.unique s2)

section

variable {R : Type} [CommRing R]

theorem unitriangular_iff_mem_unipotent {u : GL (Fin n) R} : SymplecticTransfer.UniT u ↔ u ∈ unipotent n R := mem_unipotent.symm

theorem mem_rowGrp_zero {u : GL (Fin n) R} : u ∈ rowGrp n 0 R ↔ SymplecticTransfer.UniT u :=
  forall₂_congr fun i j => by simp [one_apply, eq_comm (a := i)]

theorem superdiagonalSum_eq_superSum (x : Matrix (Fin n) (Fin n) R) : SymplecticTransfer.supA x = superSum x :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    congr 1; rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, eq_comm (b := j.val)]

theorem unitriangular_emb_iff (le : k ≤ n) {u : GL (Fin k) R} : SymplecticTransfer.UniT (emb le u) ↔ SymplecticTransfer.UniT u :=
  ⟨fun h i j l => by simpa [emb_val, upperLeftEmbedMatrix_apply, one_apply] using h (i.castLE le) (j.castLE le) l, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni le⟩

theorem emb_mem_rowGrp (le : k ≤ n) (g : GL (Fin k) R) : emb le g ∈ rowGrp n k R :=
  RankinSelbergTheory.C2.emb_row le fun i _ hi => absurd i.2 hi.not_gt

theorem exists_emb (le : k ≤ n) {p : GL (Fin n) R} (hp : p ∈ rowGrp n k R) : ∃ g, p * emb le g ∈ rowGrp n 0 R := by
  have block {p : GL (Fin n) R} (hp : p ∈ rowGrp n k R) :
      p.val * LeadingInclusionMatrix R n k = LeadingInclusionMatrix R n k * p.val.submatrix (Fin.castLE le) (Fin.castLE le) := Matrix.ext fun i j => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.mul_leadingInclusionMatrix_apply le, LocalHarmonicAnalysis.MirabolicRankinSelberg.leadingInclusionMatrix_mul_apply]
    split_ifs with h
    · rfl
    · have : j.castLE le < i := show j.val < i by omega
      exact (hp i _ (by omega) this.le).trans (if_neg this.ne)
  have e : p.val * (LeadingInclusionMatrix R n k * (p⁻¹).val.submatrix (Fin.castLE le) (Fin.castLE le)) = LeadingInclusionMatrix R n k := by
    rw [← block (inv_mem hp), ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  obtain ⟨g, hg⟩ : IsUnit ((p⁻¹).val.submatrix (Fin.castLE le) (Fin.castLE le)) :=
    .of_mul_eq_one_right ((LeadingInclusionMatrix R n k)ᵀ * p.val * LeadingInclusionMatrix R n k) (by simp only [Matrix.mul_assoc, e, LocalHarmonicAnalysis.MirabolicRankinSelberg.PtP le])
  rw [← hg, ← LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_mul_leadingInclusion le, ← Matrix.mul_assoc] at e
  refine ⟨g, fun i j _ l => ?_⟩
  rcases le_or_gt k i with h | h
  · exact mul_mem hp (emb_mem_rowGrp le g) i j h l
  have := congrFun₂ e i ⟨j, by omega⟩
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.mul_leadingInclusionMatrix_apply le] at this
  exact this.trans (by simp [LeadingInclusionMatrix, Fin.ext_iff, eq_comm])

theorem lastRow_eq (g : GL (Fin k) R) : lastRow g = SymplecticTransfer.eA k R ᵥ* g.val := funext fun j => by
  cases k with
  | zero => exact j.elim0
  | succ k => rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂]; rfl

end

theorem coeff_mul (hφ : RankinSelbergTheory.Au φ) {u : G K n} (hu : SymplecticTransfer.UniT u) (g : G K n) :
    coeff 1 φ (u * g) = psi K (SymplecticTransfer.supA u.val) * coeff 1 φ g := by
  have det : u.val.det = 1 := by rw [← upper_val (unitriangular_iff_mem_unipotent.1 hu)]; exact det_upper _
  have e : jH (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 u det) = u := jG_tG_eq_self _
  have := RankinSelbergTheory.C2.W_V psK (RankinSelbergTheory.C2.pa_of_au hφ) (k := 1) (v := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 u det)
    (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.2 (e.symm ▸ fun i j h => mem_rowGrp_zero.2 hu i j i.val.zero_le (by omega))) (tG g)
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA, e] at this
  rw [coeff, modelTransfer_mul]
  exact this

theorem isWhittaker_coeff (hφ : RankinSelbergTheory.Au φ) (le : k ≤ n) : IsWhittaker fun g => coeff 1 φ (emb le g) := fun x g => by
  simp only [map_mul]
  rw [coeff_mul hφ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni le (unitriangular_iff_mem_unipotent.2 (upper_mem x))), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup, superdiagonalSum_eq_superSum, superSum_upper]

theorem map_emb {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (le : k ≤ n) (g : GL (Fin k) R) :
    GeneralLinearGroup.map f (emb le g) = emb le (GeneralLinearGroup.map f g) := by
  ext i j
  simp [emb_val, upperLeftEmbedMatrix_apply, apply_dite f, one_apply]

theorem norm_series_le_coeff (hφ : RankinSelbergTheory.Cu φ) (lt : k < n) (u : Fin k → Adele K) (h : G K k) :
    ‖series (fun g => coeff 1 φ (emb lt.le g)) u h‖ ≤ ‖coeff (k + 1) φ (emb lt.le h * xk lt u)‖ := by
  have term (γ : GL (Fin k) K) : coeff 1 φ (emb lt.le (rat K γ * h)) * psi K (lastRow (rat K γ * h) ⬝ᵥ u) =
      coeff 1 φ (rat K (emb lt.le γ) * (emb lt.le h * xk lt u)) := by
    rw [show rat K (emb lt.le γ) = emb lt.le (rat K γ) from map_emb .., ← mul_assoc, ← map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_columnUnipotent,
      coeff_mul hφ.toAu (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _), LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct, dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, lastRow_eq, mul_comm]
  simp only [series, term]
  by_cases sum : Summable fun γ : GL (Fin k) K ⧸ unipotent k K =>
    coeff 1 φ (rat K (emb lt.le γ.out⁻¹) * (emb lt.le h * xk lt u))
  swap
  · rw [tsum_eq_zero_of_not_summable sum, norm_zero]; exact norm_nonneg _
  rw [(hasSum_coeff hφ lt _ (fun _ => emb_mem_rowGrp _ _) (fun p hp => ?_) _ sum).tsum_eq]
  obtain ⟨g, hg⟩ := exists_emb lt.le hp
  have (γ : GL (Fin k) K ⧸ unipotent k K) : p * (emb lt.le γ.out⁻¹)⁻¹ ∈ rowGrp n 0 K ↔ g = γ := by
    rw [show p * (emb lt.le γ.out⁻¹)⁻¹ = p * emb lt.le g * emb lt.le (g⁻¹ * γ.out) by simp [mul_assoc],
      mul_mem_cancel_left hg, mem_rowGrp_zero, unitriangular_emb_iff, unitriangular_iff_mem_unipotent, ← QuotientGroup.eq, QuotientGroup.out_eq']
  simp only [this, existsUnique_eq']

theorem dd'_le (g : G K n) (c : Fin n) {M : ℕ} (hM : 0 < M)
    (small : ∀ i, ‖((g⁻¹).val i c).1‖ ≤ M ∧ ∀ v, ‖at_ v ((M : Adele K) * (g⁻¹).val i c)‖ ≤ 1) :
    RankinSelbergTheory.dd' (tG g) ≤ Real.exp (-degree g / RankinSelbergTheory.nd K (Fin n)) * (M * M) := by
  have e : RankinSelbergTheory.act (RankinSelbergTheory.rv (Pi.single c 1)) (AutomorphicRepresentationsGL.scA 1 * RankinSelbergTheory.iT (tG g)) = fun i => (g⁻¹).val i c := by
    have : LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (tG g)⁻¹ = (g⁻¹).val := congrArg Units.val ((map_inv jG _).trans (congrArg _ (jG_tG_eq_self g)))
    rw [AutomorphicRepresentationsGL.adelicScalar_one, one_mul, RankinSelbergTheory.act, RankinSelbergTheory.vG_iT_eq_transpose, this]
    funext i
    simp [vecMul, dotProduct, RankinSelbergTheory.rv, Pi.single_apply]
  rw [RankinSelbergTheory.dd', RankinSelbergTheory.normalizedMinimalVector_eq, RankinSelbergTheory.tG_iT_eq_neg, neg_neg, degree, neg_neg]
  refine mul_le_mul_of_nonneg_left ((RankinSelbergTheory.mv_le' hM (ξ := Pi.single c 1) (by simp) (one_mem _) ?_).trans ?_) (Real.exp_nonneg _)
  · rw [e]; exact fun i => (small i).2
  · rw [e]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg M.cast_nonneg).2 fun i => (small i).1) M.cast_nonneg

theorem exists_norm_series_le (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) (lt : k < n) (B : ℕ) : ∃ C ≥ 0, ∀ (u : Fin k → Adele K) h (M : ℕ), 0 < M →
    (∀ i, ‖(u i).1‖ ≤ M) → (∀ i v, ‖at_ v ((M : Adele K) * u i)‖ ≤ 1) →
    ‖series (fun g => coeff 1 φ (emb lt.le g)) u h‖ ≤ C * (Real.exp (-degree h / RankinSelbergTheory.nd K (Fin n)) * (M * M)) ^ B := by
  let c : Fin n := ⟨k, lt⟩
  have : Nonempty (Fin n) := ⟨c⟩
  obtain ⟨U, hU, fix⟩ := hφ.lev
  obtain ⟨m, C, decay⟩ := RankinSelbergTheory.A2.decay K n U B (by omega) hU
  obtain ⟨A, hA⟩ := hφ.bd m
  refine ⟨|C * A|, abs_nonneg _, fun u h M hM norm den => (norm_series_le_coeff hφ.toCu lt u h).trans ?_⟩
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) (k + 1)).prob
  refine (norm_integral_le_of_norm_le_const (.of_forall fun v => ?_)).trans
    (le_of_eq (by rw [probReal_univ]; exact mul_one _))
  rw [norm_mul, Complex.norm_conj, norm_psi, mul_one, show v.1.1 = tG (jH v.1) from rfl, ← modelTransfer_mul]
  have pos (g : RankinSelbergTheory.G K n) : 0 ≤ min 1 (min (RankinSelbergTheory.dd g) (RankinSelbergTheory.dd' g)) := by positivity [RankinSelbergTheory.normalizedMinimalVector_pos g, RankinSelbergTheory.dd'_pos g]
  refine (decay φ A hφ fix hA _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (pos _)
    (min_le_of_right_le (min_le_of_right_le ?_)) _) (pow_nonneg (pos _) _) (abs_nonneg _))
  have zero {y : G K n} (hy : SymplecticTransfer.UniT y) : degree y = 0 := by rw [← upper_val (unitriangular_iff_mem_unipotent.1 hy)]; exact degree_upper _
  have keep (x : G K n) {y : G K n} (hy : ∀ j, y.val j c = if c = j then 1 else 0) (i) : (x * y).val i c = x.val i c := by
    simp [Matrix.mul_apply, hy]
  refine (dd'_le _ c hM fun i => ?_).trans_eq ?_
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, ← map_inv,
      keep _ fun j => LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 (inv_mem v.2) j c (.inr k.lt_succ_self),
      keep _ fun j => by simp [-map_inv, emb_val, upperLeftEmbedMatrix_apply, c, one_apply, eq_comm], LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_val_eq_xM, LocalHarmonicAnalysis.MirabolicRankinSelberg.xM_apply_eq_dite]
    split_ifs with hi
    · simpa only [Pi.neg_apply, Prod.fst_neg, mul_neg, map_neg, norm_neg] using ⟨norm _, den _⟩
    · have one := SizeLE.one (K := K) (n := n) hM
      exact ⟨(le_archNorm _ i c).trans one.2, fun v => by simpa only [Matrix.smul_apply, nsmul_eq_mul M (_ : Adele K)] using one.1 v i c⟩
  · rw [degree_mul, degree_mul, zero (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk lt u), degree_congr (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det lt.le h),
      zero (mem_rowGrp_zero.1 fun i j _ l => LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 v.2 i j (.inl l)), zero_add, add_zero]

end FontaineMazurTheory.Automorphy.Bridges
