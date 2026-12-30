import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.CellRelation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace TorsionFlagValuationIntegrality
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem chart_gen (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) (a : D.A) (h : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ D.U a) :
    ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ D.U a := by
  obtain ⟨y, hy1, hy2⟩ := M.red_spec v p ⟨(T.pt K p).1 ≫ M.j, by
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K p).2]
    simp only [spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl⟩ rfl
  intro t _
  let s₀ : PrimeSpectrum (primeResidueField v.P) := default
  have hs : (M.red v p).1.base s₀ ∈ D.U a := h (Set.mem_univ _)
  rw [← hy2] at hs
  show ((T.pt K p).1 ≫ M.j).base t ∈ D.U a
  have hy1' : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = (T.pt K p).1 ≫ M.j := hy1
  rw [← hy1']
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at hs ⊢
  refine Specializes.mem_open (Specializes.map ?_ y.1.base.hom.continuous) (D.U a).isOpen hs
  refine (PrimeSpectrum.le_iff_specializes (R := ClosureValuationRing v.P) _ _).1 ?_
  intro z hz
  have h1 : z ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P) := IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime _).ne_top hz
  have e : ((spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P))).base s₀).asIdeal = Ideal.comap (IsLocalRing.residue (ClosureValuationRing v.P)) s₀.asIdeal := rfl
  rw [e, Ideal.mem_comap, (IsLocalRing.residue_eq_zero_iff z).2 h1]
  exact Ideal.zero_mem _

theorem theta_sum (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) (δ δ₀ : UnitarySimilitudeGroupType B C) (c : Ew k w)
    (h0 : cw ψ δ₀⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w))) (hc : Valued.v c = WithZero.exp (-1 : ℤ))
    (h1 : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹)) (h2 : IsIntegralLocalMatrix₂ (cw ψ (δ⁻¹ * δ₀)⁻¹)) :
    ∑ᶠ x ∈ kerS ψ δ, D.val v p x + ∑ᶠ x ∈ kerS ψ (δ⁻¹ * δ₀), D.val v (T.act p δ) x = 1 := by
  obtain ⟨a, ha⟩ := IntegralTowerCharts.chart D (M.red v p).1
  obtain ⟨a', ha'⟩ := IntegralTowerCharts.chart D (M.red v (T.act p δ)).1
  obtain ⟨a'', ha''⟩ := IntegralTowerCharts.chart D (M.red v (T.act p δ₀)).1
  have e0 : T.act (T.act p δ) (δ⁻¹ * δ₀) = T.act p δ₀ := by rw [← T.act_mul, mul_inv_cancel_left]
  have e1 := D.θ_val v p δ a a' h1 ha ha'
  have e2 := D.θ_val v (T.act p δ) (δ⁻¹ * δ₀) a' a'' h2 ha' (by rw [e0]; exact ha'')
  have e3 := D.θ_pi v p δ₀ a a'' c 1 h0 hc ha ha''
  have hm := D.θ_mul p δ (δ⁻¹ * δ₀) a a' a'' (chart_gen D v _ a' ha')
  rw [mul_inv_cancel_left] at hm
  have n1 := D.θ_ne p δ a a' (chart_gen D v _ a ha) (chart_gen D v _ a' ha')
  have n2 := D.θ_ne (T.act p δ) (δ⁻¹ * δ₀) a' a'' (chart_gen D v _ a' ha')
    (by rw [e0]; exact chart_gen D v _ a'' ha'')
  rw [hm, D.ν_mul v _ _ n1 n2, e1, e2] at e3
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  push_cast at e3
  exact mul_left_cancel₀ hN (by rw [mul_add, mul_one]; linarith)

end TorsionFlagValuationIntegrality
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace TorsionDegreeIdentity
open UnitarySimilitudeShimura IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def torsionSetDegree (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) (S : Set (TorsionPointQuotient k w N)) : ℝ := ∑ᶠ x ∈ S, D.val v q x

theorem integralMatrix_mul_of_integralMatrix {A A' : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) (hB : IsIntegralLocalMatrix₂ A') : IsIntegralLocalMatrix₂ (A * A') := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  exact mul_le_one' (hA i l) (hB l j)

theorem torsionSetDegree_ker_mul (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) (ε ε' : UnitarySimilitudeGroupType B C) (h1 : IsIntegralLocalMatrix₂ (cw ψ ε⁻¹))
    (h2 : IsIntegralLocalMatrix₂ (cw ψ ε'⁻¹)) :
    torsionSetDegree D v p (kerS ψ (ε * ε')) = torsionSetDegree D v p (kerS ψ ε) + torsionSetDegree D v (T.act p ε) (kerS ψ ε') := by
  obtain ⟨a, ha⟩ := IntegralTowerCharts.chart D (M.red v p).1
  obtain ⟨a', ha'⟩ := IntegralTowerCharts.chart D (M.red v (T.act p ε)).1
  obtain ⟨a'', ha''⟩ := IntegralTowerCharts.chart D (M.red v (T.act p (ε * ε'))).1
  have e0 : T.act (T.act p ε) ε' = T.act p (ε * ε') := by rw [T.act_mul]
  have h3 : IsIntegralLocalMatrix₂ (cw ψ (ε * ε')⁻¹) := by rw [_root_.mul_inv_rev, cw_map_mul]; exact integralMatrix_mul_of_integralMatrix h2 h1
  have e1 := D.θ_val v p ε a a' h1 ha ha'
  have e2 := D.θ_val v (T.act p ε) ε' a' a'' h2 ha' (by rw [e0]; exact ha'')
  have e3 := D.θ_val v p (ε * ε') a a'' h3 ha ha''
  have hm := D.θ_mul p ε ε' a a' a'' (TorsionFlagValuationIntegrality.chart_gen D v _ a' ha')
  have n1 := D.θ_ne p ε a a' (TorsionFlagValuationIntegrality.chart_gen D v _ a ha) (TorsionFlagValuationIntegrality.chart_gen D v _ a' ha')
  have n2 := D.θ_ne (T.act p ε) ε' a' a'' (TorsionFlagValuationIntegrality.chart_gen D v _ a' ha')
    (by rw [e0]; exact TorsionFlagValuationIntegrality.chart_gen D v _ a'' ha'')
  rw [hm, D.ν_mul v _ _ n1 n2, e1, e2] at e3
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold torsionSetDegree
  exact mul_left_cancel₀ hN (by rw [mul_add]; linarith)

theorem integralMatrix_of_uniformizer_scalar {s : UnitarySimilitudeGroupType B C} {u : Ew k w} (hs : cw ψ s⁻¹ = u • (1 : Matrix (Fin N) (Fin N) (Ew k w)))
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) : IsIntegralLocalMatrix₂ (cw ψ s⁻¹) := fun r t => by
  rw [hs, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · rw [mul_one, hu]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  · simp

theorem torsionSetDegree_ker_uniformizer_eq_one (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) {s : UnitarySimilitudeGroupType B C} {u : Ew k w}
    (hs : cw ψ s⁻¹ = u • (1 : Matrix (Fin N) (Fin N) (Ew k w))) (hu : Valued.v u = WithZero.exp (-1 : ℤ)) :
    torsionSetDegree D v q (kerS ψ s) = 1 := by
  obtain ⟨a, ha⟩ := IntegralTowerCharts.chart D (M.red v q).1
  obtain ⟨a', ha'⟩ := IntegralTowerCharts.chart D (M.red v (T.act q s)).1
  have e1 := D.θ_val v q s a a' (integralMatrix_of_uniformizer_scalar hs hu) ha ha'
  have e2 := D.θ_pi v q s a a' u 1 hs hu ha ha'
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold torsionSetDegree
  rw [e1] at e2
  exact mul_left_cancel₀ hN (by rw [e2]; simp)

theorem fin_sub (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) {s : UnitarySimilitudeGroupType B C} {u : Ew k w}
    (hs : cw ψ s⁻¹ = u • (1 : Matrix (Fin N) (Fin N) (Ew k w))) (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {S : Set (TorsionPointQuotient k w N)} (hS : S ⊆ kerS ψ s) : (S ∩ Function.support (D.val v q)).Finite := by
  have h1 := torsionSetDegree_ker_uniformizer_eq_one D v q hs hu
  have hfin : (kerS ψ s ∩ Function.support (D.val v q)).Finite := by
    by_contra h
    unfold torsionSetDegree at h1
    rw [finsum_mem_eq_zero_of_infinite h] at h1
    exact zero_ne_one h1
  exact hfin.subset (Set.inter_subset_inter_left _ hS)

theorem torsionSetDegree_mono (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) {S S' : Set (TorsionPointQuotient k w N)} (h : S ⊆ S')
    (hf : (S' ∩ Function.support (D.val v q)).Finite) : torsionSetDegree D v q S ≤ torsionSetDegree D v q S' := by
  unfold torsionSetDegree
  rw [show S' = S ∪ (S' \ S) from (Set.union_sdiff_cancel h).symm, finsum_mem_union' Set.disjoint_sdiff_right
    (hf.subset (Set.inter_subset_inter_left _ h)) (hf.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))]
  have h0 : 0 ≤ ∑ᶠ x ∈ S' \ S, D.val v q x := finsum_nonneg fun x => finsum_nonneg fun _ => D.val_nn v q x
  linarith

theorem torsionSetDegree_union_add_inter (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) {S S' : Set (TorsionPointQuotient k w N)}
    (hf : (S ∩ Function.support (D.val v q)).Finite) (hf' : (S' ∩ Function.support (D.val v q)).Finite) :
    torsionSetDegree D v q S + torsionSetDegree D v q S' = torsionSetDegree D v q (S ∪ S') + torsionSetDegree D v q (S ∩ S') := by
  unfold torsionSetDegree
  exact (finsum_mem_union_inter' hf hf').symm

theorem le_of_bij (D : TorsionValuationDeterminantData M) (v : Over k w) (q q' : T.Pt) {S : Set (TorsionPointQuotient k w N)}
    (e : TorsionPointQuotient k w N → TorsionPointQuotient k w N) (he : Set.BijOn e S S) (hle : ∀ x ∈ S, D.val v q x ≤ D.val v q' (e x))
    (hf : (S ∩ Function.support (D.val v q')).Finite) : torsionSetDegree D v q S ≤ torsionSetDegree D v q' S := by
  have hA : (S ∩ Function.support (fun x => D.val v q' (e x))).Finite :=
    Set.Finite.of_finite_image (hf.subset (by
      rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩; exact ⟨he.mapsTo hx, hs⟩)) (he.injOn.mono Set.inter_subset_left)
  have hB : (S ∩ Function.support (D.val v q)).Finite := hA.subset (fun x ⟨hx, hs⟩ => ⟨hx, fun h0 =>
    hs (le_antisymm (h0 ▸ hle x hx) (D.val_nn v q x))⟩)
  unfold torsionSetDegree
  have hb : ∑ᶠ x ∈ S, D.val v q' (e x) = ∑ᶠ x ∈ S, D.val v q' x := finsum_mem_eq_of_bijOn e he (fun x _ => rfl)
  have hC : (S ∩ Function.support (fun x => D.val v q' (e x) - D.val v q x)).Finite :=
    (hA.union hB).subset fun x ⟨hx, hs⟩ => by
      by_contra hc
      simp only [Set.mem_union, Set.mem_inter_iff, Function.mem_support, not_or, not_and, not_not] at hc
      exact hs (by simp [hc.1 hx, hc.2 hx])
  have h1 : ∑ᶠ x ∈ S, D.val v q' (e x) =
      ∑ᶠ x ∈ S, D.val v q x + ∑ᶠ x ∈ S, (D.val v q' (e x) - D.val v q x) := by
    rw [← finsum_mem_add_distrib' hB hC]
    exact finsum_congr fun x => finsum_congr fun _ => by ring
  have h0 : 0 ≤ ∑ᶠ x ∈ S, (D.val v q' (e x) - D.val v q x) :=
    finsum_nonneg fun x => finsum_nonneg fun hx => sub_nonneg.2 (hle x hx)
  linarith

end TorsionDegreeIdentity
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem FrobeniusReducedCount.finite_support_val_torsionFlag (hC : LocalComponentSurjective C ψ) (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) :
    (TorsionFlagSubgroup k w N N ∩ Function.support (D.val v p)).Finite := by
  obtain ⟨δ, c, hδ, hc⟩ := scalar_exists_of_localComponentSurjective hC
  exact TorsionDegreeIdentity.fin_sub D v p hδ hc (IntegralTowerCharts.hf_sub hδ hc N)

theorem FrobeniusReducedCount.cell_line_unit_coordinate (hC : LocalComponentSurjective C ψ) (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) (d : Fin (N - 1) → ℕ)
    (hd : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j) :
    ∃ u : Fin N → Ew k w, M.W v p = Submodule.span (Ew k w) {u} ∧ (∀ l, Valued.v (u l) ≤ 1) ∧
      Valued.v (u (FrobeniusReducedCount.cellIndex₂ d)) = 1 ∧ ∀ l : Fin N, FrobeniusReducedCount.cellIndex₂ d < l → Valued.v (u l) < 1 :=
  FrobeniusReducedCount.exists_connected_line_of_integral_degree D (hfLeP_holds D hC) v p d (FrobeniusReducedCount.finite_support_val_torsionFlag hC D v p) hd

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def FrobeniusReducedCount.diagInvUniformizerFirst (N : ℕ) [NeZero N] (ϖ : Ew k w) : Matrix (Fin N) (Fin N) (Ew k w) :=
  Matrix.diagonal fun i => if i = 0 then ϖ⁻¹ else 1

theorem FrobeniusReducedCount.frob_e0 {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (v : Over k w) (p : T.Pt)
    (hW : M.W v p = Submodule.span (Ew k w) {Pi.single 0 1}) (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1))
    (δ : UnitarySimilitudeGroupType B C) (hδ : AtW w δ) (hδc : cw ψ δ = FrobeniusReducedCount.diagInvUniformizerFirst N ϖ) :
    v.Fr 1 (M.red v p) (M.red v (T.act p (δ * c))) := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h; rw [h, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  set D' : Matrix (Fin N) (Fin N) (Ew k w) := Matrix.diagonal fun i => if i = 0 then ϖ else 1 with hD'
  have h1 : cw ψ δ * D' = 1 := by
    rw [hδc, FrobeniusReducedCount.diagInvUniformizerFirst, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; split_ifs <;> simp [hϖ0]
  have hinv : cw ψ δ⁻¹ = D' := by
    have h2 : D' * cw ψ δ = 1 := mul_eq_one_comm.mp h1
    calc cw ψ δ⁻¹ = (D' * cw ψ δ) * cw ψ δ⁻¹ := by rw [h2, Matrix.one_mul]
      _ = D' := by rw [Matrix.mul_assoc, IntegralTowerCharts.cw_mul_cw_inv, Matrix.mul_one]
  refine M.frob v p δ c 1 hδ ?_ ?_ ?_ (by simpa using hc)
  · intro i j
    rw [hinv, hD']
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]; split_ifs
      · rw [hϖ]; rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)
      · rw [map_one]
    · rw [Matrix.diagonal_apply_ne _ hij, map_zero]; exact zero_le
  · intro y hy
    refine ⟨fun i => if i = 0 then 0 else y i, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [map_zero]; exact zero_le
      · exact hy i
    · rw [hW, hδc, FrobeniusReducedCount.diagInvUniformizerFirst]
      refine Submodule.mem_span_singleton.mpr ⟨ϖ⁻¹ * y 0, ?_⟩
      funext i
      simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
  · rw [hδc, FrobeniusReducedCount.diagInvUniformizerFirst, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin N), if_pos (Finset.mem_univ _),
      map_inv₀, hϖ, Nat.cast_one, ← WithZero.exp_neg, neg_neg]

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def FrobeniusReducedCount.colLine (i : Fin N) (ϖ : Ew k w) (u : Fin N → Ew k w) : Matrix (Fin N) (Fin N) (Ew k w) :=
  (1 : Matrix (Fin N) (Fin N) (Ew k w)).updateCol i (ϖ⁻¹ • u)

theorem FrobeniusReducedCount.colLine_mul {i : Fin N} {ϖ : Ew k w} (hϖ0 : ϖ ≠ 0) {u : Fin N → Ew k w} (hui : u i = 1) :
    FrobeniusReducedCount.colLine i ϖ u * (1 : Matrix (Fin N) (Fin N) (Ew k w)).updateCol i (fun l => if l = i then ϖ else -u l) = 1 := by
  refine Matrix.ext fun r s => ?_
  simp only [FrobeniusReducedCount.colLine, Matrix.mul_apply, Matrix.updateCol_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = i
  · subst hs
    by_cases hr : r = s
    · subst hr
      rw [Finset.sum_eq_single r (fun t _ ht => by simp [ht, Ne.symm ht]) (fun h => absurd (Finset.mem_univ r) h)]
      simp [hui, hϖ0]
    · rw [Fintype.sum_eq_add s r (Ne.symm hr) (fun t ⟨h1, h2⟩ => by simp [h1, Ne.symm h2])]
      simp only [hr, ↓reduceIte, one_mul]
      rw [mul_comm (ϖ⁻¹ * u r), ← mul_assoc, mul_inv_cancel₀ hϖ0, one_mul, add_neg_cancel]
  · simp [hs]

theorem FrobeniusReducedCount.frob_line {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (v : Over k w) (p : T.Pt)
    {u : Fin N → Ew k w} {i : Fin N} (hW : M.W v p = Submodule.span (Ew k w) {u}) (hu : ∀ l, Valued.v (u l) ≤ 1)
    (hui : u i = 1) (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1)) (δ : UnitarySimilitudeGroupType B C) (hδ : AtW w δ)
    (hδc : cw ψ δ = FrobeniusReducedCount.colLine i ϖ u) :
    v.Fr 1 (M.red v p) (M.red v (T.act p (δ * c))) := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h; rw [h, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  set Z' : Matrix (Fin N) (Fin N) (Ew k w) :=
    (1 : Matrix (Fin N) (Fin N) (Ew k w)).updateCol i (fun l => if l = i then ϖ else -u l) with hZ'
  have h1 : cw ψ δ * Z' = 1 := by rw [hδc]; exact FrobeniusReducedCount.colLine_mul hϖ0 hui
  have hinv : cw ψ δ⁻¹ = Z' := by
    have h2 : Z' * cw ψ δ = 1 := mul_eq_one_comm.mp h1
    calc cw ψ δ⁻¹ = (Z' * cw ψ δ) * cw ψ δ⁻¹ := by rw [h2, Matrix.one_mul]
      _ = Z' := by rw [Matrix.mul_assoc, IntegralTowerCharts.cw_mul_cw_inv, Matrix.mul_one]
  refine M.frob v p δ c 1 hδ ?_ ?_ ?_ (by simpa using hc)
  · intro r s
    rw [hinv, hZ', Matrix.updateCol_apply]
    split_ifs with hs hr
    · rw [hϖ, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)
    · rw [Valuation.map_neg]; exact hu r
    · rw [Matrix.one_apply]; split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
  · intro y hy
    refine ⟨Function.update y i 0, fun l => ?_, ?_⟩
    · rw [Function.update_apply]
      split_ifs
      · rw [map_zero]; exact zero_le
      · exact hy l
    · rw [hW, hδc]
      refine Submodule.mem_span_singleton.mpr ⟨ϖ⁻¹ * y i, ?_⟩
      funext l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, FrobeniusReducedCount.colLine,
        Matrix.updateCol_apply, Matrix.one_apply, Function.update_apply]
      by_cases hl : l = i
      · subst hl
        rw [Finset.sum_eq_single l (fun t _ ht => by simp [ht, Ne.symm ht]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [hui]
      · rw [Fintype.sum_eq_add i l (Ne.symm hl) (fun t ⟨h1, h2⟩ => by simp [h1, Ne.symm h2])]
        simp [hl]
        ring
  · rw [hδc, FrobeniusReducedCount.colLine, ← Matrix.cramer_apply, Matrix.cramer_one, Module.End.one_apply, Pi.smul_apply, hui,
      smul_eq_mul, mul_one, map_inv₀, hϖ, Nat.cast_one, ← WithZero.exp_neg, neg_neg]

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem FrobeniusReducedCount.cell_frob (hC : LocalComponentSurjective C ψ) {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (D : TorsionValuationDeterminantData M)
    (v : Over k w) (p : T.Pt) (d : Fin (N - 1) → ℕ)
    (hd : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j) :
    ∃ (u : Fin N → Ew k w) (ϖ : Ew k w) (δ : UnitarySimilitudeGroupType B C), M.W v p = Submodule.span (Ew k w) {u} ∧
      (∀ l, Valued.v (u l) ≤ 1) ∧ u (FrobeniusReducedCount.cellIndex₂ d) = 1 ∧ (∀ l : Fin N, FrobeniusReducedCount.cellIndex₂ d < l → Valued.v (u l) < 1) ∧
      Valued.v ϖ = WithZero.exp (-1) ∧ AtW w δ ∧ cw ψ δ = FrobeniusReducedCount.colLine (FrobeniusReducedCount.cellIndex₂ d) ϖ u ∧
      v.Fr 1 (M.red v p) (M.red v (T.act p (δ * c))) := by
  obtain ⟨u0, hW, hIV, h1, hlt⟩ := FrobeniusReducedCount.cell_line_unit_coordinate hC D v p d hd
  set i := FrobeniusReducedCount.cellIndex₂ d with hi
  have ha0 : u0 i ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  have hva : Valued.v (u0 i)⁻¹ = 1 := by rw [map_inv₀, h1, inv_one]
  set u : Fin N → Ew k w := (u0 i)⁻¹ • u0 with hu
  have hW' : M.W v p = Submodule.span (Ew k w) {u} := by
    rw [hW, hu, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero ha0))]
  have hIV' : ∀ l, Valued.v (u l) ≤ 1 := fun l => by
    rw [hu, Pi.smul_apply, smul_eq_mul, map_mul, hva, one_mul]; exact hIV l
  have hui : u i = 1 := by rw [hu, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha0]
  have hlt' : ∀ l : Fin N, i < l → Valued.v (u l) < 1 := fun l hl => by
    rw [hu, Pi.smul_apply, smul_eq_mul, map_mul, hva, one_mul]; exact hlt l hl
  obtain ⟨t, ht⟩ := FrobeniusReducedCount.exists_exp_one k w
  have ht0 : t ≠ 0 := by intro h; rw [h, map_zero] at ht; exact WithZero.zero_ne_coe ht
  have hϖ : Valued.v t⁻¹ = WithZero.exp (-1) := by rw [map_inv₀, ht, ← WithZero.exp_neg]
  have hm := FrobeniusReducedCount.colLine_mul (inv_ne_zero ht0) hui
  let Y : GL (Fin N) (Ew k w) := ⟨FrobeniusReducedCount.colLine i t⁻¹ u, _, hm, mul_eq_one_comm.mp hm⟩
  obtain ⟨δ, hδ, hδc⟩ := hC Y
  exact ⟨u, t⁻¹, δ, hW', hIV', hui, hlt', hϖ, hδ, hδc,
    FrobeniusReducedCount.frob_line hc v p hW' hIV' hui t⁻¹ hϖ δ hδ hδc⟩

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
open IwahoriModel (Rank)
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura IwahoriModel.IwahoriDoubleCosetMatrices

theorem FrobeniusReducedCount.finite_cosets_in_doubleCosetSet {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (H : Subgroup Γ)
    (hc : IsCompact (H : Set Γ)) (s : Γ) (ho : IsOpen ((H ⊓ H.map (MulAut.conj s).toMonoidHom : Subgroup Γ) : Set Γ)) :
    {q : Γ ⧸ H | q.out ∈ doubleCosetSet H s}.Finite := by
  set H' := (H ⊓ H.map (MulAut.conj s).toMonoidHom).subgroupOf H with hH'
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have hop : IsOpen (H' : Set H) := ho.preimage continuous_subtype_val
  have : Finite (H ⧸ H') := Subgroup.quotient_finite_of_isOpen H' hop
  let f : H ⧸ H' → Γ ⧸ H := Quotient.lift (fun h : H => (((h : Γ) * s : Γ) : Γ ⧸ H)) (by
    intro a b hab
    have h1 : a⁻¹ * b ∈ H' := QuotientGroup.leftRel_apply.mp hab
    rw [hH', Subgroup.mem_subgroupOf] at h1
    obtain ⟨-, y, hy, hye⟩ := h1
    show (((a : Γ) * s : Γ) : Γ ⧸ H) = (((b : Γ) * s : Γ) : Γ ⧸ H)
    rw [QuotientGroup.eq]
    have e : ((a : Γ) * s)⁻¹ * ((b : Γ) * s) = y := by
      have hye' : s * y * s⁻¹ = (a : Γ)⁻¹ * b := by
        simpa [MulAut.conj_apply] using hye
      calc ((a : Γ) * s)⁻¹ * ((b : Γ) * s) = s⁻¹ * ((a : Γ)⁻¹ * b) * s := by group
        _ = y := by rw [← hye']; group
    rw [e]; exact hy)
  refine (Set.finite_range f).subset ?_
  rintro q ⟨h₁, h1m, h₂, h2m, e⟩
  refine ⟨((⟨h₁, h1m⟩ : H) : H ⧸ H'), ?_⟩
  show (((h₁ : Γ) * s : Γ) : Γ ⧸ H) = q
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [QuotientGroup.eq]
  have : (h₁ * s)⁻¹ * q.out = h₂ := by rw [e]; group
  rw [this]; exact h2m

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem FrobeniusReducedCount.ufFin (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) : HeckeFunctionFiniteSupport (E₀ := E₀) (T := T) (K := K) (ψ := ψ) KI c := by
  intro hS j b
  obtain ⟨⟨-, hK, hI, hLv, hC⟩, hcz⟩ := hS
  have hc : ∀ h, c * h = h * c := by
    intro h
    obtain ⟨z, hz, -⟩ := hcz
    apply Subtype.ext; apply Units.ext
    show (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
    rw [hz]; exact cen z _
  by_cases hex : ∃ ϖ : Ew k w, Valued.v ϖ = WithZero.exp (-1 : ℤ)
  swap
  · have hU0 : ∀ x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j b x = 0 := by
      intro x
      unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW
      rw [ite_eq_right_iff]; intro _
      exact Set.indicator_of_notMem (fun h => by obtain ⟨-, -, -, -, ϖ, hϖ, -⟩ := h; exact hex ⟨ϖ, hϖ⟩) _
    refine Set.Finite.subset Set.finite_empty fun δ hδ => hδ (hU0 _)
  obtain ⟨ϖ, hv⟩ := hex
  have hϖ : ϖ ≠ 0 := fun h => by rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  set s := iota ψ hC (cocharacterGL ϖ hϖ j) * c ^ (if b then 1 else 0)
  have : FiniteDimensional k B := fd_of_spl ψ
  have := UnitarySimilitudeShimura.ShimuraTowerCohomology.isTopologicalGroup_unitarySimilitude (B := B) (C := C)
  refine (FrobeniusReducedCount.finite_cosets_in_doubleCosetSet KI hLv.1.2.1 s (hLv.2 s).1).subset fun δ hδ => ?_
  have h1 : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j b δ.out ≠ 0 := hδ
  rw [uf_eq_indicator_doubleCoset ψ hK hI hC ϖ hv hϖ c hc j b] at h1
  by_contra hn
  exact h1 (if_neg hn)
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem FrobeniusReducedCount.red_integralPoint_eq_of_reduction_eq {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (q q' : T.Pt)
    (h : spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v q).1 = spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v q').1) :
    (b.ptI q).red = (b.ptI q').red := by
  apply Subtype.ext
  apply b.e_isPullback.hom_ext
  · change (spectrumMap₂ (IsLocalRing.residue _) ≫ (b.ptI q).1) ≫ b.e = (spectrumMap₂ (IsLocalRing.residue _) ≫ (b.ptI q').1) ≫ b.e
    rw [Category.assoc, Category.assoc, b.ptI_e, b.ptI_e]; exact h
  · change (spectrumMap₂ (IsLocalRing.residue _) ≫ (b.ptI q).1) ≫ b.X.f = (spectrumMap₂ (IsLocalRing.residue _) ≫ (b.ptI q').1) ≫ b.X.f
    rw [Category.assoc, Category.assoc, (b.ptI q).2, (b.ptI q').2]

theorem FrobeniusReducedCount.open_inf {KI K : Subgroup (UnitarySimilitudeGroupType B C)} (hLv : IwahoriConjugatesAreLevels K KI) (S : Finset (UnitarySimilitudeGroupType B C ⧸ KI)) :
    IsOpen (((S.inf fun δ => KI ⊓ KI.map (MulAut.conj δ.out).toMonoidHom) ⊓ KI : Subgroup (UnitarySimilitudeGroupType B C)) :
      Set (UnitarySimilitudeGroupType B C)) := by
  rw [Subgroup.coe_inf]
  refine IsOpen.inter ?_ hLv.1.1
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.inf_insert, Subgroup.coe_inf]; exact ((hLv.2 a.out).1).inter ih

theorem FrobeniusReducedCount.wd_all {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (hT : T.sm K) (hLv : IwahoriConjugatesAreLevels K KI)
    (hKI : KI ≤ K) (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C) (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X) (hU : ActsByHeckeFunctions b c U)
    (g : Fin (N + 1) × Bool) (L : Set b.X.M) (y y₂ : b.X.Pt) (he : y.red = y₂.red) :
    FrobeniusReducedCount.redCnt (U g) L y = FrobeniusReducedCount.redCnt (U g) L y₂ := by
  obtain ⟨p, rfl⟩ := b.ptI_surj y
  obtain ⟨p₂, rfl⟩ := b.ptI_surj y₂
  have hrd : spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v p).1 = spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v p₂).1 := by
    have h := congrArg (fun x : b.X.SpecialFibrePoints₂ => x.1 ≫ b.e) he
    simpa only [NearbyCycles.IntegralModel₂.Pt.red, Category.assoc, b.ptI_e] using h
  have hsupp : ∀ q : T.Pt, (Function.support fun δ : UnitarySimilitudeGroupType B C ⧸ KI =>
      EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act q δ.out)).red (1 : ℤ)) =
      Function.support fun δ : UnitarySimilitudeGroupType B C ⧸ KI => EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out := by
    intro q; ext δ
    simp only [Function.mem_support, ne_eq, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_zero]
  by_cases hS : (Function.support fun δ : UnitarySimilitudeGroupType B C ⧸ KI => EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out).Finite
  · obtain ⟨J, hJle, hJsm, hJn⟩ := T.small_cofinal K _ hT (FrobeniusReducedCount.open_inf hLv hS.toFinset)
    have hJK : J ≤ K := le_trans hJle inf_le_left
    have hJKI : J ≤ KI := le_trans hJle (le_trans inf_le_right inf_le_right)
    have hConj_mem_iwahoriUnits : ∀ δ ∈ hS.toFinset, ∀ x ∈ J, δ.out⁻¹ * x * δ.out ∈ KI := by
      intro δ hδ x hx
      have h1 := (inf_le_left : _ ⊓ KI ≤ _) ((inf_le_right : K ⊓ _ ≤ _) (hJle hx))
      have h2 := (Finset.inf_le hδ : hS.toFinset.inf (fun δ => KI ⊓ KI.map (MulAut.conj δ.out).toMonoidHom) ≤ _) h1
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 (Subgroup.mem_inf.1 h2).2
      simpa [MulAut.conj_apply, mul_assoc] using hy
    have hJLv : IsOpenCompactConjugateInto K J := ⟨(T.small_isOpen_isCompact J hJsm).1, (T.small_isOpen_isCompact J hJsm).2, 1, fun a ha => by simpa using hJK ha⟩
    have h3 : ∀ a ∈ J, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI := fun a ha => by simpa using hJKI ha
    have hz : (spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt J v p).1) ≫ Z.f J = spectrumMap₂ v.toRes := by
      rw [Category.assoc, (Z.pt J v p).2]
      show Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    obtain ⟨a, ha, hza⟩ := Z.orb J KI hJLv hLv.1 h3 v (fun a ha x hx => hJn a (hKI ha) x hx)
      ⟨_, hz⟩ p₂ (by
        show (spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt J v p).1) ≫ Z.τ 1 J KI hJLv hLv.1 h3 = _
        rw [Category.assoc, Z.pt_τ, T.act_one]; exact hrd)
    have hza' : spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt J v p).1 =
        spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt J v (T.act p₂ a)).1 := hza
    have key : ∀ δ ∈ hS.toFinset, (b.ptI (T.act p δ.out)).red = (b.ptI (T.act (T.act p₂ a) δ.out)).red := by
      intro δ hδ
      apply FrobeniusReducedCount.red_integralPoint_eq_of_reduction_eq
      have hc := hConj_mem_iwahoriUnits δ hδ
      rw [← Z.pt_τ δ.out J KI hJLv hLv.1 hc v p, ← Z.pt_τ δ.out J KI hJLv hLv.1 hc v (T.act p₂ a),
        ← Category.assoc, ← Category.assoc, hza']
    have hp₂ : b.ptI (T.act p₂ a) = b.ptI p₂ := ((b.ptI_eq p₂ _).2 ⟨a, ha, rfl⟩).symm
    rw [← hp₂, FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU, FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU]
    congr 1
    apply finsum_congr; intro δ
    by_cases hδ : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out = 0
    · rw [hδ, zero_smul, zero_smul]
    · rw [key δ (hS.mem_toFinset.2 hδ)]
  · have h0 : ∀ q : T.Pt, ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI,
        EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act q δ.out)).red (1 : ℤ) = 0 :=
      fun q => finsum_of_infinite_support (by rw [hsupp q]; exact hS)
    rw [FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU, FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU, h0, h0]
end IwahoriModel.IwahoriLevelModel₂
end
end
