import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.ResultantBezout
section
open NumberField MvPolynomial
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open NormFunctor (mkT Cmn)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TruncatedReductionLemmas
variable {l : ℕ} [Fact l.Prime] {E' : Cf l}

theorem truncationReduction_mk₄ {K K' : ℕ} (h : K' ≤ K) (o : OE E') : truncationReduction₂ E' h (mkT E' K o) = mkT E' K' o := by
  simp [truncationReduction₂, mkT]

theorem common_truncationReduction_comp {K K₁ K' : ℕ} (h₁ : K₁ ≤ K) (h : K' ≤ K₁) (u : Trc E' K) :
    Cmn u (truncationReduction₂ E' h (truncationReduction₂ E' h₁ u)) := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact ⟨o, rfl, by rw [show (Ideal.Quotient.mk _ o : Trc E' K) = mkT E' K o from rfl, truncationReduction_mk₄, truncationReduction_mk₄]⟩

theorem common_truncation_neg {K K' : ℕ} {u : Trc E' K} {v : Trc E' K'} (c : Cmn u v) : Cmn (-u) (-v) := by
  obtain ⟨o, h1, h2⟩ := c
  exact ⟨-o, by rw [map_neg, h1], by rw [map_neg, h2]⟩

theorem pow_l_zero (K : ℕ) : ((l : Trc E' K)) ^ K = 0 := by
  have : ((l : OE E') ^ K) ∈ Ideal.span {((l : OE E') ^ K)} := Ideal.subset_span rfl
  have h2 : Ideal.Quotient.mk (Ideal.span {((l : OE E') ^ K)}) ((l : OE E') ^ K) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 this
  rw [map_pow, map_natCast] at h2
  exact h2

theorem cast_one_of_dvd {K k N : ℕ} (hk : K ≤ k) (hN : 1 ≤ N) (hd : l ^ k ∣ N - 1) : ((N : ℕ) : Trc E' K) = 1 := by
  obtain ⟨c, hc⟩ := hd
  have : N = 1 + l ^ K * (l ^ (k - K) * c) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]; omega
  rw [this]; push_cast; rw [pow_l_zero]; simp

theorem hpoly_coeff {R : Type} [CommRing R] (m N : ℕ) (t : ℕ → R) {k : ℕ} (hk : k ≤ m) :
    (UnitarySimilitudeShimura.hpoly m N t).coeff (m - k) = (-1) ^ k * (N : R) ^ (k * (k - 1) / 2) * t k := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    rw [Polynomial.coeff_monomial]
    have : m - j ≠ m - k := by
      have := Finset.mem_range.1 hj; omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem coeff_sum_C_mul_X_pow_sub {R : Type} [CommRing R] (m : ℕ) (c : Fin (m + 1) → R) {k : ℕ} (hk : k ≤ m) :
    (∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (m - (j : ℕ))).coeff (m - k) = c ⟨k, by omega⟩ := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨k, by omega⟩]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have : m - k ≠ m - (j : ℕ) := by
      intro e; apply hne; ext; have := j.isLt; simp only; omega
    simp [this]
  · simp

end TruncatedReductionLemmas
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeVariableInjection
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ}
  {D : WeightedPointData L l m a δ₀} {q : ℕ} {E' : Cf l} {K : ℕ}

theorem tY_inj_eq_X_inl (V : WeightedPointLevelData D q) (i : V.Y.I) :
    tY V.Y (V.Y.inj i).1.1 ((V.Y.inj i).2.val + 1) = X (Sum.inl i) := by
  have hex : ∃ a, ((V.Y.inj a).1 : Pl L) = (V.Y.inj i).1.1 ∧ (V.Y.inj a).2.val + 1 = (V.Y.inj i).2.val + 1 := ⟨i, rfl, rfl⟩
  unfold tY
  rw [if_neg (by omega), dif_pos hex]
  congr 2
  obtain ⟨h1, h2⟩ := hex.choose_spec
  apply V.tw.inj
  exact Prod.ext (Subtype.ext h1) (Fin.ext (by omega))

theorem evaluation_at_point (V : WeightedPointLevelData D q) (S₁ : Finset (Pl L)) (x : V.Y.T₁ →+* Trc E' K) {w : Pl L} {k : ℕ}
    (hw : w ∉ S₁) (hc : cP w ≠ w) (h1 : 1 ≤ k) (hk : k ≤ m) :
    xv (yP V S₁ x) w true k = x (tY V.Y w k) := by
  unfold xv
  rw [if_neg (by omega), dif_pos ⟨hw, hc, hk⟩]
  simp [yP, extendHeckePoint]

theorem absNorm_conjPlace_eq_one_truncation (V : WeightedPointLevelData D q) (hK : K ≤ V.b) (j : Fin q) :
    ((Ideal.absNorm (cP (V.Y.w j)).asIdeal : ℕ) : Trc E' K) = 1 := by
  apply TruncatedReductionLemmas.cast_one_of_dvd (k := V.n + 2) (by have := V.le; omega)
  · apply Nat.one_le_iff_ne_zero.2
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact (cP (V.Y.w j)).ne_bot
  · exact (V.spl j).2.2.2

end HeckeVariableInjection
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MaximalIdealOverPlace

theorem maximalIdealLiesOverPlace_holds : UnramifiedConjugateStatements.MaximalIdealLiesOverPlace := by
  intro L _ l P hP hl
  have hov : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt L P hP).v P := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ P).2 ⟨hP, rfl⟩
  refine ⟨(PolarisedDeformation.pt L P hP).v, ?_, hov⟩
  have hu : ((l : ℕ) : 𝓞 L) ∈ P.under (𝓞 L) := Ideal.mem_comap.2 (by rw [map_natCast]; exact hl)
  have e : P.under (𝓞 L) = (PolarisedDeformation.pt L P hP).v.asIdeal := hov.2
  show ((l : ℕ) : 𝓞 L) ∈ (PolarisedDeformation.pt L P hP).v.asIdeal
  rw [← e]
  exact hu

end MaximalIdealOverPlace
end WeightedShifting
end
end
section

open Polynomial
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)

noncomputable section
namespace WeightedShifting
namespace MonicNormBezout

variable {p : ℕ} [Fact p.Prime]

theorem norm_eval_monic (A : Polynomial (AutomorphyLiftingStatement.Ql p)) (hA : A.Monic) (x : AutomorphyLiftingStatement.Ql p) :
    ‖A.eval x‖ = (A.roots.map (fun α => ‖x - α‖)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits A).eq_prod_roots_of_monic hA]
  rw [eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  induction A.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, ih]

theorem one_le_prod_of {s : Multiset ℝ} (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem norm_le_one (x : AutomorphyLiftingStatement.Ol p) : ‖(x : AutomorphyLiftingStatement.Ql p)‖ ≤ 1 := by
  have h := x.2
  rwa [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one] at h

theorem mem_of_norm_le_one (x : AutomorphyLiftingStatement.Ql p) (h : ‖x‖ ≤ 1) : x ∈ AutomorphyLiftingStatement.Ol p := by
  rwa [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

theorem eval_small (m : ℕ) (E' : Cf p) (A : Polynomial (AutomorphyLiftingStatement.Ql p)) (t : Fin m → OE E') (hm : 0 < m) (hmon : A.Monic)
    (hdeg : A.natDegree = m)
    (hclose : ∀ k : Fin m, ‖((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) ((k : ℕ) + 1) : OE E') : AutomorphyLiftingStatement.Ql p) -
      (-1) ^ ((k : ℕ) + 1) * A.coeff (m - ((k : ℕ) + 1))‖ < 1) (s : Fin m) :
    ‖A.eval ((t s : OE E') : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  set u : Fin m → AutomorphyLiftingStatement.Ql p := fun s => ((t s : OE E') : AutomorphyLiftingStatement.Ql p) with hu
  set P : Polynomial (AutomorphyLiftingStatement.Ql p) := ∏ s, (X - C (u s)) with hP
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  have hesy : ∀ j, ((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) j : OE E') : AutomorphyLiftingStatement.Ql p) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ S, u i := by
    intro j; simp [NormFunctor.elementarySymmetricValue, u]
  have hPc : ∀ k ≤ m, P.coeff k = (-1) ^ (m - k) * ((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) (m - k) : OE E') : AutomorphyLiftingStatement.Ql p) := by
    intro k hk
    have := Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin m)).val.map u) (k := k) (by simpa using hk)
    rw [Multiset.map_map] at this
    rw [hesy, hP, Finset.prod_eq_multiset_prod, ← Finset.esymm_map_val]
    simpa [Function.comp_def] using this
  have hP0 : P.eval (u s) = 0 := by
    rw [hP, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)
  have hPd : P.natDegree = m := by rw [hP, natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hdeg' : (A - P).natDegree < m + 1 :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (by rw [hdeg, hPd, max_self]; omega)
  have hev : A.eval (u s) = ∑ i ∈ Finset.range m, (A - P).coeff i * u s ^ i := by
    have h1 : A.eval (u s) = (A - P).eval (u s) := by rw [eval_sub, hP0, sub_zero]
    rw [h1, eval_eq_sum_range' hdeg', Finset.sum_range_succ, coeff_sub, hPc m le_rfl]
    have hAm : A.coeff m = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
    simp [hAm, NormFunctor.elementarySymmetricValue]
  rw [hev]
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.2 hm.ne') (fun i => (A - P).coeff i * u s ^ i)
  refine lt_of_le_of_lt hle ?_
  have him : i < m := Finset.mem_range.1 hi
  have hus : ‖u s‖ ≤ 1 := norm_le_one ⟨u s, (Subring.mem_inf.1 (t s).2).2⟩
  rw [norm_mul, norm_pow]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hus)) ?_
  set k : Fin m := ⟨m - i - 1, by omega⟩ with hk
  have hk1 : (k : ℕ) + 1 = m - i := by simp [hk]; omega
  have hk2 : m - ((k : ℕ) + 1) = i := by rw [hk1]; omega
  have hc := hclose k
  rw [hk2, hk1] at hc
  rw [coeff_sub, hPc i him.le]
  set e := ((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) (m - i) : OE E') : AutomorphyLiftingStatement.Ql p)
  have hsq : ((-1 : AutomorphyLiftingStatement.Ql p) ^ (m - i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have heq : A.coeff i - (-1) ^ (m - i) * e = -(-1) ^ (m - i) * (e - (-1) ^ (m - i) * A.coeff i) := by
    linear_combination (-(A.coeff i)) * hsq
  rw [heq, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hc



theorem norm_p_lt_one : ‖(p : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  have h : (algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (p : ℚ_[p])) = (p : AutomorphyLiftingStatement.Ql p) := map_natCast _ _
  have h2 := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [← h]
  exact lt_of_eq_of_lt h2 Padic.norm_p_lt_one

theorem norm_of_isUnit (x : AutomorphyLiftingStatement.Ol p) (h : IsUnit x) : ‖(x : AutomorphyLiftingStatement.Ql p)‖ = 1 := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) * ((u⁻¹ : (AutomorphyLiftingStatement.Ol p)ˣ) : AutomorphyLiftingStatement.Ol p) = 1 := by
    rw [← Subring.coe_mul, u.mul_inv]; rfl
  have e2 := congrArg norm e
  rw [norm_mul, norm_one] at e2
  have h1 := norm_le_one (u : AutomorphyLiftingStatement.Ol p)
  have h2 := norm_le_one ((u⁻¹ : (AutomorphyLiftingStatement.Ol p)ˣ) : AutomorphyLiftingStatement.Ol p)
  have h3 := norm_nonneg ((u : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)
  have h4 := norm_nonneg (((u⁻¹ : (AutomorphyLiftingStatement.Ol p)ˣ) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)
  nlinarith

theorem isUnit_of_norm (x : AutomorphyLiftingStatement.Ol p) (h : ‖(x : AutomorphyLiftingStatement.Ql p)‖ = 1) : IsUnit x := by
  have hx : (x : AutomorphyLiftingStatement.Ql p) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hy : (x : AutomorphyLiftingStatement.Ql p)⁻¹ ∈ AutomorphyLiftingStatement.Ol p := mem_of_norm_le_one _ (by rw [norm_inv, h, inv_one])
  have e : x * ⟨_, hy⟩ = 1 := Subtype.ext (show (x : AutomorphyLiftingStatement.Ql p) * (x : AutomorphyLiftingStatement.Ql p)⁻¹ = 1 from mul_inv_cancel₀ hx)
  exact IsUnit.of_mul_eq_one _ e

theorem residue_eq_of_norm (a b : AutomorphyLiftingStatement.Ol p) (h : ‖(a : AutomorphyLiftingStatement.Ql p) - b‖ ≤ ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ 1) :
    IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) a = IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) b := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 := norm_of_isUnit _ hu
  have e : ((a - b : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) = (a : AutomorphyLiftingStatement.Ql p) - b := rfl
  rw [e] at h1
  have h2 := norm_p_lt_one (p := p)
  rw [pow_one] at h
  linarith

def inc (E' : Cf p) : OE E' →+* AutomorphyLiftingStatement.Ol p := Subring.inclusion (T := (AutomorphyLiftingStatement.Ol p).toSubring) inf_le_right

theorem eval_unit {m : ℕ} (E' : Cf p) (N : Matrix (Fin m) (Fin m) (AutomorphyLiftingStatement.Ol p)) (t : OE E')
    (hroot : ∀ β, (N.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p))).charpoly.IsRoot β → ‖((t : OE E') : AutomorphyLiftingStatement.Ql p) - β‖ = 1) :
    IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) (N.charpoly.eval (inc E' t)) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  apply isUnit_of_norm
  have key : ((N.charpoly.eval (inc E' t) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) =
      (N.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p))).charpoly.eval ((t : OE E') : AutomorphyLiftingStatement.Ql p) := by
    rw [Matrix.charpoly_map, eval_map]
    exact (eval₂_at_apply (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) (inc E' t)).symm
  rw [key, norm_eval_monic _ (Matrix.charpoly_monic _)]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
  exact hroot β (isRoot_of_mem_roots hβ)




theorem bez : DisjointRootsBezoutOne := by
  intro m F p _ K E' R ρ t g hK hg hnear hroot
  choose o ho hcg using hnear g hg
  set M : Matrix (Fin m) (Fin m) (OE E') := Matrix.of o with hM
  set N : Matrix (Fin m) (Fin m) (AutomorphyLiftingStatement.Ol p) := (R g).val with hN
  set f₀ : Polynomial (OE E') := ∏ s, (X - C (t s)) with hf₀
  have hf₀d : f₀.natDegree = m := by rw [hf₀, natDegree_finsetProd_X_sub_C_eq_card]; simp
  have hg₀d : M.charpoly.natDegree = m := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfT : f₀.map (NormFunctor.mkT E' K) = ∏ s, (X - C (NormFunctor.mkT E' K (t s))) := by simp [hf₀, Polynomial.map_prod]
  have hgT : M.charpoly.map (NormFunctor.mkT E' K) = (ρ g).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j; exact ho i j
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact ⟨1, 0, by simp⟩
  set φ : OE E' →+* IsLocalRing.ResidueField (AutomorphyLiftingStatement.Ol p) := (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)).comp (inc E') with hφ
  have hunit : IsUnit (Polynomial.resultant f₀ M.charpoly m m) := by
    set r₀ := Polynomial.resultant f₀ M.charpoly m m with hr₀
    have hres : IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) (inc E' r₀) ≠ 0 := by
      have e1 : IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) (inc E' r₀) = φ r₀ := rfl
      rw [e1, hr₀, ← resultant_map_map]
      have hfm : f₀.map φ = ∏ s, (X - C (φ (t s))) := by simp [hf₀, Polynomial.map_prod]
      have hgm : M.charpoly.map φ = (N.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p))).charpoly := by
        rw [← Matrix.charpoly_map]; congr 1; ext i j
        exact residue_eq_of_norm _ _ (hcg i j)
      rw [hfm, hgm]
      set G := (N.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p))).charpoly with hG
      have hGd : G.natDegree ≤ m := by rw [hG, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hdeg : (∏ s, (X - C (φ (t s)))).natDegree = m := by
        rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
      have hp := resultant_prod_left Finset.univ (fun s => X - C (φ (t s))) G m (by simp) hGd
      rw [hdeg] at hp
      rw [hp, Finset.prod_ne_zero_iff]
      intro s _
      have h1 := resultant_X_sub_C_pow_left (φ (t s)) G 1 m hGd
      rw [pow_one, pow_one] at h1
      rw [natDegree_X_sub_C, h1, hG, Matrix.charpoly_map, eval_map]
      have h2 := eval₂_at_apply (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)) (p := N.charpoly) (inc E' (t s))
      rw [show φ (t s) = IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) (inc E' (t s)) from rfl, h2]
      exact eval_unit E' N (t s) (hroot s)
    have h1 : 1 ≤ ‖((r₀ : OE E') : AutomorphyLiftingStatement.Ql p)‖ :=
      le_of_eq (norm_of_isUnit _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hres)).symm
    obtain ⟨u, hu⟩ := ResultantBezoutIdentity.dvd_of_norm E' 0 r₀ (by rwa [pow_zero])
    exact IsUnit.of_mul_eq_one u (by rw [← hu, pow_zero])
  obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (f₀.map (NormFunctor.mkT E' K)) (M.charpoly.map (NormFunctor.mkT E' K))
    (m := m) (n := m) (natDegree_map_le.trans hf₀d.le) (natDegree_map_le.trans hg₀d.le) (Or.inl hm.ne')
  rw [resultant_map_map, hfT, hgT] at e
  obtain ⟨u, hu⟩ := hunit.map (NormFunctor.mkT E' K)
  rw [← hu] at e
  have hc : C (↑u⁻¹ : Trc E' K) * C (↑u : Trc E' K) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  exact ⟨C (↑u⁻¹ : Trc E' K) * a, C (↑u⁻¹ : Trc E' K) * b, by linear_combination C (↑u⁻¹ : Trc E' K) * e + hc⟩

end MonicNormBezout
end WeightedShifting
end
end
section

open Polynomial

noncomputable section
namespace WeightedShifting

theorem rootNear_holds : RootNear := by
  intro p _ m E' A t hm hmon hdeg hcoef hclose s
  by_contra hcon
  push Not at hcon
  have h1 : 1 ≤ ‖A.eval ((t s : LocalLiftingRing.OE E') : AutomorphyLiftingStatement.Ql p)‖ := by
    rw [MonicNormBezout.norm_eval_monic A hmon]
    apply MonicNormBezout.one_le_prod_of
    intro y hy
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hy
    exact hcon α (isRoot_of_mem_roots hα)
  have h2 := MonicNormBezout.eval_small m E' A t hm hmon hdeg hclose s
  linarith

theorem disjointRootsBezoutOne_holds : DisjointRootsBezoutOne := MonicNormBezout.bez

end WeightedShifting

end
end
