import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PadicLogarithm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]
def UnifOf (H : Subgroup (Γ p)) (ϖ : Qp p) : Prop := (∀ h ∈ H, h ϖ = ϖ) ∧ ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧
  ∀ x : Qp p, (∀ h ∈ H, h x = x) → ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖
namespace T
variable (p)
def DeepNormsInOpenSubgroup : Prop := ∀ (H : Subgroup (Γ p)) (n r : ℕ), IsOpen (H : Set (Γ p)) → 0 < n →
  ∃ H₁ ≤ H, IsOpen (H₁ : Set (Γ p)) ∧ ∀ H' ≤ H₁, IsOpen (H' : Set (Γ p)) → ∀ (T : Finset (Γ p)) (x : Qp p),
    (∀ t ∈ T, t ∈ H) → (∀ g ∈ H, ∃! t, t ∈ T ∧ t⁻¹ * g ∈ H') → (∀ h ∈ H', h x = x) → x ≠ 0 →
    ∃ y z : Qp p, (∀ h ∈ H, h y = y ∧ h z = z) ∧ ‖z - 1‖ ≤ ‖(p : Qp p)‖ ^ r ∧ ∏ t ∈ T, t x = y ^ n * z
def FrobeniusValueCongruenceDeepField : Prop := ∀ (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (b : Qp p) (e : Γ p → ℤ) (c : ℕ),
  IsOpen (H : Set (Γ p)) → IsIntegralCrystallineCharacter H ψ b e → (∀ δ, ∀ s ∈ H, e (δ * s) = e δ) →
  ∃ H₁ ≤ H, IsOpen (H₁ : Set (Γ p)) ∧ ∀ H' ≤ H₁, IsOpen (H' : Set (Γ p)) → ∀ (f : ℕ) (T : Finset (Γ p)) (ϖ : Qp p),
    PeriodModule.RDx H' f → (∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H' δ δ') → UnifOf H' ϖ →
    ‖b ^ f / ∏ δ ∈ T, δ ϖ ^ e δ - 1‖ ≤ ‖(p : Qp p)‖ ^ c
end T
end SemistableCompatibility
end
end
section

open PadicHodge IsLocalRing
open scoped Classical

noncomputable section
namespace SemistableCompatibility.ResidueFieldCardinality
variable {p : ℕ} [Fact p.Prime]

theorem card_res : Nat.card (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) = p :=
  (Nat.card_congr (PadicInt.residueField (p := p)).toEquiv).trans (Nat.card_zmod p)

set_option synthInstance.maxHeartbeats 200000 in
theorem card_mod_p (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    Nat.card (OE E ⧸ (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (OE E))) = p ^ Module.finrank ℚ_[p] E := by
  have hq := IsLocalRing.finrank_quotient_map (R := ℤ_[p]) (S := OE E)
  rw [PhiModuleTheory.X.UnitGroupBall.finrank_integers_eq_finrank] at hq
  have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := Nat.finite_of_card_ne_zero (by rw [card_res]; exact (Fact.out : p.Prime).ne_zero)
  let _ := Ideal.Quotient.field (maximalIdeal ℤ_[p])
  have : Module.Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (OE E ⧸ (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (OE E))) :=
    Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
  rw [Module.natCard_eq_pow_finrank (K := ℤ_[p] ⧸ maximalIdeal ℤ_[p]), card_res, hq]

theorem map_max (E : PadicCoeffField p) :
    (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] (OE E)) = Ideal.span {(p : OE E)} := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]

theorem card_res_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)}
    (hE : ∀ x : Qp p, x ∈ E ↔ ∀ h ∈ H, h x = x) {f f' : ℕ} (hf : PeriodModule.RDx H f)
    (hc : Nat.card (OE E ⧸ maximalIdeal (OE E)) = p ^ f') : f' = f := by
  let M := maximalIdeal (OE E)
  let _ := Ideal.Quotient.field M
  have hfin : Finite (OE E ⧸ M) := Nat.finite_of_card_ne_zero (by
    rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite (OE E ⧸ M)
  have hcard : Fintype.card (OE E ⧸ M) = p ^ f' := by rw [Fintype.card_eq_nat_card, hc]
  have f'0 : 0 < f' := by
    rcases Nat.eq_zero_or_pos f' with h | h
    · have := Fintype.one_lt_card (α := OE E ⧸ M)
      rw [hcard, h, pow_zero] at this
      exact absurd this (lt_irrefl 1)
    · exact h
  have mem : ∀ x : Qp p, (∀ h ∈ H, h x = x) → ‖x‖ ≤ 1 → ∃ o : OE E, (o : Qp p) = x := fun x hx h1 =>
    ⟨⟨x, (hE x).2 hx, h1⟩, rfl⟩
  have rd' : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f' := ⟨f'0, fun x hx h1 => by
    obtain ⟨o, rfl⟩ := mem x hx h1
    have e : Ideal.Quotient.mk M (o ^ p ^ f' - o) = 0 := by
      rw [map_sub, map_pow, ← hcard, FiniteField.pow_card, sub_self]
    have := TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 (Ideal.Quotient.eq_zero_iff_mem.1 e)
    simpa using this⟩
  have le1 : f ≤ f' := Nat.le_of_dvd f'0 (hf.2 f' rd')
  have q1 : 1 < p ^ f := Nat.one_lt_pow hf.1.1.ne' (Fact.out : p.Prime).one_lt
  let P : Polynomial (OE E ⧸ M) := Polynomial.X ^ p ^ f - Polynomial.X
  have P0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ q1
  have sub : (Finset.univ : Finset (OE E ⧸ M)) ⊆ P.roots.toFinset := fun a _ => by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Multiset.mem_toFinset, Polynomial.mem_roots P0, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    refine TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.2 ?_
    have := hf.1.2 (o : Qp p) ((hE _).1 o.2.1) o.2.2
    simpa using this
  have c1 := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rw [Finset.card_univ, hcard, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact q1), Polynomial.natDegree_X_pow] at c1
  have := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 c1
  omega

theorem unif_abs {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) {ϖ : Qp p}
    (hϖ : SemistableCompatibility.UnifOf H ϖ) :
    ‖ϖ‖ ^ Module.finrank ℚ_[p] (IntermediateField.fixedField H) = ‖(p : Qp p)‖ ^ f := by
  set E : PadicCoeffField p := IntermediateField.fixedField H with hEdef
  have := PadicHodge.fin_fixed H hH
  have hE : ∀ x : Qp p, x ∈ E ↔ ∀ h ∈ H, h x = x := fun x => by
    rw [hEdef, IntermediateField.mem_fixedField_iff]
  obtain ⟨fx, h0, h1, hmax⟩ := hϖ
  let ϖo : OE E := ⟨ϖ, (hE ϖ).2 fx, h1.le⟩
  have hM : maximalIdeal (OE E) = Ideal.span {ϖo} := by
    ext o
    rw [TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂, Ideal.mem_span_singleton]
    refine ⟨fun a => TameTaylorWilesSystems.FB.dvd_of_norm_le_integers E (hmax o ((hE o).1 o.2.1) a), fun ⟨c, hc⟩ => ?_⟩
    rw [hc]
    change ‖ϖ * (c : Qp p)‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) c.2.2) h1
  have hd : ∀ x ∈ E, ‖x‖ < 1 → ∃ y ∈ E, ‖y‖ ≤ 1 ∧ x = ϖ * y := fun x hx hx1 => by
    obtain ⟨c, hc⟩ := TameTaylorWilesSystems.FB.dvd_of_norm_le_integers E (a := ϖo) (b := ⟨x, hx, hx1.le⟩) (hmax x ((hE x).1 hx) hx1)
    exact ⟨c, c.2.1, c.2.2, congrArg Subtype.val hc⟩
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := PeriodModule.UniformizerPowerApproximation.exists_norm_eq_uniformiser_zpow h0 h1 hd (E := E) (natCast_mem E p) hp0
  have n0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  have k0 : 0 < k := by
    by_contra hk0
    have : 1 ≤ ‖ϖ‖ ^ k := one_le_zpow_of_nonpos₀ n0 h1.le (not_lt.1 hk0)
    rw [← hk] at this
    have hp1 : ‖(p : Qp p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
    exact absurd this (not_le.2 hp1)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  rw [zpow_natCast] at hk
  have assoc : Associated (p : OE E) (ϖo ^ e) := by
    refine associated_of_dvd_dvd (TameTaylorWilesSystems.FB.dvd_of_norm_le_integers E ?_) (TameTaylorWilesSystems.FB.dvd_of_norm_le_integers E ?_) <;>
      simp only [SubmonoidClass.coe_pow, SubringClass.coe_natCast] <;> rw [norm_pow, ← hk]
  have hsp : Ideal.span {(p : OE E)} = maximalIdeal (OE E) ^ e := by
    rw [hM, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton.2 assoc]
  have := TameTaylorWilesSystems.FB.isDiscreteValuationRing_integers₄ E
  have hM0 : maximalIdeal (OE E) ≠ ⊥ := by
    rw [hM, Ne, Ideal.span_singleton_eq_bot]
    exact fun h => h0 (congrArg Subtype.val h)
  have c1 := card_mod_p E
  rw [map_max, hsp, ← Submodule.cardQuot_apply, cardQuot_pow_of_prime hM0, Submodule.cardQuot_apply] at c1
  have e0 : e ≠ 0 := by rintro rfl; simp at k0
  obtain ⟨f', hf'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (c1 ▸ dvd_pow_self _ e0)
  have := card_res_eq hE hf (hf'.2)
  rw [hf'.2, this, ← pow_mul] at c1
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le c1
  rw [← this, mul_comm, pow_mul, hk]

end SemistableCompatibility.ResidueFieldCardinality
end
end
section

open PadicHodge IsLocalRing
open scoped Classical

noncomputable section
namespace SemistableCompatibility.UniformUnitExponent₂
variable {p : ℕ} [Fact p.Prime]

theorem fin_res (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] : Finite (OE F ⧸ maximalIdeal (OE F)) := by
  have h := SemistableCompatibility.ResidueFieldCardinality.card_mod_p F
  rw [SemistableCompatibility.ResidueFieldCardinality.map_max] at h
  have : Finite (OE F ⧸ Ideal.span {(p : OE F)}) :=
    Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have le : Ideal.span {(p : OE F)} ≤ maximalIdeal (OE F) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂]
    simpa using PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃ (p := p)
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective le)

theorem unif_exp (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] (c : ℕ) :
    ∃ N, 0 < N ∧ ∀ u ∈ F, ‖u‖ = 1 → ‖u ^ N - 1‖ ≤ ‖(p : Qp p)‖ ^ c := by
  obtain ⟨ϖ, hϖ, h0, h1, hd⟩ := PeriodModule.UniformizerPowerApproximation.unifQ F
  let M := maximalIdeal (OE F)
  let _ := Ideal.Quotient.field M
  have := fin_res F
  let _ := Fintype.ofFinite (OE F ⧸ M)
  set q := Fintype.card (OE F ⧸ M)
  have q1 : 1 < q := Fintype.one_lt_card
  set κ := max ‖(p : Qp p)‖ (‖ϖ‖ ^ (p - 1))
  have κ1 : κ < 1 := max_lt PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃ (pow_lt_one₀ (norm_nonneg _) h1
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos (PeriodModule.PrincipalUnitRoots.norm_p_pos₃ (p := p)) c) κ1
  refine ⟨(q - 1) * p ^ k, Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _), fun u hu n1 => ?_⟩
  let o : OE F := ⟨u, hu, n1.le⟩
  have o0 : Ideal.Quotient.mk M o ≠ 0 := fun e => by
    have := TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 (Ideal.Quotient.eq_zero_iff_mem.1 e)
    change ‖u‖ < 1 at this
    rw [n1] at this; exact lt_irrefl _ this
  have e1 : Ideal.Quotient.mk M (o ^ (q - 1) - 1) = 0 := by
    rw [map_sub, map_pow, FiniteField.pow_card_sub_one_eq_one _ o0, map_one, sub_self]
  have w1 : ‖u ^ (q - 1) - 1‖ < 1 := by
    have := TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 (Ideal.Quotient.eq_zero_iff_mem.1 e1)
    simpa [o] using this
  have wρ : ‖u ^ (q - 1) - 1‖ ≤ ‖ϖ‖ := by
    obtain ⟨y, -, hy, e⟩ := hd _ (sub_mem (pow_mem hu _) (one_mem F)) w1
    rw [e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  have it := PeriodModule.PrincipalUnitRoots.norm_pow_p_pow_sub_one_le w1.le k
  rw [pow_mul]
  refine it.trans ?_
  have : max ‖(p : Qp p)‖ (‖u ^ (q - 1) - 1‖ ^ (p - 1)) ≤ κ :=
    max_le_max le_rfl (pow_le_pow_left₀ (norm_nonneg _) wρ _)
  calc _ ≤ κ ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) this _) w1.le
          (norm_nonneg _) (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
    _ ≤ _ := by rw [mul_one]; exact hk.le

theorem dvd_sub (n : ℕ) (hn : 0 < n) : ∃ H₀ : Subgroup (Γ p), IsOpen (H₀ : Set (Γ p)) ∧
    ∀ H' ≤ H₀, ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides H' f → n ∣ f := by
  have Q1 : 1 < p ^ n - 1 + 1 := by
    have := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
    omega
  have : NeZero (p ^ n - 1) := ⟨by omega⟩
  have : NeZero ((p ^ n - 1 : ℕ) : Qp p) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ n - 1)
  refine ⟨MulAction.stabilizer (Γ p) ζ, stabilizer_isOpen_of_isIntegral ζ, fun H' le f hf => ?_⟩
  have q1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  have ζq : ζ ^ p ^ n = ζ := by
    have := hζ.pow_eq_one
    calc ζ ^ p ^ n = ζ ^ (p ^ n - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel q1.le]
      _ = ζ := by rw [this, one_mul]
  have nq : ‖((p ^ n : ℕ) : Qp p)‖ < 1 := by
    rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃ hn.ne'
  have fix : ∀ g ∈ H', g ζ = ζ := fun g hg => le hg
  have hr := hf.2 ζ fix (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.norm_root q1 ζq)
  have e : ζ ^ p ^ f = ζ := by
    by_contra hne
    refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far q1 nq ?_ ζq hne hr
    rw [← pow_mul, mul_comm, pow_mul, ζq]
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have f1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e2 : ζ ^ (p ^ f - 1) = 1 := by
    have : ζ ^ (p ^ f - 1) * ζ = 1 * ζ := by rw [← pow_succ, Nat.sub_add_cancel f1, one_mul, e]
    exact mul_right_cancel₀ ζ0 this
  have dv := hζ.dvd_of_pow_eq_one _ e2
  have g := Nat.pow_sub_one_gcd_pow_sub_one p n f
  rw [Nat.gcd_eq_left dv] at g
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (show p ^ n = p ^ (Nat.gcd n f) by
      have a := Nat.one_le_pow (Nat.gcd n f) p (Fact.out : p.Prime).pos
      omega)
  rw [this]
  exact Nat.gcd_dvd_right n f

end SemistableCompatibility.UniformUnitExponent₂
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA PadicHodge Filter Topology

noncomputable section
namespace SemistableCompatibility.LocalNormProduct
variable {l : ℕ} [Fact l.Prime] {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l}

theorem norm_eq_prod_coset_reps (h : T.Emb x j e) (h' : T.Emb y j e') (hl : x.IsLocalExtension y) (T : Finset (Γ l))
    (hT : ∀ t ∈ T, t ∈ localGaloisComap j x.k x.P)
    (rep : ∀ g ∈ localGaloisComap j x.k x.P, ∃! t, t ∈ T ∧ t⁻¹ * g ∈ localGaloisComap j y.k y.P) (b : y.K) :
    e (x.nm y b) = ∏ t ∈ T, t (e' b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have ec := emb_comp h h' hl.1 hf
  let _ := f.toAlgebra
  have := hf.fin
  let _ : Algebra x.K (Ql l) := e.toAlgebra
  have : CharZero x.K := e.charZero
  let s : T → (y.K →ₐ[x.K] Ql l) := fun t => ⟨(t.1 : Ql l →+* Ql l).comp e', fun a =>
    (congrArg t.1 (ec a)).trans ((ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes h).1 (hT _ t.2) a)⟩
  rw [localNorm_eq₂ hl.1 hf, ← Finset.prod_coe_sort]
  refine (Algebra.norm_eq_prod_embeddings x.K (Ql l) b).trans (Fintype.prod_bijective s ⟨fun t t' H => ?_, fun σ => ?_⟩ _ _
    fun _ => rfl).symm
  · have : (t.1)⁻¹ * t'.1 ∈ PadicHodge.localGaloisComap j y.k y.P := (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes h').2 fun a => by
      have : t.1 (e' a) = t'.1 (e' a) := DFunLike.congr_fun H a
      rw [AlgEquiv.mul_apply, ← this]; exact t.1.symm_apply_apply _
    exact Subtype.ext ((rep _ (hT _ t'.2)).unique ⟨t.2, this⟩ ⟨t'.2, by rw [inv_mul_cancel]; exact one_mem _⟩)
  · obtain ⟨d, hd⟩ := ext_emb h' σ.toRingHom fun b r hb => by
      obtain ⟨a, ha⟩ := rng h.2.1 r
      obtain rfl : f a = b := e'.injective (by rw [ec, ha, hb])
      exact (σ.commutes a).trans (ec a).symm
    have m : d ∈ PadicHodge.localGaloisComap j x.k x.P :=
      (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes h).2 fun a => by rw [← ec, ← hd]; exact (σ.commutes a).trans (ec a).symm
    obtain ⟨t, ⟨ht, k1⟩, -⟩ := rep d m
    refine ⟨⟨t, ht⟩, AlgHom.ext fun b => Eq.trans ?_ (hd b).symm⟩
    change t (e' b) = _
    have := (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes h').1 k1 b
    rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left, this]

theorem ex_pre (h : T.Emb x j e) {s : Ql l} (s0 : s ≠ 0)
    (hs : ∀ g ∈ localGaloisComap j x.k x.P, g s = s) : ∃ a : x.Kˣ, e a = s := by
  obtain ⟨a, ha⟩ : s ∈ e.fieldRange := ClassFieldsTheory.LT.mem_of_fix h.2.1 e.fieldRange (fun a => ⟨a, rfl⟩)
    fun γ H => hs γ ((ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes h).2 fun a => H _ ⟨a, rfl⟩)
  exact ⟨Units.mk0 a (by rintro rfl; exact s0 (ha.symm.trans (map_zero _))), ha⟩

theorem ex_ab (x : Pt) {n : ℕ} (hn : 0 < n) : ∃ y, x.Ab y ∧ ∀ a ∈ x.LocalNormGroup y, ∃ c : x.Kˣ, a = c ^ n := by
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
  have ho : IsOpen ((powMonoidHom n : x.Kˣ →* x.Kˣ).range : Set x.Kˣ) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) ((WeilDeligneTheory.pow_nhds x.v hn.ne').mono fun _ ⟨y, hy⟩ => ⟨y, hy.symm⟩)
  have hf : ((powMonoidHom n : x.Kˣ →* x.Kˣ).range).FiniteIndex := by
    constructor
    rw [ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds x.k x.v n (Units.mk0 n (by exact_mod_cast hn.ne')) rfl]
    have q0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
    have : Finite {z : FinitePlaceCompletion x.v // z ^ n = 1} := by
      refine (((Polynomial.nthRoots n (1 : FinitePlaceCompletion x.v)).toFinset.finite_toSet).subset fun z hz => ?_).to_subtype
      have hz' : z ^ n = 1 := hz
      simpa [Polynomial.mem_nthRoots hn] using hz'
    have : Nonempty {z : FinitePlaceCompletion x.v // z ^ n = 1} := ⟨⟨1, one_pow _⟩⟩
    have := Nat.card_pos (α := {z : FinitePlaceCompletion x.v // z ^ n = 1})
    positivity
  obtain ⟨y, hy, e⟩ := (ClassFieldsTheory.classFieldTheory_of_reciprocity.le x (powMonoidHom n : x.Kˣ →* x.Kˣ).range).2 ⟨ho, hf⟩
  refine ⟨y, hy, fun a ha => ?_⟩
  rw [← e] at ha
  obtain ⟨c, hc⟩ := ha
  exact ⟨c, hc.symm⟩

theorem nrm_pow (H : Subgroup (Γ l)) (n : ℕ) (hH : IsOpen (H : Set (Γ l))) (hn : 0 < n) :
    ∃ H₁ ≤ H, IsOpen (H₁ : Set (Γ l)) ∧ ∀ H' ≤ H₁, IsOpen (H' : Set (Γ l)) → ∀ (T : Finset (Γ l)) (z : Qp l),
    (∀ t ∈ T, t ∈ H) → (∀ g ∈ H, ∃! t, t ∈ T ∧ t⁻¹ * g ∈ H') → (∀ h ∈ H', h z = z) → z ≠ 0 →
    ∃ c : Qp l, (∀ h ∈ H, h c = c) ∧ ∏ t ∈ T, t z = c ^ n := by
  obtain ⟨x, j, e, he, rfl⟩ := PeriodModule.OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨y, hy, hp⟩ := ex_ab x hn
  have hl := hy.1
  have hj : Ind j y.P := hl.2 ▸ he.1
  refine ⟨localGaloisComap j y.k y.P, decompositionSubgroup_antitone hl, LarsenPink.isOpen_localGaloisSubgroup hj y.k, fun H' le o T z hT rep fx z0 => ?_⟩
  obtain ⟨k, h1, h2, h3⟩ := PadicHodge.exact_fld hj y.k H' o
  rw [inf_eq_right.2 le] at h3
  let w := ptP k h2 y.P y.max
  have yw : y.IsLocalExtension w := ⟨h1, rfl⟩
  have xw : x.IsLocalExtension w := ⟨hl.1.trans h1, hl.2⟩
  obtain ⟨e', he'⟩ := exists_emb (y := w) hj
  have hw : localGaloisComap j w.k w.P = H' := h3
  rw [← hw] at rep fx
  obtain ⟨b, rfl⟩ := ex_pre he' z0 fx
  have key := norm_eq_prod_coset_reps he he' xw T hT rep b
  have n0 : x.nm w b ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, Finset.prod_eq_zero_iff] at key
    obtain ⟨t, -, ht⟩ := key
    exact z0 ((map_eq_zero t).1 ht)
  obtain ⟨c, hc⟩ := hp (Units.mk0 _ n0) ((ClassFieldsTheory.locNm x y hl).2.2.2 w xw
    (fun g hg => ⟨hg.1, Gal_anti h1 hg.2⟩) ⟨b, rfl⟩)
  refine ⟨e c, fun h hh => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes he).1 hh _, ?_⟩
  rw [← key, ← map_pow, ← Units.val_pow_eq_pow_val, ← hc]
  rfl

theorem deepNormsInOpenSubgroup_holds (p : ℕ) [Fact p.Prime] : SemistableCompatibility.T.DeepNormsInOpenSubgroup p := fun H n r hH hn => by
  obtain ⟨H₁, le, o, h⟩ := nrm_pow H n hH hn
  refine ⟨H₁, le, o, fun H' le' o' T z hT rep fx z0 => ?_⟩
  obtain ⟨c, hc, e⟩ := h H' le' o' T z hT rep fx z0
  exact ⟨c, 1, fun g hg => ⟨hc g hg, map_one g⟩, by simp, by rw [e, mul_one]⟩

end SemistableCompatibility.LocalNormProduct
end
end
section

open PadicHodge
open scoped Classical

noncomputable section
namespace SemistableCompatibility.EmbeddingClassRegroup
variable {p : ℕ} [Fact p.Prime]

theorem sameK_iff_inv_mul_mem {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (g g' : Γ p) :
    Classicality.SameFixedFieldEmbedding H g g' ↔ g⁻¹ * g' ∈ H := by
  constructor
  · intro h
    rw [← PeriodModule.FrobeniusSlopePoint.fix_eq hH]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have hx' : ∀ h ∈ H, h x = x := fun h hh => ((IntermediateField.mem_fixedField_iff _ _).1 hx) h hh
    rw [AlgEquiv.mul_apply, ← h x hx']
    exact g.symm_apply_apply x
  · intro h a ha
    have := ha _ h
    rw [AlgEquiv.mul_apply] at this
    calc g a = g (g⁻¹ (g' a)) := by rw [this]
      _ = g' a := g.apply_symm_apply _

theorem regroup {H H' : Subgroup (Γ p)} (hH' : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) {T T₀ T₁ : Finset (Γ p)}
    {e : Γ p → ℤ} (he : ∀ δ, ∀ s ∈ H, e (δ * s) = e δ) {ϖ : Qp p} (fix : ∀ h ∈ H', h ϖ = ϖ)
    (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H' δ δ') (h0 : ∀ g, ∃! s, s ∈ T₀ ∧ s⁻¹ * g ∈ H)
    (h1s : ∀ t ∈ T₁, t ∈ H) (h1 : ∀ g ∈ H, ∃! s, s ∈ T₁ ∧ s⁻¹ * g ∈ H') :
    ∏ δ ∈ T, δ ϖ ^ e δ = ∏ τ ∈ T₀, τ (∏ t ∈ T₁, t ϖ) ^ e τ := by
  have sk := sameK_iff_inv_mul_mem hH'
  have ev : ∀ g g', Classicality.SameFixedFieldEmbedding H' g g' → g ϖ = g' ϖ := fun g g' h => h ϖ fix
  rw [show ∏ τ ∈ T₀, τ (∏ t ∈ T₁, t ϖ) ^ e τ = ∏ τ ∈ T₀, ∏ t ∈ T₁, τ (t ϖ) ^ e τ from
    Finset.prod_congr rfl fun τ _ => by rw [map_prod, Finset.prod_zpow]]
  rw [← Finset.prod_product (s := T₀) (t := T₁) (f := fun x : Γ p × Γ p => x.1 (x.2 ϖ) ^ e x.1)]
  let rep : Γ p → Γ p := fun g => Classical.choose (hT g).exists
  have rs : ∀ g, rep g ∈ T ∧ Classicality.SameFixedFieldEmbedding H' g (rep g) := fun g => Classical.choose_spec (hT g).exists
  symm
  refine Finset.prod_bij (fun x _ => rep (x.1 * x.2)) (fun x _ => (rs _).1) ?_ ?_ ?_
  · rintro ⟨τ, t⟩ hx ⟨τ', t'⟩ hx' eq
    rw [Finset.mem_product] at hx hx'
    have a1 := (sk _ _).1 (rs (τ * t)).2
    have a2 := (sk _ _).1 (rs (τ' * t')).2
    simp only at eq
    rw [← eq] at a2
    have m : (τ * t)⁻¹ * (τ' * t') ∈ H' := by
      have := mul_mem a1 (inv_mem a2)
      simpa [mul_assoc] using this
    have mH : τ⁻¹ * τ' ∈ H := by
      have := mul_mem (mul_mem (h1s t hx.2) (le m)) (inv_mem (h1s t' hx'.2))
      simpa [mul_assoc] using this
    obtain rfl : τ = τ' := (h0 τ').unique ⟨hx.1, mH⟩ ⟨hx'.1, by simp⟩
    have mt : t⁻¹ * t' ∈ H' := by simpa [mul_assoc] using m
    obtain rfl : t = t' := (h1 t' (h1s t' hx'.2)).unique ⟨hx.2, mt⟩ ⟨hx'.2, by simp⟩
    rfl
  · intro δ hδ
    obtain ⟨τ, ⟨hτ, mτ⟩, -⟩ := h0 δ
    obtain ⟨t, ⟨ht, mt⟩, -⟩ := h1 _ mτ
    refine ⟨(τ, t), Finset.mem_product.2 ⟨hτ, ht⟩, ?_⟩
    have s1 : Classicality.SameFixedFieldEmbedding H' (τ * t) δ := (sk _ _).2 (by simpa [mul_assoc] using mt)
    exact (hT (τ * t)).unique (rs _) ⟨hδ, s1⟩
  · rintro ⟨τ, t⟩ hx
    rw [Finset.mem_product] at hx
    have s := (rs (τ * t)).2
    simp only
    rw [← ev _ _ s, AlgEquiv.mul_apply]
    congr 1
    have m := le ((sk _ _).1 s)
    have := he (τ * t) _ m
    rw [mul_inv_cancel_left] at this
    rw [this, he τ t (h1s t hx.2)]

end SemistableCompatibility.EmbeddingClassRegroup
end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
def OrdMono (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) : Prop :=
  ∀ l l', (o l).1 = (o l').1 → (l < l' ↔ (o l).2 < (o l').2)
def OrdSort (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (a : Fin n₀ → ℤ) (G : ℕ) : Prop :=
  StrictMono fun l => a (o l).1 + (o l).2.val * G
def IsGenericFrobeniusValues (b : Fin n₀ → Qp p) (β : ℕ → Qp p) : Prop :=
  ∀ (e : Fin n₀ → ℤ) (e' : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k →
    (∏ a, b a ^ (e a * k)) * (∏ x ∈ e'.support, β x ^ (e' x * k)) = (p : Qp p) ^ j → e = 0 ∧ e' = 0
def BlockEigenvaluesIndependent (β : ℕ → Qp p) : Prop :=
  ∀ (e' : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → (∏ x ∈ e'.support, β x ^ (e' x * k)) = (p : Qp p) ^ j → e' = 0
def HasGoodDatumOnOpenSubgroups (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ) (γ : Fin m → Qp p) : Prop :=
  ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], E₀ ≤ E → PeriodModule.Big H' E → (∀ g ∈ H', ∀ (σ : Sg E) a, g (σ a) = σ a) → ∃ (lam : Sg E → Fin m → ℕ) (δ : Dat lam (inc (le_refl E)))
      (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (_ : NeZero f) (ε : ZMod f → AinfWithCoefficients p (OE E)) (α : ZMod f → Fin m → OE E)
      (ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)) (cs : Sg E → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i) (ρ₀ : Γ p → GL (Fin m) (OE E)),
      GenericSemistableDatum lam δ N f ε α ν cs ∧ TyN J N ∧ GalN δ N H' ρ₀ ∧ (∀ g ∈ H', C g = toL ρ₀ g) ∧
      (∀ h ∈ H', ∀ j, (mσ _ h).R (ε j) = ε j) ∧
      (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧
      (∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l') ∧
      ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f
namespace T
variable (p)
def TupleTensorBasePoint : Prop := ∀ (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (γ : Fin n₀ → Fin m → Qp p) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
  (IsB : Γ p → Prop) (η : ℕ → Γ p → (Qp p)ˣ) (ew : ℕ → Γ p → ℤ) (g : ℕ) (kB : ℕ → Γ p → ℕ) (lo hi : Γ p → ℤ),
  (∀ a', IsRealisedByMonodromyDatum H (C a') J G ∧ HasGoodDatumOnOpenSubgroups H (C a') J G (γ a')) → (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a')) → OrdMono o → (∀ δ, IsB δ → OrdSort o (fun a' => a a' δ) G) →
  (∀ δ, ¬ IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (o l).1 δ + (o l).2.val * G) →
  (∀ a', ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → IsStableFlagFrobeniusEigenvalues H' f (C a') fun j => γ a' j ^ f) →
  (∃ (β : ℕ → Qp p) (blk lev : Fin m → ℕ), IsGenericFrobeniusValues b β ∧ (∀ a' j, γ a' j = β (blk j) * (p : Qp p) ^ lev j) ∧ Monotone blk ∧
    ∀ j j', blk j = blk j' → j < j' → lev j < lev j') →
  (∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).1 (o l).2 else 1) (ew i)) →
  (∀ i δ, n₀ * m < i → ew i δ = 0) →
  (∀ δ, ∀ s ∈ H, (IsB (δ * s) ↔ IsB δ) ∧ (∀ a', a a' (δ * s) = a a' δ) ∧ ∀ i, ew i (δ * s) = ew i δ ∧ kB i (δ * s) = kB i δ) →
  (∀ i δ, 1 ≤ i → i ≤ n₀ * m → IsB δ → (kB i δ : ℤ) = g + PeriodModule.partialWeightSum (fun l => a (o l).1 δ + (o l).2.val * G) i - ew i δ) →
  (∀ i δ (S : Finset (Fin (n₀ * m))), 1 ≤ i → S.card = i → ew i δ ≤ g + ∑ l ∈ S, (a (o l).1 δ + (o l).2.val * G)) →
  (∀ i δ, ¬ IsB δ → kB i δ = 0) → (∀ δ, ¬ IsB δ → ∀ l, lo δ ≤ a (o l).1 δ + (o l).2.val * G ∧ a (o l).1 δ + (o l).2.val * G ≤ hi δ) →
  ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η' : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = sumCharTensorOrdered o χ C h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η' i h : (OE E)ˣ) : OE E) : Qp p) = η i h) → (∀ i, n₀ * m < i → η' i = 1) →
    (∀ h ∈ H', ∀ x y, (p : OE E) ∣ ((ρ h).val - 1) x y) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n₀ * m) g (fun σ => IsB (dOf σ)) (fun i σ => kB i (dOf σ)) (fun δ => ¬ IsB δ) lo hi ρ η'
      (fun δ l => a (o l).1 δ + (o l).2.val * G) ew
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
def ChainC (H : Subgroup (Γ p)) (f : ℕ) (C : LRep p m) (γ : Fin m → Qp p) (blk lev : Fin m → ℕ) : Prop :=
  ∃ (r : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (N : Matrix (Fin m) (Fin m) (Qp p)) (Y : GL (Fin m) (Qp p)), IsWeilDeligneRepOf H C r N ∧ (∀ g ∈ H, Deg g 0 f → Y⁻¹.val * r g * Y.val = Matrix.diagonal fun j => γ j ^ f) ∧
    ∀ j j', (Y⁻¹.val * N * Y.val) j' j ≠ 0 ↔ blk j = blk j' ∧ lev j = lev j' + 1
def GenData (H : Subgroup (Γ p)) (C : LRep p m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) : Prop :=
  ∃ (wC : Γ p → Fin m → ℤ) (a : Fin n₀ → Γ p → ℤ), IsRepL H C ∧ (∀ δ, W.HasWeightEigenbasis₂ C δ (wC δ) ∧
    ∀ a', IsRepL H (dgL fun _ : Fin 1 => χ a') ∧ W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χ a') δ fun _ => a a' δ) ∧
  (∀ a' b (e : ℤ), |e| ≤ 2 * (n₀ * m) + 2 → (a' ≠ b ∨ e ≠ 0) → ∀ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) →
    ∃ g ∈ U', g ∈ H ∧ χ a' g ≠ epsL g ^ e * χ b g) ∧
  ∀ δ a' b (e : ℤ) l l', |e| ≤ 2 * (n₀ * m) + 2 → l ≠ l' → a a' δ + wC δ l ≠ a b δ + wC δ l' - e
namespace T
variable (p)
def LinExt : Prop := ∀ (N : ℕ) (R : Fin N → Fin N → Prop) (q : Qp p) (lam : Fin N → Qp p) (s t : Equiv.Perm (Fin N)),
  (∀ x y, R x y → (lam x ≠ lam y)) → (∀ x y, x ≠ y → ¬ Relation.TransGen R x y → ¬ Relation.TransGen R y x →
    lam x ≠ lam y ∧ lam x ≠ q * lam y ∧ lam y ≠ q * lam x) →
  (∀ i j, Relation.TransGen R (s i) (s j) → i < j) → (∀ i j, Relation.TransGen R (t i) (t j) → i < j) →
  Function.Injective lam → SwapPath q (lam ∘ s) (lam ∘ t)
def TupleSortedAdmissible : Prop := ∀ (H H' : Subgroup (Γ p)) (f : ℕ) (C : Fin n₀ → LRep p m) (γ : Fin n₀ → Fin m → Qp p)
  (blk lev : Fin n₀ → Fin m → ℕ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ)
  (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m),
  H' ≤ H → IsOpen (H' : Set (Γ p)) → PeriodModule.RDx H' f → (∀ a', IsRepL H (C a') ∧ ChainC H' f (C a') (γ a') (blk a') (lev a')) →
  (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a')) →
  (∀ l l', (o l).1 = (o l').1 → blk (o l).1 (o l).2 = blk (o l).1 (o l').2 → lev (o l).1 (o l).2 < lev (o l).1 (o l').2 → l < l') →
  IsStableFlagFrobeniusEigenvalues H' f (sumCharTensorOrdered o χ C) fun l => (b (o l).1 * γ (o l).1 (o l).2) ^ f
def TupleSwapConnected : Prop := ∀ (H H' : Subgroup (Γ p)) (f : ℕ) (C : Fin n₀ → LRep p m) (γ : Fin n₀ → Fin m → Qp p)
  (blk lev : Fin n₀ → Fin m → ℕ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ)
  (β : ℕ → Qp p) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (α : Fin (n₀ * m) → Qp p),
  H' ≤ H → IsOpen (H' : Set (Γ p)) → PeriodModule.RDx H' f → 0 < f →
  (∀ a', IsRepL H (C a') ∧ ChainC H' f (C a') (γ a') (blk a') (lev a')) →
  (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a')) → IsGenericFrobeniusValues b β → (∀ a' j, γ a' j = β (blk a' j) * (p : Qp p) ^ lev a' j) →
  (∀ a', Function.Injective fun j => (blk a' j, lev a' j)) →
  (∀ l l', (o l).1 = (o l').1 → blk (o l).1 (o l).2 = blk (o l).1 (o l').2 → lev (o l).1 (o l).2 < lev (o l).1 (o l').2 → l < l') →
  IsStableFlagFrobeniusEigenvalues H' f (sumCharTensorOrdered o χ C) α → SwapPath ((p : Qp p) ^ f) α fun l => (b (o l).1 * γ (o l).1 (o l).2) ^ f
def TuplePeriodsTwistInvariant : Prop := ∀ (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) (χ θ : Fin n₀ → Γ p → (Qp p)ˣ) (b bθ : Fin n₀ → Qp p)
  (a dθ : Fin n₀ → Γ p → ℤ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (η : ℕ → Γ p → (Qp p)ˣ) (β : ℕ → Qp p)
  (γ : Fin n₀ → Fin m → Qp p) (blk lev : Fin n₀ → Fin m → ℕ) (g : ℕ) (kB : ℕ → Γ p → ℕ) (k : ℕ) (ew : ℕ → Γ p → ℤ),
  (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a') ∧ IsIntegralCrystallineCharacter H (θ a') (bθ a') (dθ a')) → IsGenericFrobeniusValues b β →
  (∀ a' j, γ a' j = β (blk a' j) * (p : Qp p) ^ lev a' j) → (∀ a', IsRepL H (C a')) →
  (∀ a', ∀ H'' ≤ H, IsOpen (H'' : Set (Γ p)) → ∀ f, PeriodModule.RDx H'' f → ChainC H'' f (C a') (γ a') (blk a') (lev a')) →
  (∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).1 (o l).2 else 1) (ew i)) →
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ρ ρ' : Γ p → GL (Fin (n₀ * m)) (OE E))
    (η₀ η' : ℕ → Γ p → (OE E)ˣ), PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = sumCharTensorOrdered o χ C h) →
    (∀ h ∈ H', toL ρ' h = sumCharTensorOrdered o (fun a' h => χ a' h * θ a' h ^ k) C h) →
    (∀ i, ∀ h ∈ H', (((η₀ i h : (OE E)ˣ) : OE E) : Qp p) = η i h) →
    (∀ i, ∀ h ∈ H', (((η' i h : (OE E)ˣ) : OE E) : Qp p) =
      η i h * ∏ a', θ a' h ^ (k * (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i ∧ (o l).1 = a').card)) →
    ∀ i, 1 ≤ i → i ≤ n₀ * m → PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g
      (fun σ => kB i (dOf σ)) →
    PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i)) (AlgHom.id ℤ_[p] (OE E)) g (fun σ => kB i (dOf σ))
def LocalDataAtPlace : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks), 0 < Ks → IsRealisedByMonodromyDatum H C J G → IsClusteredCrystallineTuple H m G χ' → IsClusteredCrystallineTuple H m G χ →
  (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) → (∀ δ δ', cls δ = cls δ' → Classicality.SameFixedFieldEmbedding H δ δ') →
  ∃ (H' : Subgroup (Γ p)) (C' : Fin n₀ → LRep p m) (S : Fin Ks → WeightChangeStepData p n₀ m), C' = (fun _ => C) ∧ H' ≤ H ∧
    IsOpen (H' : Set (Γ p)) ∧ LocalWeightChangeData H' C' c Ks S ∧ (∀ k δ, (S k).IsB δ ↔ cls δ = k) ∧
    (∀ k : Fin Ks, ∀ δ, HasHT H' ((S k).pt C' 0) δ (Finset.univ.val.map ((S k).wt 0 δ)) ∧
      HasHT H' ((S k).pt C' 1) δ (Finset.univ.val.map ((S k).wt 1 δ))) ∧
    (∀ k : Fin Ks, k.val = 0 → OrbitConnected (reindexedKronecker₂ 1 J) (sumCharTensor χ' fun _ => C) ((S k).pt C' 0)) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → OrbitConnected (reindexedKronecker₂ 1 J) ((S k).pt C' 1) (sumCharTensor χ fun _ => C)) ∧
    (∀ k : Fin Ks, GenData H' C ((S k).chi 0) ∧ GenData H' C ((S k).chi 1)) ∧
    ∀ k : Fin Ks, ∀ P ∈ ({(S k).pt C' 0, (S k).pt C' 1} : Set (LRep p (n₀ * m))), SSt H' P ∧ IsIntegralRepOn H' P ∧
      TyL (reindexedKronecker₂ 1 J) H' P ∧ ∀ H'' ≤ H', IsOpen (H'' : Set (Γ p)) → IsWeilDeligneGeneric H'' P
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
namespace T
variable (p : ℕ) [Fact p.Prime]
def GoodChain : Prop := ∀ (m : ℕ) (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ),
  IsRealisedByMonodromyDatum H C J G → ∃ (H₁ : Subgroup (Γ p)) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ), H₁ ≤ H ∧
    IsOpen (H₁ : Set (Γ p)) ∧ IsRealisedByMonodromyDatum H₁ C J G ∧ HasGoodDatumOnOpenSubgroups H₁ C J G γ ∧
    (∀ H' ≤ H₁, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev) ∧
    (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) ∧ BlockEigenvaluesIndependent β ∧ Monotone blk ∧
    ∀ j j', blk j = blk j' → j < j' → lev j < lev j'
def BasePointConjInvariant : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (N g : ℕ) (ρ ρ' : Γ p → GL (Fin N) (OE E))
  (Y : GL (Fin N) (OE E)), (∀ h ∈ H, ρ' h = Y * ρ h * Y⁻¹) →
  (∀ (i : ℕ) (η : Γ p → (OE E)ˣ) (k : Sg E → ℕ), PeriodModule.HasPer H (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) η) (AlgHom.id ℤ_[p] (OE E)) g k →
    PeriodModule.HasPer H (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) η) (AlgHom.id ℤ_[p] (OE E)) g k) ∧
  ∀ IsB kB IsA lo hi η wt ew, IsOpen (H : Set (Γ p)) → PeriodModule.BasePointHypotheses H N g IsB kB IsA lo hi ρ η wt ew →
    PeriodModule.BasePointHypotheses H N g IsB kB IsA lo hi ρ' η wt ew
def TanAtS : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (lo hi : ℤ) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (σ : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol l)),
  lo ≤ hi → LocalLiftingRing.At l k P → AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ → IsSemistableWeightsInRange N lo hi k P σ → GenAt k P σ →
  (semistableBox l N lo hi).TanAt k P σ (PerfectRingCohomology.deg l k P * (N * (N - 1) / 2))
def LocalDataAtPlaceOfInputs : Prop := ∀ n₀ m : ℕ, SemistableLocalLaws → TupleTensorBasePoint p (n₀ := n₀) (m := m) → TupleSortedAdmissible p (n₀ := n₀) (m := m) →
  TupleSortedAdmissible p (n₀ := 1) (m := m) →
  TupleSwapConnected p (n₀ := n₀) (m := m) → TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m) → GoodChain p → BasePointConjInvariant p → LinExt p → Theta p → PhiModuleTheory.P.Same p → PhiModuleTheory.P.PDp p →
  LocalDataAtPlace p (n₀ := n₀) (m := m)
def SemistableLocalConditionsAtP : Prop :=
  ∀ (l n₀ m : ℕ) [Fact l.Prime] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ) (K : CharactersWithLocalConditions.Fld) (μ μ' : LocalLiftingRing.HodgeTateWeightFamily l) (R R' : AutomorphyLiftingStatement.Rep (n₀ * m) (AutomorphyLiftingStatement.Ol l)) (lo hi : ℤ),
  1 < n₀ * m → FiniteDimensional ℚ K → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) R → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) R' → DrW K μ R → DrW K μ' R' →
  (∀ (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql l), P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) → StBase R' R → (∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) →
  WeightChangeHypothesisAtL K R' R μ' μ (semistableBox l (n₀ * m) lo hi)
end T
end SemistableCompatibility
end
end
