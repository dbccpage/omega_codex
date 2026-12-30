import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.SolubleChainField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.BiquadraticCMExtension

theorem conj_neg_of_sq {z : ℂ} {d : ℝ} (hd : 0 < d) (h : z ^ 2 = -(d : ℂ)) : starRingEnd ℂ z = -z := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero] at h1 h2
  have hr : z.re = 0 := by
    by_contra hr
    have him : z.im = 0 := by
      have : z.re * z.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hr
    rw [him] at h1
    nlinarith [sq_nonneg z.re]
  apply Complex.ext <;> simp [hr]

theorem conj_sq {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {δ : Qb} {d : ℕ} (hd : 0 < d) (h : δ ^ 2 = -(d : Qb)) : c δ = -δ := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, map_neg]
  refine conj_neg_of_sq (d := d) (by exact_mod_cast hd) ?_
  have := congrArg φ h
  simpa using this

theorem pm (g : G) {δ : Qb} {d : ℕ} (h : δ ^ 2 = -(d : Qb)) : g δ = δ ∨ g δ = -δ := by
  have : (g δ) ^ 2 = δ ^ 2 := by rw [← map_pow, h]; simp
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

theorem ne0 {δ : Qb} {d : ℕ} (hd : 0 < d) (h : δ ^ 2 = -(d : Qb)) : δ ≠ 0 := fun e => by
  rw [e] at h
  have : (d : Qb) = 0 := by linear_combination h
  exact hd.ne' (by exact_mod_cast this)

theorem solStep_adj {F : Fld} (hF : FiniteDimensional ℚ F) {δ : Qb} {d : ℕ} (hd : 0 < d) (h : δ ^ 2 = -(d : Qb)) :
    SolStep F (F ⊔ IntermediateField.adjoin ℚ {δ}) := by
  have δ0 := ne0 hd h
  have hg0 : ∀ g : G, g δ / δ ≠ 0 := fun g => div_ne_zero (by simpa using δ0) δ0
  let φ : Gal F →* Qbˣ :=
    { toFun := fun g => Units.mk0 (((g : G)) δ / δ) (hg0 g)
      map_one' := by ext; simp [δ0]
      map_mul' := fun a b => by
        ext
        simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, Units.val_mk0, Units.val_mul]
        rcases pm (b : G) h with e | e <;> rcases pm (a : G) h with e' | e' <;>
          simp [e, e', map_neg, δ0] }
  have e : (Gal (F ⊔ IntermediateField.adjoin ℚ {δ})).subgroupOf (Gal F) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem_Gal_sup, mem_Gal_adjoin]
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.ext_iff, Units.val_mk0, Units.val_one]
    rw [div_eq_one_iff_eq δ0]
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  have : FiniteDimensional ℚ F := hF
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  refine ⟨le_sup_left, inferInstance, ?_⟩
  rw [e]
  exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ)⟩

section key
variable {k : Fld} [NumberField k] [IsCMField k] {δ δ₁ : Qb} {d d₁ : ℕ}

theorem two_mem (F : Fld) : (2 : Qb) ∈ F := by
  simp

theorem key (hd : 0 < d) (hd₁ : 0 < d₁) (h : δ ^ 2 = -(d : Qb)) (h₁ : δ₁ ^ 2 = -(d₁ : Qb)) {g : G}
    (hg : g ∈ Gal (PolarisedDeformation.kp (k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁})))
    (hgδ : g δ = δ) : g ∈ Gal (k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁}) := by
  set K₀ := k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁} with hK₀
  have δ0 := ne0 hd h
  have kK : k ≤ K₀ := le_sup_left.trans le_sup_left
  have δK : δ ∈ K₀ := (le_sup_right.trans le_sup_left : IntermediateField.adjoin ℚ {δ} ≤ K₀)
    (IntermediateField.mem_adjoin_simple_self ℚ δ)
  have δ₁K : δ₁ ∈ K₀ := (le_sup_right : IntermediateField.adjoin ℚ {δ₁} ≤ K₀)
    (IntermediateField.mem_adjoin_simple_self ℚ δ₁)
  obtain ⟨c₀, hc₀⟩ := DworkFamily.BrauerGaloisStep.ex_conj
  have hdd : δ * δ₁ ∈ PolarisedDeformation.kp K₀ := PolarisedDeformation.kb3.mem_maximalRealSubfield_iff_conj_fixed.2 ⟨K₀.mul_mem δK δ₁K, fun c hc => by
    rw [map_mul, conj_sq hc hd h, conj_sq hc hd₁ h₁]; ring⟩
  have hδ₁ : g δ₁ = δ₁ := by
    have := mem_Gal.1 hg _ hdd
    rw [map_mul, hgδ] at this
    exact mul_left_cancel₀ δ0 this
  have hk : g ∈ Gal k := mem_Gal.2 fun y hy => by
    have cc : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c y = c₀ y := fun c hc => by
      rw [← DworkFamily.BrauerGaloisStep.cc_eq hc ⟨y, hy⟩, ← DworkFamily.BrauerGaloisStep.cc_eq hc₀ ⟨y, hy⟩]
    have cy : c₀ y ∈ k := by rw [← DworkFamily.BrauerGaloisStep.cc_eq hc₀ ⟨y, hy⟩]; exact SetLike.coe_mem _
    have ccy : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c (c₀ y) = y := fun c hc => by
      have e := DworkFamily.BrauerGaloisStep.cc_eq hc (IsCMField.complexConj k ⟨y, hy⟩)
      rw [IsCMField.complexConj_apply_apply] at e
      rw [← DworkFamily.BrauerGaloisStep.cc_eq hc₀ ⟨y, hy⟩, ← e]
    have hp : (y + c₀ y) / 2 ∈ PolarisedDeformation.kp K₀ := PolarisedDeformation.kb3.mem_maximalRealSubfield_iff_conj_fixed.2 ⟨K₀.div_mem (K₀.add_mem (kK hy) (kK cy)) (two_mem K₀),
      fun c hc => by rw [map_div₀, map_add, cc c hc, ccy c hc]; simp only [map_ofNat]; ring⟩
    have hm : (y - c₀ y) / (2 * δ) ∈ PolarisedDeformation.kp K₀ := PolarisedDeformation.kb3.mem_maximalRealSubfield_iff_conj_fixed.2 ⟨K₀.div_mem (K₀.sub_mem (kK hy) (kK cy))
      (K₀.mul_mem (two_mem K₀) δK), fun c hc => by
        rw [map_div₀, map_sub, map_mul, cc c hc, ccy c hc, conj_sq hc hd h]
        simp only [map_ofNat]
        rw [div_eq_div_iff (by simp [δ0]) (by simp [δ0])]; ring⟩
    have e : y = (y + c₀ y) / 2 + (y - c₀ y) / (2 * δ) * δ := by field_simp; ring
    rw [e, map_add, map_mul, mem_Gal.1 hg _ hp, mem_Gal.1 hg _ hm, hgδ]
  exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨hk, mem_Gal_adjoin.2 hgδ⟩, mem_Gal_adjoin.2 hδ₁⟩

theorem mul_sqrt_mem_kp_compositum (hd : 0 < d) (hd₁ : 0 < d₁) (h : δ ^ 2 = -(d : Qb)) (h₁ : δ₁ ^ 2 = -(d₁ : Qb)) :
    δ * δ₁ ∈ PolarisedDeformation.kp (k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁}) := by
  refine PolarisedDeformation.kb3.mem_maximalRealSubfield_iff_conj_fixed.2 ⟨IntermediateField.mul_mem _ ?_ ?_, fun c hc => by
    rw [map_mul, conj_sq hc hd h, conj_sq hc hd₁ h₁]; ring⟩
  · exact (le_sup_right.trans le_sup_left : IntermediateField.adjoin ℚ {δ} ≤ _)
      (IntermediateField.mem_adjoin_simple_self ℚ δ)
  · exact (le_sup_right : IntermediateField.adjoin ℚ {δ₁} ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ δ₁)

theorem neg_of_not (hd : 0 < d) (hd₁ : 0 < d₁) (h : δ ^ 2 = -(d : Qb)) (h₁ : δ₁ ^ 2 = -(d₁ : Qb)) {g : G}
    (hg : g ∈ Gal (PolarisedDeformation.kp (k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁})))
    (hgK : g ∉ Gal (k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁})) :
    g δ = -δ ∧ g δ₁ = -δ₁ := by
  have e1 : g δ = -δ := (pm g h).resolve_left fun e => hgK (key hd hd₁ h h₁ hg e)
  refine ⟨e1, ?_⟩
  have := mem_Gal.1 hg _ (mul_sqrt_mem_kp_compositum hd hd₁ h h₁)
  rw [map_mul, e1] at this
  have δ0 := ne0 hd h
  have : δ * g δ₁ = δ * -δ₁ := by linear_combination -this
  exact mul_left_cancel₀ δ0 this

end key

theorem half_int {δ : Qb} {d : ℕ} (h : δ ^ 2 = -(d : Qb)) (d7 : d % 8 = 7) : IsIntegral ℤ ((1 + δ) / 2) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, d + 1 = 4 * t := ⟨(d + 1) / 4, by omega⟩
  have ht' : (4 : Qb) * t = d + 1 := by have := congrArg (Nat.cast : ℕ → Qb) ht; push_cast at this; exact this.symm
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (t : ℤ), by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C]
  push_cast
  linear_combination (1 / 4 : Qb) * h + (1 / 4 : Qb) * ht'

theorem mem_of_inertia_map_eq_neg {δ : Qb} {d : ℕ} (h : δ ^ 2 = -(d : Qb)) (d7 : d % 8 = 7) {P : Ideal Zb} {g : G}
    (hI : g ∈ Ine P) (e : g δ = -δ) : (d : Zb) ∈ P := by
  let x : Zb := ⟨(1 + δ) / 2, half_int h d7⟩
  have hx : g • x - x ∈ P := hI x
  have ev : ((g • x - x : Zb) : Qb) = -δ := by
    show g ((1 + δ) / 2) - (1 + δ) / 2 = -δ
    rw [map_div₀, map_add, e]
    simp only [map_one, map_ofNat]
    ring
  have e2 : (g • x - x) * (g • x - x) = -(d : Zb) := by
    apply Subtype.val_injective
    show ((g • x - x : Zb) : Qb) * ((g • x - x : Zb) : Qb) = -((d : Zb) : Qb)
    rw [ev]
    push_cast
    linear_combination h
  have := P.mul_mem_left (g • x - x) hx
  rw [e2] at this
  exact (P.neg_mem_iff).1 this

theorem fd_K₀ {k : Fld} [NumberField k] [IsCMField k] {δ δ₁ : Qb} {d d₁ : ℕ} (hd : d.Prime) (hd₁ : d₁.Prime)
    (hne : d ≠ d₁) (d7 : d % 8 = 7) (d17 : d₁ % 8 = 7) (h : δ ^ 2 = -(d : Qb)) (h₁ : δ₁ ^ 2 = -(d₁ : Qb)) :
    PolarisedDeformation.Fd (k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁}) := by
  set K₀ := k ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁} with hK₀
  have hd0 := hd.pos
  have hd10 := hd₁.pos
  have fK : FiniteDimensional ℚ K₀ := by
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ₁}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ₁)
    infer_instance
  have δK : δ ∈ K₀ := (le_sup_right.trans le_sup_left : IntermediateField.adjoin ℚ {δ} ≤ K₀)
    (IntermediateField.mem_adjoin_simple_self ℚ δ)
  have δ₁K : δ₁ ∈ K₀ := (le_sup_right : IntermediateField.adjoin ℚ {δ₁} ≤ K₀)
    (IntermediateField.mem_adjoin_simple_self ℚ δ₁)
  refine ⟨{ tr := DworkFamily.BrauerDescentConjugateFields.tr_of (EichlerShimuraIwahori.GaloisClosureAndConjugation.fd_of_le inf_le_left fK) fun c hc => EichlerShimuraIwahori.IwahoriGaloisOrbit₂.conj_mem_gal_totallyReal₂ hc
            le := inf_le_left
            fd := fK
            two := fun g hg g' hg' hgK hg'K => ?_
            cx := fun c hc hcK => ?_
            unr := fun P hP g hg => ?_ },
    ⟨IntermediateField.adjoin ℚ {δ}, ⟨d, δ, hd0, h, rfl⟩, le_sup_right.trans le_sup_left, d, δ, d7,
      IntermediateField.mem_adjoin_simple_self ℚ δ, h⟩,
    d * d₁, δ * δ₁, TotallyRealModularity.SmoothingRotationAverages.not_sq hd hd₁ hne, K₀.mul_mem δK δ₁K, by rw [mul_pow, h, h₁]; push_cast; ring⟩
  · have e := (neg_of_not hd0 hd10 h h₁ hg hgK).1
    have e' := (neg_of_not hd0 hd10 h h₁ hg' hg'K).1
    exact key hd0 hd10 h h₁ (mul_mem hg hg') (by rw [AlgEquiv.mul_apply, e', map_neg, e, neg_neg])
  · have e := mem_Gal.1 hcK δ δK
    rw [conj_sq hc hd0 h] at e
    have h2 : (2 : Qb) * δ = 0 := by linear_combination -e
    exact ne0 hd0 h ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  · by_contra hgK
    obtain ⟨e, e₁⟩ := neg_of_not hd0 hd10 h h₁ hg.2 hgK
    exact TotallyRealModularity.SmoothingRotationAverages.two_primes hP hd hd₁ hne (mem_of_inertia_map_eq_neg h d7 hg.1 e) (mem_of_inertia_map_eq_neg h₁ d17 hg.1 e₁)

theorem solubleChainToSplitField_holds : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainToSplitField := by
  intro k _ _ P₀ hP₀ hspl
  have := hP₀
  obtain ⟨ℓ, hℓ, hℓP⟩ := CharactersWithLocalConditions.exists_prime_under P₀
  obtain ⟨d, δ, hd, -, d7, h, spE, -⟩ := TotallyRealModularity.SmoothingRotationAverages.exD {ℓ} 1
  obtain ⟨d₁, δ₁, hd₁, hlt, d17, h₁, spE₁, -⟩ := TotallyRealModularity.SmoothingRotationAverages.exD {ℓ} d
  have hne : d ≠ d₁ := by omega
  have fk : FiniteDimensional ℚ k := inferInstance
  have s1 := solStep_adj fk hd.pos h
  have s2 := solStep_adj s1.2.1 hd₁.pos h₁
  refine ⟨_, (Relation.ReflTransGen.single s1).tail s2, fd_K₀ hd hd₁ hne d7 d17 h h₁, fun g hg y hy => ?_⟩
  have hm := LocalLiftingRing.smul_max g hP₀
  have hl := (EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul g ℓ).2 hℓP
  exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨hy.2, spE ℓ (Finset.mem_singleton_self ℓ) hℓ _ hm hl hy.1⟩,
    spE₁ ℓ (Finset.mem_singleton_self ℓ) hℓ _ hm hl hy.1⟩

end EichlerShimuraIwahori.BiquadraticCMExtension
end
end
section
namespace EichlerShimuraIwahori
theorem supercuspidalBaseChangeExists_of_span_iwaC : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainInRangeExists → EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleBaseChangeApproximant → EichlerShimuraIwahori.SolubleBaseChangeStatements.LatticeSymmetricPairingExists → EichlerShimuraIwahori.SolubleBaseChangeStatements.RegularSemisimpleImagesSpan → EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace →
    EichlerShimuraIwahori.SplitSupercuspidalBaseChange.SupercuspidalBaseChangeExists := EichlerShimuraIwahori.SolubleBaseChangeExistence.supercuspidalBaseChangeExists_of
theorem solubleChainToSplitField_imp_inRange : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainToSplitField → EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainInRangeExists := EichlerShimuraIwahori.SolubleFieldPrimeOrbit.solubleChainInRangeExists_of_toSplitField
theorem supercuspidalBaseChange_of_solubleChain (hFd : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainToSplitField) : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleBaseChangeApproximant → EichlerShimuraIwahori.SolubleBaseChangeStatements.LatticeSymmetricPairingExists → EichlerShimuraIwahori.SolubleBaseChangeStatements.RegularSemisimpleImagesSpan → EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace →
    EichlerShimuraIwahori.SplitSupercuspidalBaseChange.SupercuspidalBaseChangeExists := supercuspidalBaseChangeExists_of_span_iwaC (solubleChainToSplitField_imp_inRange hFd)
theorem solubleChainToSplitField₂ : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainToSplitField := EichlerShimuraIwahori.BiquadraticCMExtension.solubleChainToSplitField_holds
theorem supercuspidalBaseChange_of_lattice_big : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleBaseChangeApproximant → EichlerShimuraIwahori.SolubleBaseChangeStatements.LatticeSymmetricPairingExists → EichlerShimuraIwahori.SolubleBaseChangeStatements.RegularSemisimpleImagesSpan → EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace → EichlerShimuraIwahori.SplitSupercuspidalBaseChange.SupercuspidalBaseChangeExists :=
  supercuspidalBaseChange_of_solubleChain solubleChainToSplitField₂
end EichlerShimuraIwahori
end
