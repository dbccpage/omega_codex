import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.DifferenceOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open ArithmeticGroupCohomology (Level LocalisationVanishes)
open LocallySymmetricDeRham (pullLev)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.GroupAlgebraIdealTwist
variable {𝒢 𝒢' H : Type} [Group 𝒢] [Group 𝒢'] [Group H]
theorem gen_mem (L : Level ℂ 𝒢) (k : L.K) : MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 (L.χ k).val ∈ L.ideal :=
  Ideal.subset_span ⟨k, rfl⟩
theorem ideal_mono {L L' : Level ℂ 𝒢} (h : L'.K ≤ L.K) (hχ : ∀ u : L'.K, L.χ ⟨u, h u.2⟩ = L'.χ u) {x : MonoidAlgebra ℂ 𝒢}
    (hx : x ∈ L'.ideal) : x ∈ L.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := gen_mem L ⟨k.1, h k.2⟩
    rw [hχ k] at this
    exact this
  | zero => simp
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Ideal.mul_mem_left _ _ hx
theorem pull_ideal (p : 𝒢' →* 𝒢) (q : 𝒢 →* 𝒢') (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) (L : Level ℂ 𝒢)
    {x : MonoidAlgebra ℂ 𝒢'} (hx : MonoidAlgebra.mapDomain p x ∈ L.ideal) : x ∈ (pullLev p L).ideal := by
  have key : ∀ y ∈ L.ideal, MonoidAlgebra.mapDomain q y ∈ (pullLev p L).ideal := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      have m : q k.1 ∈ (pullLev p L).K := by show p (q k.1) ∈ L.K; rw [hpq]; exact k.2
      have := gen_mem (pullLev p L) ⟨_, m⟩
      have e : (pullLev p L).χ ⟨_, m⟩ = L.χ k := by
        show L.χ (p.subgroupComap L.K ⟨_, m⟩) = _
        congr 1
        exact Subtype.ext (hpq _)
      rw [e] at this
      have e' : MonoidAlgebra.mapDomain q (MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 (L.χ k).val) =
          MonoidAlgebra.single (q k.1) (1 : ℂ) - MonoidAlgebra.single 1 (L.χ k).val := by
        have := map_sub (MonoidAlgebra.mapDomainRingHom ℂ q) (MonoidAlgebra.single k.1 (1 : ℂ)) (MonoidAlgebra.single 1 (L.χ k).val)
        simpa [MonoidAlgebra.mapDomain_single] using this
      rw [e']; exact this
    | zero => simp
    | add x y _ _ hx hy => rw [MonoidAlgebra.mapDomain_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, MonoidAlgebra.mapDomain_mul]
      exact Ideal.mul_mem_left _ _ hx
  have e : ∀ x : MonoidAlgebra ℂ 𝒢', MonoidAlgebra.mapDomain q (MonoidAlgebra.mapDomain p x) = x := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hs, ht]
    | single h c => simp [MonoidAlgebra.mapDomain_single, hqp]
  have := key _ hx
  rwa [e] at this
theorem map_coeff (p : 𝒢' →* 𝒢) (hp : Function.Injective p) (x : MonoidAlgebra ℂ 𝒢') (g : 𝒢') :
    (MonoidAlgebra.mapDomain p x).coeff (p g) = x.coeff g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hs, ht]
  | single h c =>
    by_cases e : h = g
    · subst e; simp [MonoidAlgebra.mapDomain_single]
    · have e' : p h ≠ p g := fun x => e (hp x)
      simp [MonoidAlgebra.mapDomain_single, e, e']
theorem op_comp {L L' : Level ℂ 𝒢} {T σ : Type} [CommRing T] [Algebra ℂ T] (hL : ∀ x, x ∈ L'.ideal → x ∈ L.ideal) (a : L.Act T)
    (b : L'.Act (MvPolynomial σ ℂ)) (s : σ → T) (h : ∀ i, a.op (s i) - b.op (MvPolynomial.X i) ∈ L.ideal)
    (p : MvPolynomial σ ℂ) : a.op (MvPolynomial.aeval s p) - b.op p ∈ L.ideal := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e1 := a.alg c
    have e2 := hL _ (b.alg c)
    have : a.op (MvPolynomial.aeval s (MvPolynomial.C c : MvPolynomial σ ℂ)) - b.op (MvPolynomial.C c) =
        (a.op (algebraMap ℂ T c) - algebraMap ℂ _ c) - (b.op (algebraMap ℂ _ c) - algebraMap ℂ _ c) := by
      simp [MvPolynomial.algebraMap_eq]
    rw [this]; exact sub_mem e1 e2
  | add p q hp hq =>
    have e : a.op (MvPolynomial.aeval s (p + q)) - b.op (p + q) = (a.op (MvPolynomial.aeval s p + MvPolynomial.aeval s q) -
        (a.op (MvPolynomial.aeval s p) + a.op (MvPolynomial.aeval s q))) + (a.op (MvPolynomial.aeval s p) - b.op p) +
        (a.op (MvPolynomial.aeval s q) - b.op q) - (b.op (p + q) - (b.op p + b.op q)) := by
      rw [map_add]; abel
    rw [e]
    exact sub_mem (add_mem (add_mem (a.add _ _) hp) hq) (hL _ (b.add _ _))
  | mul_X p i hp =>
    have e : a.op (MvPolynomial.aeval s (p * MvPolynomial.X i)) - b.op (p * MvPolynomial.X i) =
        (a.op (MvPolynomial.aeval s p * s i) - a.op (MvPolynomial.aeval s p) * a.op (s i)) +
        (a.op (MvPolynomial.aeval s p) - b.op p) * a.op (s i) + b.op p * (a.op (s i) - b.op (MvPolynomial.X i)) -
        (b.op (p * MvPolynomial.X i) - b.op p * b.op (MvPolynomial.X i)) := by
      rw [map_mul, MvPolynomial.aeval_X]; noncomm_ring
    rw [e]
    exact sub_mem (add_mem (add_mem (a.mul _ _) (a.mem (s i) _ hp)) (Ideal.mul_mem_left _ _ (h i))) (hL _ (b.mul _ _))
theorem map_twist (p : 𝒢' →* 𝒢) (hi : Function.Injective p) (hs : Function.Surjective p) (ν : 𝒢 →* ℂˣ) (x : MonoidAlgebra ℂ 𝒢)
    (x' : MonoidAlgebra ℂ 𝒢') (h : ∀ g, x'.coeff g = x.coeff (p g) * (ν (p g) : ℂ)) : MonoidAlgebra.mapDomain p x' = twist ν x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  obtain ⟨g, rfl⟩ := hs g
  rw [map_coeff p hi, twist_coeff, h, mul_comm]
theorem twist_map (j : H →* 𝒢) (ν : 𝒢 →* ℂˣ) (r : MonoidAlgebra ℂ H) :
    twist ν (MonoidAlgebra.mapDomain j r) = MonoidAlgebra.mapDomain j (twist (ν.comp j) r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c => simp [MonoidAlgebra.mapDomain_single, twist_single]
theorem twist_inj (ν : 𝒢 →* ℂˣ) : Function.Injective (twist ν) := fun x y e => by
  have := congrArg (twist ν⁻¹) e
  rwa [AutomorphicCohomology.CharacterTwistCohomology.inv_twist, AutomorphicCohomology.CharacterTwistCohomology.inv_twist] at this
theorem map_finsum_inj {M M' α : Type} [AddCommMonoid M] [AddCommMonoid M'] (φ : M →+ M') (hφ : Function.Injective φ) (s : Set α) (f : α → M) :
    φ (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, φ (f x) := by
  have hs : Function.support (fun x => φ (f x)) = Function.support f := by
    ext x
    simp only [Function.mem_support, ne_eq]
    rw [← map_zero φ]
    exact hφ.ne_iff
  by_cases hf : (s ∩ Function.support f).Finite
  · exact AddMonoidHom.map_finsum_mem' φ hf
  · rw [finsum_mem_eq_zero_of_infinite hf, finsum_mem_eq_zero_of_infinite (by rwa [hs]), map_zero]
theorem twist_dbl (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) (ν : 𝒢 →* ℂˣ) (hK : ∀ k ∈ Kw, ν (j k) = 1) :
    twist ν (ArithmeticGroupCohomology.dbl ℂ j Kw δ) = (ν (j δ) : ℂ) • ArithmeticGroupCohomology.dbl ℂ j Kw δ := by
  have hc : (ν (j δ) : ℂ) ≠ 0 := Units.ne_zero _
  have e1 := map_finsum_inj (twist ν).toLinearMap.toAddMonoidHom (twist_inj ν)
    (MulAction.orbit Kw (δ : H ⧸ Kw)) (fun h => MonoidAlgebra.single (j h.out) (1 : ℂ))
  have e2 := map_finsum_inj (AddMonoidHom.mk' (fun x : MonoidAlgebra ℂ 𝒢 => (ν (j δ) : ℂ) • x) (smul_add _))
    (fun x y e => by
      have := congrArg (((ν (j δ) : ℂ))⁻¹ • ·) e
      simpa [smul_inv_smul₀ hc, inv_smul_smul₀ hc] using this)
    (MulAction.orbit Kw (δ : H ⧸ Kw)) (fun h => MonoidAlgebra.single (j h.out) (1 : ℂ))
  refine Eq.trans e1 (Eq.trans ?_ e2.symm)
  refine finsum_mem_congr rfl fun h hh => ?_
  obtain ⟨k, rfl⟩ := hh
  have hq : ((k.1 * δ : H) : H ⧸ Kw) = (((k • (δ : H ⧸ Kw)).out : H) : H ⧸ Kw) := (QuotientGroup.out_eq' _).symm
  obtain ⟨k', h1, hk'⟩ : ∃ k' ∈ Kw, (k • (δ : H ⧸ Kw)).out = k.1 * δ * k' :=
    ⟨_, QuotientGroup.eq.1 hq, by group⟩
  show twist ν (MonoidAlgebra.single _ 1) = (ν (j δ) : ℂ) • MonoidAlgebra.single _ 1
  rw [twist_single, MonoidAlgebra.smul_single, hk', map_mul, map_mul, map_mul, map_mul, hK _ k.2, hK _ h1]
  simp
end AutomorphicCohomology.GroupAlgebraIdealTwist
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TwistCharacterVanishing
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ)
def nuH (x : ℝ) : GLa E N →* ℂˣ where
  toFun g := Units.mk0 ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N))) ^ x : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) x).ne')
  map_one' := Units.ext (by
    have : ((1, 1) : AutomorphicRepresentationsGL.GA E (Fin N)) = 1 := rfl
    simp [this, AutomorphicRepresentationsGL.adelicDet_one, AutomorphicRepresentationsGL.ideleNorm_one₂])
  map_mul' g h := Units.ext (by
    have : ((1, g * h) : AutomorphicRepresentationsGL.GA E (Fin N)) = (1, g) * (1, h) := by simp
    simp only [Units.val_mk0, Units.val_mul]
    rw [this, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le]
    push_cast; rfl)
variable {E N}
theorem nu_val (x : ℝ) (g : GLa E N) : (nuH E N x g : ℂ) = ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N))) ^ x : ℝ) : ℂ) := rfl
theorem nu_prod (x : ℝ) {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) {g : GLa E N}
    (hg : g ∈ prodGL J) : nuH E N x g = 1 := by
  refine Units.ext ?_
  rw [nu_val]
  have e : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N))) = 1 := by
    have h1 : ∀ v, ‖AutomorphicRepresentationsGL.ev v g.val.det‖ = 1 := fun v => by
      have m : localComponentGL v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := hJ v ((Subgroup.mem_iInf.1 hg) v)
      have := SymplecticTransfer.norm_det_integralGLSubgroup m
      rw [← this, (AutomorphicRepresentationsGL.ev v).map_det]; rfl
    simp [AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, h1]
  simp [e]
theorem nu_loc (x : ℝ) (w : Pl E) (r : GLv (Fin N) w) : (nuH E N x (localToAdelicGL w r) : ℂ) = ((‖r.val.det‖ : ℝ) : ℂ) ^ (x : ℂ) := by
  rw [nu_val, show ((1, localToAdelicGL w r) : AutomorphicRepresentationsGL.GA E (Fin N)) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w r from rfl, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion,
    Complex.ofReal_cpow (norm_nonneg _)]
  rfl
theorem nu_integralGLSubgroup (x : ℝ) (w : Pl E) {r : GLv (Fin N) w} (h : r ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) : nuH E N x (localToAdelicGL w r) = 1 := by
  refine Units.ext ?_
  rw [nu_loc, SymplecticTransfer.norm_det_integralGLSubgroup h]; simp
theorem nuH_locGL_tk (x : ℝ) (w : Pl E) {k : ℕ} (hk : k ≤ N) : (nuH E N x (localToAdelicGL w (UnitaryTraceFormula.tk w N k)) : ℂ) =
    (((SymplecticTransfer.qv w : ℝ) ^ (-(k : ℝ) * x) : ℝ) : ℂ) := by
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := by have := SymplecticTransfer.two_le_residueCard₃ w; linarith
  rw [nu_loc]
  have e : ‖(UnitaryTraceFormula.tk w N k).val.det‖ = (SymplecticTransfer.qv w : ℝ) ^ (-(k : ℝ)) := by
    have : (UnitaryTraceFormula.tk w N k).val.det = ((SymplecticTransfer.unif w ^ k : (Fv E w)ˣ) : Fv E w) := congrArg Units.val (UnitaryTraceFormula.BoxProductExpansion.det_uniformiserDiagonal hk)
    rw [this, Units.val_pow_eq_pow_val, norm_pow, SymplecticTransfer.norm_unif, Real.rpow_neg q0.le, Real.rpow_natCast, inv_pow]
  rw [e, ← Complex.ofReal_cpow (Real.rpow_nonneg q0.le _), ← Real.rpow_mul q0.le]
section ops
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev eI : GLa E (n + 1) →* GfN E n := (e0 E (n + 1)).symm.toMulEquiv.toMonoidHom
theorem groupIso_apply_inverse (x : GLa E (n + 1)) : eN E n (eI x) = x := (e0 E (n + 1)).toMulEquiv.apply_symm_apply x
theorem inverse_apply_groupIso (x : GfN E n) : eI (eN E n x) = x := (e0 E (n + 1)).toMulEquiv.symm_apply_apply x
theorem eN_injective : Function.Injective (eN E n) := fun x y e => by rw [← inverse_apply_groupIso x, e, inverse_apply_groupIso]
theorem eN_surjective : Function.Surjective (eN E n) := fun x => ⟨_, groupIso_apply_inverse x⟩
theorem map_sub' {G G' : Type} [Group G] [Group G'] (p : G →* G') (x y : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomain p (x - y) = MonoidAlgebra.mapDomain p x - MonoidAlgebra.mapDomain p y :=
  map_sub (MonoidAlgebra.mapDomainRingHom ℂ p) x y
theorem map_smul' {G G' : Type} [Group G] [Group G'] (p : G →* G') (c : ℂ) (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomain p (c • x) = c • MonoidAlgebra.mapDomain p x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [smul_add, MonoidAlgebra.mapDomain_add, hs, ht, MonoidAlgebra.mapDomain_add, smul_add]
  | single h c' => simp [MonoidAlgebra.mapDomain_single, MonoidAlgebra.smul_single]
theorem mem_levN_ideal_of_mapDomain_mem {L : Level ℂ (GLa E (n + 1))} {x : MonoidAlgebra ℂ (GfN E n)}
    (h : MonoidAlgebra.mapDomain (eN E n) x ∈ L.ideal) : x ∈ (pulledBackGeneralLinearLevel L).ideal :=
  pull_ideal (eN E n) eI groupIso_apply_inverse inverse_apply_groupIso L h
variable {L L₀ : Level ℂ (GLa E (n + 1))} {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
def OperatorCoefficientsRelated (x : ℝ) (a : L.Act T) (a' : (pulledBackGeneralLinearLevel L).Act T) : Prop := ∀ t g, (a'.op t).coeff g =
  (a.op t).coeff (eN E n g) * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, eN E n g) : AutomorphicRepresentationsGL.GA E _)) ^ x : ℝ) : ℂ)
theorem map_op {x : ℝ} {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} (hc : OperatorCoefficientsRelated x a a') (t : T) :
    MonoidAlgebra.mapDomain (eN E n) (a'.op t) = twist (nuH E _ x) (a.op t) :=
  map_twist _ eN_injective eN_surjective _ _ _ fun g => hc t g
theorem cmp_ops {x : ℝ} {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} {b : L₀.Act T'} {b' : (pulledBackGeneralLinearLevel L₀).Act T'} (hc : OperatorCoefficientsRelated x a a')
    (hc' : OperatorCoefficientsRelated x b b') (ν1 : ∀ u ∈ L.K, nuH E _ x u = 1) {τ : T} {t : T'} (h : a.op τ - b.op t ∈ L.ideal) :
    a'.op τ - b'.op t ∈ (pulledBackGeneralLinearLevel L).ideal := by
  apply mem_levN_ideal_of_mapDomain_mem
  rw [map_sub', map_op hc, map_op hc', ← map_sub]
  exact twist_ideal L _ ν1 h
theorem nu_lev {S : Finset (Pl E)} (hLS : IsProductLevelGL L S) (x : ℝ) : ∀ u ∈ L.K, nuH E _ x u = 1 := fun u hu => by
  obtain ⟨J, hJ, e, -⟩ := hLS.prod
  exact nu_prod x (fun w => (hJ.1 w).2) (e ▸ hu)
theorem mapDomain_eN_tN (v : Pl E) (k : ℕ) : MonoidAlgebra.mapDomain (eN E n) (tN (n := n) v k) =
    ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) (UnitaryTraceFormula.tk v (n + 1) k) := by
  have inj : Function.Injective (MonoidAlgebra.mapDomainRingHom ℂ (eN E n)).toAddMonoidHom := fun x y e => by
    have := congrArg (MonoidAlgebra.mapDomain (eI (E := E) (n := n))) e
    have key : ∀ x : MonoidAlgebra ℂ (GfN E n), MonoidAlgebra.mapDomain (eI (E := E) (n := n)) (MonoidAlgebra.mapDomain (eN E n) x) = x := fun x => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add s t hs ht => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hs, ht]
      | single h c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, inverse_apply_groupIso]
    exact (key x).symm.trans (this.trans (key y))
  refine (map_finsum_inj _ inj _ _).trans (finsum_mem_congr rfl fun h _ => ?_)
  show MonoidAlgebra.mapDomain _ (MonoidAlgebra.single _ _) = _
  rw [MonoidAlgebra.mapDomain_single, MonoidHom.comp_apply, groupIso_apply_inverse]
theorem op_sub_nuH_smul_tN {x : ℝ} {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} (hc : OperatorCoefficientsRelated x a a') (ν1 : ∀ u ∈ L.K, nuH E _ x u = 1) {v : Pl E} {k : ℕ}
    {t : T} (h : ActsAsSphericalHeckeOperator a v k t) : a'.op t - (nuH E _ x (localToAdelicGL v (UnitaryTraceFormula.tk v (n + 1) k)) : ℂ) • tN (n := n) v k ∈ (pulledBackGeneralLinearLevel L).ideal := by
  apply mem_levN_ideal_of_mapDomain_mem
  rw [map_sub', map_op hc, map_smul', mapDomain_eN_tN, ← twist_dbl (localToAdelicGL v) _ _ _ fun k hk => nu_integralGLSubgroup x v hk, ← map_sub]
  exact twist_ideal L _ ν1 h
end ops
section misc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem iso_congr {N r : ℕ} {S : Finset (Pl E)} {c c' : Pl E → ℕ → ℂ} (h : ∀ v ∉ S, ∀ k ∈ Finset.Icc 1 N, c v k = c' v k)
    (hc : IsIsobaricEigensystem N r S c) : IsIsobaricEigensystem N r S c' := by
  obtain ⟨B, h1, h2, h3, h4⟩ := hc
  exact ⟨B, h1, h2, h3, fun v hv => ⟨(h4 v hv).1, fun k hk => by rw [← h v hv k hk]; exact (h4 v hv).2 k hk⟩⟩
variable {T M M' : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M']
theorem dies_of_linearEquiv₂ (m : Ideal T) (e : M ≃ₗ[T] M') (h : LocalisationVanishes m M) : LocalisationVanishes m M' := by
  obtain ⟨t, ht, hk⟩ := h
  refine ⟨t, ht, fun x => ?_⟩
  have := hk (e.symm x)
  rw [← map_smul, LinearEquiv.map_eq_zero_iff] at this
  exact this
theorem dies_ker_prod (θ : T →ₐ[ℂ] ℂ) (h : LocalisationVanishes (RingHom.ker θ) M) (h' : LocalisationVanishes (RingHom.ker θ) M') : LocalisationVanishes (RingHom.ker θ) (M × M') := by
  obtain ⟨t, ht, hk⟩ := h
  obtain ⟨t', ht', hk'⟩ := h'
  refine ⟨t * t', fun e => ?_, fun x => ?_⟩
  · rw [RingHom.mem_ker, map_mul, mul_eq_zero] at e
    exact e.elim (fun e => ht (RingHom.mem_ker.2 e)) fun e => ht' (RingHom.mem_ker.2 e)
  · refine Prod.ext ?_ ?_
    · show (t * t') • x.1 = 0
      rw [mul_comm, mul_smul, hk, smul_zero]
    · show (t * t') • x.2 = 0
      rw [mul_smul, hk', smul_zero]
theorem dies_fst_of_prod {m : Ideal T} (h : LocalisationVanishes m (M × M')) : LocalisationVanishes m M := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, fun x => congrArg Prod.fst (hk (x, 0))⟩
theorem dies_snd_of_prod {m : Ideal T} (h : LocalisationVanishes m (M × M')) : LocalisationVanishes m M' := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, fun x => congrArg Prod.snd (hk (0, x))⟩
end misc
end AutomorphicCohomology.TwistCharacterVanishing
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TranslationOperatorMap
section tr
variable {𝒢 Γ N N' T : Type} [Group 𝒢] [Group Γ] [CommRing T] [Algebra ℂ T] {L : Level ℂ 𝒢} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N']
theorem transl_eq (u : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    u (ArithmeticGroupCohomology.transl N t f g) = ArithmeticGroupCohomology.transl N' t (fun y => u (f y)) g := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnMap (a : L.Act T) (e : N ≃ₗ[ℂ] N') : ArithmeticGroupCohomology.Fn a N ≃ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun f := ⟨fun g => e (f.val g), fun k g => by
    show e (f.val _) = _ • e (f.val _)
    rw [← map_smul]; exact congrArg _ (f.2 k _)⟩
  invFun f := ⟨fun g => e.symm (f.val g), fun k g => by
    show e.symm (f.val _) = _ • e.symm (f.val _)
    rw [← map_smul]; exact congrArg _ (f.2 k _)⟩
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => map_add e _ _
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show e (ArithmeticGroupCohomology.transl N _ f.val _) = ArithmeticGroupCohomology.transl N' _ (fun y => e (f.val y)) g
    exact transl_eq (e : N →ₗ[ℂ] N') _ f.val g
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun g => e.symm_apply_apply _
  right_inv f := ArithmeticGroupCohomology.Fn.ext fun g => e.apply_symm_apply _
theorem coh_tr (hC : CohIso) (a : L.Act T) (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N') (ι : Γ →* 𝒢) (e : N ≃ₗ[ℂ] N')
    (he : ∀ γ v, e (ρ γ v) = ρ' γ (e v)) (k : ℕ) : Nonempty (coefficientCohomology a ρ ι k ≃ₗ[T] coefficientCohomology a ρ' ι k) :=
  hC.1 T Γ Γ (MulEquiv.refl Γ) (coefficientModule a ρ ι) (coefficientModule a ρ' ι) (fnMap a e) (fun γ x => Subtype.ext (funext fun g => he γ _)) k
end tr
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem wt_red (hH : HighestWeightDecomposition) {wt : (E →+* ℂ) → Fin (n + 1) → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GLq E (n + 1)) V} (hw : IsWt wt ρ) : ∃ (l : GeneralLinearWeight E (n + 1)) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ),
      l.Uni ∧ l.a = wt ∧ IsAlgebraicWeightRep W ∧ (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
      ∃ e : V ≃ₗ[ℂ] (l.δ → ℂ), ∀ γ v, e (ρ γ v) = matRep W γ (e v) := by
  obtain ⟨l₀, e₀, ha, he⟩ := hw
  obtain ⟨-, l, P, P', hla, hPP, hPP', hPe, hU⟩ := (hH E (n + 1)).2 l₀
  obtain ⟨⟨W, hW, hWe⟩, -⟩ := (hH E (n + 1)).2 l
  refine ⟨l, W, hU, hla.trans ha, hW, hWe, e₀.trans (Matrix.toLin'OfInv hPP' hPP), fun γ v => ?_⟩
  show P *ᵥ e₀ (ρ γ v) = W γ *ᵥ (P *ᵥ e₀ v)
  have e1 : e₀ (ρ γ v) = Matrix.of (l₀.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) *ᵥ e₀ v := by
    funext p
    rw [he γ v p]; rfl
  rw [e1, Matrix.mulVec_mulVec, hPe, hWe, Matrix.mulVec_mulVec]
theorem coh_top (hC : CohIso) {L : Level ℂ (GLa E (n + 1))} {T δ : Type} [CommRing T] [Algebra ℂ T] [Fintype δ] [DecidableEq δ] (a : L.Act T)
    (W : GLq E (n + 1) →* Matrix δ δ ℂ) (k : ℕ) :
    Nonempty (coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) k ≃ₗ[T]
      coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E _) k) := by
  have ht : standardParabolic E (n + 1) ∅ = ⊤ := by simp [standardParabolic]
  exact hC.1 T _ _ ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv) (coefficientModule a _ _) (coefficientModule a _ _) (LinearEquiv.refl T _)
    (fun γ x => rfl) k
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
def CNu (u : GeneralLinearDatum l) : Prop := ∀ (L : Level ℂ (GLa E (n + 1))) S, IsProductLevelGL L S →
  OpenLev (pulledBackGeneralLinearLevel L) ∧ IsCompact ((pulledBackGeneralLinearLevel L).K : Set (GfN E n)) ∧ (pulledBackGeneralLinearLevel L).K ≤ KfN E n ∧
  ∀ (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T), ∃ a' : (pulledBackGeneralLinearLevel L).Act T, OperatorCoefficientsRelated (-l.ex / 2) a a' ∧
    ∀ (σ : Finset ℕ) (Δ : Subgroup (GiN E n × GfN E n)) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ),
      (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
      (∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) → LocallySymmetricDeRham.Disc Δ ∧
      Nonempty (latticeCoefficientCohomology u.w Δ a' 0 ≃ₗ[T] coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) 0) ∧
      ∀ k, Nonempty (latticeCoefficientCohomology u.w Δ a' (k + 1) ≃ₗ[T]
        coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) (k + 1) ×
        coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) k)
theorem comparison_identity (h1 : CohIso) (h2 : ZSplit) (h3 : TwChar) (hN : GeneralLinearCohomologyComparison) (u : GeneralLinearDatum l) : CNu u := hN h1 h2 h3 E n l u
theorem dies_cohG_parabolic (hF : Flat) (hCalc : Calc) (hD : DeRhamIsomorphism) (hS : SphEx) (u : GeneralLinearDatum l) (hC : CNu u) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ) (hWa : IsAlgebraicWeightRep W)
    (hWe : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hLS : IsProductLevelGL L S)
    {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (a' : (pulledBackGeneralLinearLevel L).Act T) (hc : OperatorCoefficientsRelated (-l.ex / 2) a a') (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ActsAsSphericalHeckeOperator a v j (s v j)) (hI : ¬ IsIsobaricEigensystem (n + 1) 2 S fun v j => θ (s v j)) (σ : Finset ℕ)
    (hσ : ParabolicCohomologyVanishing E (n + 1) 2 σ) {Δ : Subgroup (GiN E n × GfN E n)} (hΔ : ∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) (j : ℕ) :
    LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w Δ a' j) := by
  obtain ⟨-, m, m0, hLP, hle, hχ⟩ := hS E (n + 1) L S hLS
  obtain ⟨⟨b, hb⟩, -⟩ := hS E (n + 1) (principalLevel₂ (n + 1) m) S hLP
  obtain ⟨oL, cL, -, -⟩ := hC L S hLS
  obtain ⟨oP, cP, -, hP⟩ := hC (principalLevel₂ (n + 1) m) S hLP
  obtain ⟨b', hb', hcoh⟩ := hP _ b
  obtain ⟨disc, e0', e1'⟩ := hcoh σ Δ W hWe hΔ
  let s' : {v : Pl E // v ∉ S} × Fin (n + 1) → T := fun p => s p.1.1 (p.2.val + 1)
  let θ₀ : TS S (n + 1) →ₐ[ℂ] ℂ := θ.comp (MvPolynomial.aeval s')
  have hI' : ¬ IsIsobaricEigensystem (n + 1) 2 S (heckeEigensystemOfHom θ₀) := fun h => hI (iso_congr (fun v hv k hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    have hh : v ∉ S ∧ 1 ≤ k ∧ k ≤ n + 1 := ⟨hv, k1, k2⟩
    rw [heckeEigensystemOfHom, dif_pos hh]
    simp only [θ₀, AlgHom.comp_apply, MvPolynomial.aeval_X, s']
    congr 2
    omega) h)
  have D := fun k => hσ S m b l.δ W θ₀ k m0 hb hWa hI'
  have key : LocalisationVanishes (RingHom.ker θ₀) (latticeCoefficientCohomology u.w Δ b' j) := by
    cases j with
    | zero => obtain ⟨f⟩ := e0'; exact dies_of_linearEquiv₂ _ f.symm (D 0)
    | succ j => obtain ⟨f⟩ := e1' j; exact dies_of_linearEquiv₂ _ f.symm (dies_ker_prod θ₀ (D _) (D _))
  obtain ⟨t, ht, hk⟩ := key
  have hL' : ∀ x, x ∈ (principalLevel₂ (E := E) (n + 1) m).ideal → x ∈ L.ideal := fun x hx => ideal_mono hle (fun u => hχ u) hx
  have hab : a.op (MvPolynomial.aeval s' t) - b.op t ∈ L.ideal := op_comp hL' a b s' (fun p => by
    have e1 : ActsAsSphericalHeckeOperator a p.1.1 (p.2.val + 1) (s' p) := hs _ p.1.2 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have e2 := hL' _ (hb p)
    have := sub_mem e1 e2
    rwa [sub_sub_sub_cancel_right] at this) t
  refine ⟨MvPolynomial.aeval s' t, fun e => ht e, fun x => ?_⟩
  exact lvl_kill u.w u.finiteAdelicGLGroupData hCalc hF hD u.lie.star disc oL oP cL cP (L := pulledBackGeneralLinearLevel L) (L' := pulledBackGeneralLinearLevel (principalLevel₂ (n + 1) m))
    (fun x hx => hle hx) (fun v => (hχ ⟨_, v.2⟩).symm) a' b' _ t j (cmp_ops hc hb' (nu_lev hLS _) hab) hk x
end AutomorphicCohomology.TranslationOperatorMap
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling AutomorphicCohomology.TranslationOperatorMap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.LocalComponentTwistIso
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem alg_tw {w : Pl E} (ρ : Rp (GLv (Fin N) w)) (x : ℝ) (r : MonoidAlgebra ℂ (GLv (Fin N) w)) (y : ρ.Y) :
    (ρ.tw (x : ℂ)).π.asAlgebraHom r y = ρ.π.asAlgebraHom (twist ((nuH E N x).comp (localToAdelicGL w)) r) y := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp; rfl
  | add s t hs ht =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hs ht
  | single g c =>
    rw [twist_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    show c • ((((‖g.val.det‖ : ℝ) : ℂ) ^ (x : ℂ)) • ρ.π g y) = (c * ((nuH E N x (localToAdelicGL w g) : ℂ))) • ρ.π g y
    rw [nu_loc, mul_smul]
theorem alg_iso {H : Type} [Group H] {a b : Rp H} (e : a.Y ≃ₗ[ℂ] b.Y) (he : ∀ g y, e (a.π g y) = b.π g (e y)) (r : MonoidAlgebra ℂ H) (y : a.Y) :
    e (a.π.asAlgebraHom r y) = b.π.asAlgebraHom r (e y) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | single g c => simp [Representation.asAlgebraHom_single, he]
theorem tw_iso (π : Cusp E (Fin N)) (w : Pl E) (x : ℝ) : ∃ e : (π.loc w).Y ≃ₗ[ℂ] ((π.twAbs (x : ℂ)).loc w).Y,
    (∀ r y, ((π.twAbs (x : ℂ)).loc w).π.asAlgebraHom r (e y) = e ((π.loc w).π.asAlgebraHom (twist ((nuH E N x).comp (localToAdelicGL w)) r) y)) ∧
    ∀ g y, ((π.twAbs (x : ℂ)).loc w).π g (e y) = (nuH E N x (localToAdelicGL w g) : ℂ) • e ((π.loc w).π g y) := by
  have h1 := (LocalHarmonicAnalysis.locAll.1 E N (π.twAbs (x : ℂ)) w).2.2.1 _ ((LocalHarmonicAnalysis.locAll.1 E N π w).2.2.2.2.1 (x : ℂ))
  obtain ⟨e, he⟩ := h1
  let e' : (π.loc w).Y ≃ₗ[ℂ] ((π.twAbs (x : ℂ)).loc w).Y := e
  refine ⟨e', fun r y => ?_, fun g y => ?_⟩
  · exact (alg_iso e he r y).symm.trans (congrArg e (alg_tw (π.loc w) x r y))
  · exact (he g y).symm.trans ((map_smul e' _ _).trans (by rw [nu_loc]))
theorem nu_neg (x : ℝ) : nuH E N (-x) = (nuH E N x)⁻¹ := by
  ext g
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, nu_val, nu_val, Real.rpow_neg (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le]
  push_cast; rfl
end AutomorphicCohomology.LocalComponentTwistIso
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling AutomorphicCohomology.TranslationOperatorMap AutomorphicCohomology.LocalComponentTwistIso
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TwistEigenspaceDegree
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem mem_par (u : GeneralLinearDatum l) {C : Cusps (SymmetricSpaceGL E n) (latticeImage u.d.g) (KfN E n) n} {F : Flags C} (hCu : IsStandardCuspSystem u.d C F) (σ : Finset (Fin n))
    (hσ : σ.Nonempty) (x : GiN E n × GfN E n) : x ∈ parabolicRationalPoints (latticeImage u.d.g) (F.par σ) ↔
      x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) (σ.image fun j => j.val + 1) := by
  have e : x ∈ parabolicRationalPoints (latticeImage u.d.g) (F.par σ) ↔ x ∈ u.Γ ∧ x.1 ∈ (F.par σ).P := Iff.rfl
  rw [e, F.mem σ hσ]
  refine and_congr_right fun _ => ?_
  simp only [hCu.par, standardParabolic, Subgroup.mem_iInf, Finset.mem_image]
  constructor
  · rintro h i _ ⟨j, hj, rfl⟩
    exact h j hj i
  · intro h j hj i
    exact h i _ ⟨j, hj, rfl⟩
theorem tw_eig {T : Type} [CommRing T] [Algebra ℂ T] {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hLS : IsProductLevelGL L S) (a : L.Act T) (a' : (pulledBackGeneralLinearLevel L).Act T)
    {x : ℝ} (hc : OperatorCoefficientsRelated x a a') (θ : T →ₐ[ℂ] ℂ) (Pi' : Cusp E (Fin (n + 1))) (hz : ∀ w, ∃ z : (Pi'.loc w).Y, z ≠ 0 ∧
      (∀ g (h : localToAdelicGL w g ∈ L.K), (Pi'.loc w).π g z = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z) ∧ ∀ t r,
        MonoidAlgebra.mapDomain (eN E n) (a'.op t) - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal → (Pi'.loc w).π.asAlgebraHom r z = θ t • z) :
    LocEig a θ (Pi'.twAbs (x : ℂ)) := fun w => by
  obtain ⟨z, z0, zK, zE⟩ := hz w
  obtain ⟨e, e1, e2⟩ := tw_iso Pi' w x
  refine ⟨e z, fun h => z0 (by simpa using h), fun g h => ?_, fun t r hr => ?_⟩
  · rw [e2, nu_lev hLS x _ h, zK g h, map_smul]; simp
  · rw [e1, zE t _ ?_, map_smul]
    rw [map_op hc, ← twist_map, ← map_sub]
    exact twist_ideal L _ (nu_lev hLS x) hr
set_option maxHeartbeats 1600000 in
theorem deg_core (hG : GeneralLinearCohomologyInputs) (u : GeneralLinearDatum l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hLS : IsProductLevelGL L S)
    {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (a' : (pulledBackGeneralLinearLevel L).Act T) (hc : OperatorCoefficientsRelated (-l.ex / 2) a a') (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ActsAsSphericalHeckeOperator a v j (s v j)) (hI : ¬ IsIsobaricEigensystem (n + 1) 2 S fun v j => θ (s v j))
    (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ) (hWa : IsAlgebraicWeightRep W)
    (hWe : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ))
    (hPar : ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < n + 1) → ParabolicCohomologyVanishing E (n + 1) 2 σ) (k : ℕ)
    (hnd : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' k)) : (cohomologyBottomDegree E (n + 1) ≤ k ∧ k ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1) ∧
      ∃ Pi : Cusp E (Fin (n + 1)), Pi.Wt l.a ∧ LocEig a θ Pi := by
  obtain ⟨hIn, hDeRh, hKM, hKP, hFin, hInjC, hCharacterProjectionTrace, hCoh, hZ, hNil, hTw, hRes, hSph, hHWD, hGN, hGraysonHeightProperties, hCusp, hCohN, hWig, hPsi, hPur, hLoc, hWtN,
    hArch, hVec, hCore, hD1, hD2, hEig, hDat⟩ := hG
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id hIn
  have cn := comparison_identity hCoh hZ hTw hCohN u
  obtain ⟨oL, cL, kL, -⟩ := cn L S hLS
  obtain ⟨C, F, hCu⟩ := hCusp hGraysonHeightProperties hD1 hD2 E n u.d u.lie
  have hPd : ∀ σ : Finset (Fin n), σ.Nonempty → ∀ j, LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w (parabolicRationalPoints (latticeImage u.d.g) (F.par σ)) a' j) := fun σ hσ j => by
    obtain ⟨j₀, hj₀⟩ := hσ
    exact dies_cohG_parabolic hFl hCalc hDeRh hSph u cn W hWa hWe hLS a a' hc θ s hs hI _
      (hPar _ ⟨j₀.val + 1, Finset.mem_image.2 ⟨j₀, hj₀, rfl⟩, by omega, by omega⟩) (mem_par u hCu σ ⟨j₀, hj₀⟩) j
  obtain ⟨c, cF, cD, cd, cC, cN, cE⟩ := hCore hIn hDeRh hKM hKP hFin _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.lie.star u.d.g (pulledBackGeneralLinearLevel L) (KfN E n) n C F T a' θ k
    kL oL cL hPd hnd
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.d.g u.M u.i u.smoothSymmetricSpaceGL u.harm
  obtain ⟨y, ψ, yI, yD, pF, pD, pd, pc, pS, pP, pE, pΦ, pI⟩ := hCharacterProjectionTrace hIn _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.d.g u.M u.i u.smoothSymmetricSpaceGL u.harm h hH (pulledBackGeneralLinearLevel L) oL cL T
    (fun x => a'.op x) (fun x => θ x) k c (fun x => a'.mem x) cF cD cd cC cE
  obtain ⟨-, c2, -, -, -⟩ := hCalc _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.Γ (pulledBackGeneralLinearLevel L)
  have hψ : ψ = 0 := by
    by_contra p0
    have q0 : ∀ v : Pl E, (SymplecticTransfer.qv v : ℂ) ≠ 0 := fun v => by
      have := SymplecticTransfer.two_le_residueCard₃ v
      exact Complex.ofReal_ne_zero.2 (by linarith)
    let Cq : Pl E → ℕ → ℂ := fun v k => (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)
    have Cq0 : ∀ v k, Cq v k ≠ 0 := fun v k => by
      simp only [Cq, ne_eq, Complex.cpow_eq_zero_iff, not_and]
      exact fun h => absurd h (q0 v)
    have e := hPsi hEig hDat hWig hEP hCalc hSmoo E n l u L S ψ (fun v k => θ (s v k) * (Cq v k)⁻¹) hLS pF pd pc pS pP pΦ p0 (fun v hv k hk => by
      obtain ⟨-, -, -, -, -, -, -, -, hid⟩ := c2 ψ pF
      have hr := op_sub_nuH_smul_tN hc (nu_lev hLS _) (hs v hv k hk)
      have e1 := hid.1 _ hr
      rw [heckeActionForm_sub_left, heckeActionForm_smul_left₂, sub_eq_zero, (pE (s v k)).1] at e1
      have e2 : (nuH E (n + 1) (-l.ex / 2) (localToAdelicGL v (UnitaryTraceFormula.tk v (n + 1) k)) : ℂ) = Cq v k := by
        rw [nuH_locGL_tk _ _ (Finset.mem_Icc.1 hk).2, Complex.ofReal_cpow (by have := SymplecticTransfer.two_le_residueCard₃ v; linarith)]
        simp only [Cq]
        congr 1
        push_cast; ring
      rw [e2] at e1
      rw [mul_comm, mul_smul, e1, smul_smul, inv_mul_cancel₀ (Cq0 v k), one_smul])
    exact hI (iso_congr (fun v hv k hk => by
      simp only [Cq]
      rw [mul_assoc, inv_mul_cancel₀ (Cq0 v k), mul_one]) e)
  subst hψ
  have hy : y ≠ 0 := by
    rintro rfl
    refine cN (hDual hFl hCalc _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.lie.star u.d.g (pulledBackGeneralLinearLevel L) oL cL c k cF cD cd fun c' f1 _ f2 f3 => ?_)
    rw [← pI c' f1 f2 f3, map_zero]
    simp [formInnerProduct]
  obtain ⟨Zs, Pi', y', hcor, y'0, hZs, hsub, hloc⟩ := (hVec E n l u L S hLS).1 T (fun x => a'.op x) (fun x => θ x) y hy yI (fun x => (pE x).2)
  obtain ⟨hW, hR⟩ := hWtN hPur hLoc E n l u Zs Pi' y' hcor y'0 hZs
  obtain ⟨p, hp⟩ : ∃ p, u.i y' p ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : u.i y' = 0 := funext h
    first
      | exact y'0 (u.harm.inj (h0.trans (map_zero u.i).symm))
      | exact y'0 (u.harm.inj (by rw [map_zero]; exact funext h))
  have hk : p.1.card = k := by
    by_contra hne
    exact hsub p hp (repr_zero (hH.rep y p) fun x => yD x p hne)
  have hz : (-(l.ex : ℂ) / 2) = ((-l.ex / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hz] at hW
  have hR' := hR p hp
  rw [hk] at hR'
  refine ⟨hR', Pi'.twAbs ((-l.ex / 2 : ℝ) : ℂ), hW, tw_eig hLS a a' hc θ Pi' fun w => ?_⟩
  obtain ⟨z, z0, zK, zE⟩ := hloc w
  exact ⟨z, z0, zK, fun t r hr => zE t r hr⟩
theorem top_of : TopOf := by
  intro hG E _ _ N hN hPar wt V _ _ ρ L S T _ _ a θ s k hw hLS hs hx hI
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hG' := hG
  obtain ⟨hIn, hDeRh, hKM, hKP, hFin, hInjC, hCharacterProjectionTrace, hCoh, hZ, hNil, hTw, hRes, hSph, hHWD, hGN, hGraysonHeightProperties, hCusp, hCohN, hWig, hPsi, hPur, hLoc, hWtN,
    hArch, hVec, hCore, hD1, hD2, hEig, hDat⟩ := hG
  obtain ⟨l, W, hU, hla, hWa, hWe, e, he⟩ := wt_red hHWD hw
  obtain ⟨groupStructure₂, lgf, hex⟩ := hGN E n
  obtain ⟨u⟩ := hex l hU
  obtain ⟨-, -, -, hL⟩ := comparison_identity hCoh hZ hTw hCohN u L S hLS
  obtain ⟨a', hc, hcoh⟩ := hL T a
  have hΔ : ∀ x, x ∈ u.Γ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨-, e0', e1'⟩ := hcoh ∅ u.Γ W hWe hΔ
  have tr : ∀ j, LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) j) →
      LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) j) := fun j h => by
    obtain ⟨f⟩ := coh_top hCoh a W j
    obtain ⟨f'⟩ := coh_tr hCoh a ρ (matRep W) (rationalToAdelicGL₅ E (n + 1)) e he j
    exact dies_of_linearEquiv₂ _ f'.symm (dies_of_linearEquiv₂ _ f h)
  have n1 : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' (k + 1)) := fun h => by
    obtain ⟨f⟩ := e1' k
    exact hx (tr k (dies_snd_of_prod (dies_of_linearEquiv₂ _ f h)))
  have n0 : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' k) := fun h => by
    cases k with
    | zero => obtain ⟨f⟩ := e0'; exact hx (tr 0 (dies_of_linearEquiv₂ _ f h))
    | succ k => obtain ⟨f⟩ := e1' k; exact hx (tr _ (dies_fst_of_prod (dies_of_linearEquiv₂ _ f h)))
  obtain ⟨⟨r1, -⟩, Pi, hW, hE⟩ := deg_core hG' u hLS a a' hc θ s hs hI W hWa hWe hPar k n0
  obtain ⟨⟨-, r2⟩, -⟩ := deg_core hG' u hLS a a' hc θ s hs hI W hWa hWe hPar (k + 1) n1
  exact ⟨⟨r1, by omega⟩, Pi, hla ▸ hW, hE⟩
end AutomorphicCohomology.TwistEigenspaceDegree
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CentralDirectionStep
def CentralDirectionWedgeContraction : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ Zs Pi y (k : ℕ), u.d.cor Zs Pi → y ≠ 0 → (∀ p, u.i y p ∈ Zs) →
  (∀ p, p.1.card ≠ k → u.i y p = 0) → ∃ y', y' ≠ 0 ∧ (∀ p, u.i y' p ∈ Zs) ∧
    ((∀ p, p.1.card ≠ k + 1 → u.i y' p = 0) ∨ (0 < k ∧ ∀ p, p.1.card ≠ k - 1 → u.i y' p = 0))
end AutomorphicCohomology.CentralDirectionStep
end
end
