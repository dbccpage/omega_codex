import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.PolynomialDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.TensorCongruences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace InteriorBoundaryAnnihilation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem kills_iso {T : Type} [CommRing T] {M N : ModuleCat.{0} T} (e : M ≅ N) (I : Ideal T) (h : Kills I M) :
    Kills I N := by
  intro t ht x
  obtain ⟨y, rfl⟩ : ∃ y, e.hom.hom y = x := ⟨e.inv.hom x, by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]⟩
  rw [← map_smul, h t ht, map_zero]
theorem kills_mul {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : Submodule T M) (J K : Ideal T)
    (hJ : ∀ t ∈ J, ∀ y ∈ P, t • y = 0) (hK : Kills K (M ⧸ P)) : Kills (J * K) M := by
  intro t ht x
  refine Submodule.mul_induction_on ht ?_ ?_
  · intro s hs u hu
    have : u • x ∈ P := (Submodule.Quotient.mk_eq_zero P).1 (by rw [Submodule.Quotient.mk_smul]; exact hK u hu _)
    rw [mul_smul, hJ s hs _ this]
  · intro u v hu hv; rw [add_smul, hu, hv, add_zero]
theorem ovP_disjoint_of_prime_ne {q₀ : ℕ} (hq : q₀.Prime) (hne : q₀ ≠ p) (w : Pl F) (h1 : w ∈ UnitaryTraceFormula.ovP F p)
    (h2 : w ∈ UnitaryTraceFormula.ovP F q₀) : False := by
  have hc : Nat.Coprime p q₀ := (Nat.coprime_primes (Fact.out : p.Prime) hq).2 (Ne.symm hne)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hc
  have e := congrArg (Int.cast : ℤ → 𝓞 F) huv
  push_cast at e
  have : (1 : 𝓞 F) ∈ w.asIdeal := by
    rw [← e]; exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
theorem core_fix (hBd : IntegralDuality.BdK) (hNil : WeightedShifting.HochschildSerreIdealPower) {n : ℕ} (a : Pl F) (o : Pl F → Fin n → ℕ) (d : ℕ)
    (V : maximalLevel n S a o →* Matrix (Fin d) (Fin d) (Ol p)) (m : Pl F → ℕ) (Γ : Subgroup (GLq F n)) (hΓ : Γ ≤ maximalLevel n S a o)
    (hC : lev n S m a o ≤ maximalLevel n S a o) (hΓC : Γ ≤ lev n S m a o) (hN : (Γ.subgroupOf (lev n S m a o)).Normal)
    (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k D : ℕ) (Iint Ifl : Ideal (HeckeRingGLAwayS p n S))
    (hint : ∀ q ≤ D, ∀ t ∈ Iint, ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
      (AutomorphicCohomology.coefficientModule A (mRep p k (V.comp (Subgroup.inclusion hΓ))) ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q, t • y = 0)
    (hflag : ∀ q ≤ D, ∀ Fl : Finset (Submodule F (Fin n → F)), Fl.Nonempty → (∀ U ∈ Fl, U ≠ ⊤ ∧ U ≠ ⊥) →
      (∀ U ∈ Fl, ∀ U' ∈ Fl, U ≤ U' ∨ U' ≤ U) → Kills Ifl (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer
        ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
          (AutomorphicCohomology.coefficientModule A (mRep p k (V.comp (Subgroup.inclusion hΓ))) ((rationalToAdelicGL₅ F n).comp Γ.subtype))) q)) :
    ∀ q ≤ D, Kills ((Iint * Ifl ^ (2 ^ n)) ^ (q + 1)) (TorsionLatticeCohomology A hC V k q) := by
  intro q hq
  have hG : ∀ b ≤ q, Kills (Iint * Ifl ^ (2 ^ n)) (TorsionLatticeCohomology A hΓ V k b) := by
    intro b hb
    obtain ⟨-, h2⟩ := hBd F Γ (Fin n → F) (HeckeRingGLAwayS p n S) ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) (IntegralDuality.InvariantSubspaceFamily.prop _)
      (AutomorphicCohomology.coefficientModule A (mRep p k (V.comp (Subgroup.inclusion hΓ))) ((rationalToAdelicGL₅ F n).comp Γ.subtype)) Ifl n b
      (fun W _ => (Submodule.finrank_le W).trans (by simp))
      (fun Fl hne hW hch j hj => hflag j (by omega) Fl hne hW hch)
    exact kills_mul _ Iint _ (fun t ht y hy => hint b (by omega) t ht y hy) h2
  haveI := hN
  exact hNil _ _ (Γ.subgroupOf (lev n S m a o))
    (AutomorphicCohomology.coefficientModule A (mRep p k (V.comp (Subgroup.inclusion hC))) ((rationalToAdelicGL₅ F n).comp (lev n S m a o).subtype)) _ q
    (fun b hb => kills_iso (groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe hΓC) (LinearEquiv.refl _ _)
      (fun g => rfl) b).symm _ (hG b hb))
end InteriorBoundaryAnnihilation
end NonPolarizableAndCovers.J
end
end
section
open scoped Matrix
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphyLiftingStatement (Ol Ql)
open WeightedShifting (Ok)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace CoefficientSummandAnnihilation
open AutomorphicCohomology AutomorphicCohomology.FunctionModuleMaps AutomorphicCohomology.CoefficientShortComplex AutomorphicCohomology.QuotientCoefficientAnnihilation AutomorphicCohomology.ScalarReductionEquivariance
variable {p : ℕ} [Fact p.Prime] {T 𝒢 Γ δ : Type} [CommRing T] [Algebra (Ol p) T] [Group 𝒢] [Group Γ] [Fintype δ]
  [DecidableEq δ] {K : Subgroup 𝒢}

theorem mRep_apply (k : ℕ) (W : Γ →* Matrix δ δ (Ol p)) (γ : Γ) (v : δ → Ok p k) (i : δ) :
    mRep p k W γ v i = ∑ j, W γ i j • v j := by
  show ((W γ).map (algebraMap (Ol p) (Ok p k)) *ᵥ v) i = _
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]

def mulPrimePowVec (m d : ℕ) : (δ → Ok p m) →ₗ[Ol p] (δ → Ok p (m + d)) := (inc (p : Ol p) m d).compLeft δ
def projPrimePowVec (m d : ℕ) : (δ → Ok p (m + d)) →ₗ[Ol p] (δ → Ok p d) := (prj (p : Ol p) m d).compLeft δ

theorem mulPrimePowVec_equivariant (W : Γ →* Matrix δ δ (Ol p)) (m d : ℕ) (γ : Γ) (v : δ → Ok p m) :
    mulPrimePowVec m d (mRep p m W γ v) = mRep p (m + d) W γ (mulPrimePowVec m d v) := by
  funext i
  simp only [mulPrimePowVec, LinearMap.compLeft_apply, Function.comp_apply, mRep_apply, map_sum, map_smul]

theorem projPrimePowVec_equivariant (W : Γ →* Matrix δ δ (Ol p)) (m d : ℕ) (γ : Γ) (v : δ → Ok p (m + d)) :
    projPrimePowVec m d (mRep p (m + d) W γ v) = mRep p d W γ (projPrimePowVec m d v) := by
  funext i
  simp only [projPrimePowVec, LinearMap.compLeft_apply, Function.comp_apply, mRep_apply, map_sum, map_smul]

theorem p_ne : (p : Ol p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem mulPrimePowVec_injective (m d : ℕ) : Function.Injective (mulPrimePowVec (p := p) (δ := δ) m d) := fun v w h =>
  funext fun i => inc_inj _ p_ne m d (congrFun h i)

theorem projPrimePowVec_mulPrimePowVec (m d : ℕ) (v : δ → Ok p m) : projPrimePowVec m d (mulPrimePowVec m d v) = 0 :=
  funext fun i => prj_inc _ m d (v i)

theorem projPrimePowVec_eq_zero_iff (m d : ℕ) (y : δ → Ok p (m + d)) : projPrimePowVec m d y = 0 ↔ ∃ x, mulPrimePowVec m d x = y := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => hx ▸ projPrimePowVec_mulPrimePowVec m d x⟩
  have hi : ∀ i, ∃ x, inc (p : Ol p) m d x = y i := fun i => (prj_ex _ m d (y i)).1 (congrFun h i)
  choose x hx using hi
  exact ⟨x, funext hx⟩

theorem projPrimePowVec_surjective (m d : ℕ) : Function.Surjective (projPrimePowVec (p := p) (δ := δ) m d) := fun y => by
  choose x hx using fun i => prj_surj (p : Ol p) m d (y i)
  exact ⟨x, funext hx⟩

theorem pow_succ_smul_cohW_eq_zero_of_le (a : (Level.triv (Ol p) K).Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix δ δ (Ol p)) (k q : ℕ) (t : T)
    (h : ∀ j ≤ q, ∀ x : coefficientCohomology a (mRep p k W) ι j, t • x = 0) :
    ∀ j ≤ q, ∀ m ≤ k, ∀ x : coefficientCohomology a (mRep p m W) ι j, t ^ (j + 1) • x = 0 := by
  intro j
  induction j with
  | zero =>
    intro _ m hm x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (DimensionShifting.dimShift_holds T Γ _ (sc_exact a ι (mRep p m W) (mRep p (m + d) W) (mRep p d W) (mulPrimePowVec m d) (projPrimePowVec m d)
      (mulPrimePowVec_equivariant W m d) (projPrimePowVec_equivariant W m d) (projPrimePowVec_mulPrimePowVec m d) (mulPrimePowVec_injective m d) (projPrimePowVec_eq_zero_iff m d) (projPrimePowVec_surjective m d)) t).1 1
      (fun y => by rw [pow_one]; exact h 0 (Nat.zero_le _) y) x
  | succ j ih =>
    intro hj m hm x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (DimensionShifting.dimShift_holds T Γ _ (sc_exact a ι (mRep p m W) (mRep p (m + d) W) (mRep p d W) (mulPrimePowVec m d) (projPrimePowVec m d)
      (mulPrimePowVec_equivariant W m d) (projPrimePowVec_equivariant W m d) (projPrimePowVec_mulPrimePowVec m d) (mulPrimePowVec_injective m d) (projPrimePowVec_eq_zero_iff m d) (projPrimePowVec_surjective m d)) t).2 j 1 (j + 1)
      (fun y => by rw [pow_one]; exact h (j + 1) hj y) (fun y => ih (by omega) d (by omega) y) x

end CoefficientSummandAnnihilation
end NonPolarizableAndCovers.J
end
end
section
open scoped Matrix
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphyLiftingStatement (Ol Ql)
open WeightedShifting (Ok)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace CoefficientDevissageProof
open AutomorphicCohomology AutomorphicCohomology.FunctionModuleMaps AutomorphicCohomology.CoefficientShortComplex AutomorphicCohomology.QuotientCoefficientAnnihilation AutomorphicCohomology.ScalarReductionEquivariance CoefficientSummandAnnihilation
variable {p : ℕ} [Fact p.Prime] {T 𝒢 Γ δ ε N : Type} [CommRing T] [Algebra (Ol p) T] [Group 𝒢] [Group Γ] [Fintype δ]
  [DecidableEq δ] [Fintype ε] [DecidableEq ε] {K : Subgroup 𝒢} [AddCommGroup N] [Module (Ol p) N]

def piRep (ρ : Representation (Ol p) Γ N) (ε : Type) : Representation (Ol p) Γ (ε → N) where
  toFun γ := LinearMap.pi fun j => (ρ γ).comp (LinearMap.proj j)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem piRep_apply (ρ : Representation (Ol p) Γ N) (γ : Γ) (f : ε → N) (j : ε) : piRep ρ ε γ f j = ρ γ (f j) := rfl

theorem smul_cohW_piRep_eq_zero (hC : CohIso) (a : (Level.triv (Ol p) K).Act T) (ι : Γ →* 𝒢) (ρ : Representation (Ol p) Γ N)
    (j : ℕ) (s : T) (h : ∀ x : coefficientCohomology a ρ ι j, s • x = 0) :
    ∀ x : coefficientCohomology a (piRep ρ ε) ι j, s • x = 0 := by
  obtain ⟨E⟩ := hC.2.2 T Γ ε (coefficientModule a (piRep ρ ε) ι) (fun _ => coefficientModule a ρ ι)
    (fun i => fnHom a ι (piRep ρ ε) ρ (LinearMap.proj i) (fun _ _ => rfl))
    ⟨fun F F' hFF => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => funext fun i =>
      congrArg (fun E : ArithmeticGroupCohomology.Fn a N => E.val x) (congrFun hFF i),
     fun G => ⟨⟨fun x i => (show ArithmeticGroupCohomology.Fn a N from G i).val x, fun k g => funext fun i => (show ArithmeticGroupCohomology.Fn a N from G i).2 k g⟩,
      funext fun i => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => rfl⟩⟩ j
  intro x
  apply E.injective
  rw [map_smul, map_zero]
  funext i
  exact h _

def reduceModPowCurried (e : ℕ) : (ε × δ → Ol p) →ₗ[Ol p] (ε → δ → Ok p e) :=
  LinearMap.pi fun j => LinearMap.pi fun i => (Submodule.mkQ _).comp (LinearMap.proj (j, i))

theorem reduceModPowCurried_apply (e : ℕ) (v : ε × δ → Ol p) (j : ε) (i : δ) : reduceModPowCurried e v j i = Submodule.Quotient.mk (v (j, i)) := rfl

theorem reduceModPowCurried_eq_zero_iff (e : ℕ) (y : ε × δ → Ol p) : reduceModPowCurried e y = 0 ↔ ∃ x, scalarMulPi ((p : Ol p) ^ e) x = y := by
  rw [← red_ex]
  exact ⟨fun h => funext fun ji => congrFun (congrFun h ji.1) ji.2, fun h => funext fun j => funext fun i => congrFun h (j, i)⟩

theorem reduceModPowCurried_surjective (e : ℕ) : Function.Surjective (reduceModPowCurried (p := p) (ε := ε) (δ := δ) e) := fun y => by
  obtain ⟨x, hx⟩ := red_surj (δ := ε × δ) (p : Ol p) e fun ji => y ji.1 ji.2
  exact ⟨x, funext fun j => funext fun i => congrFun hx (j, i)⟩

theorem red2_mulc_pow_eq_zero (e : ℕ) (v : ε × δ → Ol p) : reduceModPowCurried e (scalarMulPi ((p : Ol p) ^ e) v) = 0 := (reduceModPowCurried_eq_zero_iff e _).2 ⟨v, rfl⟩

theorem reduceModPowCurried_equivariant (W : Γ →* Matrix δ δ (Ol p)) (W'' : Γ →* Matrix ε ε (Ol p)) (Λ : Γ →* Matrix (ε × δ) (ε × δ) (Ol p)) (e : ℕ)
    (hΛ : ∀ γ j i j' i', Λ γ (j, i) (j', i') = W'' γ j j' * W γ i i')
    (hW : ∀ γ j j', (W'' γ - 1) j j' ∈ Ideal.span {(p : Ol p) ^ e}) (γ : Γ) (v : ε × δ → Ol p) :
    reduceModPowCurried e (matRep Λ γ v) = piRep (mRep p e W) ε γ (reduceModPowCurried e v) := by
  funext j i
  have h1 : ∀ j', Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ e}) (W'' γ j j') = if j = j' then 1 else 0 := fun j' => by
    rw [Ideal.Quotient.eq.2 (hW γ j j')]
    by_cases h : j = j' <;> simp [h, Matrix.one_apply]
  rw [piRep_apply, mRep_apply, reduceModPowCurried_apply, matRep_apply]
  change Ideal.Quotient.mk _ _ = ∑ i', W γ i i' • Ideal.Quotient.mk _ (v (j, i'))
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hΛ, map_sum, map_mul, h1, ite_mul, zero_mul, one_mul,
    Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun x _ => if_neg (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ j) h)]
  exact Finset.sum_congr rfl fun x _ => if_pos rfl

theorem keyW (a : (Level.triv (Ol p) K).Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix δ δ (Ol p)) (W'' : Γ →* Matrix ε ε (Ol p))
    (Λ : Γ →* Matrix (ε × δ) (ε × δ) (Ol p)) (e : ℕ) (hΛ : ∀ γ j i j' i', Λ γ (j, i) (j', i') = W'' γ j j' * W γ i i')
    (hW : ∀ γ j j', (W'' γ - 1) j j' ∈ Ideal.span {(p : Ol p) ^ e}) (j : ℕ) (s : T)
    (hs : ∀ x : coefficientCohomology a (piRep (mRep p e W) ε) ι j, s • x = 0) :
    ∀ x : coefficientCohomology a (matRep Λ) ι j, ∃ x', s • x = algebraMap (Ol p) T ((p : Ol p) ^ e) • x' := by
  intro x
  have hX := sc_exact a ι (matRep Λ) (matRep Λ) (piRep (mRep p e W) ε) (scalarMulPi ((p : Ol p) ^ e)) (reduceModPowCurried e) (mulc_matRep_comm Λ _)
    (reduceModPowCurried_equivariant W W'' Λ e hΛ hW) (red2_mulc_pow_eq_zero e) (mulc_injective _ (pow_ne_zero e p_ne)) (reduceModPowCurried_eq_zero_iff e) (reduceModPowCurried_surjective e)
  have hS := groupCohomology.mapShortComplex₂_exact hX j
  rw [ShortComplex.moduleCat_exact_iff] at hS
  have hS' : ∀ x₂ : coefficientCohomology a (matRep Λ) ι j,
      (groupCohomology.map (MonoidHom.id Γ) (fnHom a ι (matRep Λ) _ (reduceModPowCurried e) (reduceModPowCurried_equivariant W W'' Λ e hΛ hW)) j).hom x₂ = 0 →
      ∃ x₁ : coefficientCohomology a (matRep Λ) ι j,
        (groupCohomology.map (MonoidHom.id Γ) (fnHom a ι (matRep Λ) (matRep Λ) (scalarMulPi ((p : Ol p) ^ e)) (mulc_matRep_comm Λ _)) j).hom x₁
          = x₂ := hS
  obtain ⟨x', hx'⟩ := hS' (s • x) (by rw [map_smul]; exact hs _)
  refine ⟨x', ?_⟩
  rw [← hx']
  exact mapSmul _ _ _ (fun v => ProductAnnihilationDevissage.fnHom_mulc_eq_smul a ι Λ ((p : Ol p) ^ e) v) j x'

theorem pow_smul_mem_prime_pow_smul_of_kills (hC : CohIso) (a : (Level.triv (Ol p) K).Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix δ δ (Ol p))
    (W'' : Γ →* Matrix ε ε (Ol p)) (Λ : Γ →* Matrix (ε × δ) (ε × δ) (Ol p)) (e k q : ℕ) (t : T) (hek : e ≤ k)
    (hΛ : ∀ γ j i j' i', Λ γ (j, i) (j', i') = W'' γ j j' * W γ i i')
    (hW : ∀ γ j j', (W'' γ - 1) j j' ∈ Ideal.span {(p : Ol p) ^ e})
    (ht : ∀ j ≤ q, ∀ x : coefficientCohomology a (mRep p k W) ι j, t • x = 0) :
    ∀ j ≤ q, ∀ x : coefficientCohomology a (matRep Λ) ι j, ∃ x', t ^ (q + 1) • x = algebraMap (Ol p) T ((p : Ol p) ^ e) • x' := by
  intro j hj x
  have hK := pow_succ_smul_cohW_eq_zero_of_le a ι W k q t ht j hj e hek
  have hP := smul_cohW_piRep_eq_zero (ε := ε) hC a ι (mRep p e W) j _ hK
  obtain ⟨x', hx'⟩ := keyW a ι W W'' Λ e hΛ hW j _ hP x
  refine ⟨t ^ (q - j) • x', ?_⟩
  rw [smul_comm (algebraMap (Ol p) T _) (t ^ (q - j)) x', ← hx', ← mul_smul, ← pow_add,
    show q - j + (j + 1) = q + 1 by omega]

end CoefficientDevissageProof
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace RationalCoefficientCongruence
open AutomorphicCohomology.TensorUniformDenominator
section rat
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
theorem rat_const (c : ℂ) : Rat (fun _ => c : (T → GL (Fin n) ℂ) → ℂ) := ⟨0, MvPolynomial.C c, fun x => by simp⟩
theorem rat_add {f g : (T → GL (Fin n) ℂ) → ℂ} (hf : Rat f) (hg : Rat g) : Rat fun x => f x + g x := by
  obtain ⟨m, P, e⟩ := hf
  obtain ⟨m', P', e'⟩ := hg
  refine ⟨m + m', P * (∏ τ, DeterminantPolynomialAt τ) ^ m' + P' * (∏ τ, DeterminantPolynomialAt τ) ^ m, fun x => ?_⟩
  rw [map_add, ← Rat.bump e m' x, ← Rat.bump e' m x, add_comm m' m, add_mul]
theorem rat_sum {J : Type} (s : Finset J) {f : J → (T → GL (Fin n) ℂ) → ℂ} (h : ∀ j ∈ s, Rat (f j)) :
    Rat fun x => ∑ j ∈ s, f j x := by
  induction s using Finset.induction_on with
  | empty => simpa using rat_const (T := T) (n := n) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact rat_add (h a (by simp)) (ih fun j hj => h j (by simp [hj]))
end rat

variable {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

theorem entries_congr_one_of_mem_Km {τ : F →+* ℂ} {w : Pl F} (h : OvT ι τ w) (K mw : ℕ) (hm : K * Module.finrank ℚ F ≤ mw) (γ : GLq F n)
    (hγ : localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n mw) (i j : Fin n) :
    ∃ x : Ol p, (x : Ql p) = ι.symm (τ (γ.val i j)) ∧ x - (1 : Matrix (Fin n) (Fin n) (Ol p)) i j ∈ Ideal.span {(p : Ol p) ^ K} := by
  obtain ⟨e, ⟨-, e2⟩, e3⟩ := NonPolarizableAndCovers.UniformiserEmbeddings.ex_data ι h
  have hw : w ∈ UnitaryTraceFormula.ovP F p := NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.mem_placesOver_of_over h
  rw [AutomorphicCohomology.PrincipalCongruenceOpen.mem_congruenceSubgroup_iff₃] at hγ
  have key := AutomorphicCohomology.RamificationPadicEstimate.ext_le w p hw e e3 K mw hm _ (hγ.2 i j)
  refine AutomorphicCohomology.RamificationPadicEstimate.exists_integral_congr_of_norm_sub_le p _ _ K ?_
  have key' : ‖e (algebraMap F (Fv F w) (γ.val i j) - (1 : Matrix (Fin n) (Fin n) (Fv F w)) i j)‖
      ≤ ‖(p : Ql p)‖ ^ K := key
  rw [map_sub, e2] at key'
  by_cases hij : i = j
  · subst hij; simpa using key'
  · simpa [Matrix.one_apply_ne hij] using key'

theorem weight_factor_congr_one_of_mem_Km {d : ℕ} {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∃ c : ℕ,
    ∀ (τ : F →+* ℂ) (w : Pl F), OvT ι τ w → ∀ K mw : ℕ, K * Module.finrank ℚ F ≤ mw → c ≤ K → ∀ γ : GLq F n,
      localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n mw → ∀ u v, ∃ y : Ol p, (y : Ql p) = ι.symm (ξ (Matrix.GeneralLinearGroup.map τ γ) u v) ∧
        y - (1 : Matrix (Fin d) (Fin d) (Ol p)) u v ∈ Ideal.span {(p : Ol p) ^ (K - c)} := by
  obtain ⟨c, hc⟩ := AutomorphicCohomology.polynomialIdentity_holds p ι n d a ξ hξ
  refine ⟨c, fun τ w h K mw hm hK γ hγ u v => ?_⟩
  have e : Matrix.GeneralLinearGroup.map τ γ = Matrix.GeneralLinearGroup.map ι.toRingHom
      (Matrix.GeneralLinearGroup.map (ι.symm.toRingHom.comp τ) γ) := by
    rw [AutomorphicCohomology.MatrixRepresentationSubring.map_map]; congr 1; ext x; simp
  rw [e]
  exact hc K hK _ (fun i j => entries_congr_one_of_mem_Km ι h K mw hm γ hγ i j) u v

variable [IsCMField F]
open ComplexEmbedding (conjugate)
def weightPartialFactor (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) :
    ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix (∀ i : {i // Q i}, Fin (l.d i) × Fin (l.d' i)) (∀ i : {i // Q i}, Fin (l.d i) × Fin (l.d' i)) ℂ where
  toFun x := tn fun i : {i // Q i} => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) ⊗ₖ l.ξ' i (x (conjugate (AutomorphicRepresentationsGL.coE i)))
  map_one' := by
    simp only [Pi.one_apply, map_one, Matrix.one_kronecker_one]
    exact piKronecker_one₃
  map_mul' x y := by
    rw [piKronecker_mul₃]
    congr 1
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, Matrix.mul_kronecker_mul]

theorem weightPartialFactor_apply (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (x : (F →+* ℂ) → GL (Fin n) ℂ) (u v) :
    weightPartialFactor l Q x u v = ∏ i : {i // Q i}, l.ξ i (x (AutomorphicRepresentationsGL.coE i)) (u i).1 (v i).1 * l.ξ' i (x (conjugate (AutomorphicRepresentationsGL.coE i))) (u i).2 (v i).2 := rfl

theorem weightPartialFactor_rational (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (u v) : Rat fun x => weightPartialFactor l Q x u v :=
  Rat.prod _ fun i _ => (Rat.at (l.ξ i) (l.hw i.1).1 _ _ _).mul (Rat.at (l.ξ' i) (l.hw' i.1).1 _ _ _)

theorem weightPartialFactor_eq_one (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (x : (F →+* ℂ) → GL (Fin n) ℂ)
    (hx : ∀ i, Q i → x (AutomorphicRepresentationsGL.coE i) = 1 ∧ x (conjugate (AutomorphicRepresentationsGL.coE i)) = 1) : weightPartialFactor l Q x = 1 := by
  show tn _ = 1
  have : (fun i : {i // Q i} => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) ⊗ₖ l.ξ' i (x (conjugate (AutomorphicRepresentationsGL.coE i)))) = fun i => 1 := by
    funext i
    rw [(hx i.1 i.2).1, (hx i.1 i.2).2, map_one, map_one, Matrix.one_kronecker_one]
  rw [this]
  exact piKronecker_one₃

@[irreducible] def pairPredicateCompl (Q : AutomorphicRepresentationsGL.CP F → Prop) : AutomorphicRepresentationsGL.CP F → Prop := fun i => ¬ Q i

theorem pairPredicateCompl_iff (Q : AutomorphicRepresentationsGL.CP F → Prop) (i : AutomorphicRepresentationsGL.CP F) : pairPredicateCompl Q i ↔ ¬ Q i := by unfold pairPredicateCompl; exact Iff.rfl

theorem ent_split (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (γ : GLq F n) (x y : l.δ) :
    AutomorphicCohomology.SphericalLevelStatements.weightEntry l γ x y = weightPartialFactor l Q (cpt γ) (fun i => x i) (fun i => y i) *
      weightPartialFactor l (pairPredicateCompl Q) (cpt γ) (fun i => x i) (fun i => y i) := by
  have h1 : AutomorphicCohomology.SphericalLevelStatements.weightEntry l γ x y = ∏ i, (l.ξ i (cpt γ (AutomorphicRepresentationsGL.coE i)) (x i).1 (y i).1 *
      l.ξ' i (cpt γ (conjugate (AutomorphicRepresentationsGL.coE i))) (x i).2 (y i).2) := by
    show ∏ i, _ = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AutomorphicCohomology.TensorEntries.map_conj_map_embedding]
    rfl
  have h2 : ∏ i : {i // ¬ Q i}, (l.ξ i (cpt γ (AutomorphicRepresentationsGL.coE i)) (x i).1 (y i).1 *
      l.ξ' i (cpt γ (conjugate (AutomorphicRepresentationsGL.coE i))) (x i).2 (y i).2) = ∏ i : {i // pairPredicateCompl Q i}, (l.ξ i (cpt γ (AutomorphicRepresentationsGL.coE i)) (x i).1 (y i).1 *
      l.ξ' i (cpt γ (conjugate (AutomorphicRepresentationsGL.coE i))) (x i).2 (y i).2) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => (pairPredicateCompl_iff Q i).symm) _ _ fun _ => rfl
  rw [h1, weightPartialFactor_apply, weightPartialFactor_apply, ← h2]
  exact (Fintype.prod_subtype_mul_prod_subtype Q (fun i => l.ξ i (cpt γ (AutomorphicRepresentationsGL.coE i)) (x i).1 (y i).1 *
    l.ξ' i (cpt γ (conjugate (AutomorphicRepresentationsGL.coE i))) (x i).2 (y i).2)).symm

theorem weightPartialFactor_congr_one (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) : ∃ C : ℕ, ∀ (K : ℕ) (γ : GLq F n), C ≤ K →
    (∀ τ : F →+* ℂ, (∃ i, Q i ∧ (τ = AutomorphicRepresentationsGL.coE i ∨ τ = conjugate (AutomorphicRepresentationsGL.coE i))) → ∃ w mw, OvT ι τ w ∧
      K * Module.finrank ℚ F ≤ mw ∧ localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n mw) →
    ∀ u v, ∃ z : Ol p, (z : Ql p) = ι.symm (weightPartialFactor l Q (cpt γ) u v) ∧
      z - (1 : Matrix (∀ i : {i // Q i}, Fin (l.d i) × Fin (l.d' i)) (∀ i : {i // Q i}, Fin (l.d i) × Fin (l.d' i)) (Ol p)) u v ∈
        Ideal.span {(p : Ol p) ^ (K - C)} := by
  choose c hc using fun i : AutomorphicRepresentationsGL.CP F => weight_factor_congr_one_of_mem_Km (F := F) ι (l.hw i)
  choose c' hc' using fun i : AutomorphicRepresentationsGL.CP F => weight_factor_congr_one_of_mem_Km (F := F) ι (l.hw' i)
  refine ⟨Finset.univ.sup fun i => max (c i) (c' i), fun K γ hK hγ u v => ?_⟩
  have h1 : ∀ i, c i ≤ Finset.univ.sup fun i => max (c i) (c' i) := fun i =>
    (le_max_left _ _).trans (Finset.le_sup (f := fun i => max (c i) (c' i)) (Finset.mem_univ i))
  have h2 : ∀ i, c' i ≤ Finset.univ.sup fun i => max (c i) (c' i) := fun i =>
    (le_max_right _ _).trans (Finset.le_sup (f := fun i => max (c i) (c' i)) (Finset.mem_univ i))
  have g1 : ∀ i : {i // Q i}, ∃ z : Ol p, (z : Ql p) = ι.symm (l.ξ i (cpt γ (AutomorphicRepresentationsGL.coE i)) (u i).1 (v i).1) ∧
      z - (1 : Matrix _ _ (Ol p)) (u i).1 (v i).1 ∈ Ideal.span {(p : Ol p) ^ (K - Finset.univ.sup fun i => max (c i) (c' i))} :=
    fun i => by
      obtain ⟨w, mw, hw, hm, hγw⟩ := hγ _ ⟨i, i.2, Or.inl rfl⟩
      obtain ⟨z, hz1, hz2⟩ := hc i _ w hw K mw hm ((h1 i).trans hK) γ hγw (u i).1 (v i).1
      exact ⟨z, hz1, AutomorphicCohomology.MatrixRepresentationSubring.span_mono (h1 i) hz2⟩
  have g2 : ∀ i : {i // Q i}, ∃ z : Ol p, (z : Ql p) = ι.symm (l.ξ' i (cpt γ (conjugate (AutomorphicRepresentationsGL.coE i))) (u i).2 (v i).2) ∧
      z - (1 : Matrix _ _ (Ol p)) (u i).2 (v i).2 ∈ Ideal.span {(p : Ol p) ^ (K - Finset.univ.sup fun i => max (c i) (c' i))} :=
    fun i => by
      obtain ⟨w, mw, hw, hm, hγw⟩ := hγ _ ⟨i, i.2, Or.inr rfl⟩
      obtain ⟨z, hz1, hz2⟩ := hc' i _ w hw K mw hm ((h2 i).trans hK) γ hγw (u i).2 (v i).2
      exact ⟨z, hz1, AutomorphicCohomology.MatrixRepresentationSubring.span_mono (h2 i) hz2⟩
  choose z hz1 hz2 using g1
  choose z' hz1' hz2' using g2
  refine ⟨∏ i, z i * z' i, ?_, ?_⟩
  · show (Ol p).subtype (∏ i, z i * z' i) = _
    rw [map_prod, weightPartialFactor_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
    change (z i : Ql p) * (z' i : Ql p) = _
    rw [hz1, hz1']
  · rw [← AutomorphicCohomology.MatrixRepresentationTensor.one_pi]
    refine AutomorphicCohomology.MatrixRepresentationTensor.prod_sub _ _ _ fun i => ?_
    rw [← AutomorphicCohomology.MatrixRepresentationTensor.one_prod, ← Ideal.Quotient.eq, map_mul, map_mul, Ideal.Quotient.eq.2 (hz2 i), Ideal.Quotient.eq.2 (hz2' i)]

end RationalCoefficientCongruence
end NonPolarizableAndCovers.J
end
end
section
open scoped Matrix
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace StableLatticeIntegralConjugate
variable {p : ℕ} [Fact p.Prime] {H δ : Type} [Group H] [Fintype δ] [DecidableEq δ]

def translatesColumnLattice (σ : H →* Matrix δ δ (Ql p)) (T : Finset H) : Submodule (Ol p) (δ → Ql p) :=
  Submodule.span (Ol p) (Set.range fun x : T × δ => fun i => σ x.1 i x.2)

theorem col_mem (σ : H →* Matrix δ δ (Ql p)) (N : Subgroup H) (T : Finset H) (hT : ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N)
    (hN : ∀ x ∈ N, ∀ i j, σ x i j ∈ Ol p) (h : H) (j : δ) : (fun i => σ h i j) ∈ translatesColumnLattice σ T := by
  obtain ⟨t, ht, hx⟩ := hT h
  have e : (fun i => σ h i j) = ∑ k, (⟨σ (t⁻¹ * h) k j, hN _ hx k j⟩ : Ol p) • fun i => σ t i k := by
    funext i
    have : σ h = σ t * σ (t⁻¹ * h) := by rw [← map_mul, mul_inv_cancel_left]
    rw [this, Matrix.mul_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply]
    change _ = (σ (t⁻¹ * h) k j) * _
    ring
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨t, ht⟩, k), rfl⟩)

theorem stab (σ : H →* Matrix δ δ (Ql p)) (N : Subgroup H) (T : Finset H) (hT : ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N)
    (hN : ∀ x ∈ N, ∀ i j, σ x i j ∈ Ol p) (h : H) : ∀ v ∈ translatesColumnLattice σ T, σ h *ᵥ v ∈ translatesColumnLattice σ T := by
  have : translatesColumnLattice σ T ≤ (translatesColumnLattice σ T).comap (((σ h).mulVecLin).restrictScalars (Ol p)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    change σ h *ᵥ (fun i => σ x.1 i x.2) ∈ translatesColumnLattice σ T
    have e : σ h *ᵥ (fun i => σ x.1 i x.2) = fun i => σ (h * x.1) i x.2 := by
      funext i; rw [map_mul, Matrix.mul_apply]; rfl
    rw [e]
    exact col_mem σ N T hT hN _ _
  exact fun v hv => this hv

theorem single_mem (σ : H →* Matrix δ δ (Ql p)) (N : Subgroup H) (T : Finset H) (hT : ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N)
    (hN : ∀ x ∈ N, ∀ i j, σ x i j ∈ Ol p) (j : δ) : (Pi.single j 1 : δ → Ql p) ∈ translatesColumnLattice σ T := by
  have := col_mem σ N T hT hN 1 j
  rw [map_one] at this
  convert this using 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

theorem torsion (L : Submodule (Ol p) (δ → Ql p)) : Submodule.torsion (Ol p) L = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h0 : ((a : Ol p) : Ql p) ≠ 0 := fun h => nonZeroDivisors.ne_zero a.2 (Subtype.ext h)
  have h1 : ((a : Ol p) : Ql p) • (x : δ → Ql p) = 0 := by
    have := congrArg Subtype.val ha
    rw [Submonoid.smul_def, Submodule.coe_smul, Submodule.coe_zero] at this
    exact this
  rw [Submodule.mem_bot]
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h0)

theorem basis_ex (σ : H →* Matrix δ δ (Ql p)) (N : Subgroup H) (T : Finset H) (hT : ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N)
    (hN : ∀ x ∈ N, ∀ i j, σ x i j ∈ Ol p) : ∃ b : Module.Basis δ (Ol p) (translatesColumnLattice σ T),
      LinearIndependent (Ql p) fun i => (b i : δ → Ql p) := by
  have : Module.Finite (Ol p) (translatesColumnLattice σ T) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol p) (translatesColumnLattice σ T) := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (torsion _)
  have : Module.Free (Ol p) (translatesColumnLattice σ T) := Module.free_of_flat_of_isLocalRing
  let b0 := Module.Free.chooseBasis (Ol p) (translatesColumnLattice σ T)
  have li : ∀ {κ : Type} (b : Module.Basis κ (Ol p) (translatesColumnLattice σ T)), LinearIndependent (Ql p) fun i => (b i : δ → Ql p) :=
    fun b => (LinearIndependent.iff_fractionRing (Ol p) (Ql p)).1
      (b.linearIndependent.map' (translatesColumnLattice σ T).subtype (Submodule.ker_subtype _))
  have sp : Submodule.span (Ql p) (Set.range fun i => (b0 i : δ → Ql p)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have col : ∀ x : translatesColumnLattice σ T, (x : δ → Ql p) ∈ Submodule.span (Ql p) (Set.range fun i => (b0 i : δ → Ql p)) := fun x => by
      have hx := congrArg Subtype.val (b0.linearCombination_repr x)
      rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Submodule.coe_smul]
      change ((b0.repr x i : Ol p) : Ql p) • (b0 i : δ → Ql p) ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hy : y = ∑ j, y j • (Pi.single j 1 : δ → Ql p) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (col ⟨_, single_mem σ N T hT hN j⟩)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (Ol p) (translatesColumnLattice σ T)) = Fintype.card δ := by
    let bq := Module.Basis.mk (li b0) sp.ge
    have := Module.finrank_eq_card_basis bq
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  exact ⟨b0.reindex (Fintype.equivOfCardEq hcard), li _⟩

theorem lattice (σ : H →* Matrix δ δ (Ql p)) (N : Subgroup H) (T : Finset H) (hT : ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N)
    (hN : ∀ x ∈ N, ∀ i j, σ x i j ∈ Ol p) : ∃ (G G' : Matrix δ δ (Ql p)) (W : H →* Matrix δ δ (Ol p)),
      G * G' = 1 ∧ G' * G = 1 ∧ ∀ h, (W h).map (fun o : Ol p => (o : Ql p)) = G' * σ h * G := by
  obtain ⟨b, hb⟩ := basis_ex σ N T hT hN
  let G : Matrix δ δ (Ql p) := Matrix.of fun i k => (b k : δ → Ql p) i
  have hG : IsUnit G := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hb
  have hG1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).1 hG)
  have hG2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).1 hG)
  let M : H →* Matrix δ δ (Ql p) :=
    { toFun := fun h => G⁻¹ * σ h * G
      map_one' := by rw [map_one, Matrix.mul_one, hG2]
      map_mul' := fun x y => by
        rw [map_mul]
        calc G⁻¹ * (σ x * σ y) * G = G⁻¹ * σ x * (G * G⁻¹) * σ y * G := by rw [hG1]; simp [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc] }
  have hint : ∀ h i j, ∃ o : Ol p, (Ol p).subtype o = M h i j := fun h i j => by
    let x : translatesColumnLattice σ T := ⟨σ h *ᵥ (b j : δ → Ql p), stab σ N T hT hN h _ (b j).2⟩
    refine ⟨b.repr x i, ?_⟩
    have hx := congrArg Subtype.val (b.sum_repr x)
    rw [Submodule.coe_sum] at hx
    have e1 : σ h *ᵥ (b j : δ → Ql p) = G *ᵥ fun k => ((b.repr x k : Ol p) : Ql p) := by
      rw [← show (x : δ → Ql p) = σ h *ᵥ (b j : δ → Ql p) from rfl, ← hx]
      funext i'
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_smul]
      change ((b.repr x k : Ol p) : Ql p) * _ = _
      ring
    have e2 : M h i j = (G⁻¹ *ᵥ (σ h *ᵥ (b j : δ → Ql p))) i := by
      show (G⁻¹ * σ h * G) i j = _
      rw [Matrix.mul_assoc]
      rfl
    rw [e2, e1, Matrix.mulVec_mulVec, hG2, Matrix.one_mulVec]
    rfl
  refine ⟨G, G⁻¹, AutomorphicCohomology.MatrixRepresentationTensor.restr (Ol p).subtype Subtype.val_injective M hint, hG1, hG2, fun h => ?_⟩
  ext i j
  exact AutomorphicCohomology.MatrixRepresentationTensor.restr_apply (Ol p).subtype Subtype.val_injective M hint h i j

end StableLatticeIntegralConjugate
end NonPolarizableAndCovers.J
end
end
