import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.PolynomialIdentity
section
open scoped Matrix Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MatrixRepresentationTensor
variable {Γ : Type} [Group Γ]
def tens {R : Type} [CommRing R] {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    [∀ j, DecidableEq (κ j)] (τ : ∀ j, Γ →* Matrix (κ j) (κ j) R) : Γ →* Matrix (∀ j, κ j) (∀ j, κ j) R where
  toFun g := Matrix.of fun a b => ∏ j, τ j g (a j) (b j)
  map_one' := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      simp only [map_one, Matrix.of_apply, Matrix.one_apply_ne h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  map_mul' g h := by
    ext a b
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, Finset.prod_univ_sum,
      Fintype.piFinset_univ, Finset.prod_mul_distrib]
theorem tens_apply {R : Type} [CommRing R] {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    [∀ j, DecidableEq (κ j)] (τ : ∀ j, Γ →* Matrix (κ j) (κ j) R) (g : Γ) (a b : ∀ j, κ j) :
    tens τ g a b = ∏ j, τ j g (a j) (b j) := rfl
def kron {R : Type} [CommRing R] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Γ →* Matrix α α R) (σ' : Γ →* Matrix β β R) : Γ →* Matrix (α × β) (α × β) R where
  toFun g := Matrix.kroneckerMap (· * ·) (σ g) (σ' g)
  map_one' := by rw [map_one, map_one]; exact Matrix.one_kronecker_one
  map_mul' g h := by rw [map_mul, map_mul]; exact Matrix.mul_kronecker_mul _ _ _ _
theorem kron_apply {R : Type} [CommRing R] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Γ →* Matrix α α R) (σ' : Γ →* Matrix β β R) (g : Γ) (a b : α × β) :
    kron σ σ' g a b = σ g a.1 b.1 * σ' g a.2 b.2 := rfl
def restr {K B : Type} [CommRing K] [CommRing B] {σ : Type} [Fintype σ] [DecidableEq σ] (φ : B →+* K)
    (hφ : Function.Injective φ) (f : Γ →* Matrix σ σ K) (h : ∀ g i j, ∃ b, φ b = f g i j) : Γ →* Matrix σ σ B where
  toFun g := Matrix.of fun i j => (h g i j).choose
  map_one' := by
    ext i j
    apply hφ
    rw [Matrix.of_apply, (h 1 i j).choose_spec, map_one]
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
  map_mul' g g' := by
    ext i j
    apply hφ
    rw [Matrix.of_apply, (h _ i j).choose_spec, map_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Matrix.of_apply, Matrix.of_apply, (h g i x).choose_spec, (h g' x j).choose_spec]
theorem restr_apply {K B : Type} [CommRing K] [CommRing B] {σ : Type} [Fintype σ] [DecidableEq σ] (φ : B →+* K)
    (hφ : Function.Injective φ) (f : Γ →* Matrix σ σ K) (h : ∀ g i j, ∃ b, φ b = f g i j) (g : Γ) (i j : σ) :
    φ (restr φ hφ f h g i j) = f g i j := (h g i j).choose_spec
theorem prod_sub {R : Type} [CommRing R] (I : Ideal R) {J : Type} [Fintype J] (x y : J → R) (h : ∀ j, x j - y j ∈ I) :
    ∏ j, x j - ∏ j, y j ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl fun j _ => Ideal.Quotient.eq.2 (h j)
theorem one_pi {R : Type} [CommRing R] {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, DecidableEq (κ j)]
    (a b : ∀ j, κ j) : ∏ j, (1 : Matrix (κ j) (κ j) R) (a j) (b j) = (1 : Matrix (∀ j, κ j) (∀ j, κ j) R) a b := by
  by_cases h : a = b
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
theorem one_prod {R : Type} [CommRing R] {α β : Type} [DecidableEq α] [DecidableEq β] (a b : α × β) :
    (1 : Matrix α α R) a.1 b.1 * (1 : Matrix β β R) a.2 b.2 = (1 : Matrix (α × β) (α × β) R) a b := by
  by_cases h : a = b
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    by_cases h1 : a.1 = b.1
    · rw [Matrix.one_apply_ne (fun e => h (Prod.ext h1 e)), mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]
end MatrixRepresentationTensor
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MatrixRepresentationSubring
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
def fac (l : GeneralLinearWeight F n) (i : AutomorphicRepresentationsGL.CP F) :
    GLq F n →* Matrix (Fin (l.d i) × Fin (l.d' i)) (Fin (l.d i) × Fin (l.d' i)) ℂ :=
  MatrixRepresentationTensor.kron ((l.ξ i).comp (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i)))
    ((l.ξ' i).comp ((Matrix.GeneralLinearGroup.map (starRingEnd ℂ)).comp (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i))))
def weightMatrixRep (l : GeneralLinearWeight F n) : GLq F n →* Matrix l.δ l.δ ℂ := MatrixRepresentationTensor.tens (fac l)
theorem weightMatrixRep_apply (l : GeneralLinearWeight F n) (γ : GLq F n) (x y : l.δ) : weightMatrixRep l γ x y = SphericalLevelStatements.weightEntry l γ x y := rfl
def phi {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (l : GeneralLinearWeight F n) : GLq F n →* Matrix l.δ l.δ (Ql p) :=
  (ι.symm.toRingHom.mapMatrix : Matrix l.δ l.δ ℂ →+* Matrix l.δ l.δ (Ql p)).toMonoidHom.comp (weightMatrixRep l)
theorem phi_apply {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (l : GeneralLinearWeight F n) (γ : GLq F n) (x y : l.δ) :
    phi ι l γ x y = ι.symm (SphericalLevelStatements.weightEntry l γ x y) := rfl
theorem map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (g : R →+* S) (γ : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map g γ) = Matrix.GeneralLinearGroup.map (f.comp g) γ :=
  Matrix.GeneralLinearGroup.ext fun _ _ => rfl
theorem ex_l (hH : LocalPolynomialWeightStatements.HighestWeightExistence) (wt : (F →+* ℂ) → Fin n → ℤ) (hn : 0 < n) (ha : ∀ τ, Antitone (wt τ)) :
    ∃ l : GeneralLinearWeight F n, l.a = wt := by
  choose d ξ hξ using fun τ => hH F n (wt τ) hn (ha τ)
  exact ⟨⟨wt, ha, fun i => d (AutomorphicRepresentationsGL.coE i), fun i => d (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)), fun i => ξ _, fun i => ξ _,
    fun i => hξ _, fun i => hξ _⟩, rfl⟩
theorem span_mono {p : ℕ} [Fact p.Prime] {k c c' : ℕ} (h : c ≤ c') {x : Ol p} (hx : x ∈ Ideal.span {(p : Ol p) ^ (k - c)}) :
    x ∈ Ideal.span {(p : Ol p) ^ (k - c')} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega)) hx
theorem fac_cong (hL : LocalPolynomialWeightStatements.EmbeddingPrincipalCongruence) (hP : LocalPolynomialWeightStatements.PolyP) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {d : ℕ}
    {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (τ : F →+* ℂ) : ∃ c : ℕ, ∀ (k : ℕ)
    (S : Finset (Pl F)) (m : Pl F → ℕ), UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → c ≤ k →
    ∀ γ ∈ cong n S m, ∀ u v, ∃ y : Ol p, (y : Ql p) = ι.symm (ξ (Matrix.GeneralLinearGroup.map τ γ) u v) ∧
      y - (1 : Matrix (Fin d) (Fin d) (Ol p)) u v ∈ Ideal.span {(p : Ol p) ^ (k - c)} := by
  obtain ⟨c, hc⟩ := hP p ι n d a ξ hξ
  refine ⟨c, fun k S m hS hm ck γ hγ u v => ?_⟩
  have e : Matrix.GeneralLinearGroup.map τ γ = Matrix.GeneralLinearGroup.map ι.toRingHom
      (Matrix.GeneralLinearGroup.map (ι.symm.toRingHom.comp τ) γ) := by
    rw [map_map]; congr 1; ext x; simp
  rw [e]
  exact hc k ck _ (fun i j => hL F p (ι.symm.toRingHom.comp τ) n k S m hS hm γ hγ i j) u v
theorem deep (hL : LocalPolynomialWeightStatements.EmbeddingPrincipalCongruence) (hP : LocalPolynomialWeightStatements.PolyP) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (l : GeneralLinearWeight F n) :
    ∃ C : ℕ, ∀ (k : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ), UnitaryTraceFormula.ovP F p ⊆ S →
    (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → C ≤ k → ∀ γ ∈ cong n S m, ∀ x y, ∃ z : Ol p,
      (z : Ql p) = ι.symm (SphericalLevelStatements.weightEntry l γ x y) ∧
      z - (1 : Matrix l.δ l.δ (Ol p)) x y ∈ Ideal.span {(p : Ol p) ^ (k - C)} := by
  choose c hc using fun i : AutomorphicRepresentationsGL.CP F => fac_cong hL hP ι (l.hw i) (AutomorphicRepresentationsGL.coE i)
  choose c' hc' using fun i : AutomorphicRepresentationsGL.CP F => fac_cong hL hP ι (l.hw' i) ((starRingEnd ℂ).comp (AutomorphicRepresentationsGL.coE i))
  refine ⟨Finset.univ.sup fun i => max (c i) (c' i), fun k S m hS hm hk γ hγ x y => ?_⟩
  have h1 : ∀ i, c i ≤ Finset.univ.sup fun i => max (c i) (c' i) := fun i =>
    (le_max_left _ _).trans (Finset.le_sup (f := fun i => max (c i) (c' i)) (Finset.mem_univ i))
  have h2 : ∀ i, c' i ≤ Finset.univ.sup fun i => max (c i) (c' i) := fun i =>
    (le_max_right _ _).trans (Finset.le_sup (f := fun i => max (c i) (c' i)) (Finset.mem_univ i))
  choose z hz1 hz2 using fun i => hc i k S m hS hm ((h1 i).trans hk) γ hγ (x i).1 (y i).1
  choose z' hz1' hz2' using fun i => hc' i k S m hS hm ((h2 i).trans hk) γ hγ (x i).2 (y i).2
  refine ⟨∏ i, z i * z' i, ?_, ?_⟩
  · show (Ol p).subtype (∏ i, z i * z' i) = _
    rw [map_prod]
    show _ = ι.symm (∏ i, _ * _)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
    change (z i : Ql p) * (z' i : Ql p) = _
    rw [hz1, hz1', map_map]
  · rw [← MatrixRepresentationTensor.one_pi]
    refine MatrixRepresentationTensor.prod_sub _ _ _ fun i => ?_
    rw [← MatrixRepresentationTensor.one_prod, ← Ideal.Quotient.eq, map_mul, map_mul, Ideal.Quotient.eq.2 (span_mono (h1 i) (hz2 i)),
      Ideal.Quotient.eq.2 (span_mono (h2 i) (hz2' i))]
theorem field {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (l : GeneralLinearWeight F n) : ∃ E₀ : IntermediateField ℚ_[p] (Ql p),
    FiniteDimensional ℚ_[p] E₀ ∧ ∀ γ x y, ι.symm (SphericalLevelStatements.weightEntry l γ x y) ∈ E₀ := by
  choose s sf hs using fun i => UnitaryTraceFormula.SmallMatrixCongruences.xi_mem (l.hw i)
  choose s' sf' hs' using fun i => UnitaryTraceFormula.SmallMatrixCongruences.xi_mem (l.hw' i)
  let b := Module.finBasis ℚ F
  let em : AutomorphicRepresentationsGL.CP F ⊕ AutomorphicRepresentationsGL.CP F → (F →+* ℂ) := Sum.elim (fun i => AutomorphicRepresentationsGL.coE i) fun i => (starRingEnd ℂ).comp (AutomorphicRepresentationsGL.coE i)
  let T : Set (Ql p) := ι.symm '' (((⋃ i, s i) ∪ ⋃ i, s' i) ∪
    Set.range fun x : (AutomorphicRepresentationsGL.CP F ⊕ AutomorphicRepresentationsGL.CP F) × Fin (Module.finrank ℚ F) => em x.1 (b x.2))
  haveI : Finite T := (((Set.finite_iUnion sf).union (Set.finite_iUnion sf')).union (Set.finite_range _)).image _
  refine ⟨IntermediateField.adjoin ℚ_[p] T, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun γ x y => ?_⟩
  let K : Subfield ℂ := (IntermediateField.adjoin ℚ_[p] T).toSubfield.comap ι.symm.toRingHom
  have hT : ∀ c, c ∈ ((⋃ i, s i) ∪ ⋃ i, s' i) ∪
      Set.range (fun x : (AutomorphicRepresentationsGL.CP F ⊕ AutomorphicRepresentationsGL.CP F) × Fin (Module.finrank ℚ F) => em x.1 (b x.2)) → c ∈ K :=
    fun c hc => IntermediateField.subset_adjoin _ _ ⟨c, hc, rfl⟩
  have hem : ∀ e (z : F), em e z ∈ K := fun e z => by
    rw [← b.sum_repr z, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (hT _ (Or.inr ⟨(e, j), rfl⟩))
  show SphericalLevelStatements.weightEntry l γ x y ∈ K
  refine prod_mem fun i _ => mul_mem ?_ ?_
  · exact hs i K (fun c hc => hT c (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i, hc⟩)))) _ (fun u v => hem (.inl i) _) _ _
  · exact hs' i K (fun c hc => hT c (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hc⟩)))) _ (fun u v => hem (.inr i) _) _ _
theorem asm (hL : LocalPolynomialWeightStatements.EmbeddingPrincipalCongruence) (hP : LocalPolynomialWeightStatements.PolyP) (hH : LocalPolynomialWeightStatements.HighestWeightExistence) : SphericalLevelStatements.IntegralWeightModelExists := by
  intro F _ _ p _ ι n wt hn ha
  obtain ⟨l, hl⟩ := ex_l hH wt hn ha
  obtain ⟨E₀, fd, hE⟩ := field ι l
  obtain ⟨C, hC⟩ := deep hL hP ι l
  refine ⟨l, hl, ⟨E₀, MatrixRepresentationTensor.restr (algebraMap E₀ (Ql p)) (algebraMap E₀ (Ql p)).injective (phi ι l)
    (fun γ x y => ⟨⟨_, hE γ x y⟩, rfl⟩), fd, fun γ x y => ?_⟩, C, fun k S m hS hm hk => ?_⟩
  · have := MatrixRepresentationTensor.restr_apply (algebraMap E₀ (Ql p)) (algebraMap E₀ (Ql p)).injective (phi ι l)
      (fun γ x y => ⟨⟨_, hE γ x y⟩, rfl⟩) γ x y
    change ι (algebraMap E₀ (Ql p) _) = _
    rw [this, phi_apply, ι.apply_symm_apply]
  · choose z hz1 hz2 using hC k S m hS hm hk
    have hW := MatrixRepresentationTensor.restr_apply (Ol p).subtype Subtype.val_injective ((phi ι l).comp (cong n S m).subtype)
      (fun γ x y => ⟨z γ.1 γ.2 x y, hz1 γ.1 γ.2 x y⟩)
    refine ⟨MatrixRepresentationTensor.restr (Ol p).subtype Subtype.val_injective ((phi ι l).comp (cong n S m).subtype)
      (fun γ x y => ⟨z γ.1 γ.2 x y, hz1 γ.1 γ.2 x y⟩), fun γ x y => ?_, fun γ x y => ?_⟩
    · change ι ((Ol p).subtype _) = _
      rw [hW]
      exact ι.apply_symm_apply _
    · have e : MatrixRepresentationTensor.restr (Ol p).subtype Subtype.val_injective ((phi ι l).comp (cong n S m).subtype)
          (fun γ x y => ⟨z γ.1 γ.2 x y, hz1 γ.1 γ.2 x y⟩) γ x y = z γ.1 γ.2 x y :=
        Subtype.val_injective ((hW γ x y).trans (hz1 γ.1 γ.2 x y).symm)
      rw [Matrix.sub_apply, e]
      exact hz2 γ.1 γ.2 x y
end MatrixRepresentationSubring
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem wMod_holds : SphericalLevelStatements.IntegralWeightModelExists := MatrixRepresentationSubring.asm embeddingPrincipalCongruence_holds polynomialIdentity_holds HighestWeightExistenceProof.highestWeightExistence_holds

end AutomorphicCohomology

end
end
