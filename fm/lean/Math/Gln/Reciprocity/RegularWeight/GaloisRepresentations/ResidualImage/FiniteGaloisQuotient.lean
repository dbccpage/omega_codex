import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.PRegularPermutation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.ConjugacyFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Polarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
section

open CharactersWithLocalConditions

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace FiniteGaloisQuotient

def restrictionEmbedding (M : Fld) (g : G) : M →ₐ[ℚ] Qb := (g : Qb →ₐ[ℚ] Qb).comp (IntermediateField.val M)

theorem restriction_eq_iff_inv_mul_mem (M : Fld) (a b : G) : restrictionEmbedding M a = restrictionEmbedding M b ↔ a⁻¹ * b ∈ Gal M := by
  unfold CharactersWithLocalConditions.Gal
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have hx' := congrArg (fun φ : M →ₐ[ℚ] Qb => φ ⟨x, hx⟩) h
    change a x = b x at hx'
    rw [AlgEquiv.mul_apply, ← hx', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · intro h
    ext ⟨x, hx⟩
    have h1 := congrArg a (h x hx)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h1
    show a x = b x
    exact h1.symm

theorem fin_q (F M : Fld) [FiniteDimensional ℚ M] :
    Finite (Gal F ⧸ (Gal M).subgroupOf (Gal F)) := by
  let f : Gal F ⧸ (Gal M).subgroupOf (Gal F) → (M →ₐ[ℚ] Qb) :=
    Quotient.lift (fun g : Gal F => restrictionEmbedding M g) (fun a b hab => by
      have h := QuotientGroup.leftRel_apply.mp hab
      rw [Subgroup.mem_subgroupOf] at h
      exact (restriction_eq_iff_inv_mul_mem M a b).mpr (by simpa using h))
  refine Finite.of_injective f ?_
  intro x y hxy
  induction x using Quotient.inductionOn with | h a => ?_
  induction y using Quotient.inductionOn with | h b => ?_
  apply Quotient.sound
  apply QuotientGroup.leftRel_apply.mpr
  rw [Subgroup.mem_subgroupOf]
  have := (restriction_eq_iff_inv_mul_mem M a b).mp hxy
  simpa using this

theorem finiteGaloisQuotient_holds : GalQ := by
  intro F M hM _ hG
  haveI : FiniteDimensional ℚ M := hM
  haveI hN : ((Gal M).subgroupOf (Gal F)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hG.2 g g.2 n hn⟩
  refine ⟨Gal F ⧸ (Gal M).subgroupOf (Gal F), inferInstance, FiniteGaloisQuotient.fin_q F M,
    QuotientGroup.mk' _, fun g => ?_⟩
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

end FiniteGaloisQuotient
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace RepresentationExtension
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily

section
variable {p n : ℕ} [Fact p.Prime] {F : Fld} {Γ : Type} [Group Γ]

def extendRepByOne (π : Gal F →* Γ) (ρ : Γ →* GL (Fin n) (kl p)) : Rep n (kl p) :=
  fun g => if h : g ∈ Gal F then ρ (π ⟨g, h⟩) else 1

theorem extendRepByOne_of_mem (π : Gal F →* Γ) (ρ : Γ →* GL (Fin n) (kl p)) {g : G} (h : g ∈ Gal F) :
    extendRepByOne π ρ g = ρ (π ⟨g, h⟩) := dif_pos h

theorem isHom_extendRepByOne (π : Gal F →* Γ) (ρ : Γ →* GL (Fin n) (kl p)) {K : Fld} (hKF : Gal K ≤ Gal F) :
    IsHom (Gal K) (extendRepByOne π ρ) := by
  intro a ha b hb
  rw [extendRepByOne_of_mem π ρ (hKF ha), extendRepByOne_of_mem π ρ (hKF hb), extendRepByOne_of_mem π ρ (hKF (mul_mem ha hb)), ← map_mul, ← map_mul]
  rfl

theorem extendRepByOne_conj (π : Gal F →* Γ) (ρ : Γ →* GL (Fin n) (kl p)) {c g : G} (hc : c ∈ Gal F) (hg : g ∈ Gal F) :
    extendRepByOne π ρ (c * g * c⁻¹) = ρ (π ⟨c, hc⟩ * π ⟨g, hg⟩ * (π ⟨c, hc⟩)⁻¹) := by
  have h : c * g * c⁻¹ ∈ Gal F := mul_mem (mul_mem hc hg) (inv_mem hc)
  rw [extendRepByOne_of_mem π ρ h, ← map_inv, ← map_mul, ← map_mul]
  rfl

theorem frobenius_fixed_of_entries_zero_or_one {q : ℕ} (hq : 0 < q) (A : Matrix (Fin n) (Fin n) (kl p)) (h : ∀ i j, A i j = 0 ∨ A i j = 1) :
    C.Fix q A := by
  intro i j
  rcases h i j with h0 | h1
  · rw [h0, zero_pow hq.ne']
  · rw [h1, one_pow]

end

theorem conj_mem (K : Fld) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) := by
  unfold CharactersWithLocalConditions.Gal
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hx2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hx.2
  rw [IntermediateField.mem_fixedField_iff] at hx2
  exact hx2 c (Subgroup.subset_closure hc)

theorem conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  apply AlgEquiv.ext
  intro x
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ, Complex.conj_conj]
  rfl

theorem gal_le_gal_plusSubfield (K : Fld) : Gal K ≤ Gal (kp K) :=
  IntermediateField.fixingSubgroup_le inf_le_left

end RepresentationExtension
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace RepresentationExtensionTensorAbsorb
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily RepresentationExtension

theorem absorbing_extendRepByOne {p n : ℕ} [Fact p.Prime] {F K M : Fld} {Γ : Type} [Group Γ] (π : Gal F →* Γ)
    (ρ : Γ →* GL (Fin n) (kl p)) (hKF : Gal K ≤ Gal F) (hπ : ∀ g : Gal F, π g = 1 ↔ (g : G) ∈ Gal M)
    (hT : ∀ (H : Subgroup Γ) (m : ℕ) (σ : H →* GL (Fin m) (kl p)) (γ : H),
      (Matrix.kroneckerMap (· * ·) (σ γ).val (ρ γ).val).charpoly = (ρ γ).val.charpoly ^ m) :
    TensorAbsorbsRepresentations K M (extendRepByOne π ρ) := by
  intro m σ hσ hker g hg
  let ψ : Gal K →* Γ := π.comp (Subgroup.inclusion hKF)
  let σK : Gal K →* GL (Fin m) (kl p) := MonoidHom.mk' (fun k => σ k) (fun a b => hσ a a.2 b b.2)
  have hle : ψ.ker ≤ σK.ker := by
    intro k hk
    rw [MonoidHom.mem_ker] at hk ⊢
    exact hker k ((hπ _).mp hk)
  let σ' : ψ.range →* GL (Fin m) (kl p) :=
    (QuotientGroup.lift ψ.ker σK hle).comp (QuotientGroup.quotientKerEquivRange ψ).symm.toMonoidHom
  have hq : (QuotientGroup.quotientKerEquivRange ψ).symm (ψ.rangeRestrict ⟨g, hg⟩) =
      (QuotientGroup.mk ⟨g, hg⟩ : Gal K ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  have hs : σ' (ψ.rangeRestrict ⟨g, hg⟩) = σ g := by
    simp only [σ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hq, QuotientGroup.lift_mk]
    rfl
  have h1 := hT ψ.range m σ' (ψ.rangeRestrict ⟨g, hg⟩)
  rw [hs] at h1
  have he : extendRepByOne π ρ g = ρ (ψ.rangeRestrict ⟨g, hg⟩ : Γ) := extendRepByOne_of_mem π ρ (hKF hg)
  have ht : (tn σ (extendRepByOne π ρ) g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (σ g).val (extendRepByOne π ρ g).val) := rfl
  rw [ht, Matrix.charpoly_reindex, he]
  exact h1

end RepresentationExtensionTensorAbsorb
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily

theorem finiteGaloisQuotient_holds₂ : GalQ := FiniteGaloisQuotient.finiteGaloisQuotient_holds

theorem sylowPermutationTargetsOfFinite_holds : SylowPermutationTargetsOfFinite := by
  intro hQ hF p _ K M m₀ _ hAv
  obtain ⟨Γ, iG, iF, π, hπ⟩ := hQ (kp K) M hAv.fin (le_trans inf_le_left hAv.le) hAv.gal
  obtain ⟨n, hn, hpty, ρ, h01, hdet, hJ, hT⟩ := hF p Γ m₀
  refine ⟨n, hn, hpty, fun f hf c₀ hc x hx hxq => ?_⟩
  have hcF := RepresentationExtension.conj_mem K hc
  have hKF := RepresentationExtension.gal_le_gal_plusSubfield K
  have hcc : π ⟨c₀, hcF⟩ * π ⟨c₀, hcF⟩ = 1 := by
    rw [← map_mul, ← map_one π]
    exact congrArg π (Subtype.ext (RepresentationExtension.conj_sq hc))
  obtain ⟨J₀, hJf, hJs, hJd, hJp⟩ := hJ (π ⟨c₀, hcF⟩) hcc f x hf hx hxq
  refine ⟨RepresentationExtension.extendRepByOne π ρ, J₀, ⟨RepresentationExtension.isHom_extendRepByOne π ρ hKF, ?_, ?_, hJf, hJs, ?_⟩, hJd,
    RepresentationExtensionTensorAbsorb.absorbing_extendRepByOne π ρ hKF hπ hT⟩
  · intro g hg hgM
    rw [RepresentationExtension.extendRepByOne_of_mem π ρ (hKF hg), (hπ ⟨g, hKF hg⟩).mpr hgM, map_one]
  · intro g hg
    rw [RepresentationExtension.extendRepByOne_of_mem π ρ (hKF hg)]
    exact ⟨RepresentationExtension.frobenius_fixed_of_entries_zero_or_one (pow_pos (Nat.Prime.pos Fact.out) f) _ (h01 _), hdet _⟩
  · intro g hg
    rw [RepresentationExtension.extendRepByOne_conj π ρ hcF (hKF hg), RepresentationExtension.extendRepByOne_of_mem π ρ (hKF hg)]
    exact hJp _

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation

theorem absPerm_holds : AbsPerm := by
  intro p _ Γ Ω _ _ _ _ _ m σ γ hst
  have : CharP (AutomorphyLiftingStatement.kl p) p := DworkFamily.G.DworkRationalTraces.charP_kl p
  have h := DeRhamReciprocity.MonodromyResidualImage.PermutationTensorCharpoly.charpoly_kronecker_permMatrix_eq_pow (K := AutomorphyLiftingStatement.kl p) p m σ γ hst
  have he : (DeRhamReciprocity.MonodromyResidualImage.PermutationMatrixRepresentation.pm (AutomorphyLiftingStatement.kl p) γ : Matrix Ω Ω (AutomorphyLiftingStatement.kl p)) = permutationActionMatrix (AutomorphyLiftingStatement.kl p) γ := by
    ext a b
    simp only [DeRhamReciprocity.MonodromyResidualImage.PermutationMatrixRepresentation.pm, permutationActionMatrix, Matrix.of_apply]
    congr 1
  rw [he] at h
  exact h

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation

end
end
section

open scoped Matrix Classical
open Matrix

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace PermutationMatrixForm

set_option linter.unusedSectionVars false

variable {Γ Ω K : Type} [Group Γ] [MulAction Γ Ω] [Fintype Ω] [Field K]

theorem actionMatrix_mul (g h : Γ) : (permutationActionMatrix K (g * h) : Matrix Ω Ω K) = permutationActionMatrix K g * permutationActionMatrix K h := by
  ext a b
  simp only [permutationActionMatrix, Matrix.of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (h • b)]
  simp [mul_smul]

theorem actionMatrix_one₂ : (permutationActionMatrix K (1 : Γ) : Matrix Ω Ω K) = 1 := by
  ext a b
  simp [permutationActionMatrix, Matrix.one_apply]

theorem actionMatrix_transpose (g : Γ) : (permutationActionMatrix K g : Matrix Ω Ω K)ᵀ = permutationActionMatrix K g⁻¹ := by
  ext a b
  simp only [permutationActionMatrix, Matrix.transpose_apply, Matrix.of_apply]
  have : (b = g • a) ↔ (a = g⁻¹ • b) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [this]

def ones : Matrix Ω Ω K := Matrix.of fun _ _ => 1

theorem actionMatrix_mul_ones (g : Γ) : (permutationActionMatrix K g : Matrix Ω Ω K) * ones = ones := by
  ext a b
  simp only [permutationActionMatrix, ones, Matrix.of_apply, Matrix.mul_apply, mul_one]
  have : ∀ x : Ω, (a = g • x) ↔ (x = g⁻¹ • a) := by
    intro x; constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [this]
  simp

theorem ones_mul_actionMatrix (g : Γ) : (ones : Matrix Ω Ω K) * permutationActionMatrix K g = ones := by
  ext a b
  simp [permutationActionMatrix, ones, Matrix.mul_apply]

theorem actionMatrix_mul_inv (g : Γ) : (permutationActionMatrix K g : Matrix Ω Ω K) * permutationActionMatrix K g⁻¹ = 1 := by
  rw [← actionMatrix_mul, mul_inv_cancel, actionMatrix_one₂]

theorem actionMatrix_inv_mul (g : Γ) : (permutationActionMatrix K g⁻¹ : Matrix Ω Ω K) * permutationActionMatrix K g = 1 := by
  rw [← actionMatrix_mul, inv_mul_cancel, actionMatrix_one₂]

def permutationRepUnits : Γ →* (Matrix Ω Ω K)ˣ where
  toFun g := ⟨permutationActionMatrix K g, permutationActionMatrix K g⁻¹, actionMatrix_mul_inv g, actionMatrix_inv_mul g⟩
  map_one' := by ext1; exact actionMatrix_one₂
  map_mul' g h := by ext1; exact actionMatrix_mul g h

theorem prep_coe_val (g : Γ) : ((permutationRepUnits (Γ := Γ) (Ω := Ω) (K := K) g : (Matrix Ω Ω K)ˣ) : Matrix Ω Ω K) = permutationActionMatrix K g := rfl

theorem det_sq (g : Γ) : (permutationActionMatrix K g : Matrix Ω Ω K).det * (permutationActionMatrix K g : Matrix Ω Ω K).det = 1 := by
  have h1 := congrArg Matrix.det (actionMatrix_mul_inv (K := K) (Ω := Ω) g)
  rw [Matrix.det_mul, Matrix.det_one, ← actionMatrix_transpose, Matrix.det_transpose] at h1
  exact h1

def jform (c : Γ) (b : K) : Matrix Ω Ω K := permutationActionMatrix K c + b • ones

theorem jform_equiv (c g : Γ) (b : K) :
    (permutationActionMatrix K (c * g * c⁻¹) : Matrix Ω Ω K) * jform c b = jform c b * permutationActionMatrix K g := by
  unfold jform
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, actionMatrix_mul_ones, ones_mul_actionMatrix,
    ← actionMatrix_mul, ← actionMatrix_mul]
  simp [mul_assoc]

theorem ones_transpose : (ones : Matrix Ω Ω K)ᵀ = ones := by
  ext a b; simp [ones]

theorem jform_symm (c : Γ) (b : K) (hc : c * c = 1) : (jform c b : Matrix Ω Ω K)ᵀ = jform c b := by
  unfold jform
  rw [Matrix.transpose_add, Matrix.transpose_smul, ones_transpose, actionMatrix_transpose,
    inv_eq_of_mul_eq_one_right hc]

theorem det_one_add_ones (b : K) : ((1 : Matrix Ω Ω K) + b • ones).det = 1 + b * Fintype.card Ω := by
  have h : (b • ones : Matrix Ω Ω K) =
      Matrix.replicateCol Unit (fun _ => b) * Matrix.replicateRow Unit (fun _ => (1 : K)) := by
    ext x y
    simp [ones, Matrix.mul_apply]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, mul_comm]

theorem jform_det (c : Γ) (b : K) :
    (jform c b : Matrix Ω Ω K).det = (permutationActionMatrix K c : Matrix Ω Ω K).det * (1 + b * Fintype.card Ω) := by
  have h : (jform c b : Matrix Ω Ω K) = permutationActionMatrix K c * (1 + b • ones) := by
    unfold jform
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, actionMatrix_mul_ones]
  rw [h, Matrix.det_mul, det_one_add_ones]

end PermutationMatrixForm
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Classical
open Matrix

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace ProductFirstFactorAction

set_option linter.unusedSectionVars false

variable {Γ X : Type} [Group Γ] [MulAction Γ X]

abbrev fstMulAction (j : ℕ) : MulAction Γ (X × Fin j) where
  smul g z := (g • z.1, z.2)
  one_smul z := Prod.ext (one_smul Γ z.1) rfl
  mul_smul g h z := Prod.ext (mul_smul g h z.1) rfl

theorem fstMulAction_smul (j : ℕ) (g : Γ) (z : X × Fin j) :
    @HSMul.hSMul Γ (X × Fin j) (X × Fin j) (@instHSMul Γ (X × Fin j) (fstMulAction j).toSMul) g z = (g • z.1, z.2) := rfl

theorem actionMatrix_actL_eq_kroneckerMap (K : Type) [Field K] (j : ℕ) (g : Γ) :
    @permutationActionMatrix Γ (X × Fin j) _ (fstMulAction j) K _ g = Matrix.kroneckerMap (· * ·) (permutationActionMatrix K g : Matrix X X K) (1 : Matrix (Fin j) (Fin j) K) := by
  ext ⟨a, t⟩ ⟨b, u⟩
  simp only [permutationActionMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply, fstMulAction_smul, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = g • b <;> by_cases h2 : t = u <;> simp [h1, h2]

theorem det_permutationActionMatrix_fstMulAction (K : Type) [Field K] [Fintype X] (j : ℕ) (g : Γ) :
    (@permutationActionMatrix Γ (X × Fin j) _ (fstMulAction j) K _ g).det = (permutationActionMatrix K g : Matrix X X K).det ^ j := by
  rw [actionMatrix_actL_eq_kroneckerMap, Matrix.det_kronecker]
  simp

end ProductFirstFactorAction
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Classical
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace PermutationTensorRepresentation

set_option linter.unusedSectionVars false

open PermutationMatrixForm

variable {p : ℕ} [Fact p.Prime]

theorem frob_b (f : ℕ) (x s : kl p) (N : ℕ) (hx : x ^ (p ^ f) = x) (hs : s * s = 1) :
    ((x * s - 1) / (N : kl p)) ^ (p ^ f) = (x * s - 1) / (N : kl p) := by
  have h1 : ∀ y : kl p, iterateFrobenius (kl p) p f y = y ^ (p ^ f) := fun y => iterateFrobenius_def p f y
  have hs' : iterateFrobenius (kl p) p f s = s := by
    rcases mul_self_eq_one_iff.1 hs with h | h <;> simp [h]
  rw [← h1, map_div₀, map_sub, map_mul, map_one, map_natCast, hs', h1, hx]

variable {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [Fintype Ω]

def rho : Γ →* GL (Fin (Fintype.card Ω)) (kl p) :=
  (Units.map (Matrix.reindexAlgEquiv (kl p) (kl p) (Fintype.equivFin Ω)).toRingEquiv.toMonoidHom).comp permutationRepUnits

theorem rho_val (g : Γ) : (rho (p := p) (Ω := Ω) g).val =
    Matrix.reindex (Fintype.equivFin Ω) (Fintype.equivFin Ω) (permutationActionMatrix (kl p) g) := rfl

theorem rho_01 (g : Γ) (i j : Fin (Fintype.card Ω)) :
    (rho (p := p) (Ω := Ω) g).val i j = 0 ∨ (rho (p := p) (Ω := Ω) g).val i j = 1 := by
  rw [rho_val]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, permutationActionMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem rho_det (hdet : ∀ g : Γ, (permutationActionMatrix (kl p) g : Matrix Ω Ω (kl p)).det = 1) (g : Γ) :
    (rho (p := p) (Ω := Ω) g).val.det = 1 := by
  rw [rho_val, Matrix.det_reindex_self, hdet]

theorem rho_tensor [Finite Γ] (hA : AbsPerm) (hst : ∀ (H : Subgroup Γ) (ω : Ω), IsPGroup p (MulAction.stabilizer H ω))
    (H : Subgroup Γ) (m : ℕ) (σ : H →* GL (Fin m) (kl p)) (γ : H) :
    (Matrix.kroneckerMap (· * ·) (σ γ).val (rho (p := p) (Ω := Ω) (γ : Γ)).val).charpoly =
      (rho (p := p) (Ω := Ω) (γ : Γ)).val.charpoly ^ m := by
  rw [rho_val, Matrix.kroneckerMap_reindex_right, Matrix.charpoly_reindex, Matrix.charpoly_reindex]
  exact hA p H Ω m σ γ (hst H)

theorem rho_form (hcard : ((Fintype.card Ω : ℕ) : kl p) ≠ 0) (c : Γ) (hc : c * c = 1) (f : ℕ) (x : kl p)
    (hx0 : x ≠ 0) (hx : x ^ (p ^ f) = x) :
    ∃ J₀ : GL (Fin (Fintype.card Ω)) (kl p), DworkFamily.C.Fix (p ^ f) J₀.val ∧ J₀.valᵀ = J₀.val ∧ J₀.val.det = x ∧
      ∀ γ, (rho (p := p) (Ω := Ω) (c * γ * c⁻¹)).val = J₀.val * ((rho (p := p) (Ω := Ω) γ)⁻¹.val)ᵀ * J₀⁻¹.val := by
  set s := (permutationActionMatrix (kl p) c : Matrix Ω Ω (kl p)).det with hs_def
  have hs : s * s = 1 := det_sq c
  set b : kl p := (x * s - 1) / ((Fintype.card Ω : ℕ) : kl p) with hb_def
  set J : Matrix Ω Ω (kl p) := jform c b with hJ_def
  have hbN : b * ((Fintype.card Ω : ℕ) : kl p) = x * s - 1 := div_mul_cancel₀ _ hcard
  have hLeftMulJacobian : J.det = x := by
    rw [hJ_def, jform_det, ← hs_def, hbN]
    linear_combination x * hs
  have hJu : IsUnit J.det := by rw [hLeftMulJacobian]; exact isUnit_iff_ne_zero.2 hx0
  let J₁ : (Matrix Ω Ω (kl p))ˣ := ⟨J, J⁻¹, J.mul_nonsing_inv hJu, J.nonsing_inv_mul hJu⟩
  let F := (Matrix.reindexAlgEquiv (kl p) (kl p) (Fintype.equivFin Ω)).toRingEquiv.toMonoidHom
  have hv : (Units.map F J₁).val = Matrix.reindex (Fintype.equivFin Ω) (Fintype.equivFin Ω) J := rfl
  have hvi : (Units.map F J₁)⁻¹.val = Matrix.reindex (Fintype.equivFin Ω) (Fintype.equivFin Ω) J⁻¹ := rfl
  refine ⟨Units.map F J₁, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hv]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hJ_def, jform, ones, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, permutationActionMatrix, smul_eq_mul, mul_one]
    have hfb := frob_b f x s (Fintype.card Ω) hx hs
    rw [← hb_def] at hfb
    split_ifs
    · rw [add_pow_char_pow, one_pow, hfb]
    · rw [zero_add, hfb]
  · rw [hv, Matrix.transpose_reindex, hJ_def, jform_symm c b hc]
  · rw [hv, Matrix.det_reindex_self, hLeftMulJacobian]
  · intro γ
    have key : (permutationActionMatrix (kl p) (c * γ * c⁻¹) : Matrix Ω Ω (kl p)) = J * (permutationActionMatrix (kl p) γ⁻¹)ᵀ * J⁻¹ := by
      rw [actionMatrix_transpose, inv_inv, hJ_def, ← jform_equiv, Matrix.mul_assoc, ← hJ_def,
        J.mul_nonsing_inv hJu, Matrix.mul_one]
    rw [hv, hvi, ← map_inv, rho_val, rho_val, key]
    simp only [Matrix.reindex_apply]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end PermutationTensorRepresentation
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Classical
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace PermutationStabilizerPGroup

theorem stab_pgroup {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] (p : ℕ) (S H : Subgroup Γ) (hS : IsPGroup p S)
    (π : Ω → Γ ⧸ S) (hπ : ∀ (g : Γ) (ω : Ω), π (g • ω) = g • π ω) (ω : Ω) :
    IsPGroup p (MulAction.stabilizer H ω) := by
  intro h
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (π ω)
  have hh : ((h : H) : Γ) • ω = ω := h.2
  have h1 : ((((h : H) : Γ) * g : Γ) : Γ ⧸ S) = (g : Γ ⧸ S) := by
    have := congrArg π hh
    rw [hπ, ← hg] at this
    simpa [MulAction.Quotient.smul_mk] using this
  rw [QuotientGroup.eq] at h1
  obtain ⟨k, hk⟩ := hS ⟨_, h1⟩
  refine ⟨k, ?_⟩
  have hk' : ((g⁻¹ * ((h : H) : Γ)⁻¹ * g) ^ (p ^ k) : Γ) = 1 := by
    have := congrArg Subtype.val hk
    simpa [_root_.mul_inv_rev, mul_assoc] using this
  have h2 : (((h : H) : Γ)) ^ (p ^ k) = 1 := by
    have e : (g⁻¹ * ((h : H) : Γ)⁻¹ * g) ^ (p ^ k) = g⁻¹ * (((h : H) : Γ)⁻¹) ^ (p ^ k) * g := by
      have := conj_pow (a := g⁻¹) (b := ((h : H) : Γ)⁻¹) (i := p ^ k)
      simpa using this
    rw [e] at hk'
    have : (((h : H) : Γ)⁻¹) ^ (p ^ k) = 1 := by
      have := congrArg (fun y => g * y * g⁻¹) hk'
      simpa [mul_assoc] using this
    rwa [inv_pow, inv_eq_one] at this
  apply Subtype.ext
  apply Subtype.ext
  simpa using h2

theorem body (p : ℕ) [Fact p.Prime] {Γ Ω : Type} [Group Γ] [Finite Γ] [MulAction Γ Ω] [Fintype Ω]
    (hA : AbsPerm) (m₀ : ℕ) (hlt : m₀ < Fintype.card Ω) (hP : Pty p (Fintype.card Ω))
    (hdet : ∀ g : Γ, (permutationActionMatrix (kl p) g : Matrix Ω Ω (kl p)).det = 1)
    (hst : ∀ (H : Subgroup Γ) (ω : Ω), IsPGroup p (MulAction.stabilizer H ω)) :
    ∃ n, m₀ < n ∧ Pty p n ∧
    ∃ ρ : Γ →* GL (Fin n) (kl p), (∀ γ i j, (ρ γ).val i j = 0 ∨ (ρ γ).val i j = 1) ∧ (∀ γ, (ρ γ).val.det = 1) ∧
    (∀ c : Γ, c * c = 1 → ∀ (f : ℕ) (x : kl p), 0 < f → x ≠ 0 → x ^ (p ^ f) = x →
      ∃ J₀ : GL (Fin n) (kl p), DworkFamily.C.Fix (p ^ f) J₀.val ∧ J₀.valᵀ = J₀.val ∧ J₀.val.det = x ∧
        ∀ γ, (ρ (c * γ * c⁻¹)).val = J₀.val * ((ρ γ)⁻¹.val)ᵀ * J₀⁻¹.val) ∧
    ∀ (H : Subgroup Γ) (m : ℕ) (σ : H →* GL (Fin m) (kl p)) (γ : H),
      (Matrix.kroneckerMap (· * ·) (σ γ).val (ρ γ).val).charpoly = (ρ γ).val.charpoly ^ m := by
  have hc' : ((Fintype.card Ω : ℕ) : kl p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (kl p) p]; exact hP.1
  refine ⟨Fintype.card Ω, hlt, hP, PermutationTensorRepresentation.rho, PermutationTensorRepresentation.rho_01, PermutationTensorRepresentation.rho_det hdet, ?_, PermutationTensorRepresentation.rho_tensor hA hst⟩
  intro c hc f x _ hx0 hx
  exact PermutationTensorRepresentation.rho_form hc' c hc f x hx0 hx

end PermutationStabilizerPGroup
end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Classical
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace ParityCoprimeExponent

theorem exists_j (p m₀ : ℕ) (hp : p.Prime) : ∃ j : ℕ, ¬ p ∣ j ∧ m₀ < j ∧ (p = 2 ↔ Odd j) := by
  have hs : ¬ p ∣ p * m₀ + 1 := by
    intro h
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p m₀)).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  by_cases hp2 : p = 2
  · refine ⟨p * m₀ + 1, hs, by nlinarith [hp.two_le], ⟨fun _ => ⟨m₀, by rw [hp2]⟩, fun _ => hp2⟩⟩
  · refine ⟨2 * (p * m₀ + 1), ?_, by nlinarith [hp.two_le], ⟨fun h => absurd h hp2, fun h => ?_⟩⟩
    · intro h
      rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
      · exact hs h1
    · exact absurd (even_two_mul _) (Nat.not_even_iff_odd.2 h)

theorem parity_mul (p a j : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) (hj : ¬ p ∣ j) (hpar : p = 2 ↔ Odd j) :
    Pty p (a * j) := by
  refine ⟨fun h => ?_, ⟨fun hp2 => ?_, fun h => hpar.2 (Nat.Odd.of_mul_right h)⟩⟩
  · rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact ha h1
    · exact hj h1
  · have h2 : Odd a := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 (by rwa [← hp2]))
    exact h2.mul (hpar.1 hp2)

theorem det_pow (p : ℕ) [Fact p.Prime] (d : kl p) (hd : d * d = 1) (j : ℕ) (hpar : p = 2 ↔ Odd j) :
    d ^ j = 1 := by
  by_cases hp : p = 2
  · have h0 := CharP.cast_eq_zero (kl p) p
    have e : ((p : ℕ) : kl p) = ((2 : ℕ) : kl p) := congrArg (fun n : ℕ => (n : kl p)) hp
    have h2' : ((2 : ℕ) : kl p) = 0 := e.symm.trans h0
    have h2 : (2 : kl p) = 0 := by exact_mod_cast h2'
    have hd1 : d = 1 := by
      rcases mul_self_eq_one_iff.1 hd with h | h
      · exact h
      · rw [h]; linear_combination -h2
    rw [hd1, one_pow]
  · obtain ⟨r, hr⟩ : Even j := Nat.not_odd_iff_even.1 (fun h => hp (hpar.2 h))
    rw [hr, pow_add, ← mul_pow, hd, one_pow]

end ParityCoprimeExponent

theorem finiteSylowTargetsOfPermutation_holds : FiniteSylowTargetsOfPermutation := by
  intro hA p _ Γ _ _ m₀
  obtain ⟨S⟩ : Nonempty (Sylow p Γ) := inferInstance
  let _ : Fintype (Γ ⧸ (S : Subgroup Γ)) := Fintype.ofFinite _
  have hpr : p.Prime := Fact.out
  have hX : ¬ p ∣ Fintype.card (Γ ⧸ (S : Subgroup Γ)) := by
    have := Sylow.not_dvd_index S
    rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at this
  have hXpos : 0 < Fintype.card (Γ ⧸ (S : Subgroup Γ)) := Fintype.card_pos
  obtain ⟨j, hjp, hjlt, hpar⟩ := ParityCoprimeExponent.exists_j p m₀ hpr
  have hcard : Fintype.card ((Γ ⧸ (S : Subgroup Γ)) × Fin j) = Fintype.card (Γ ⧸ (S : Subgroup Γ)) * j := by
    simp
  have hlt : m₀ < Fintype.card ((Γ ⧸ (S : Subgroup Γ)) × Fin j) := by
    rw [hcard]; nlinarith
  have hP : Pty p (Fintype.card ((Γ ⧸ (S : Subgroup Γ)) × Fin j)) := by
    rw [hcard]; exact ParityCoprimeExponent.parity_mul p _ j hpr hX hjp hpar
  exact @PermutationStabilizerPGroup.body p _ Γ ((Γ ⧸ (S : Subgroup Γ)) × Fin j) _ _ (ProductFirstFactorAction.fstMulAction j) _ hA m₀ hlt hP
    (fun g => by
      have h1 := ProductFirstFactorAction.det_permutationActionMatrix_fstMulAction (X := Γ ⧸ (S : Subgroup Γ)) (kl p) j g
      have h2 := ParityCoprimeExponent.det_pow p _ (PermutationMatrixForm.det_sq (Ω := Γ ⧸ (S : Subgroup Γ)) g) j hpar
      convert h1.trans h2
      all_goals rfl)
    (fun H ω => @PermutationStabilizerPGroup.stab_pgroup Γ ((Γ ⧸ (S : Subgroup Γ)) × Fin j) _ (ProductFirstFactorAction.fstMulAction j) p S H S.isPGroup'
      Prod.fst (fun _ _ => rfl) ω)

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GaloisRestrictionToConstants

lemma conj_root {σ : G} (hc : GreenbergWilesCohomology.Conj σ) {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) : σ z = z⁻¹ := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  have h1 : (φ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have hn : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hN.ne'
  rw [hφ, map_inv₀, Complex.inv_eq_conj hn]

lemma conj_acts_on_roots_of_unity_by_neg_one {σ : G} (hc : GreenbergWilesCohomology.Conj σ) {N : ℕ} (hN : 1 < N) : ActsOnRootsOfUnityByPow N σ (-1) := by
  intro z hz
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [conj_root hc (by omega) hz, ZMod.val_neg_one]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact zero_ne_one hz
  rw [pow_succ] at hz
  exact (eq_inv_of_mul_eq_one_left hz).symm

lemma over_uniq {g : GK} {σ σ' : G} (h : Over g σ) (h' : Over g σ') : σ = σ' :=
  AlgEquiv.ext fun x => DworkFamily.M.DworkMonodromyPermutation.constEmbed_inj ((h x).symm.trans (h' x))

lemma over_mul {a b : GK} {σ τ : G} (ha : Over a σ) (hb : Over b τ) : Over (a * b) (σ * τ) := fun x => by
  show a (b (kc x)) = _
  rw [hb, ha]
  rfl

lemma over_one : Over (1 : GK) 1 := fun _ => rfl

def sg (g : GK) : G := if h : ∃ σ, Over g σ then h.choose else 1

lemma restriction_eq_of_over {g : GK} {σ : G} (h : Over g σ) : sg g = σ := by
  have e : ∃ σ, Over g σ := ⟨σ, h⟩
  rw [sg, dif_pos e]
  exact over_uniq e.choose_spec h

lemma tt_pow {N n u : ℕ} {L : Fld} {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S) (h : FunctionFieldGaloisGroup (kp L))
    (hc : c ∈ kp L) (hc0 : c ≠ 0) : Θ.g h tt ^ N = tt ^ N := by
  have hσ : S.σ h c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (S.mem h) c hc
  have hq : (Θ.γ / S.σ h Θ.γ) ^ N = 1 := by
    rw [div_pow, ← map_pow, Θ.hγ, hσ, div_self hc0]
  rw [Θ.ht h, mul_pow, ← DworkFamily.M.DworkMonodromyPermutation.constEmbed_pow, hq, DworkFamily.M.DworkMonodromyPermutation.constEmbed_one, one_mul]

end DeRhamReciprocity.MonodromyResidualImage.GaloisRestrictionToConstants
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MonodromyTransposeInverse
open DeRhamReciprocity.MonodromyResidualImage.ConjugateOfEqualTraces DeRhamReciprocity.MonodromyResidualImage.GaloisRestrictionToConstants DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} {F : Fam N n u p j J}

def r0 (hP : IsDworkParameterAnyRank N n u) (O : IntegralFamilyMonodromy F) : DworkMonodromyDomain N n u hP →* GL (Fin n) (Ol p) :=
  MonoidHom.mk' (fun g => O.ro g.1) (fun a b => O.mul _ _ a.2 b.2)

def tI {K : Type} [CommRing K] (A : GL (Fin n) K) : GL (Fin n) K :=
  ⟨A⁻¹.valᵀ, A.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

def r2 (hP : IsDworkParameterAnyRank N n u) (O : IntegralFamilyMonodromy F) : DworkMonodromyDomain N n u hP →* GL (Fin n) (Ol p) :=
  MonoidHom.mk' (fun g => tI (r0 hP O g)) (fun a b => Units.ext (by
    show ((r0 hP O (a * b))⁻¹).valᵀ = ((r0 hP O a)⁻¹).valᵀ * ((r0 hP O b)⁻¹).valᵀ
    rw [map_mul, mul_inv_rev, Units.val_mul, Matrix.transpose_mul]))

def sc : (Ol p)ˣ →* GL (Fin n) (Ol p) := Units.map (Matrix.scalar (Fin n) : Ol p →+* _).toMonoidHom

lemma sc_val (x : (Ol p)ˣ) : (sc (n := n) x).val = Matrix.scalar (Fin n) (x : Ol p) := rfl

lemma sc_comm (x : (Ol p)ˣ) (A : GL (Fin n) (Ol p)) : sc x * A = A * sc x :=
  Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq

def chi (hP : IsDworkParameterAnyRank N n u) : DworkMonodromyDomain N n u hP →* (Ol p)ˣ :=
  MonoidHom.mk' (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ p (sg g.1) ^ (N - 2)) (fun a b => by
    obtain ⟨σ, -, -, ha, -⟩ := a.2
    obtain ⟨τ, -, -, hb, -⟩ := b.2
    show WeilDeligneTheory.A.integralCyclotomicCharacter₂ p (sg (a.1 * b.1)) ^ (N - 2) = _
    rw [restriction_eq_of_over (over_mul ha hb), restriction_eq_of_over ha, restriction_eq_of_over hb, map_mul, mul_pow])

def r1 (hP : IsDworkParameterAnyRank N n u) (O : IntegralFamilyMonodromy F) {hh : GK} {σ : G} (ho : Over hh σ) (hN : hh tt ^ N = tt ^ N) :
    DworkMonodromyDomain N n u hP →* GL (Fin n) (Ol p) :=
  MonoidHom.mk' (fun g => sc (chi hP g) * O.ro (hh * g.1 * hh⁻¹)) (fun a b => by
    have e : hh * (a.1 * b.1) * hh⁻¹ = (hh * a.1 * hh⁻¹) * (hh * b.1 * hh⁻¹) := by group
    show sc (chi hP (a * b)) * O.ro (hh * (a.1 * b.1) * hh⁻¹) = _
    rw [e, O.mul _ _ (inG0_conj hP ho hN a.2) (inG0_conj hP ho hN b.2), map_mul, map_mul,
      mul_assoc (sc (chi hP a)), ← mul_assoc (sc (chi hP b)), sc_comm (chi hP b) (O.ro (hh * a.1 * hh⁻¹))]
    simp only [mul_assoc])

end DeRhamReciprocity.MonodromyResidualImage.MonodromyTransposeInverse
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TraceComparisonSpan
open DeRhamReciprocity.MonodromyResidualImage.ConjugateOfEqualTraces DeRhamReciprocity.MonodromyResidualImage.GaloisRestrictionToConstants DeRhamReciprocity.MonodromyResidualImage.MonodromyTransposeInverse DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} {F : Fam N n u p j J}

lemma fin_inj : Function.Injective (algebraMap (Ol p) (Ql p)) := fun _ _ h => Subtype.ext h

lemma trace_generic_eq_algebraMap (A : GL (Fin n) (Ol p)) : (gn A).val.trace = algebraMap (Ol p) (Ql p) A.val.trace := by
  show (A.val.map (algebraMap (Ol p) (Ql p))).trace = _
  simp [Matrix.trace, map_sum]

lemma scal_mul (c : Ol p) (M : Matrix (Fin n) (Fin n) (Ol p)) : Matrix.scalar (Fin n) c * M = c • M := by
  rw [Matrix.smul_eq_diagonal_mul]; rfl

lemma eps_chi (hP : IsDworkParameterAnyRank N n u) (x : DworkMonodromyDomain N n u hP) {σ' : G} (h : Over x.1 σ') :
    algebraMap (Ol p) (Ql p) ((chi (p := p) hP x : (Ol p)ˣ) : Ol p) = eps p σ' ^ (N - 2) := by
  show algebraMap (Ol p) (Ql p) ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ p (sg x.1) ^ (N - 2) : (Ol p)ˣ) : Ol p) = _
  rw [restriction_eq_of_over h, Units.val_pow_eq_pow_val, map_pow]
  congr 1
  exact WeilDeligneTheory.A.coe_integralCyclotomicCharacter σ'

lemma htr (hP : IsDworkParameterAnyRank N n u) (O : IntegralFamilyMonodromy F) {hh : GK} {σ : G} (ho : Over hh σ) (hN : hh tt ^ N = tt ^ N)
    (polarization_condition : ∀ g (σ' : G), ScalesParameterByRootOfUnity N n u g → Over g σ' →
      eps p σ' ^ (N - 2) * (gn (O.ro (hh * g * hh⁻¹))).val.trace = (gn (O.ro g)⁻¹).val.trace)
    (x : DworkMonodromyDomain N n u hP) : (r1 hP O ho hN x).val.trace = (r2 hP O x).val.trace := by
  obtain ⟨σ', -, -, hσ', -⟩ := x.2
  apply fin_inj
  show algebraMap (Ol p) (Ql p) ((sc (chi hP x)).val * (O.ro (hh * x.1 * hh⁻¹)).val).trace =
    algebraMap (Ol p) (Ql p) ((((O.ro x.1)⁻¹).val)ᵀ).trace
  rw [sc_val, scal_mul, Matrix.trace_smul, smul_eq_mul, map_mul, eps_chi hP x hσ', Matrix.trace_transpose,
    ← trace_generic_eq_algebraMap, ← trace_generic_eq_algebraMap]
  exact polarization_condition x.1 σ' x.2 hσ'

lemma hsp (hP : IsDworkParameterAnyRank N n u) (O : IntegralFamilyMonodromy F) (hI : IrG F) :
    Submodule.span (IsLocalRing.ResidueField (Ol p))
      (Set.range fun g => (r2 hP O g).val.map (IsLocalRing.residue (Ol p))) = ⊤ := by
  haveI : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  let R : DworkMonodromyDomain N n u hP →* GL (Fin n) (kl p) :=
    (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p))).comp (r2 hP O)
  refine DworkFamily.C.BrauerNesbittIrreducible₂.burnside_span_eq_top₂ hP.np.pos R fun V hV => ?_
  refine eq_bot_or_eq_top_of_transpose_stable {A | ∃ g, Geo g ∧ A = (F.rhob g).val}
    (fun W hW => hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)) V ?_
  rintro _ ⟨g, hg, rfl⟩ v hv
  let x : DworkMonodromyDomain N n u hP := ⟨g, mem_dworkMonodromyDomain_of_geometric hP hg⟩
  have e : (R x⁻¹).val = (F.rhob g).valᵀ := by
    show ((((r0 hP O x⁻¹)⁻¹).val)ᵀ).map (IsLocalRing.residue (Ol p)) = _
    rw [map_inv, inv_inv, Matrix.transpose_map, ← O.red g (mem_dworkMonodromyDomain_of_geometric hP hg)]
    rfl
  have := hV x⁻¹ v hv
  rwa [e] at this

end DeRhamReciprocity.MonodromyResidualImage.TraceComparisonSpan
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.ScalarMatrixMultiplier
open DeRhamReciprocity.MonodromyResidualImage.ConjugateOfEqualTraces DeRhamReciprocity.MonodromyResidualImage.GaloisRestrictionToConstants DeRhamReciprocity.MonodromyResidualImage.MonodromyTransposeInverse DeRhamReciprocity.MonodromyResidualImage.TraceComparisonSpan DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups

lemma scalar_mul_eq_smul {n : ℕ} {K : Type} [CommRing K] (c : K) (M : Matrix (Fin n) (Fin n) K) :
    Matrix.scalar (Fin n) c * M = c • M := by
  rw [Matrix.smul_eq_diagonal_mul]; rfl

lemma map_scal {n p : ℕ} [Fact p.Prime] (c : Ol p) :
    (Matrix.scalar (Fin n) c).map (algebraMap (Ol p) (Ql p)) = Matrix.scalar (Fin n) (algebraMap _ _ c) := by
  ext i k
  simp only [Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem polarisationMatrix_integral : PolarisationMultiplierSign.PolarisationMatrixIntegral := by
  intro N n u p _ j J F O L c S Θ h hP _ _ _ hc hc0 hI hconj
  have ho : Over (Θ.g h) (S.σ h) := Θ.ovr h
  have hN : Θ.g h tt ^ N = tt ^ N := tt_pow Θ h hc hc0
  have polarization_condition := O.pol (Θ.g h) (S.σ h) 1 ho (memPowersMod_one₂ hP) (conj_acts_on_roots_of_unity_by_neg_one hconj (by have := hP.three; omega)) hN
  obtain ⟨X, hX⟩ := conj_of (r1 hP O ho hN) (r2 hP O) (htr hP O ho hN polarization_condition) (hsp hP O hI)
  refine ⟨X, fun g σ' hg hσ' => ?_⟩
  let x : DworkMonodromyDomain N n u hP := ⟨g, hg⟩
  have e0 : (sc (chi hP x)).val * (O.ro (Θ.g h * g * (Θ.g h)⁻¹)).val =
      X.val * (((O.ro g)⁻¹).val)ᵀ * X⁻¹.val := congrArg Units.val (hX x)
  have e1 := congrArg (algebraMap (Ol p) (Ql p)).mapMatrix e0
  rw [map_mul, map_mul, map_mul, sc_val] at e1
  simp only [RingHom.mapMatrix_apply] at e1
  rw [map_scal, scalar_mul_eq_smul, eps_chi hP x hσ', Matrix.transpose_map] at e1
  exact e1

end DeRhamReciprocity.MonodromyResidualImage.ScalarMatrixMultiplier
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign

theorem polarisationMatrixIntegral_holds : PolarisationMatrixIntegral := DeRhamReciprocity.MonodromyResidualImage.ScalarMatrixMultiplier.polarisationMatrix_integral

end DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign

end
