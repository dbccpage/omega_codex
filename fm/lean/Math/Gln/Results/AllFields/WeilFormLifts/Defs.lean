import Gln.Results.AllFields.Lifts.Defs
import Gln.Results.AllFields.WeilForm.Statement

set_option autoImplicit false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open WeilForm (AtInfinity IsContinuous)

section
variable (𝒲 : Candidate) {F : Type} [Field F] (J : Qb ≃+* AlgebraicClosure F)
def Weil : Subgroup (Γ F × 𝒲.W) where
  carrier := {p | ∀ z, p.1 (J z) = J (𝒲.gal p.2 z)}
  one_mem' z := congrArg J (DFunLike.congr_fun (map_one 𝒲.gal) z).symm
  mul_mem' {p q} h h' z := (congrArg p.1 (h' z)).trans ((h _).trans (congrArg J (DFunLike.congr_fun (map_mul 𝒲.gal p.2 q.2) z).symm))
  inv_mem' {p} h z := p.1.symm_apply_eq.2 ((h _).trans (congrArg J ((DFunLike.congr_fun (map_mul 𝒲.gal p.2 p.2⁻¹) z).symm.trans (DFunLike.congr_fun ((congrArg 𝒲.gal (mul_inv_cancel p.2)).trans (map_one 𝒲.gal)) z)))).symm
variable {𝒲 J}
def gal : Weil 𝒲 J →* Γ F := (MonoidHom.fst _ _).comp (Subgroup.subtype _)
def artin {K : Type} [Field K] [NumberField K] [Algebra F K] (t : Emb F K) (w : Weil 𝒲 J) : IdeleClass K := (𝒲.artin (J.symm.toRingHom.comp t.toRingHom) w.1.2)⁻¹
variable [NumberField F]
def logNorm (w : Weil 𝒲 J) : ℝ := Real.log (modulus (artin (Algebra.ofId F _) w).out)
structure IsFinMap (a : LocalCorrespondence.ArtinMapFamily) (v : Pl F) (c : AlgebraicClosure F →+* (lf v).Kb) (μ : (lf v).W →* Weil 𝒲 J) : Prop where
  cont : Continuous μ
  galois (w z) : c (gal (μ w) z) = w.1.1 (c z)
  artin (K : Type) [Field K] [NumberField K] [Algebra F K] (t : Emb F K) (u : Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)) : (∀ y : K, e.b (c (t y)) = algebraMap (lf u).K _ (algebraMap K _ y)) →
    ∀ w' w, e.Im w' w → artin t (μ w) = atPlace u (a (lf u) w')
structure IsInfMap (θ : AlgebraicClosure F →+* ℂ) (μ : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F _)) →* Weil 𝒲 J) : Prop where
  cont : Continuous μ
  galois (w y) : (θ (gal (μ w) y) : Quaternion ℝ) * w.1.val = w.1.val * θ y
  artin (K : Type) [Field K] [NumberField K] [Algebra F K] (t : Emb F K) (w x) : w.1 ∈ ArchimedeanLanglandsParameter.W (θ.comp t.toRingHom) → w.1.val = x → AtInfinity (θ.comp t.toRingHom)
    (if ComplexEmbedding.IsReal (θ.comp t.toRingHom) then (x.re ^ 2 + x.imI ^ 2 - x.imJ ^ 2 - x.imK ^ 2 : ℝ) else ⟨x.re, x.imI⟩) (artin t (μ w))
end

section
variable (𝒲 : Candidate) {F : Type} [Field F] (J : Qb ≃+* AlgebraicClosure F) {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)
abbrev Form : Type := Dual ℂ F E n ⋊[(permute ℂ F E n).comp gal] Weil 𝒲 J
variable {𝒲 J E n} {m : ℕ} (r : Form 𝒲 J E n →* GL (Fin m) ℂ)
def galois : Form 𝒲 J E n →* LGroup ℂ F E n where
  toFun b := ⟨b.left, gal b.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def IsRep : Prop := IsContinuous r ∧ (∀ p q, ∃ φ : (∀ i, Emb F (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ b : Dual ℂ F E n,
  DifferentiableAt ℂ φ (fun i t => (b i t).val) ∧ (r ⟨b, 1⟩).val p q = φ fun i t => (b i t).val) ∧ IsSemisimple r
variable [NumberField F]
def HasExponent (y : ℝ) : Prop := ∃ T : GL (Fin m) ℂ, ∀ b, galois b ∈ compact F E n → exp (-(y * logNorm b.right)) • (T⁻¹ * r b * T).val ∈ unitaryGroup (Fin m) ℂ
def HasTypeA₀ : Prop := ∀ θ μ, IsInfMap θ μ → ∃ p q : Fin m → ℤ, ∀ (w : ArchimedeanLanglandsParameter.W _) (z : ℂ), w.1.val = (z : Quaternion ℝ) → (r ⟨1, μ w⟩).val.trace = ∑ b, z ^ p b * conj z ^ q b

variable [∀ i, NumberField (E i)] (a : LocalCorrespondence.ArtinMapFamily) (ψ : ∀ i, Fam (E i) (n i)) (χ : Fam F m)
def IsLiftAt (v : Pl F) : Prop := ∀ c l N μ, IsOver v c → IsFin ψ v c l N → IsFinMap a v c μ → ∃ X : GL (Fin m) ℂ, (∀ w, (χ.fin v).ρ w * X.val = X.val * (r ⟨(l w).left, μ w⟩).val) ∧
  ∀ (z : ℂ) (b : Dual ℂ F E n), (∀ i t, (b i t).val = NormedSpace.exp (z • N i t)) → NormedSpace.exp (z • (χ.fin v).N) * X.val = X.val * (r ⟨b, 1⟩).val
def IsLiftAlong (θ : AlgebraicClosure F →+* ℂ) : Prop := ∀ l μ, IsInf ψ θ l → IsInfMap θ μ → ∃ X : GL (Fin m) ℂ, ∀ w z, χ.inf _ w (X.val *ᵥ z) = X.val *ᵥ (r ⟨(l w).left, μ w⟩).val *ᵥ z
def IsLiftW : Prop := (∀ v, IsLiftAt r a ψ χ v) ∧ ∀ θ, IsLiftAlong r ψ χ θ
end

end SectionsAndComplements.Close.Gr
