import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Results.AllFields.Lifts.Instances

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)

abbrev Γ (F : Type) [Field F] : Type := Gal(AlgebraicClosure F/F)
abbrev AdicRepresentation (F : Type) [Field F] (ℓ n : ℕ) [Fact ℓ.Prime] : Type := Γ F →* GL (Fin n) (PadicAlgCl ℓ)

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {n m : ℕ}
def One (P : Fam F m → Prop) : Prop := ∃ χ : Fam F m, ∀ χ', P χ' ↔ χ.Iso χ'
def IsSum {ι : Type} [Fintype ι] {d : ι → ℕ} (φ : ∀ i, Fam F (d i)) (ψ : Fam F n) : Prop :=
  (∀ v, LocalCorrespondence.WD.IsSum (fun i => (φ i).fin v) 0 (ψ.fin v)) ∧ ∀ τ, Nonempty ((ψ.inf τ).Equiv (Representation.directSum fun i => (φ i).inf τ))
def IsTwist (x : ℝ) (ψ χ : Fam F n) : Prop :=
  (∀ v, LocalCorrespondence.WD.IsSum (fun _ : Unit => ψ.fin v) (fun _ => x) (χ.fin v)) ∧ ∀ τ, Nonempty ((χ.inf τ).Equiv (ArchimedeanLanglandsParameter.tw x (ψ.inf τ)))
def IsMoved (θ : F ≃+* F) (ψ χ : Fam F n) : Prop := @AutomorphicRepresentation.Fam.Res F _ _ n F _ _ θ.toRingHom.toAlgebra ψ χ
structure IsLift (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (ψ : Fam F n) (χ : Fam F m) : Prop where
  fin (v) : ∃ X : GL (Fin m) ℂ, (∀ w g, g.val = (ψ.fin v).ρ w → (χ.fin v).ρ w * X.val = X.val * (r g).val) ∧
    ∀ (c : ℂ) g, g.val = NormedSpace.exp (c • (ψ.fin v).N) → NormedSpace.exp (c • (χ.fin v).N) * X.val = X.val * (r g).val
  inf (τ) : ∃ X : GL (Fin m) ℂ, ∀ w g, g.val.mulVecLin = ψ.inf τ w → ∀ z, χ.inf τ w (X.val *ᵥ z) = X.val *ᵥ (r g).val *ᵥ z
def IsWeakLift (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (ψ : Fam F n) (χ : Fam F m) : Prop :=
  ∃ b c, CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ∧ CompletedLFunctionResults.HasFrobeniusEigenvalues χ c ∧ ∀ᶠ v in cofinite, ∀ g, g.val.charpoly.roots = b v → (r g).val.charpoly.roots = c v
def HasPoles (ψ : Fam F n) (T : Multiset ℝ) : Prop := if n = 0 then T = 0 else Riemann ε ψ T
def Corresponds {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : AdicRepresentation F ℓ n) (ψ : Fam F n) : Prop :=
  Geometric ρ ∧ IsSemisimple ρ ∧ Isobaric rec ψ .univ ∧ Matching ι ρ ψ
end

section
variable (F K : Type) [Field F] [Field K] [Algebra F K]
abbrev Emb : Type := K →ₐ[F] AlgebraicClosure F
variable {F K}
def act (g : Γ F) (t : Emb F K) : Emb F K := g.toAlgHom.comp t
def IsRestriction (res : Γ K →* Γ F) : Prop := ∃ j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F, ∀ g z, res g (j z) = j (g z)
end

section
variable (R : Type) [Field R] (F : Type) [Field F] {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)
abbrev Dual : Type := ∀ i, Emb F (E i) → GL (Fin (n i)) R
def permute : Γ F →* MulAut (Dual R F E n) where
  toFun g := ⟨⟨fun U i t => U i (act g⁻¹ t), fun U i t => U i (act g t), fun U => funext₂ fun i t => congrArg (U i) (AlgHom.ext fun y => g.symm_apply_apply (t y)),
    fun U => funext₂ fun i t => congrArg (U i) (AlgHom.ext fun y => g.apply_symm_apply (t y))⟩, fun _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev LGroup : Type := Dual R F E n ⋊[permute R F E n] Γ F
abbrev Admissible : Type := {ρ : Γ F →* LGroup R F E n // ∀ g, (ρ g).right = g}
def compact : Subgroup (LGroup ℂ F E n) where
  carrier := {a | ∀ i t, (a.left i t).val ∈ unitaryGroup (Fin (n i)) ℂ}
  one_mem' _ _ := one_mem _
  mul_mem' a b i t := mul_mem (a i t) (b i _)
  inv_mem' {a} h i t := by
    have e : (a.left i (act a.right t))⁻¹.val = star (a.left i (act a.right t)).val := Units.inv_eq_of_mul_eq_one_right (h i _).2
    exact (congrArg (· ∈ unitaryGroup (Fin (n i)) ℂ) e).mpr (Unitary.star_mem (h i _))
variable {R F E n} {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ)
def IsConjugate {W : Type} (l l' : W → LGroup R F E n) : Prop := ∃ a : LGroup R F E n, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹
def toComplex (σ : R →+* ℂ) : LGroup R F E n →* LGroup ℂ F E n where
  toFun a := ⟨fun i t => GeneralLinearGroup.map σ (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map σ)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun _ _ => map_mul (GeneralLinearGroup.map σ) _ _) rfl
def central (x : Fin s → ℝ) (z : ℂ) : LGroup ℂ F E n :=
  ⟨fun i _ => Units.map (algebraMap ℂ (LocalCorrespondence.Mat (n i))).toMonoidHom (Units.mk0 (exp (z * x i)) (exp_ne_zero _)), 1⟩
def IsHolomorphic : Prop := (Continuous fun a : Dual ℂ F E n × Γ F => r ⟨a.1, a.2⟩) ∧
  ∀ p q, ∃ φ : (∀ i, Emb F (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : Dual ℂ F E n,
    DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ (r ⟨a, 1⟩).val p q = φ fun i t => (a i t).val
def IsAlgebraicLRepresentation : Prop := IsOpen {g : Γ F | r ⟨1, g⟩ = 1} ∧
  ∀ p q, (fun a : Dual ℂ F E n => (r ⟨a, 1⟩).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : Dual ℂ F E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}
variable (i : Fin s)
def IsInducedStandard : Prop := ∃ e : Emb F (E i) × Fin (n i) ≃ Fin m, ∀ a t u p q, (r a).val (e (t, p)) (e (u, q)) = if act a.right u = t then (a.left i t).val p q else 0
def IsAsai (ε : ℤˣ) : Prop := ∃ e : (Emb F (E i) → Fin (n i)) ≃ Fin m, ∀ a p q,
  (r a).val (e p) (e q) = (if ∀ t : Emb F (E i), act a.right t = t then 1 else ((ε : ℤ) : ℂ)) * ∏ᶠ t, (a.left i t).val (p t) (q (act a.right⁻¹ t))
end

section
variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {m : ℕ}
  (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (ψ : ∀ i, Fam (E i) (n i)) (χ : Fam F m)
def IsOver (v : Pl F) (ι : AlgebraicClosure F →+* (lf v).Kb) : Prop := ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)
structure IsFin (v : Pl F) (ι : AlgebraicClosure F →+* (lf v).Kb) (l : (lf v).W →* LGroup ℂ F E n) (N : ∀ i, Emb F (E i) → LocalCorrespondence.Mat (n i)) : Prop where
  galois (w z) : ι ((l w).right z) = w.1.1 (ι z)
  monodromy (w i t) : ((l w).left i t).val * N i (act (l w).right⁻¹ t) = LocalCorrespondence.LF.nrm 1 w • (N i t * ((l w).left i t).val)
  entry (i t) (u : Pl (E i)) (e : LocalCorrespondence.Ext (lf v) (lf u)) : (∀ y : E i, e.b (ι (t y)) = algebraMap (lf u).K _ (algebraMap (E i) _ y)) →
    ∃ X : GL (Fin (n i)) ℂ, ((ψ i).fin u).N * X.val = X.val * N i t ∧ ∀ w' w, e.Im w' w → ((ψ i).fin u).ρ w' * X.val = X.val * ((l w).left i t).val
structure IsInf (θ : AlgebraicClosure F →+* ℂ) (l : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F _)) →* LGroup ℂ F E n) : Prop where
  galois (w y) : (θ ((l w).right y) : Quaternion ℝ) * w.1.val = w.1.val * θ y
  entry (i) (t : Emb F (E i)) : ∃ X : GL (Fin (n i)) ℂ, ∀ (w' : ArchimedeanLanglandsParameter.W (θ.comp t.toRingHom)) w, w'.1 = w.1 → ∀ z, (ψ i).inf _ w' (X.val *ᵥ z) = X.val *ᵥ ((l w).left i t).val *ᵥ z
def IsLiftAt (v : Pl F) : Prop := ∀ ι l N, IsOver v ι → IsFin ψ v ι l N → ∃ X : GL (Fin m) ℂ, (∀ w, (χ.fin v).ρ w * X.val = X.val * (r (l w)).val) ∧
  ∀ (c : ℂ) (a : Dual ℂ F E n), (∀ i t, (a i t).val = NormedSpace.exp (c • N i t)) → NormedSpace.exp (c • (χ.fin v).N) * X.val = X.val * (r ⟨a, 1⟩).val
def IsLiftAlong (θ : AlgebraicClosure F →+* ℂ) : Prop := ∀ l, IsInf ψ θ l → ∃ X : GL (Fin m) ℂ, ∀ w z, χ.inf _ w (X.val *ᵥ z) = X.val *ᵥ (r (l w)).val *ᵥ z
def IsFunctorialLift : Prop := (∀ v, IsLiftAt r ψ χ v) ∧ ∀ θ, IsLiftAlong r ψ χ θ
def IsAsaiLift {K : Type} [Field K] [NumberField K] [Algebra F K] {d : ℕ} (ε : ℤˣ) (ψ : Fam K d) (χ : Fam F m) : Prop :=
  ∃ r : LGroup ℂ F (fun _ : Fin 1 => K) (fun _ => d) →* GL (Fin m) ℂ, IsAsai r 0 ε ∧ IsFunctorialLift r (fun _ => ψ) χ

variable (rec : LocalCorrespondence.Rec) {ℓ : ℕ} [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) F E n)
def HasEntries (τ : ∀ i, AdicRepresentation (E i) ℓ (n i)) : Prop :=
  ∀ i g (γ : Γ F), (∀ z, γ (j i z) = j i (g z)) → τ i g = (ρ.1 γ).left i ((j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _))
def composite : AdicRepresentation F ℓ m := (GeneralLinearGroup.map ι.symm.toRingHom).comp (r.comp ((toComplex ι.toRingHom).comp ρ.1))
def IsGeometricLValued : Prop := ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsAlgebraicLRepresentation r → Geometric (composite r ι ρ) ∧ IsSemisimple (composite r ι ρ)
def IsAttached : Prop := ∃ τ, HasEntries j ρ τ ∧ ∀ i, Corresponds rec ι (τ i) (ψ i)

variable (F E n) in
structure Chart where
  k : Fld
  [nf : NumberField k]
  σ : k ≃+* F
  J : Qb ≃+* AlgebraicClosure F
  lies (a : k) : J a = algebraMap F _ (σ a)
  K : Fin s → Fld
  [nfK : ∀ i, NumberField (K i)]
  le (i) : k ≤ K i
  τ (i) : K i ≃+* E i
  comm (i) (a : k) : τ i (AutomorphicRepresentationsGL.incl (le i) a) = algebraMap F (E i) (σ a)
  Φ : FunctorialOperations.ComplexLGroup k K n ≃* LGroup ℂ F E n
  right (a z) : (Φ a).right (J z) = J (a.right.1 z)
  left (a i) (u : CharactersWithLocalConditions.Gal k) (t : Emb F (E i)) : (∀ y : K i, t (τ i y) = J (u.1 y)) → (Φ a).left i t = a.left i u
attribute [instance] Chart.nf Chart.nfK
end

end SectionsAndComplements.Close.FunctorialLifts
