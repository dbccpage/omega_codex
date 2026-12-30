import Gln.Results.AllFields.Lifts.Statement
import Gln.Results.AllFields.LawsOfLifts.Statement
import Gln.Results.AllFields.WeilDeligne.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {n n' m : ℕ}
def IsSum₂ (ψ : Fam F n) (ψ' : Fam F n') (χ : Fam F m) : Prop := IsSum (d := fun b => cond b n n') (fun b => Bool.rec ψ' ψ b) χ
def IsPart (ψ : Fam F n) (χ : Fam F m) : Prop := ∃ (n' : ℕ) (ψ' : Fam F n'), Isobaric rec ψ' .univ ∧ IsSum₂ ψ ψ' χ
structure IsTwisted {ι : Type} [Fintype ι] (η : ι → Fam F 1) (d : ι → ℤ) (ψ χ : Fam F n) : Prop where
  fin (v) : ∃ X : GL (Fin n) ℂ, (χ.fin v).N * X.val = X.val * (ψ.fin v).N ∧ ∀ w, (χ.fin v).ρ w * X.val = (∏ i, ((η i).fin v).tr w ^ d i) • (X.val * (ψ.fin v).ρ w)
  inf (τ) : ∃ X : GL (Fin n) ℂ, ∀ w z, χ.inf τ w (X.val *ᵥ z) = (∏ i, LinearMap.det ((η i).inf τ w) ^ d i) • X.val *ᵥ ψ.inf τ w z
def IsResAlong {K : Type} [Field K] [NumberField K] (κ : F →+* K) (ψ : Fam F n) (χ : Fam K n) : Prop := @AutomorphicRepresentation.Fam.Res F _ _ n K _ _ κ.toAlgebra ψ χ
def IsLiftAlongRepWith (P : (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop) (ψ : Fam F n) (χ : Fam F m) : Prop := ∃ r, P r ∧ IsLift r ψ χ
def IsPair {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : AdicRepresentation F ℓ n) (ψ : Fam F n) : Prop := Geometric ρ ∧ Isobaric rec ψ .univ ∧ Matching ι ρ ψ
end

def IsoTo {x : LocalCorrespondence.LF} {R : Type} [Field R] {n : ℕ} (U : Place.WeilDeligne x R n) (ρ : x.W → Matrix (Fin n) (Fin n) R) (N : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ X : GL (Fin n) R, U.N * X.val = X.val * N ∧ ∀ w, U.ρ w * X.val = X.val * ρ w

section
variable {F : Type} [Field F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ} {m : ℕ} (u : LGroup ℂ F E n →* LGroup ℂ F E' n')
abbrev LRes (F K : Type) [Field F] [Field K] [Algebra F K] (m : ℕ) : Type := LGroup ℂ F (fun _ : Fin 1 => K) fun _ => m
def IsLHom : Prop := (∀ a, (u a).right = a.right) ∧ (Continuous fun a : Dual ℂ F E n × Γ F => (u ⟨a.1, a.2⟩).left) ∧
  ∀ j t p q, ∃ φ : (∀ i, Emb F (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : Dual ℂ F E n,
    DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ ((u ⟨a, 1⟩).left j t).val p q = φ fun i t => (a i t).val
def IsExp (c : ℂ) (N : ∀ i, Emb F (E i) → LocalCorrespondence.Mat (n i)) (a : Dual ℂ F E n) : Prop := ∀ i t, (a i t).val = NormedSpace.exp (c • N i t)
def along (p : Fin s' → Fin s) (κ : ∀ j, E (p j) →ₐ[F] E' j) (r : ∀ j, GL (Fin (n (p j))) ℂ →* GL (Fin (n' j)) ℂ) : LGroup ℂ F E n →* LGroup ℂ F E' n' where
  toFun a := ⟨fun j t => r j (a.left (p j) (t.comp (κ j))), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun j _ => map_one (r j)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun j _ => map_mul (r j) _ _) rfl
def IsBlockEmbedding (p : Fin s' → Fin s) (β : LGroup ℂ F (fun j => E (p j)) n' →* LGroup ℂ F E n) : Prop :=
  ∃ e : ∀ i, (Σ j : {j // p j = i}, Fin (n' j)) ≃ Fin (n i), ∀ a, (β a).right = a.right ∧
    ∀ i (t : Emb F (E i)), ((β a).left i t).val = reindex (e i) (e i) (blockDiagonal' fun j : {j // p j = i} => (a.left j (cast (congrArg (fun i => Emb F (E i)) j.2.symm) t)).val)
def IsShapiro {K : Type} [Field K] [Algebra F K] [∀ i, Algebra K (E i)] [∀ i, IsScalarTower F K (E i)] (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F)
    (r : LGroup ℂ K E n →* GL (Fin m) ℂ) (u : LGroup ℂ F E n →* LRes F K m) : Prop := (∀ a, (u a).right = a.right) ∧
  ∀ a (b : LGroup ℂ K E n), (∀ z, a.right (j z) = j (b.right z)) → (∀ i t, b.left i t = a.left i (j.toAlgHom.comp (t.restrictScalars F))) →
    (u a).left 0 (j.toAlgHom.comp (IsScalarTower.toAlgHom F K _)) = r b
def HasDegrees (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (d : Fin s → ℤ) : Prop :=
  ∀ (z : Fin s → ℂˣ) (a : Dual ℂ F E n), (∀ i t, (a i t).val = (z i : ℂ) • 1) → (r ⟨a, 1⟩).val = (∏ i, (z i : ℂ) ^ d i) • 1
def IsHodge {W : Subgroup (Quaternion ℝ)ˣ} (l : W →* LGroup ℂ F E n) (la mu : ℂˣ →* Dual ℂ F E n) : Prop :=
  (∀ i t, ∃ (X : GL (Fin (n i)) ℂ) (p q : Fin (n i) → ℤ), ∀ z, (la z i t).val * X.val = X.val * diagonal (fun b => (z : ℂ) ^ p b) ∧ (mu z i t).val * X.val = X.val * diagonal fun b => (z : ℂ) ^ q b) ∧
  ∀ (w : W) (z : ℂˣ), w.1.val = z.val → l w = ⟨la z * mu (star z), 1⟩
structure IsChart {k : Fld} (σ : k ≃+* F) (J : Qb ≃+* AlgebraicClosure F) {K : Fin s → Fld} (τ : ∀ i, K i ≃+* E i) (Φ : FunctorialOperations.ComplexLGroup k K n ≃* LGroup ℂ F E n) : Prop where
  lies (a : k) : J a = algebraMap F _ (σ a)
  le (i) : k ≤ K i
  comm (i) (a : k) : τ i (AutomorphicRepresentationsGL.incl (le i) a) = algebraMap F (E i) (σ a)
  right (a z) : (Φ a).right (J z) = J (a.right.1 z)
  left (a i) (g : CharactersWithLocalConditions.Gal k) (t : Emb F (E i)) : (∀ y : K i, t (τ i y) = J (g.1 y)) → (Φ a).left i t = a.left i g

variable [NumberField F] [∀ i, NumberField (E i)] [∀ j, NumberField (E' j)] (ψ : ∀ i, Fam (E i) (n i)) (φ : ∀ j, Fam (E' j) (n' j))
def IsTransferAt (v : Pl F) : Prop := ∀ ι l N, IsOver v ι → IsFin ψ v ι l N → ∃ N', IsFin φ v ι (u.comp l) N' ∧ ∀ c a, IsExp c N a → IsExp c N' (u ⟨a, 1⟩).left
def IsTransfer : Prop := (∀ v, IsTransferAt u ψ φ v) ∧ ∀ θ l, IsInf ψ θ l → IsInf φ θ (u.comp l)
def IsSatake (v : Pl F) (ι : AlgebraicClosure F →+* (lf v).Kb) (a : LGroup ℂ F E n) : Prop := IsOver v ι ∧ ∃ Φ : (lf v).W, deg Φ = -1 ∧ (∀ z, ι (a.right z) = Φ.1.1 (ι z)) ∧
  ∀ i t (w : Pl (E i)) (e : LocalCorrespondence.Ext (lf v) (lf w)) (f : ℕ) Φ', (∀ y : E i, e.b (ι (t y)) = algebraMap (lf w).K _ (algebraMap (E i) _ y)) → e.Im Φ' (Φ ^ f) → deg Φ' = -1 →
    ((a ^ f).left i t).val.charpoly = (((ψ i).fin w).ρ Φ').charpoly
end

def Over (F : Type) [Field F] (P : ∀ {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)], (Fin s → ℕ) → Prop) : Prop :=
  ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ), P E n

end SectionsAndComplements.Close.Gq
