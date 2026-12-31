import Gln.Results.AllFields.Transfers.Statement
import Gln.Results.AllFields.Lifts.Reduction

set_option autoImplicit false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open FunctorialOperations (IsAlgebraic HasDegree IsAdjoint IsSymmetricPower IsExteriorPower)
open MainClauses.ArithmeticGeometry.Field (HasWeights IsPure)
open Place (WeilDeligne IsWeilDeligneAt)
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam Rep)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)
open AutomorphicTensorProduct (Isob)

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, NumberField (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ} (u : LGroup ℂ F E n →* LGroup ℂ F E' n') (ψ : ∀ i, Fam (E i) (n i))
structure TransfersA : Prop where
  exist : ∃ φ : ∀ j, Fam (E' j) (n' j), ∀ φ', IsTransfer u ψ φ' ↔ ∀ j, (φ j).Iso (φ' j)
  weak (φ) : IsTransfer u ψ φ ↔ (∀ j, Isobaric rec (φ j) .univ) ∧ ∀ᶠ v in cofinite, IsTransferAt u ψ φ v
  exponents (φ x y) : IsTransfer u ψ φ → (∀ i, Isobaric rec (ψ i) {x i}) → (∀ z, u (central x z) = central y z) → ∀ j, Isobaric rec (φ j) {y j}
  comp (φ) : IsTransfer u ψ φ → (∀ m (r : _ →* GL (Fin m) ℂ) χ, IsHolomorphic r → (IsFunctorialLift (r.comp u) ψ χ ↔ IsFunctorialLift r φ χ)) ∧
    Over F fun E'' _ _ _ n'' => ∀ (w : _ →* LGroup ℂ F E'' n'') C, IsLHom w → (IsTransfer (w.comp u) ψ C ↔ IsTransfer w φ C)
structure TransfersB : Prop where
  satake (φ) : (IsTransfer u ψ φ → ∀ᶠ v in cofinite, ∀ ι a, IsSatake ψ v ι a → IsSatake φ v ι (u a)) ∧
    ((∀ j, Isobaric rec (φ j) .univ) → (∀ᶠ v in cofinite, ∃ ι a, IsSatake ψ v ι a ∧ IsSatake φ v ι (u a)) → IsTransfer u ψ φ)
variable (F) in
structure ExamplesA : Prop where
  along : Over F fun {s'} E' _ _ _ n' => ∀ (p : Fin s' → Fin s) (κ : ∀ j, E (p j) →ₐ[F] E' j) (r : ∀ j, _ →* GL (Fin (n' j)) ℂ), (∀ j, IsAlgebraic (r j)) → IsLHom (along (n := n) p κ r) ∧
    ∀ (ψ' : ∀ j, Fam (E' j) (n (p j))) φ, (∀ j, IsResAlong (κ j).toRingHom (ψ (p j)) (ψ' j)) → (IsTransfer (along p κ r) ψ φ ↔ ∀ j, IsLift (r j) (ψ' j) (φ j))
  product : Over F fun E' _ _ _ n' => ∀ u : ∀ j, LGroup ℂ F E n →* LRes F (E' j) (n' j), (∀ j, IsLHom (u j)) →
    ∃ w : _ →* LGroup ℂ F E' n', IsLHom w ∧ (∀ a j, (w a).left j = (u j a).left 0) ∧ ∀ φ, IsTransfer w ψ φ ↔ ∀ j, IsTransfer (u j) ψ fun _ => φ j
  stages (K : Type) [Field K] [NumberField K] [Algebra F K] [∀ i, Algebra K (E i)] [∀ i, IsScalarTower F K (E i)] (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F) (m) (r : LGroup ℂ K E n →* GL (Fin m) ℂ) :
    IsHolomorphic r → (∃ u, IsShapiro j r u) ∧ ∀ u, IsShapiro j r u → IsLHom u ∧ ∀ χ, (IsTransfer u ψ (fun _ => χ) ↔ IsFunctorialLift r ψ χ) ∧
      ∀ l (c : _ →* GL (Fin l) ℂ) Z, IsFunctorialLift r ψ χ → IsInducedStandard c 0 → (IsFunctorialLift (c.comp u) ψ Z ↔ χ.Ind Z)
variable (F) in
structure ExamplesB : Prop where
  blocks (t : ℕ) (p : Fin t → Fin s) (d : Fin t → ℕ) : ((∃ β : LGroup ℂ F _ d →* LGroup ℂ F E n, IsBlockEmbedding p β) ↔ ∀ i, ∑ j with p j = i, d j = n i) ∧
    ∀ β : LGroup ℂ F _ d →* LGroup ℂ F E n, IsBlockEmbedding p β → Function.Injective β ∧ IsLHom β ∧ ∀ φ, (∀ j, Isobaric rec (φ j) .univ) →
      (IsTransfer β φ ψ ↔ ∀ i, IsSum (fun j : {j // p j = i} => cast (congrArg (fun i => Fam (E i) (d j)) j.2) (φ j)) (ψ i))
  levi : ∃ (t : ℕ) (p : Fin t → Fin s) (d : Fin t → ℕ) (β : LGroup ℂ F _ d →* LGroup ℂ F E n) (φ : _) (π : ∀ j, Rep (E (p j)) (d j)), IsBlockEmbedding p β ∧ IsTransfer β φ ψ ∧ ∀ j, (π j).Cuspidal ∧ (π j).Rec rec (φ j)
structure LawsA {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (χ : Fam F m) : Prop where
  contragredient : IsHolomorphic (dual r) ∧ ∀ χ', IsFunctorialLift (dual r) ψ χ' ↔ CompletedLFunctionResults.IsDualParameterFamily χ χ'
  pair (m') (r' : _ →* GL (Fin m') ℂ) (χ') : IsHolomorphic r' → IsFunctorialLift r' ψ χ' → (∃ t, IsTensor r r' t) ∧ (∀ t, IsTensor r r' t → IsHolomorphic t ∧ ∀ Z, IsFunctorialLift t ψ Z ↔ χ.IsTensorFamily χ' Z) ∧
    (∃ t, Rest.WeilDeligneOperations₂.IsSum r r' t) ∧ ∀ t, Rest.WeilDeligneOperations₂.IsSum r r' t → IsHolomorphic t ∧ ∀ Z, IsFunctorialLift t ψ Z ↔ IsSum₂ χ χ' Z
  sum (c : ℕ) (p : Fin c → ℕ) (a) (X : ∀ j, Fam F (p j)) : LawsOfLifts.IsSumOf r a → (∀ j, IsHolomorphic (a j) ∧ IsFunctorialLift (a j) ψ (X j)) → IsSum X χ
  induction (i l) (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) (X Z) : IsInducedStandard r i → (ψ i).Ind X → IsAlgebraic r' → (IsLift r' X Z ↔ IsFunctorialLift (r'.comp r) ψ Z)
  asai (i e) : e = 1 ∨ Module.finrank F (E i) = 2 → IsAsai r i e → IsAsaiLift e (ψ i) χ
  degrees : ∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → Fin s → ℤ), LawsOfLifts.IsSumOf r (p := p) a ∧ ∀ j, IsHolomorphic (a j) ∧ HasDegrees (a j) (d j)
  twist (d) (ξ : Fin s → Fam F 1) (η : ∀ i, Fam (E i) 1) (ψ' χ') : HasDegrees r d → (∀ i, Isobaric rec (ξ i) .univ ∧ (ξ i).Res (η i) ∧ IsTwisted ![η i] 1 (ψ i) (ψ' i)) → (IsFunctorialLift r ψ' χ' ↔ IsTwisted ξ d χ χ')
structure LawsB {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (χ : Fam F m) : Prop where
  satake : (∀ v ι l N Φ, IsOver v ι → IsFin ψ v ι l N → deg Φ = -1 → IsSatake (F := F) ψ v ι (l Φ)) ∧ (∀ᶠ v in cofinite, ∀ ι a Φ, IsSatake ψ v ι a → deg Φ = -1 → (r a).val.charpoly = ((χ.fin v).ρ Φ).charpoly) ∧
    ∀ χ', Isobaric rec χ' .univ → (∀ᶠ v in cofinite, ∃ ι a Φ, IsSatake ψ v ι a ∧ deg Φ = -1 ∧ (r a).val.charpoly = ((χ'.fin v).ρ Φ).charpoly) → IsFunctorialLift r ψ χ'
structure AttachedA {ℓ : ℕ} [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) F E n) : Prop where
  transfer : Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → ∃ ρ' : Admissible (PadicAlgCl ℓ) F E' n',
    (∀ g, toComplex ι.toRingHom (ρ'.1 g) = u (toComplex ι.toRingHom (ρ.1 g))) ∧ ∀ j' φ, IsAttached φ rec j' ι ρ' ↔ IsTransfer u ψ φ
  blocks (t : ℕ) (p : Fin t → Fin s) (d : Fin t → ℕ) (β : LGroup ℂ F _ d →* LGroup ℂ F E n) (φ j') : IsBlockEmbedding p β → (∀ b, Isobaric rec (φ b) .univ) → IsTransfer β φ ψ →
    ∃ ρ', IsAttached φ rec j' ι ρ' ∧ IsConjugate (fun g => β (toComplex ι.toRingHom (ρ'.1 g))) fun g => toComplex ι.toRingHom (ρ.1 g)
  weight (m) (r : _ →* GL (Fin m) ℂ) (τ) (w d : Fin s → ℤ) : IsHolomorphic r → HasEntries j ρ τ → (∀ i, IsPure ι (τ i) (w i)) → HasDegrees r d → IsPure ι (composite r ι ρ) (∑ i, d i * w i)
  weilDeligne (m) (r : _ →* GL (Fin m) ℂ) (v c l N V) : IsHolomorphic r → IsOver v c → IsFin ψ v c l N → IsWeilDeligneAt (composite r ι ρ) v V → ∃ X : GL (Fin m) ℂ,
    (∀ w, (V.ρ w).map ι * X.val = X.val * (r (l w)).val) ∧ ∀ z a, IsExp z N a → NormedSpace.exp (z • V.N.map ι) * X.val = X.val * (r ⟨a, 1⟩).val
structure AttachedB {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) F E n) : Prop where
  grothendieck (v : Pl F) (c) : (ℓ : 𝓞 F) ∉ v.asIdeal → IsOver v c → ∃ l N Φ, ∃ t : (lf v).W → PadicAlgCl ℓ, IsFin ψ v c l N ∧ deg Φ = -1 ∧ (∀ a b, deg a = 0 → deg b = 0 → t (a * b) = t a + t b) ∧
    ContinuousOn t {a | deg a = 0} ∧ (∃ a, deg a = 0 ∧ t a ≠ 0) ∧ ∀ (k : ℤ) g a, deg g = 0 → IsExp (ι (t g)) N a → toComplex ι.toRingHom (ρ.1 (l (Φ ^ k * g)).right) = l (Φ ^ k * g) * ⟨a, 1⟩
structure AttachedC {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) F E n) : Prop where
  hodge (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (l) : IsInf ψ (ι.toRingHom.comp e) l → (∃ la mu, IsHodge l la mu) ∧ ∀ la mu, IsHodge l la mu →
    (∀ m (r : _ →* GL (Fin m) ℂ) h, IsHolomorphic r → (HasWeights (composite r ι ρ) e h ↔ ∀ z : ℂˣ, (r ⟨la z⁻¹, 1⟩).val.trace = (h.map fun b => (z : ℂ) ^ b).sum)) ∧
    ∀ w (z : ℂˣ), w.1.val = ⟨0, 0, 1, 0⟩ → (z : ℂ) = I → ∃ a : LGroup ℂ F E n, a.right = 1 ∧ toComplex ι.toRingHom (ρ.1 (l w).right) = a * (⟨la z * mu z, 1⟩ * l w) * a⁻¹
end

section
variable {F : Type} [Field F] [NumberField F] {ℓ n : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : AdicRepresentation F ℓ n)
structure LocalA (v : Pl F) (V : WeilDeligne (lf v) (PadicAlgCl ℓ) n) : Prop where
  conjugate (T ρ' U) : (∀ g, ρ' g = T * ρ g * T⁻¹) → IsWeilDeligneAt ρ' v U → IsoTo U V.ρ V.N
  pair (n') (ρ' : AdicRepresentation F ℓ n') (V') : Geometric ρ' → IsWeilDeligneAt ρ' v V' →
    (∀ τ U, Rest.WeilDeligneOperations₂.IsSum ρ ρ' τ → IsWeilDeligneAt τ v U → IsoTo U (fun w => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (V.ρ w) 0 0 (V'.ρ w))) (reindex finSumFinEquiv finSumFinEquiv (fromBlocks V.N 0 0 V'.N))) ∧
    ∀ τ U, IsTensor ρ ρ' τ → IsWeilDeligneAt τ v U → IsoTo U (fun w => reindex finProdFinEquiv finProdFinEquiv (V.ρ w ⊗ₖ V'.ρ w)) (reindex finProdFinEquiv finProdFinEquiv (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N))
  contragredient (U) : IsWeilDeligneAt (dual ρ) v U → IsoTo U (fun w => (V.ρ w⁻¹)ᵀ) (-V.Nᵀ)
  twist (μ : AdicRepresentation F ℓ 1) (V') (τ : AdicRepresentation F ℓ n) (U) : Geometric μ → IsWeilDeligneAt μ v V' → (∀ g, (τ g).val = (μ g).val.det • (ρ g).val) → IsWeilDeligneAt τ v U → IsoTo U (fun w => (V'.ρ w).det • V.ρ w) V.N
  subquotient (m) (τ : AdicRepresentation F ℓ m) (U) : IsSubquotient τ ρ → IsWeilDeligneAt τ v U → ∃ (W : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)) (p : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] Fin m → PadicAlgCl ℓ),
    W.map p = ⊤ ∧ ∀ y ∈ W, (V.N *ᵥ y ∈ W ∧ p (V.N *ᵥ y) = U.N *ᵥ p y) ∧ ∀ w, V.ρ w *ᵥ y ∈ W ∧ p (V.ρ w *ᵥ y) = U.ρ w *ᵥ p y
  composite (m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (τ : AdicRepresentation F ℓ m) (U) : IsAlgebraic r → (ℓ : 𝓞 F) ∉ v.asIdeal ∨ IsSemisimple ρ →
    (∀ g, GeneralLinearGroup.map ι.toRingHom (τ g) = r (GeneralLinearGroup.map ι.toRingHom (ρ g))) → IsWeilDeligneAt τ v U → ∃ X : GL (Fin m) ℂ,
      (∀ w g, g.val = (V.ρ w).map ι → (U.ρ w).map ι * X.val = X.val * (r g).val) ∧ ∀ (c : ℂ) g, g.val = NormedSpace.exp (c • V.N.map ι) → NormedSpace.exp (c • U.N.map ι) * X.val = X.val * (r g).val
structure LocalB (v : Pl F) (V : WeilDeligne (lf v) (PadicAlgCl ℓ) n) : Prop where
  restriction (K : Type) [Field K] [NumberField K] [Algebra F K] (res : Γ K →* Γ F) (w : Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w)) (i : (lf w).W → (lf v).W) (U) : IsRestriction res → e.Over → (∀ g, e.Im g (i g)) →
    IsWeilDeligneAt (ρ.comp res) w U → IsoTo U (fun g => V.ρ (i g)) V.N
  induction (K : Type) [Field K] [NumberField K] [Algebra F K] (res : Γ K →* Γ F) (m) (τ : AdicRepresentation K ℓ m) (e : ∀ w : {w : Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (lf v) (lf w.1))
    (U : ∀ w : Pl K, WeilDeligne (lf w) (PadicAlgCl ℓ) m) : IsRestriction res → Geometric τ → IsInduced res τ ρ → (∀ w, (e w).Over) → (∀ w, IsWeilDeligneAt τ w (U w)) → n = ∑ᶠ w, (e w).deg * m ∧
      ∃ j : _ → Matrix (Fin n) (Fin m) (PadicAlgCl ℓ), ⨆ (w) (g), LinearMap.range (V.ρ g * j w).mulVecLin = ⊤ ∧ ∀ w, V.N * j w = j w * (U w.1).N ∧ ∀ g' g, (e w).Im g' g → V.ρ g * j w = j w * (U w.1).ρ g'
end

def ForAll (P : LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F] {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ), (∀ i, Fam (E i) (n i)) → Prop) : Prop :=
  All fun _ rec F _ _ => Over F fun E _ _ _ n => ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → P rec F E n ψ

def St_core : Prop := All fun _ _ F _ _ => Over F fun {s} E _ _ _ n => Over F fun {s'} E' _ _ _ n' => ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (J : Qb ≃+* AlgebraicClosure F)
  (K : Fin s → Fld) [∀ i, NumberField (K i)] (τ : ∀ i, K i ≃+* E i) Φ (K' : Fin s' → Fld) [∀ j, NumberField (K' j)] (τ' : ∀ j, K' j ≃+* E' j) Φ' u u₀ ψ A φ B,
  IsChart (n := n) σ J τ Φ → IsChart (n := n') σ J τ' Φ' → (∀ a, u (Φ a) = Φ' (u₀ a)) → (∀ i, Has (τ i) (ψ i) (A i)) → (∀ j, Has (τ' j) (φ j) (B j)) →
  LGroupGaloisRepresentations.IsLHomomorphism u₀ → LawsOfLifts.IsTransferAlongLHomomorphism A u₀ B → IsTransfer u ψ φ
def St_coreFin : Prop := All fun _ _ F _ _ => Over F fun {s} E _ _ _ n => Over F fun {s'} E' _ _ _ n' => ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (J : Qb ≃+* AlgebraicClosure F)
  (K : Fin s → Fld) [∀ i, NumberField (K i)] (τ : ∀ i, K i ≃+* E i) Φ (K' : Fin s' → Fld) [∀ j, NumberField (K' j)] (τ' : ∀ j, K' j ≃+* E' j) Φ' u u₀ ψ A φ B,
  IsChart (n := n) σ J τ Φ → IsChart (n := n') σ J τ' Φ' → (∀ a, u (Φ a) = Φ' (u₀ a)) → (∀ i, Has (τ i) (ψ i) (A i)) → (∀ j, Has (τ' j) (φ j) (B j)) →
  LGroupGaloisRepresentations.IsLHomomorphism u₀ → LawsOfLifts.IsTransferAlongLHomomorphism A u₀ B → ∀ v, IsTransferAt u ψ φ v
def St_coreInf : Prop := All fun _ _ F _ _ => Over F fun {s} E _ _ _ n => Over F fun {s'} E' _ _ _ n' => ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (J : Qb ≃+* AlgebraicClosure F)
  (K : Fin s → Fld) [∀ i, NumberField (K i)] (τ : ∀ i, K i ≃+* E i) Φ (K' : Fin s' → Fld) [∀ j, NumberField (K' j)] (τ' : ∀ j, K' j ≃+* E' j) Φ' (u : LGroup ℂ F E n →* LGroup ℂ F E' n') u₀ ψ A φ B,
  IsChart (n := n) σ J τ Φ → IsChart (n := n') σ J τ' Φ' → (∀ a, u (Φ a) = Φ' (u₀ a)) → (∀ i, Has (τ i) (ψ i) (A i)) → (∀ j, Has (τ' j) (φ j) (B j)) →
  LGroupGaloisRepresentations.IsLHomomorphism u₀ → LawsOfLifts.IsTransferAlongLHomomorphism A u₀ B → ∀ θ l, IsInf ψ θ l → IsInf φ θ (u.comp l)
theorem core_of (p : St_coreFin) (q : St_coreInf) : St_core := fun x ε r L F _ _ s E _ _ _ n s' E' _ _ _ n' k _ σ J K _ τ Φ K' _ τ' Φ' u u₀ ψ A φ B a b c d e f g =>
  ⟨p x ε r L F s E n s' E' n' k σ J K τ Φ K' τ' Φ' u u₀ ψ A φ B a b c d e f g, q x ε r L F s E n s' E' n' k σ J K τ Φ K' τ' Φ' u u₀ ψ A φ B a b c d e f g⟩

def A_twists : Prop := All fun _ rec F _ _ => Twists rec F
def A_sums : Prop := All fun _ rec F _ _ => ∀ n n' m (ψ : Fam F n) (ψ' : Fam F n') S (Y : Fam F m), Isobaric rec ψ .univ → Isobaric rec ψ' .univ → IsSum₂ ψ ψ' S → Sums ψ ψ' S Y
def A_tensor : Prop := All fun _ rec F _ _ => TensorLifts rec F
def A_signs : Prop := All Signs
def A_pairs : Prop := All fun _ rec F _ _ => ∀ (ℓ n : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n) ψ, IsPair rec ι ρ ψ → Pairs rec ι ρ ψ
def A_local : Prop := All fun _ _ F _ _ => ∀ (ℓ n : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n) v V, Geometric ρ → IsWeilDeligneAt ρ v V → Local ι ρ v V
def A_localA : Prop := All fun _ _ F _ _ => ∀ (ℓ n : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n) v V, Geometric ρ → IsWeilDeligneAt ρ v V → LocalA ι ρ v V
def A_localB : Prop := All fun _ _ F _ _ => ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (ρ : AdicRepresentation F ℓ n) v V, Geometric ρ → IsWeilDeligneAt ρ v V → LocalB ρ v V
theorem local_of (p : A_localA) (q : A_localB) : A_local := fun x ε r L F _ _ ℓ n _ ι ρ v V g w =>
  have a := p x ε r L F ℓ n ι ρ v V g w
  have b := q x ε r L F ℓ n ρ v V g w
  ⟨a.1, a.2, a.3, a.4, a.5, b.1, b.2, a.6⟩
def A_models : Prop := All fun _ rec F _ _ => Models rec F
def A_charts : Prop := All fun _ rec F _ _ => Over F fun E _ _ _ n => Charts rec F E n
def A_criterion : Prop := All fun _ _ F _ _ => Over F fun E _ _ _ n => Over F fun E' _ _ _ n' => ∀ u : LGroup ℂ F E n →* LGroup ℂ F E' n', Criterion u
def A_transfersA : Prop := ForAll fun rec F _ _ _ _ _ _ _ _ ψ => Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → TransfersA rec u ψ
def A_transfersB : Prop := ForAll fun rec F _ _ _ _ _ _ _ _ ψ => Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → TransfersB rec u ψ
def A_examples : Prop := ForAll fun rec F _ _ _ _ _ _ _ _ ψ => Examples rec F ψ
def A_examplesA : Prop := ForAll fun _ F _ _ _ _ _ _ _ _ ψ => ExamplesA F ψ
def A_examplesB : Prop := ForAll fun rec F _ _ _ _ _ _ _ _ ψ => ExamplesB rec F ψ
theorem examples_of (p : A_examplesA) (q : A_examplesB) : A_examples := fun x ε r L F _ _ s E _ _ _ n ψ h =>
  have a := p x ε r L F s E n ψ h
  have b := q x ε r L F s E n ψ h
  ⟨a.1, a.2, b.1, b.2, a.3⟩
def A_lawsA : Prop := ForAll fun rec F _ _ _ E _ _ _ n ψ => ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ) χ, IsHolomorphic r → IsFunctorialLift r ψ χ → LawsA rec ψ r χ
def A_lawsB : Prop := ForAll fun rec F _ _ _ E _ _ _ n ψ => ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ) χ, IsHolomorphic r → IsFunctorialLift r ψ χ → LawsB rec ψ r χ
def A_attachedA : Prop := ForAll fun rec F _ _ _ E _ _ _ n ψ => ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), IsAttached ψ rec j ι ρ → AttachedA rec ψ j ι ρ
def A_attachedB : Prop := ForAll fun rec F _ _ _ E _ _ _ n ψ => ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), IsAttached ψ rec j ι ρ → AttachedB ψ ι ρ
def A_attachedC : Prop := ForAll fun rec F _ _ _ E _ _ _ n ψ => ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), IsAttached ψ rec j ι ρ → AttachedC ψ ι ρ

theorem glue (tw : A_twists) (su : A_sums) (te : A_tensor) (si : A_signs) (pa : A_pairs) (lo : A_local) (mo : A_models) (ch : A_charts) (cr : A_criterion) (ta : A_transfersA) (tb : A_transfersB)
    (ex : A_examples) (la : A_lawsA) (lb : A_lawsB) (aa : A_attachedA) (ab : A_attachedB) (ac : A_attachedC) : Result := fun x ε r L F _ _ =>
  ⟨tw x ε r L F, su x ε r L F, te x ε r L F, si x ε r L F, fun ℓ n _ ι ρ => ⟨pa x ε r L F ℓ n ι ρ, lo x ε r L F ℓ n ι ρ⟩, mo x ε r L F, fun s E _ _ _ n => ⟨ch x ε r L F s E n, cr x ε r L F s E n, fun ψ h =>
    ⟨fun s' E' _ _ _ n' u hu => have a := ta x ε r L F s E n ψ h s' E' n' u hu; ⟨a.1, a.2, (tb x ε r L F s E n ψ h s' E' n' u hu).1, a.3, a.4⟩, ex x ε r L F s E n ψ h,
      fun m t χ p q => have a := la x ε r L F s E n ψ h m t χ p q; ⟨(lb x ε r L F s E n ψ h m t χ p q).1, a.1, a.2, a.3, a.4, a.5, a.6, a.7⟩,
      fun ℓ _ j ι ρ p => have a := aa x ε r L F s E n ψ h ℓ j ι ρ p; ⟨a.1, a.2, a.3, a.4, (ab x ε r L F s E n ψ h ℓ j ι ρ p).1, (ac x ε r L F s E n ψ h ℓ j ι ρ p).1⟩⟩⟩⟩

end SectionsAndComplements.Close.Gq
