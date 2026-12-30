import Gln.Results.AllFields.LHomomorphisms.TransferDefs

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

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

structure Twists : Prop where
  exist (ι : Type) [Fintype ι] (η : ι → Fam F 1) (d n) (ψ : Fam F n) : (∀ i, Isobaric rec (η i) .univ) → Isobaric rec ψ .univ → One (IsTwisted η d ψ) ∧ ∀ χ, IsTwisted η d ψ χ → Isobaric rec χ .univ
  tensor (η n) (ψ χ : Fam F n) : IsTwisted ![η] 1 ψ χ ↔ ∃ Z, ψ.IsTensorFamily η Z ∧ IsSum (fun _ : Unit => Z) χ
  norm (z : ℂ) : ∃ η : Fam F 1, Isobaric rec η {z.re} ∧ (∀ v, (η.fin v).tr = LocalCorrespondence.LF.nrm z) ∧ ∀ (x : ℝ) n (ψ χ : Fam F n), z = x → Isobaric rec ψ .univ → (IsTwisted ![η] 1 ψ χ ↔ IsTwist x ψ χ)
  lift (η n m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (d) (ψ ψ' : Fam F n) (χ χ') : IsAlgebraic r → HasDegree r d → IsLift r ψ χ → IsTwisted ![η] 1 ψ ψ' → (IsLift r ψ' χ' ↔ IsTwisted ![η] ![d] χ χ')

variable {F} in
structure Sums {n n' : ℕ} (ψ : Fam F n) (ψ' : Fam F n') (S : Fam F (n + n')) {m : ℕ} (Y : Fam F m) : Prop where
  branching (r) (c : ℕ) (p q : Fin c → ℕ) (a b) (X : ∀ j, Fam F (p j)) (X' : ∀ j, Fam F (q j)) (Z : ∀ j, Fam F (p j * q j)) : IsAlgebraic r → LawsOfLifts.IsBranching r a b →
    (∀ j, IsLift (a j) ψ (X j) ∧ IsLift (b j) ψ' (X' j) ∧ (X j).IsTensorFamily (X' j) (Z j)) → (IsLift r S Y ↔ IsSum Z Y)
  powers (d : ℕ) (p q : Fin (d + 1) → ℕ) (X : ∀ j, Fam F (p j)) (X' : ∀ j, Fam F (q j)) (Z : ∀ j, Fam F (p j * q j)) : (∀ j, (X j).IsTensorFamily (X' j) (Z j)) →
    ((∀ j, IsLiftAlongRepWith (IsSymmetricPower j.val) ψ (X j) ∧ IsLiftAlongRepWith (IsSymmetricPower (d - j)) ψ' (X' j)) → (IsLiftAlongRepWith (IsSymmetricPower d) S Y ↔ IsSum Z Y)) ∧
    ((∀ j, IsLiftAlongRepWith (IsExteriorPower j.val) ψ (X j) ∧ IsLiftAlongRepWith (IsExteriorPower (d - j)) ψ' (X' j)) → (IsLiftAlongRepWith (IsExteriorPower d) S Y ↔ IsSum Z Y))
  adjoint (p : Fin 3 → ℕ) (X : ∀ j, Fam F (p j)) (D Z Z' a b) (A : Fam F a) (B : Fam F b) : 0 < n → 0 < n' → p 0 = 1 → IsLift 1 ψ (X 0) → IsLiftAlongRepWith IsAdjoint ψ (X 1) → IsLiftAlongRepWith IsAdjoint ψ' (X 2) →
    CompletedLFunctionResults.IsDualParameterFamily ψ' D → ψ.IsTensorFamily D Z → CompletedLFunctionResults.IsDualParameterFamily Z Z' → IsSum X A → IsSum₂ Z Z' B → (IsLiftAlongRepWith IsAdjoint S Y ↔ IsSum₂ A B Y)

def TensorLifts : Prop := ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (n m : ℕ) e (ψ : Fam K n) (χ : Fam F m), Isobaric rec ψ .univ → e = 1 ∨ Module.finrank F K = 2 → IsAsaiLift e ψ χ →
  (∀ ψ' χ', CompletedLFunctionResults.IsDualParameterFamily ψ ψ' → (IsAsaiLift e ψ' χ' ↔ CompletedLFunctionResults.IsDualParameterFamily χ χ')) ∧
  (∀ n' m' e' (ψ' : Fam K n') (χ' : Fam F m') Z W, Isobaric rec ψ' .univ → e' = 1 ∨ Module.finrank F K = 2 → IsAsaiLift e' ψ' χ' → ψ.IsTensorFamily ψ' Z → (IsAsaiLift (e * e') Z W ↔ χ.IsTensorFamily χ' W)) ∧
  ∀ η ξ ψ' χ', Isobaric rec η .univ → IsAsaiLift 1 η ξ → IsTwisted ![η] 1 ψ ψ' → (IsAsaiLift e ψ' χ' ↔ IsTwisted ![ξ] 1 χ χ')

structure Signs : Prop where
  squares (n) (π : Rep F n) (ψ) (m : ℤˣ → ℕ) (Y : ∀ e, Fam F (m e)) : π.Cuspidal → π.Rec rec ψ → (∀ e, IsLiftAlongRepWith (LGroupGaloisRepresentations.IsSquare e) ψ (Y e)) →
    (∀ η : Fam F 1, Isobaric rec η .univ → (¬∀ e, IsPart rec η (Y e)) ∧ (∀ ψ', CompletedLFunctionResults.IsDualParameterFamily ψ ψ' → ((∃ e, IsPart rec η (Y e)) ↔ IsTwisted ![η] 1 ψ' ψ)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n) μ e, Corresponds rec ι ρ ψ → Corresponds rec ι μ η →
        (IsPart rec η (Y e) ↔ ∃ J, IsUnit J ∧ Jᵀ = (e : ℤ) • J ∧ ∀ g, (ρ g).valᵀ * J * (ρ g).val = (μ g).val.det • J)) ∧
    ∀ e T τ (l : ℤ), π.Unitary → HasPoles ε (Y e) T → 0 ∈ T → ComplexEmbedding.IsReal τ → Odd (Module.finrank ℂ (CompletedLFunctionResults.wt (ψ.inf τ) l 0)) → e = l.negOnePow
  asai (K : Type) [Field K] [NumberField K] [Algebra F K] (n m) (π : Rep K n) (ψ e) (Y : Fam F m) : Module.finrank F K = 2 → π.Cuspidal → π.Rec rec ψ → IsAsaiLift e ψ Y →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation K ℓ n) μ (η : Fam F 1) (res : Γ K →* Γ F) s, IsRestriction res → s ∉ res.range → Corresponds rec ι ρ ψ → Corresponds rec ι μ η → (IsPart rec η Y ↔ ∃ J, IsUnit J ∧
      (∀ g g', res g' = s * res g * s⁻¹ → (ρ g).valᵀ * J * (ρ g').val = (μ (res g)).val.det • J) ∧ ∀ g, res g = s * s → (μ s).val.det • Jᵀ = (e : ℤ) • (J * (ρ g).val))) ∧
    ∀ T τ (l : ℤ), π.Unitary → HasPoles ε Y T → 0 ∈ T → ComplexEmbedding.IsReal (τ.comp (algebraMap F K)) → ¬ComplexEmbedding.IsReal τ → Odd (Module.finrank ℂ (CompletedLFunctionResults.wt (ψ.inf τ) l 0)) → e = l.negOnePow

section
variable {F} {ℓ n : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : AdicRepresentation F ℓ n)
structure Pairs (ψ : Fam F n) : Prop where
  semisimplification : (∃ ρ', Rest.WeilDeligneOperations₂.IsSemisimplification ρ ρ') ∧ ∀ ρ', Rest.WeilDeligneOperations₂.IsSemisimplification ρ ρ' → Corresponds rec ι ρ' ψ ∧ (∀ e h, HasWeights ρ e h ↔ HasWeights ρ' e h) ∧ ∀ w, IsPure ι ρ w ↔ IsPure ι ρ' w
  sum (n') (ρ' : AdicRepresentation F ℓ n') (ψ') : IsPair rec ι ρ' ψ' → (∃ τ, Rest.WeilDeligneOperations₂.IsSum ρ ρ' τ) ∧ ∀ τ : AdicRepresentation F ℓ (n + n'), (Rest.WeilDeligneOperations₂.IsSum ρ ρ' τ → IsSemisimple ρ → IsSemisimple ρ' → IsSemisimple τ) ∧
    (Rest.WeilDeligneOperations₂.IsSum ρ ρ' τ ∨ Geometric τ ∧ (∀ g, (τ g).val.charpoly = (ρ g).val.charpoly * (ρ' g).val.charpoly) →
      (∀ χ, IsPair rec ι τ χ ↔ IsSum₂ ψ ψ' χ) ∧ ∀ e h h', HasWeights ρ e h → HasWeights ρ' e h' → HasWeights τ e (h + h'))
  subquotient (m) (τ : AdicRepresentation F ℓ m) : IsSubquotient τ ρ → ∃ χ, IsPair rec ι τ χ ∧ IsPart rec χ ψ
  tensor (n') (ρ' : AdicRepresentation F ℓ n') (ψ') : IsPair rec ι ρ' ψ' → (∃ τ, IsTensor ρ ρ' τ) ∧ ∀ τ χ, IsTensor ρ ρ' τ → (IsPair rec ι τ χ ↔ ψ.IsTensorFamily ψ' χ)
  contragredient (χ) : IsPair rec ι (dual ρ) χ ↔ CompletedLFunctionResults.IsDualParameterFamily ψ χ
  twist (μ η) : IsPair rec ι μ η → ∃ τ : AdicRepresentation F ℓ n, (∀ g, (τ g).val = (μ g).val.det • (ρ g).val) ∧ (IsSemisimple τ ↔ IsSemisimple ρ) ∧ (∀ χ, IsPair rec ι τ χ ↔ IsTwisted ![η] 1 ψ χ) ∧
    ∀ e h a, HasWeights ρ e h → HasWeights μ e {a} → HasWeights τ e (h.map (· + a))
  restriction (K : Type) [Field K] [NumberField K] [Algebra F K] (res : Γ K →* Γ F) (χ) : IsRestriction res → (IsPair rec ι (ρ.comp res) χ ↔ ψ.Res χ)
  induction (L : Type) [Field L] [NumberField L] [Algebra L F] (res : Γ F →* Γ L) : IsRestriction res → (∃ τ : AdicRepresentation L ℓ (n * Module.finrank L F), IsInduced res ρ τ) ∧
    ∀ m (τ : AdicRepresentation L ℓ m) χ, IsInduced res ρ τ → (IsPair rec ι τ χ ↔ ψ.Ind χ)
  composite (m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) : IsAlgebraic r → ∃ τ : AdicRepresentation F ℓ m, (∀ g, GeneralLinearGroup.map ι.toRingHom (τ g) = r (GeneralLinearGroup.map ι.toRingHom (ρ g))) ∧ ∀ χ, IsPair rec ι τ χ ↔ IsLift r ψ χ
  tensorInduction (L : Type) [Field L] [NumberField L] [Algebra L F] (res : Γ F →* Γ L) (e) : IsSemisimple ρ → IsRestriction res → e = 1 ∨ Module.finrank L F = 2 →
    (∃ τ : AdicRepresentation L ℓ (n ^ Module.finrank L F), LawsOfLifts.IsAsaiInduced res e ρ τ) ∧ ∀ m (τ : AdicRepresentation L ℓ m), LawsOfLifts.IsAsaiInduced res e ρ τ → (∀ χ, Corresponds rec ι τ χ ↔ IsAsaiLift e ψ χ) ∧
      (∀ w : ℤ, IsPure ι ρ w → IsPure ι τ (Module.finrank L F * w)) ∧ ∀ c (c' : Emb L F → AlgebraicClosure F →+* PadicAlgCl ℓ) (a : Emb L F → Fin n → ℤ),
        (∀ t, (∀ y : F, c' t (algebraMap F _ y) = c (t y)) ∧ HasWeights ρ (c' t) (Finset.univ.val.map (a t))) → HasWeights τ c (∑ᶠ p : Emb L F → Fin n, {∑ᶠ t, a t (p t)})

structure Local (v : Pl F) (V : WeilDeligne (lf v) (PadicAlgCl ℓ) n) : Prop where
  conjugate (T ρ' U) : (∀ g, ρ' g = T * ρ g * T⁻¹) → IsWeilDeligneAt ρ' v U → IsoTo U V.ρ V.N
  pair (n') (ρ' : AdicRepresentation F ℓ n') (V') : Geometric ρ' → IsWeilDeligneAt ρ' v V' →
    (∀ τ U, Rest.WeilDeligneOperations₂.IsSum ρ ρ' τ → IsWeilDeligneAt τ v U → IsoTo U (fun w => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (V.ρ w) 0 0 (V'.ρ w))) (reindex finSumFinEquiv finSumFinEquiv (fromBlocks V.N 0 0 V'.N))) ∧
    ∀ τ U, IsTensor ρ ρ' τ → IsWeilDeligneAt τ v U → IsoTo U (fun w => reindex finProdFinEquiv finProdFinEquiv (V.ρ w ⊗ₖ V'.ρ w)) (reindex finProdFinEquiv finProdFinEquiv (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N))
  contragredient (U) : IsWeilDeligneAt (dual ρ) v U → IsoTo U (fun w => (V.ρ w⁻¹)ᵀ) (-V.Nᵀ)
  twist (μ : AdicRepresentation F ℓ 1) (V') (τ : AdicRepresentation F ℓ n) (U) : Geometric μ → IsWeilDeligneAt μ v V' → (∀ g, (τ g).val = (μ g).val.det • (ρ g).val) → IsWeilDeligneAt τ v U → IsoTo U (fun w => (V'.ρ w).det • V.ρ w) V.N
  subquotient (m) (τ : AdicRepresentation F ℓ m) (U) : IsSubquotient τ ρ → IsWeilDeligneAt τ v U → ∃ (W : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)) (p : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] Fin m → PadicAlgCl ℓ),
    W.map p = ⊤ ∧ ∀ y ∈ W, (V.N *ᵥ y ∈ W ∧ p (V.N *ᵥ y) = U.N *ᵥ p y) ∧ ∀ w, V.ρ w *ᵥ y ∈ W ∧ p (V.ρ w *ᵥ y) = U.ρ w *ᵥ p y
  restriction (K : Type) [Field K] [NumberField K] [Algebra F K] (res : Γ K →* Γ F) (w : Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w)) (i : (lf w).W → (lf v).W) (U) : IsRestriction res → e.Over → (∀ g, e.Im g (i g)) →
    IsWeilDeligneAt (ρ.comp res) w U → IsoTo U (fun g => V.ρ (i g)) V.N
  induction (K : Type) [Field K] [NumberField K] [Algebra F K] (res : Γ K →* Γ F) (m) (τ : AdicRepresentation K ℓ m) (e : ∀ w : {w : Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (lf v) (lf w.1))
    (U : ∀ w : Pl K, WeilDeligne (lf w) (PadicAlgCl ℓ) m) : IsRestriction res → Geometric τ → IsInduced res τ ρ → (∀ w, (e w).Over) → (∀ w, IsWeilDeligneAt τ w (U w)) → n = ∑ᶠ w, (e w).deg * m ∧
      ∃ j : _ → Matrix (Fin n) (Fin m) (PadicAlgCl ℓ), ⨆ (w) (g), LinearMap.range (V.ρ g * j w).mulVecLin = ⊤ ∧ ∀ w, V.N * j w = j w * (U w.1).N ∧ ∀ g' g, (e w).Im g' g → V.ρ g * j w = j w * (U w.1).ρ g'
  composite (m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (τ : AdicRepresentation F ℓ m) (U) : IsAlgebraic r → (ℓ : 𝓞 F) ∉ v.asIdeal ∨ IsSemisimple ρ →
    (∀ g, GeneralLinearGroup.map ι.toRingHom (τ g) = r (GeneralLinearGroup.map ι.toRingHom (ρ g))) → IsWeilDeligneAt τ v U → ∃ X : GL (Fin m) ℂ,
      (∀ w g, g.val = (V.ρ w).map ι → (U.ρ w).map ι * X.val = X.val * (r g).val) ∧ ∀ (c : ℂ) g, g.val = NormedSpace.exp (c • V.N.map ι) → NormedSpace.exp (c • U.N.map ι) * X.val = X.val * (r g).val
end

def Galois : Prop := ∀ (ℓ n : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n), (∀ ψ, IsPair rec ι ρ ψ → Pairs rec ι ρ ψ) ∧ ∀ v V, Geometric ρ → IsWeilDeligneAt ρ v V → Local ι ρ v V

def Models : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) n (ψ : Fam F n) A, Has σ ψ A →
  (∀ (ι : Type) [Fintype ι] η (d : ι → ℤ) (ξ : ι → AutomorphicRepresentationsGL.Hecke k) (ζ : AutomorphicRepresentationsGL.Hecke k) χ, (∀ i, Has σ (η i) (LocalLanglandsTheory.isobaricOfHecke (ξ i))) → ζ.χ = ∏ i, (ξ i).χ ^ d i → (IsTwisted η d ψ χ ↔ Has σ χ (AutomorphicTensorProduct.twI ζ A))) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n) θ i, IsTransport σ θ → (IsPair rec ι ρ ψ ↔ Rest.WeilDeligneOperations₂.IsPair i ι (ρ.comp θ.toMonoidHom) A)) ∧
  ∀ (L : Type) [Field L] [NumberField L] [Algebra L F] (f : Fld) [NumberField f] (h : f ≤ k) (σ' : f ≃+* L) e m (χ : Fam L m), (∀ a, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap L F (σ' a)) → e = 1 ∨ Module.finrank L F = 2 →
    (IsAsaiLift e ψ χ ↔ ∃ Y, Has σ' χ Y ∧ Rest.TensorInduction₂.IsTensorInduction f e A Y)

section
variable {F} {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, NumberField (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ} (u : LGroup ℂ F E n →* LGroup ℂ F E' n') (ψ : ∀ i, Fam (E i) (n i))

def Criterion : Prop := ((∀ a, (u a).right = a.right) → (IsLHom u ↔ ∀ m (r : _ →* GL (Fin m) ℂ), IsHolomorphic r → IsHolomorphic (r.comp u)) ∧
    (IsLHom u ↔ ∀ j m (r : _ →* GL (Fin m) ℂ), IsInducedStandard r j → IsHolomorphic (r.comp u))) ∧
  Over F fun E'' _ _ _ n'' => ∀ w : _ →* LGroup ℂ F E'' n'', IsLHom u → IsLHom w → IsLHom (w.comp u)

structure Transfers : Prop where
  exist : ∃ φ : ∀ j, Fam (E' j) (n' j), ∀ φ', IsTransfer u ψ φ' ↔ ∀ j, (φ j).Iso (φ' j)
  weak (φ) : IsTransfer u ψ φ ↔ (∀ j, Isobaric rec (φ j) .univ) ∧ ∀ᶠ v in cofinite, IsTransferAt u ψ φ v
  satake (φ) : (IsTransfer u ψ φ → ∀ᶠ v in cofinite, ∀ ι a, IsSatake ψ v ι a → IsSatake φ v ι (u a)) ∧
    ((∀ j, Isobaric rec (φ j) .univ) → (∀ᶠ v in cofinite, ∃ ι a, IsSatake ψ v ι a ∧ IsSatake φ v ι (u a)) → IsTransfer u ψ φ)
  exponents (φ x y) : IsTransfer u ψ φ → (∀ i, Isobaric rec (ψ i) {x i}) → (∀ z, u (central x z) = central y z) → ∀ j, Isobaric rec (φ j) {y j}
  comp (φ) : IsTransfer u ψ φ → (∀ m (r : _ →* GL (Fin m) ℂ) χ, IsHolomorphic r → (IsFunctorialLift (r.comp u) ψ χ ↔ IsFunctorialLift r φ χ)) ∧
    Over F fun E'' _ _ _ n'' => ∀ (w : _ →* LGroup ℂ F E'' n'') C, IsLHom w → (IsTransfer (w.comp u) ψ C ↔ IsTransfer w φ C)

variable (F) in
structure Examples : Prop where
  along : Over F fun {s'} E' _ _ _ n' => ∀ (p : Fin s' → Fin s) (κ : ∀ j, E (p j) →ₐ[F] E' j) (r : ∀ j, _ →* GL (Fin (n' j)) ℂ), (∀ j, IsAlgebraic (r j)) → IsLHom (along (n := n) p κ r) ∧
    ∀ (ψ' : ∀ j, Fam (E' j) (n (p j))) φ, (∀ j, IsResAlong (κ j).toRingHom (ψ (p j)) (ψ' j)) → (IsTransfer (along p κ r) ψ φ ↔ ∀ j, IsLift (r j) (ψ' j) (φ j))
  product : Over F fun E' _ _ _ n' => ∀ u : ∀ j, LGroup ℂ F E n →* LRes F (E' j) (n' j), (∀ j, IsLHom (u j)) →
    ∃ w : _ →* LGroup ℂ F E' n', IsLHom w ∧ (∀ a j, (w a).left j = (u j a).left 0) ∧ ∀ φ, IsTransfer w ψ φ ↔ ∀ j, IsTransfer (u j) ψ fun _ => φ j
  blocks (t : ℕ) (p : Fin t → Fin s) (d : Fin t → ℕ) : ((∃ β : LGroup ℂ F _ d →* LGroup ℂ F E n, IsBlockEmbedding p β) ↔ ∀ i, ∑ j with p j = i, d j = n i) ∧
    ∀ β : LGroup ℂ F _ d →* LGroup ℂ F E n, IsBlockEmbedding p β → Function.Injective β ∧ IsLHom β ∧ ∀ φ, (∀ j, Isobaric rec (φ j) .univ) →
      (IsTransfer β φ ψ ↔ ∀ i, IsSum (fun j : {j // p j = i} => cast (congrArg (fun i => Fam (E i) (d j)) j.2) (φ j)) (ψ i))
  levi : ∃ (t : ℕ) (p : Fin t → Fin s) (d : Fin t → ℕ) (β : LGroup ℂ F _ d →* LGroup ℂ F E n) (φ : _) (π : ∀ j, Rep (E (p j)) (d j)), IsBlockEmbedding p β ∧ IsTransfer β φ ψ ∧ ∀ j, (π j).Cuspidal ∧ (π j).Rec rec (φ j)
  stages (K : Type) [Field K] [NumberField K] [Algebra F K] [∀ i, Algebra K (E i)] [∀ i, IsScalarTower F K (E i)] (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F) (m) (r : LGroup ℂ K E n →* GL (Fin m) ℂ) :
    IsHolomorphic r → (∃ u, IsShapiro j r u) ∧ ∀ u, IsShapiro j r u → IsLHom u ∧ ∀ χ, (IsTransfer u ψ (fun _ => χ) ↔ IsFunctorialLift r ψ χ) ∧
      ∀ l (c : _ →* GL (Fin l) ℂ) Z, IsFunctorialLift r ψ χ → IsInducedStandard c 0 → (IsFunctorialLift (c.comp u) ψ Z ↔ χ.Ind Z)

structure Laws {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (χ : Fam F m) : Prop where
  satake : (∀ v ι l N Φ, IsOver v ι → IsFin ψ v ι l N → deg Φ = -1 → IsSatake (F := F) ψ v ι (l Φ)) ∧ (∀ᶠ v in cofinite, ∀ ι a Φ, IsSatake ψ v ι a → deg Φ = -1 → (r a).val.charpoly = ((χ.fin v).ρ Φ).charpoly) ∧
    ∀ χ', Isobaric rec χ' .univ → (∀ᶠ v in cofinite, ∃ ι a Φ, IsSatake ψ v ι a ∧ deg Φ = -1 ∧ (r a).val.charpoly = ((χ'.fin v).ρ Φ).charpoly) → IsFunctorialLift r ψ χ'
  contragredient : IsHolomorphic (dual r) ∧ ∀ χ', IsFunctorialLift (dual r) ψ χ' ↔ CompletedLFunctionResults.IsDualParameterFamily χ χ'
  pair (m') (r' : _ →* GL (Fin m') ℂ) (χ') : IsHolomorphic r' → IsFunctorialLift r' ψ χ' → (∃ t, IsTensor r r' t) ∧ (∀ t, IsTensor r r' t → IsHolomorphic t ∧ ∀ Z, IsFunctorialLift t ψ Z ↔ χ.IsTensorFamily χ' Z) ∧
    (∃ t, Rest.WeilDeligneOperations₂.IsSum r r' t) ∧ ∀ t, Rest.WeilDeligneOperations₂.IsSum r r' t → IsHolomorphic t ∧ ∀ Z, IsFunctorialLift t ψ Z ↔ IsSum₂ χ χ' Z
  sum (c : ℕ) (p : Fin c → ℕ) (a) (X : ∀ j, Fam F (p j)) : LawsOfLifts.IsSumOf r a → (∀ j, IsHolomorphic (a j) ∧ IsFunctorialLift (a j) ψ (X j)) → IsSum X χ
  induction (i l) (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) (X Z) : IsInducedStandard r i → (ψ i).Ind X → IsAlgebraic r' → (IsLift r' X Z ↔ IsFunctorialLift (r'.comp r) ψ Z)
  asai (i e) : e = 1 ∨ Module.finrank F (E i) = 2 → IsAsai r i e → IsAsaiLift e (ψ i) χ
  degrees : ∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → Fin s → ℤ), LawsOfLifts.IsSumOf r (p := p) a ∧ ∀ j, IsHolomorphic (a j) ∧ HasDegrees (a j) (d j)
  twist (d) (ξ : Fin s → Fam F 1) (η : ∀ i, Fam (E i) 1) (ψ' χ') : HasDegrees r d → (∀ i, Isobaric rec (ξ i) .univ ∧ (ξ i).Res (η i) ∧ IsTwisted ![η i] 1 (ψ i) (ψ' i)) → (IsFunctorialLift r ψ' χ' ↔ IsTwisted ξ d χ χ')

structure Attached {ℓ : ℕ} [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) F E n) : Prop where
  transfer : Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → ∃ ρ' : Admissible (PadicAlgCl ℓ) F E' n',
    (∀ g, toComplex ι.toRingHom (ρ'.1 g) = u (toComplex ι.toRingHom (ρ.1 g))) ∧ ∀ j' φ, IsAttached φ rec j' ι ρ' ↔ IsTransfer u ψ φ
  blocks (t : ℕ) (p : Fin t → Fin s) (d : Fin t → ℕ) (β : LGroup ℂ F _ d →* LGroup ℂ F E n) (φ j') : IsBlockEmbedding p β → (∀ b, Isobaric rec (φ b) .univ) → IsTransfer β φ ψ →
    ∃ ρ', IsAttached φ rec j' ι ρ' ∧ IsConjugate (fun g => β (toComplex ι.toRingHom (ρ'.1 g))) fun g => toComplex ι.toRingHom (ρ.1 g)
  weight (m) (r : _ →* GL (Fin m) ℂ) (τ) (w d : Fin s → ℤ) : IsHolomorphic r → HasEntries j ρ τ → (∀ i, IsPure ι (τ i) (w i)) → HasDegrees r d → IsPure ι (composite r ι ρ) (∑ i, d i * w i)
  weilDeligne (m) (r : _ →* GL (Fin m) ℂ) (v c l N V) : IsHolomorphic r → IsOver v c → IsFin ψ v c l N → IsWeilDeligneAt (composite r ι ρ) v V → ∃ X : GL (Fin m) ℂ,
    (∀ w, (V.ρ w).map ι * X.val = X.val * (r (l w)).val) ∧ ∀ z a, IsExp z N a → NormedSpace.exp (z • V.N.map ι) * X.val = X.val * (r ⟨a, 1⟩).val
  grothendieck (v : Pl F) (c) : (ℓ : 𝓞 F) ∉ v.asIdeal → IsOver v c → ∃ l N Φ, ∃ t : (lf v).W → PadicAlgCl ℓ, IsFin ψ v c l N ∧ deg Φ = -1 ∧ (∀ a b, deg a = 0 → deg b = 0 → t (a * b) = t a + t b) ∧
    ContinuousOn t {a | deg a = 0} ∧ (∃ a, deg a = 0 ∧ t a ≠ 0) ∧ ∀ (k : ℤ) g a, deg g = 0 → IsExp (ι (t g)) N a → toComplex ι.toRingHom (ρ.1 (l (Φ ^ k * g)).right) = l (Φ ^ k * g) * ⟨a, 1⟩
  hodge (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (l) : IsInf ψ (ι.toRingHom.comp e) l → (∃ la mu, IsHodge l la mu) ∧ ∀ la mu, IsHodge l la mu →
    (∀ m (r : _ →* GL (Fin m) ℂ) h, IsHolomorphic r → (HasWeights (composite r ι ρ) e h ↔ ∀ z : ℂˣ, (r ⟨la z⁻¹, 1⟩).val.trace = (h.map fun b => (z : ℂ) ^ b).sum)) ∧
    ∀ w (z : ℂˣ), w.1.val = ⟨0, 0, 1, 0⟩ → (z : ℂ) = I → ∃ a : LGroup ℂ F E n, a.right = 1 ∧ toComplex ι.toRingHom (ρ.1 (l w).right) = a * (⟨la z * mu z, 1⟩ * l w) * a⁻¹

variable (F E n) in
def Charts : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* F), (∃ J : Qb ≃+* AlgebraicClosure F, ∀ a : k, J a = algebraMap F _ (σ a)) ∧ ∀ J : Qb ≃+* AlgebraicClosure F,
  ((∀ a : k, J a = algebraMap F _ (σ a)) → ∃ (K : Fin s → Fld) (_ : ∀ i, NumberField (K i)) (τ : ∀ i, K i ≃+* E i) (Φ : _), IsChart (n := n) σ J τ Φ) ∧
  ∀ (K : Fin s → Fld) [∀ i, NumberField (K i)] (τ : ∀ i, K i ≃+* E i) Φ ψ A, IsChart (n := n) σ J τ Φ → (∀ i, Has (τ i) (ψ i) (A i)) →
    (∀ m (r : _ →* GL (Fin m) ℂ), (IsAlgebraicLRepresentation r ↔ LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp Φ.toMonoidHom)) ∧ (∀ i, (IsInducedStandard r i ↔ LGroupGaloisRepresentations.IsInducedStandard (r.comp Φ.toMonoidHom) i) ∧
      ∀ e, e = 1 ∨ Module.finrank F (E i) = 2 → (IsAsai r i e ↔ LGroupGaloisRepresentations.IsAsai (r.comp Φ.toMonoidHom) i e)) ∧
      ∀ χ, IsHolomorphic r → (IsFunctorialLift r ψ χ ↔ ∃ Y, Has σ χ Y ∧ LawsOfLifts.IsLiftAlongRepresentation (r.comp Φ.toMonoidHom) A Y)) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) j j' ρ ρ', (∀ g, toComplex ι.toRingHom (ρ.1 (Φ ⟨1, g⟩).right) = Φ (LGroupGaloisRepresentations.toComplex ι.toRingHom (ρ'.1 g))) → (IsAttached ψ rec j ι ρ ↔ LGroupGaloisRepresentations.IsAttached j' ι ρ' A)) ∧
    Over F fun {s'} E' _ _ _ n' => ∀ (K' : Fin s' → Fld) [∀ j, NumberField (K' j)] (τ' : ∀ j, K' j ≃+* E' j) Φ' u u₀, IsChart (n := n') σ J τ' Φ' → (∀ a, u (Φ a) = Φ' (u₀ a)) →
      (IsLHom u ↔ LGroupGaloisRepresentations.IsLHomomorphism u₀) ∧ ∀ φ, IsLHom u → (IsTransfer u ψ φ ↔ ∃ B, (∀ j, Has (τ' j) (φ j) (B j)) ∧ LawsOfLifts.IsTransferAlongLHomomorphism A u₀ B)
end

def LGroups : Prop := Over F fun E _ _ _ n => Charts rec F E n ∧ (Over F fun E' _ _ _ n' => ∀ u : LGroup ℂ F E n →* LGroup ℂ F E' n', Criterion u) ∧ ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) →
  (Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → Transfers rec u ψ) ∧ Examples rec F ψ ∧ (∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ) χ, IsHolomorphic r → IsFunctorialLift r ψ χ → Laws rec ψ r χ) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), IsAttached ψ rec j ι ρ → Attached rec ψ j ι ρ

def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Twists rec F ∧
  (∀ n n' m (ψ : Fam F n) (ψ' : Fam F n') S (Y : Fam F m), Isobaric rec ψ .univ → Isobaric rec ψ' .univ → IsSum₂ ψ ψ' S → Sums ψ ψ' S Y) ∧
  TensorLifts rec F ∧ Signs ε rec F ∧ Galois rec F ∧ Models rec F ∧ LGroups rec F

end SectionsAndComplements.Close.Gq
