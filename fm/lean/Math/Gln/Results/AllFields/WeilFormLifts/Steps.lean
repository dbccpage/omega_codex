import Gln.Results.AllFields.WeilFormLifts.Statement
import Gln.Results.AllFields.Lifts.Charts
import Gln.Results.AllFields.Lifts.ArchimedeanWeilGroups

set_option autoImplicit false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open Model (Has Isobaric)
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open AutomorphicTensorProduct (Isob)
open LocalLanglandsTheory (Datum)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open GeneralLinearForms.Langlands (Compact)
open WeilForm (AtInfinity IsContinuous ComplexWeilForm complexWeilFormToGalois twist)
open ArchimedeanWeilGroup.WeilGroupStructure (complexUnitToQuat quatJUnit)

section
variable (𝒲 : Candidate) {F : Type} [Field F] [NumberField F]
def eqv {k : Fld} {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} (h : Lies σ J) : WeilForm.Weil 𝒲 k ≃ₜ* Weil 𝒲 J where
  toFun w := ⟨(galOf h (WeilForm.toGal 𝒲 k w), w), galOf_apply h _⟩
  invFun w := ⟨w.1.2, mem_gal.2 fun y => J.injective ((w.2 y).symm.trans (by rw [h y, AlgEquiv.commutes]))⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext (AlgEquiv.ext (J.surjective.forall.2 fun z => (galOf_apply h _ z).trans (w.2 z).symm)) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext ((congrArg (galOf h) (map_mul _ _ _)).trans (map_mul _ _ _)) rfl)
  continuous_toFun := (((continuous_galOf h).comp ((𝒲.gal.continuous.comp continuous_subtype_val).subtype_mk _)).prodMk continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

variable {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n) {A : ∀ i, Isob (C.K i)} (S : BlockLifts.Splitting C.k A n)
def embed : WeilForm.LC 𝒲 C.k S.f →* Form 𝒲 C.J E n := .mk' (fun b => ⟨(C.Φ (S.β (complexWeilFormToGalois b))).left, eqv 𝒲 C.lies b.right⟩) fun b b' => by
  refine SemidirectProduct.ext ?_ (map_mul (eqv 𝒲 C.lies) _ _)
  have e : (C.Φ (S.β (complexWeilFormToGalois b))).right = gal (eqv 𝒲 C.lies b.right) := (C.Φ_right _).trans (congrArg C.gal (S.isBlockEmbedding.choose_spec _).1)
  exact (congrArg SemidirectProduct.left ((congrArg C.Φ ((congrArg S.β (map_mul _ _ _)).trans (map_mul _ _ _))).trans (map_mul _ _ _))).trans
    (congrArg (fun g => (C.Φ (S.β (complexWeilFormToGalois b))).left * permute ℂ F E n g (C.Φ (S.β (complexWeilFormToGalois b'))).left) e)
variable {𝒲} in
def pull {m : ℕ} (r : Form 𝒲 C.J E n →* GL (Fin m) ℂ) (b : WeilForm.L 𝒲 C.k S.f) : GL (Fin m) ℂ := r (embed 𝒲 C S (twist S.x b))
end

def AllW (P : LocalCorrespondence.ArtinMapFamily → LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → Candidate → ∀ {F : Type} [Field F] [NumberField F], (Qb ≃+* AlgebraicClosure F) → Prop) : Prop :=
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (F : Type) [Field F] [NumberField F] (J : Qb ≃+* AlgebraicClosure F), P a ε rec 𝒲 J
def AllG (P : LocalCorrespondence.ArtinMapFamily → LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → Candidate → ∀ {F : Type} [Field F] [NumberField F] (_ : Qb ≃+* AlgebraicClosure F) {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra F (E i)], (Fin s → ℕ) → Prop) : Prop :=
  AllW fun a ε rec 𝒲 F _ _ J => ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ), P a ε rec 𝒲 J E n
def OnChart (P : LocalCorrespondence.ArtinMapFamily → LocalCorrespondence.Rec → ∀ {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
    (C : Chart F E n) (_ : ∀ i, Fam (E i) (n i)) {A : ∀ i, Isob (C.K i)} (_ : BlockLifts.Splitting C.k A n) {m : ℕ}, (Form 𝒲 C.J E n →* GL (Fin m) ℂ) → Prop) : Prop :=
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]
    (n : Fin s → ℕ) (C : Chart F E n) ψ A (S : BlockLifts.Splitting C.k A n) m (r : Form 𝒲 C.J E n →* GL (Fin m) ℂ), (∀ i, Has (C.τ i) (ψ i) (A i)) → IsRep r → P a rec C ψ S r
def ForLifts (P : LocalCorrespondence.ArtinMapFamily → LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → ∀ {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {m : ℕ}, (Form 𝒲 J E n →* GL (Fin m) ℂ) → (∀ i, Fam (E i) (n i)) → Fam F m → Prop) : Prop :=
  AllG fun a ε rec 𝒲 _ _ _ J _ E _ _ _ n => ∀ m (r : Form 𝒲 J E n →* GL (Fin m) ℂ) ψ χ, IsRep r → (∀ i, Isobaric rec (ψ i) .univ) → Isobaric rec χ .univ → IsLiftW r a ψ χ → P a ε rec r ψ χ

def St_move : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (τ : K' ≃+* K), ∃ κ : IdeleClass K' ≃* IdeleClass K,
  (∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ i : K →+* Qb, ∀ w ∈ 𝒲.sub i, 𝒲.artin i w = κ (𝒲.artin (i.comp τ.toRingHom) w)) ∧ (∀ c, modulus (κ c).out = modulus c.out) ∧
  (∀ (u' : Pl K') (u : Pl K) (c : u'.adicCompletion K' ≃+* u.adicCompletion K), Continuous c → (∀ y, c (algebraMap K' _ y) = algebraMap K _ (τ y)) →
    ∀ x x', x'.val = c x.val → κ (atPlace u' x) = atPlace u x') ∧
  ∀ (θ : K →+* ℂ) z c, AtInfinity θ z (κ c) ↔ AtInfinity (θ.comp τ.toRingHom) z c
def St_finMap : Prop := AllW fun a _ _ 𝒲 F _ _ J => ∀ v : Pl F,
  (∀ (c c' : AlgebraicClosure F →+* (lf v).Kb) μ (y : Weil 𝒲 J), (∀ z, c' (gal y z) = c z) → IsFinMap a v c μ → IsFinMap a v c' ((MulAut.conj y).toMonoidHom.comp μ)) ∧
  ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (h : Lies σ J) c ι (_ : LocalCorrespondence.Pre (lf v) (WeilDeligneDictionary.ptOf σ v) c ι) (θ : (lf v).W ≃* (WeilDeligneDictionary.ptOf σ v).W),
    (∀ y : k, ι y = algebraMap (lf v).K _ (algebraMap F _ (σ y))) → (∀ w z, ι ((θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι z)) → (∀ w, WeilDeligneTheory.deg k (WeilDeligneDictionary.ptOf σ v).P (θ w) = LocalCorrespondence.LF.deg w) →
    ∀ (μ₀ : WeilDeligneTheory.WW k (WeilDeligneDictionary.ptOf σ v).P →* WeilForm.Weil 𝒲 k) μ, (∀ w, μ w = eqv 𝒲 h (μ₀ (θ w))) → (WeilForm.IsFinMap (WeilDeligneDictionary.ptOf σ v).P μ₀ ↔ IsFinMap a v (ι.comp J.symm.toRingHom) μ)
def St_infMap : Prop := AllW fun _ _ _ 𝒲 F _ _ J => ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (h : Lies σ J) (θ : AlgebraicClosure F →+* ℂ) (μ : _ →* Weil 𝒲 J), IsInfMap θ μ ↔
  ∃ ι : ℂˣ →* WeilForm.Weil 𝒲 k, WeilForm.IsInfMap (θ.comp J.toRingHom) ι ∧ (∀ w u, w.1 = complexUnitToQuat u → μ w = eqv 𝒲 h (ι u)) ∧
    ∀ w, w.1 = quatJUnit → WeilForm.IsRealMap (θ.comp J.toRingHom) ι ((eqv 𝒲 h).symm (μ w))
def St_chart : Prop := AllG fun _ _ _ 𝒲 F _ _ J _ E _ _ _ n => (∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F), Lies σ J) ∧ ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (h : Lies σ J),
  (∀ w, logNorm (eqv 𝒲 h w) = WeilForm.logNorm w) ∧ ∃ (K : Fin _ → Fld) (_ : ∀ i, NumberField (K i)) (le : ∀ i, k ≤ K i) (τ : ∀ i, K i ≃+* E i) (comm Φ right left : _),
    Nonempty {C : Chart F E n // C = ⟨k, σ, J, h, K, le, τ, comm, Φ, right, left⟩}
def St_alg : Prop := AllG fun _ _ _ 𝒲 F _ _ J _ E _ _ _ n => ∀ m (r : Form 𝒲 J E n →* GL (Fin m) ℂ), IsRep r →
  (∀ p q, (fun b : Dual ℂ F E n => (r ⟨b, 1⟩).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t c d, (φ = fun b : Dual ℂ F E n => (b i t).val c d) ∨ φ = fun b => (b i t)⁻¹.val c d}) ∧
  ∀ l (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ), FunctorialOperations.IsAlgebraic r' → IsRep (r'.comp r)
def St_pull : Prop := OnChart fun _ _ 𝒲 _ _ _ _ _ _ _ _ _ C _ _ S m r => IsContinuous (r.comp (embed 𝒲 C S)) ∧
  ∃ T : GL (Fin m) ℂ, ∀ b, ∃ M, (pull C S r b).val * T.val = T.val * M ∧ M * Mᴴ = Mᴴ * M
def St_fin : Prop := OnChart fun a _ _ _ _ _ _ _ _ _ _ _ C ψ _ S _ r => ∀ χ Y, Has C.σ χ Y → WeilForm.IsLift (fun b => (pull C S r b).val) Y → ∀ v, IsLiftAt r a ψ χ v
def St_inf : Prop := OnChart fun _ _ _ _ _ _ _ _ _ _ _ _ C ψ _ S _ r => ∀ χ Y, Has C.σ χ Y → WeilForm.IsLift (fun b => (pull C S r b).val) Y → ∀ θ, IsLiftAlong r ψ χ θ
def St_key : Prop := OnChart fun a _ _ _ _ _ _ _ _ _ _ _ C ψ _ S m r => ∃ Y, AutomorphicTensorProduct.rank Y = m ∧ (∀ Y', WeilForm.IsLift (fun b => (pull C S r b).val) Y' ↔ Y' = Y) ∧ ∀ χ, IsLiftW r a ψ χ ↔ Has C.σ χ Y
def St_function : Prop := ForLifts IsLFunction
def St_galois : Prop := ForLifts fun a _ rec => IsGaloisSide a rec
def St_tied : Prop := ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∃ D : Datum, D.IsLanglands ∧ Compact D ∧ ∀ (k : Fld) [NumberField k], ∃ w : Transfer.Grp D k →* WeilForm.Weil 𝒲 k, WeilForm.IsTied D w

def A_places : Prop := AllW fun a _ _ 𝒲 _ _ _ J => Places a 𝒲 J
def A_representations : Prop := AllG fun _ _ _ 𝒲 _ _ _ J _ E _ _ _ n => ∀ m, Representations 𝒲 J E n m
def A_lifts : Prop := AllG Lifts
def A_charts : Prop := AllG fun a _ _ => Charts a
def A_poles : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (D : Datum), D.IsLanglands → Compact D → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F), Poles ε rec D σ
def A_global : Prop := AllG fun a _ rec 𝒲 F _ _ J _ E _ _ _ n => ∀ D : Datum, D.IsLanglands → Compact D → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F), Lies σ J → Global a rec 𝒲 J E n D σ

theorem glue (w : ∃ 𝒲 : Candidate, 𝒲.IsWeil) (j : ∀ (F : Type) [Field F] [NumberField F], Nonempty (Qb ≃+* AlgebraicClosure F)) (t : St_tied) (c : St_chart) (p : A_places) (r : A_representations)
    (l : A_lifts) (h : A_charts) (o : A_poles) (g : A_global) : Result := fun a ε rec L F _ _ =>
  ⟨w, j F, fun 𝒲 W => ⟨t 𝒲 W, fun J => ⟨p a ε rec L 𝒲 W F J, (c a ε rec L 𝒲 W F J 0 (fun _ => F) fun _ => 0).1, fun s E _ _ _ n =>
    ⟨r a ε rec L 𝒲 W F J s E n, l a ε rec L 𝒲 W F J s E n, h a ε rec L 𝒲 W F J s E n, fun D d m k _ σ i => ⟨o a ε rec L F D d m k σ, g a ε rec L 𝒲 W F J s E n D d m k σ i⟩⟩⟩⟩⟩

end SectionsAndComplements.Close.Gr
