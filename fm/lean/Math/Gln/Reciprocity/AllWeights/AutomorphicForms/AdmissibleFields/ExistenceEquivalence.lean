import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.Equivalence
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Equivalence
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ExistenceStatement

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace ReciprocityAllWeights.AdmissibleFields₃
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.InfinitesimalCharacterComparison GeneralLinearForms.RamanujanBridge.Top ReciprocityAllWeights.RankinSelbergTransfers

def Existence : Prop := ∀ (F : Type) [Field F] [NumberField F], AlmostEverywhereInductionTransfer ℚ F → UnramifiedBaseChangeTransfer ℚ F → ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F

def FromPrimeFields (E : Type) [Field E] [NumberField E] : Prop := ∀ (E₀ : Type) [Field E₀] [NumberField E₀] [Algebra E₀ E],
  (∀ z : E₀, ∃ (M : ℕ) (a : ℤ), ((M + 1 : ℕ) : E₀) * z = a) → AlmostEverywhereInductionTransfer E₀ E ∧ UnramifiedBaseChangeTransfer E₀ E

theorem toLifts (c : Cusps) {E : Type} [Field E] [NumberField E] (h : FromPrimeFields E) {E₀ T₀ : Type} [Field E₀] [CommRing T₀] [TopologicalSpace T₀]
    {d₀ : ℕ} {b₀ : Fin d₀ → E₀} {ι₀ : E₀ → T₀} {ε₀ : T₀} {σ : E₀ → E} (hA : IsAdeles b₀ ι₀ ε₀)
    (prime : ∀ z : E₀, ∃ (M : ℕ) (a : ℤ), nat (M + 1) * z = int a) (hσ : IsHom σ) :
    Induction ℂ σ ι₀ ε₀ (algebraMap E (Ad E)) (eps E) ∧ BaseChange ℂ σ ι₀ ε₀ (algebraMap E (Ad E)) (eps E) := by
  have H : Frame (algebraMap E (Ad E)) (eps E) (.refl _) := ⟨⟨continuous_id, continuous_id⟩, fun _ => rfl, rfl⟩
  have k : Iso (RingEquiv.refl ℂ) := ⟨continuous_id, continuous_id⟩
  obtain ⟨_, Φ, p, q, r⟩ := adU_holds₂ E₀ T₀ d₀ b₀ ι₀ ε₀ hA
  let _ : Algebra E₀ E := (RingHom.mk' ⟨⟨σ, hσ.1⟩, hσ.3⟩ hσ.2).toAlgebra
  exact (h E₀ fun z => (prime z).imp fun M => Exists.imp fun a e => by rwa [nat_eq, int_eq] at e).imp
    (induction_iff c ⟨p, q, r⟩ H k).2 (baseChange_iff c ⟨p, q, r⟩ H k).2

theorem ofClaim (c : Cusps) (g : St_galFrom) (h : Claim) (E : Type) [Field E] [NumberField E] (lifts : FromPrimeFields E) :
    ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations E := by
  intro f x p q ℓ _ σ
  have H : Frame (algebraMap E (Ad E)) (eps E) (.refl _) := ⟨⟨continuous_id, continuous_id⟩, fun _ => rfl, rfl⟩
  have k : Iso (RingEquiv.refl ℂ) := ⟨continuous_id, continuous_id⟩
  obtain ⟨d, b, hb⟩ := (ad_holds E).1
  obtain ⟨f, rfl⟩ := toForm_surj c H k f
  refine g E c H k f ℓ σ fun Ω _ κ A => h ℂ _ cx_holds₃.1 E (Ad E) d b _ _ ((ad_holds E).2 d b hb) ?_ f _ ((isReal_iff k).2 ⟨x, rfl⟩)
    ((unramified_iff c H k f).2 p) ((algebraic_iff c H k f rfl x).2 q) Ω κ ℓ A
  intro E₀ T₀ _ _ _ d₀ b₀ ι₀ ε₀ τ hA prime hτ
  let _ := hA.ring.toCommRing
  let F : Field E₀ := IsField.toField ⟨⟨1, 0, hA.ne⟩, hA.ring.mul_comm, fun h => hA.inv _ h⟩
  exact @toLifts c E _ _ lifts E₀ T₀ F hA.toIsRing.toCommRing _ d₀ b₀ ι₀ ε₀ τ hA prime hτ

theorem toRep (c : Cusps) (g : St_galTo) (h : Existence) {E T C Ω : Type} [Field E] [CommRing T] [CommRing C] [CommRing Ω] [TopologicalSpace T] [TopologicalSpace C]
    {d : ℕ} {b : Fin d → E} {ι : E → T} {ε : T} {y : Fin 2 → C} (hC : IsComplex y) (hA : IsAdeles b ι ε)
    (lifts : ∀ (E₀ T₀ : Type) [Ops E₀] [Ops T₀] [TopologicalSpace T₀] (d₀ : Nat) (b₀ : Fin d₀ → E₀) (ι₀ : E₀ → T₀) (ε₀ : T₀) (σ : E₀ → E), IsAdeles b₀ ι₀ ε₀ →
      (∀ z : E₀, ∃ (M : Nat) (a : Int), nat (M + 1) * z = int a) → IsHom σ → Induction C σ ι₀ ε₀ ι ε ∧ BaseChange C σ ι₀ ε₀ ι ε)
    (f : Form C ι) (x : C) (r : IsReal x) (p : Unramified ε f)
    (q : Algebraic ε (y 1) f x) (κ : E → Ω) (ℓ : ℕ) (A : C → Prop) (s : IsClosure κ) (t : IsAdic ℓ A) : HasRep κ ε f ℓ A := by
  obtain ⟨_, Φ, p1, p2, p3⟩ := adU_holds₂ E T d b ι ε hA
  obtain ⟨Ψ, k, hi⟩ : ∃ Ψ : C ≃+* ℂ, Iso Ψ ∧ Ψ (y 1) = Complex.I := by
    obtain ⟨Ψ, k⟩ := cxU_holds C y hC
    have e : Ψ (y 1) * Ψ (y 1) = Complex.I * Complex.I := (map_mul Ψ _ _).symm.trans ((congrArg Ψ hC.sq).trans (by simp))
    rcases mul_self_eq_mul_self_iff.1 e with e | e
    · exact ⟨Ψ, k, e⟩
    · exact ⟨Ψ.trans starRingAut, ⟨continuous_star.comp k.1, k.2.comp continuous_star⟩, (congrArg star e).trans (by simp)⟩
  have H : Frame ι ε Φ := ⟨p1, p2, p3⟩
  have H₀ : Frame (algebraMap ℚ (Ad ℚ)) (eps ℚ) (.refl _) := ⟨⟨continuous_id, continuous_id⟩, fun _ => rfl, rfl⟩
  obtain ⟨d₀, b₀, hb₀⟩ := (ad_holds ℚ).1
  obtain ⟨induction, change⟩ := lifts ℚ (Ad ℚ) d₀ b₀ _ _ (algebraMap ℚ E) ((ad_holds ℚ).2 d₀ b₀ hb₀)
    (fun z => ⟨z.den - 1, z.num, by rw [nat_eq, int_eq, Nat.sub_add_cancel z.den_pos]; exact Rat.den_mul_eq_num z⟩)
    ⟨map_one _, map_add _, map_mul _⟩
  obtain ⟨x, rfl⟩ := (isReal_iff k).1 r
  exact g E T C Ω ι ε Φ Ψ c H k f κ ℓ A s t fun σ => h E ((induction_iff c H₀ H k).1 induction) ((baseChange_iff c H₀ H k).1 change) _ x
    ((unramified_iff c H k f).1 p) ((algebraic_iff c H k f hi x).1 q) ℓ σ

theorem toClaim (c : Cusps) (g : St_galTo) (h : Existence) : Claim := by
  intro C _ _ y hC E T _ _ _ d b ι ε hA lifts f x r p q Ω _ κ ℓ A s t
  let _ := hA.ring.toCommRing
  let F : Field E := IsField.toField ⟨⟨1, 0, hA.ne⟩, hA.ring.mul_comm, fun h => hA.inv _ h⟩
  exact @toRep c g h E T C Ω F hA.toIsRing.toCommRing hC.toIsRing.toCommRing s.toIsRing.toCommRing _ _ d b ι ε y hC hA lifts f x r p q κ ℓ A s t

end ReciprocityAllWeights.AdmissibleFields₃
