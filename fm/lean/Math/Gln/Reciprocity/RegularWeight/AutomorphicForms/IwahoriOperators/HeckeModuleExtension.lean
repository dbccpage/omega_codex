import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.HeckeModuleExtensionStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def baseChangeToForms (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) {I : Type} {ψ : I → G}
    {H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I ψ} (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)) :
    Ql l ⊗[OE E] H.M →ₗ[Ql l] (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  (TameSemisimpleStatements.kap 𝒜 Q n).comp (eM.toLinearMap.baseChange (Ql l))

def LevelActionRealisesUVia (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M)
    (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)) : Prop :=
    (∀ i v, (eM (H.act (MvPolynomial.X (Sum.inl i)) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (eM v)) ∧
    (∀ z v, (eM (H.act (DefiniteSystemTruncation.dI z) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      𝒜.Fc.tr (taylorWilesPlace Q z.1) (OE E) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2) (eM v)) ∧
    (∀ z v, (eM (H.act (DefiniteSystemTruncation.uI z) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
        (𝒜.Fc.i (taylorWilesPlace Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))) (eM v)) ∧
    ∀ (j : Fin (m + 1)) v, (eM (act (MvPolynomial.X (Sum.inl (Sum.inr j))) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (eM v)

def HeckeModuleConstituentsMatch (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) {I : Type} {ψ : I → G}
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I ψ) (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)) : Prop :=
  Function.Injective (baseChangeToForms 𝒜 Q n eM) ∧ LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)) ∧
  ∃ ix : H.Xc → 𝒜.A.X, ∀ x,
    H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM)

namespace T
def HeckeModuleExtendedAction : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'),
  IwahoriOperatorData 𝒜 U₀ w ϖ u φ e → D.Ok → D.pol → 1 < m →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) → C.Inv →
  Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∃ (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)),
    LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM ∧ HeckeModuleConstituentsMatch 𝒜 Q n H eM ∧ (∀ p, act (rename (Sum.map Sum.inl id) p) = H.act p) ∧
    ∀ g p, H.t g * act p = act p * H.t g
def ExtendedActionRelations : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'),
  IwahoriOperatorData 𝒜 U₀ w ϖ u φ e → D.Ok → D.pol → 1 < m →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) → C.Inv →
  Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)),
    LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM → HeckeModuleConstituentsMatch 𝒜 Q n H eM → (∀ p, act (rename (Sum.map Sum.inl id) p) = H.act p) →
    (∀ g p, H.t g * act p = act p * H.t g) → IwahoriSelfPatching.IwahoriExtendedAction H U₀ (Ideal.absNorm w.asIdeal) e φ act
end T
end FramedDeformation.HeckeModuleExtensionStatements
end
end
section

theorem FramedDeformation.HeckeModuleExtensionStatements.heckeModuleWithUExists_asm (hA : FramedDeformation.HeckeModuleExtensionStatements.T.HeckeModuleExtendedAction) (hR : FramedDeformation.HeckeModuleExtensionStatements.T.ExtendedActionRelations) : FramedDeformation.DefiniteIwahoriStatements.T.HeckeModuleWithUExists := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ e q Q n 𝒜 hW hOk polarization_condition hm hRc hCI hQ hDec
  obtain ⟨H, act, eM, hL, hWL, hext, hcomm⟩ := hA l E m D C ι wt R' U₀ w ϖ u φ e q Q n 𝒜 hW hOk polarization_condition hm hRc hCI hQ hDec
  exact ⟨H, act, ⟨hext, eM, hL⟩, hR l E m D C ι wt R' U₀ w ϖ u φ e q Q n 𝒜 hW hOk polarization_condition hm hRc hCI hQ hDec H act eM hL hWL hext hcomm⟩

end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriOperatorCoefficients
section gen
variable {Γ : Type} [Group Γ] {A B : Type} [CommRing A] [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sh_eq_zero_iff (τ : Γ → Matrix ι ι A) (u g : Γ) : TameTaylorWilesSystems.sh τ u g = 0 ↔ τ u = 0 := by
  constructor
  · intro h
    ext i k
    have := congrArg (fun S : Module.End A (Γ → ι → A) => S (fun _ => Pi.single k 1) 1 i) h
    simpa [TameTaylorWilesSystems.sh, Matrix.mulVec_single] using this
  · intro h
    ext F x i
    simp [TameTaylorWilesSystems.sh, h]

theorem map_heckeOperator (f : A →+* B) (hf : Function.Injective f) (U V : Subgroup Γ) (τ : Γ → Matrix ι ι A) (g : Γ)
    (F : Γ → ι → A) :
    (fun x i => f (TameTaylorWilesSystems.hk U V τ g F x i)) = TameTaylorWilesSystems.hk U V (fun h => (τ h).map f) g (fun x i => f (F x i)) := by
  have hsupp : Function.support (fun c : U ⧸ TameTaylorWilesSystems.cap U V g => TameTaylorWilesSystems.sh τ (c.out : U) g) =
      Function.support (fun c : U ⧸ TameTaylorWilesSystems.cap U V g => TameTaylorWilesSystems.sh (fun h => (τ h).map f) (c.out : U) g) := by
    ext c
    simp only [Function.mem_support, ne_eq, sh_eq_zero_iff]
    constructor
    · intro h h'
      apply h
      ext i j
      have := congrFun (congrFun h' i) j
      simp only [Matrix.map_apply, Matrix.zero_apply] at this
      simp only [Matrix.zero_apply]
      apply hf
      rw [map_zero]
      exact this
    · intro h h'
      apply h
      rw [h']
      simp
  unfold TameTaylorWilesSystems.hk
  by_cases hfin : (Function.support (fun c : U ⧸ TameTaylorWilesSystems.cap U V g => TameTaylorWilesSystems.sh τ (c.out : U) g)).Finite
  · have hfin' := hfin
    rw [hsupp] at hfin'
    rw [finsum_eq_sum _ hfin, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by
      intro c hc
      have hc' : c ∈ Function.support (fun c : U ⧸ TameTaylorWilesSystems.cap U V g => TameTaylorWilesSystems.sh τ (c.out : U) g) := by
        rw [hsupp]; exact hc
      exact (Set.Finite.mem_toFinset hfin).2 hc')]
    funext x i
    simp only [LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [TameTaylorWilesSystems.sh, LinearMap.coe_mk, AddHom.coe_mk]
    rw [RingHom.map_mulVec]
    rfl
  · have hfin' : ¬ (Function.support (fun c : U ⧸ TameTaylorWilesSystems.cap U V g =>
        TameTaylorWilesSystems.sh (fun h => (τ h).map f) (c.out : U) g)).Finite := by rw [← hsupp]; exact hfin
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hfin']
    funext x i
    simp
end gen

section tr
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.HeckeModuleExtensionStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem algebraMap_integers_injective₄ : Function.Injective (algebraMap (OE E) (Ql l)) := Subtype.val_injective

theorem algebraMap_comp_integralOperator_eq_iwahoriOperatorU (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (V : Subgroup 𝒜.Γ) (j : ℕ)
    (F : 𝒜.Γ → 𝒜.ι₀ → OE E) :
    (fun x i => algebraMap (OE E) (Ql l) (opW 𝒜 w ϖ V j F x i)) =
      iwahoriOperatorU 𝒜 w ϖ V j (fun x i => algebraMap (OE E) (Ql l) (F x i)) := by
  unfold opW iwahoriOperatorU
  split_ifs
  · exact map_heckeOperator (algebraMap (OE E) (Ql l)) algebraMap_integers_injective₄ V V 𝒜.τ _ F
  · rfl

theorem baseChangeToForms_iwahoriOperatorU (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M)
    (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)) (hL : LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM) (j : Fin (m + 1))
    (v : Ql l ⊗[OE E] H.M) :
    baseChangeToForms 𝒜 Q n eM ((act (MvPolynomial.X (Sum.inl (Sum.inr j)))).baseChange (Ql l) v) =
      iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (baseChangeToForms 𝒜 Q n eM v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c h =>
    simp only [baseChangeToForms, LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul, TameSemisimpleStatements.kap,
      LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    have e1 := hL.2.2.2 j h
    show (fun x i => algebraMap (OE E) (Ql l) ((eM (act _ h) : 𝒜.Γ → 𝒜.ι₀ → OE E) x i)) = _
    rw [e1]
    exact algebraMap_comp_integralOperator_eq_iwahoriOperatorU 𝒜 w ϖ _ j _
  | add a b ha hb => simp only [map_add, ha, hb]
end tr
end FramedDeformation.IwahoriOperatorCoefficients
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EichlerShimuraPolynomialAction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.HeckeModuleExtensionStatements FramedDeformation.IwahoriOperatorCoefficients

theorem iwahoriLinearFactorProduct_map_comp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (m q : ℕ) (u : ℕ → A) :
    (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q u).map f = FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q (f ∘ u) := by
  unfold FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct
  simp [Polynomial.map_prod]

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def rU (E : Cf l) (q m : ℕ) (I : Type) : MvPolynomial (Fin (m + 1)) (OE E) →ₐ[OE E] NormFunctor.TTa E q m (I ⊕ Fin (m + 1)) :=
  MvPolynomial.rename fun k => Sum.inl (Sum.inr k)

theorem rU_injective (q m : ℕ) (I : Type) : Function.Injective (rU E q m I) :=
  MvPolynomial.rename_injective _ (fun a b h => by simpa using h)

def uV' (m : ℕ) (j : ℕ) : MvPolynomial (Fin (m + 1)) (OE E) :=
  if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 1

theorem uV_eq_rU (q m : ℕ) (I : Type) (j : ℕ) : (FramedDeformation.IwahoriSelfPatching.uV j : NormFunctor.TTa E q m (I ⊕ Fin (m + 1))) = rU E q m I (uV' m j) := by
  unfold FramedDeformation.IwahoriSelfPatching.uV uV' rU
  split_ifs <;> simp

theorem iwahoriLinearFactorProduct_variables (q m q₀ : ℕ) (I : Type) :
    FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I) (q := q) (m := m)) =
      (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (uV' (E := E) m)).map (rU E q m I).toRingHom := by
  rw [iwahoriLinearFactorProduct_map_comp]
  congr 1
  funext j
  exact uV_eq_rU q m I j

theorem prod_iwahoriVariables (q m : ℕ) (I : Type) :
    (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I) (q := q) k) = rU E q m I (∏ k : Fin (m + 1), MvPolynomial.X k) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [uV_eq_rU]
  unfold uV'
  rw [dif_pos k.2]

section eig
variable {m q : ℕ} {I : Type} {M : Type} [AddCommGroup M] [Module (OE E) M]
  (act : NormFunctor.TTa E q m (I ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) M)

theorem act_C (a : OE E) (v : Ql l ⊗[OE E] M) :
    (act (rU E q m I (MvPolynomial.C a))).baseChange (Ql l) v = algebraMap (OE E) (Ql l) a • v := by
  rw [MvPolynomial.algHom_C, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply,
    algebraMap_smul]

theorem act_eig (lam : Fin (m + 1) → Ql l) (v : Ql l ⊗[OE E] M)
    (hv : ∀ k, (act (MvPolynomial.X (Sum.inl (Sum.inr k)))).baseChange (Ql l) v = lam k • v)
    (p : MvPolynomial (Fin (m + 1)) (OE E)) :
    (act (rU E q m I p)).baseChange (Ql l) v = MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) lam p • v := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [act_C, MvPolynomial.eval₂_C]
  | add p p' hp hp' => rw [map_add, map_add, LinearMap.baseChange_add, LinearMap.add_apply, hp, hp',
      MvPolynomial.eval₂_add, add_smul]
  | mul_X p k hp =>
    rw [map_mul, map_mul, LinearMap.baseChange_mul, Module.End.mul_apply]
    simp only [rU, MvPolynomial.rename_X]
    rw [hv k, map_smul]
    simp only [rU] at hp
    rw [hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, smul_smul, mul_comm]
end eig

section op
variable {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem act_op (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M)
    (eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)) (hL : LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM)
    (p : MvPolynomial (Fin (m + 1)) (OE E)) :
    ∃ T ∈ Algebra.adjoin (Ql l) (Set.range (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)))), ∀ v,
      baseChangeToForms 𝒜 Q n eM ((act (rU E q m (PlacesAwayFromTaylorWiles D Q) p)).baseChange (Ql l) v) = T (baseChangeToForms 𝒜 Q n eM v) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap (OE E) (Ql l) a • 1, Subalgebra.smul_mem _ (Subalgebra.one_mem _) _, fun v => ?_⟩
    rw [act_C, map_smul]
    rfl
  | add p p' hp hp' =>
    obtain ⟨T, hT, e⟩ := hp
    obtain ⟨T', hT', e'⟩ := hp'
    refine ⟨T + T', Subalgebra.add_mem _ hT hT', fun v => ?_⟩
    rw [map_add, map_add, LinearMap.baseChange_add, LinearMap.add_apply, map_add, e, e', LinearMap.add_apply]
  | mul_X p k hp =>
    obtain ⟨T, hT, e⟩ := hp
    refine ⟨T * iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) k,
      Subalgebra.mul_mem _ hT (Algebra.subset_adjoin ⟨(k : ℕ), rfl⟩), fun v => ?_⟩
    rw [map_mul, map_mul, LinearMap.baseChange_mul, Module.End.mul_apply, e, Module.End.mul_apply]
    congr 1
    simp only [rU, MvPolynomial.rename_X]
    exact baseChangeToForms_iwahoriOperatorU 𝒜 w ϖ Q n H act eM hL k v
end op
end FramedDeformation.EichlerShimuraPolynomialAction
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.TraceNilpotentStatement
namespace T
def TrNil : Prop := ∀ (l : ℕ) [Fact l.Prime] (m q : ℕ) (M : Matrix (Fin m) (Fin m) (AutomorphyLiftingStatement.Ql l)) (lam : ℕ → AutomorphyLiftingStatement.Ql l)
  (j : ℕ), 0 < j → (∀ i ≤ m, lam i ≠ 0) →
  (∀ x, M.charpoly.IsRoot x → ∃ i : Fin m, x = (q : AutomorphyLiftingStatement.Ql l) ^ i.val * lam (i + 1) / lam i) →
  ((FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q lam) ^ j).sum (fun k c => c * (M ^ k).trace) = 0
end T
end FramedDeformation.TraceNilpotentStatement
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EndomorphismPowerBaseChange

theorem gen_one {l m : ℕ} [Fact l.Prime] {L : Fld} {r : Rep m (Ol l)} (hr : IsHom (Gal L) r) :
    gen r 1 = 1 := by
  have h := hr 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [one_mul] at h
  have h2 : gen r 1 = gen r 1 * gen r 1 := by
    unfold gen; rw [← map_mul, ← h]
  exact (mul_eq_left.1 h2.symm)

theorem gen_pow {l m : ℕ} [Fact l.Prime] {L : Fld} {r : Rep m (Ol l)} (hr : IsHom (Gal L) r) {g : G}
    (hg : g ∈ Gal L) (k : ℕ) : (gen r (g ^ k)).val = (gen r g).val ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, gen_one hr]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    have h := hr (g ^ k) (Subgroup.pow_mem _ hg k) g hg
    unfold gen
    rw [h, map_mul, Units.val_mul]

theorem trace_unip {l m : ℕ} [Fact l.Prime] (A : Matrix (Fin m) (Fin m) (Ql l)) (h : (A - 1) ^ m = 0) :
    A.trace = m := by
  have hn : IsNilpotent (A - 1) := ⟨m, h⟩
  have ht := Matrix.isNilpotent_trace_of_isNilpotent hn
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at ht
  have h0 : A.trace - (m : Ql l) = 0 := ht.eq_zero
  exact sub_eq_zero.1 h0

theorem sum_map {A B N : Type} [CommRing A] [CommRing B] [AddCommMonoid N] (f : A →+* B) (hf : Function.Injective f)
    (P : Polynomial A) (g : ℕ → B → N) (hg : ∀ k, g k 0 = 0) :
    (P.map f).sum g = P.sum fun k c => g k (f c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.support_map_of_injective _ hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_map]

theorem baseChange_end_pow {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (k : ℕ) : (f ^ k).baseChange S = (f.baseChange S) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact LinearMap.baseChange_one R M
  | succ k ih => rw [pow_succ, pow_succ, LinearMap.baseChange_mul, ih]
end FramedDeformation.EndomorphismPowerBaseChange
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EigenvaluePullback
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.HeckeModuleExtensionStatements FramedDeformation.IwahoriOperatorCoefficients FramedDeformation.EichlerShimuraPolynomialAction FramedDeformation.EndomorphismPowerBaseChange
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ}
  {H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)}
  {act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M}
  {eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)} {ix : H.Xc → 𝒜.A.X}

theorem comparison_map_mem_component (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (x : H.Xc) (v : Ql l ⊗[OE E] H.M) (hv : v ∈ H.W x) :
    baseChangeToForms 𝒜 Q n eM v ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) (ix x) := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [(hix x).2] at hv; exact hv
  · rw [← hrng]; exact ⟨v, rfl⟩

theorem pre (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (x : H.Xc) (f : 𝒜.Γ → 𝒜.ι₀ → Ql l) (hf : f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) (ix x)) :
    ∃ v ∈ H.W x, baseChangeToForms 𝒜 Q n eM v = f := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  rw [← hrng] at h2
  obtain ⟨v, rfl⟩ := h2
  refine ⟨v, ?_, rfl⟩
  rw [(hix x).2]; exact h1

theorem nilpotent_baseChange_of_intertwining {U₀ : Set (Ideal Zb)} {u : ℕ → Ql l} {φ : G} {e : ℕ} (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e)
    (hQ : Q.Ok l n D.F D.L D.T) (hinj : Function.Injective (baseChangeToForms 𝒜 Q n eM))
    (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (x : H.Xc) (hirr : Irr (Gal D.L) (gen (𝒜.A.r (ix x)))) (Φ : Module.End (OE E) H.M)
    (T : Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l))
    (hT : T ∈ Algebra.adjoin (Ql l) (Set.range (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)))))
    (hΦ : ∀ v ∈ H.W x, Φ.baseChange (Ql l) v ∈ H.W x ∧
      baseChangeToForms 𝒜 Q n eM (Φ.baseChange (Ql l) v) = T (baseChangeToForms 𝒜 Q n eM v))
    (h0 : ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) (ix x), ∀ lam : ℕ → Ql l,
      (∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → T f = 0) :
    ∀ v ∈ H.W x, (Φ ^ e).baseChange (Ql l) v = 0 := by
  have hN := hW.nil q Q n hQ (ix x) hirr T hT h0
  have hk : ∀ k, ∀ v ∈ H.W x, (Φ ^ k).baseChange (Ql l) v ∈ H.W x ∧
      baseChangeToForms 𝒜 Q n eM ((Φ ^ k).baseChange (Ql l) v) = (T ^ k) (baseChangeToForms 𝒜 Q n eM v) := by
    intro k
    induction k with
    | zero => intro v hv; rw [pow_zero, pow_zero, LinearMap.baseChange_one]; exact ⟨hv, rfl⟩
    | succ k ih =>
      intro v hv
      rw [pow_succ, LinearMap.baseChange_mul, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
      obtain ⟨h1, h2⟩ := hΦ v hv
      obtain ⟨h3, h4⟩ := ih _ h1
      exact ⟨h3, by rw [h4, h2]⟩
  intro v hv
  apply hinj
  rw [map_zero, (hk e v hv).2]
  exact hN _ (comparison_map_mem_component hrng hix x v hv)

theorem eigPull (hL : LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM) (hinj : Function.Injective (baseChangeToForms 𝒜 Q n eM))
    (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (x : H.Xc) (f : 𝒜.Γ → 𝒜.ι₀ → Ql l) (hf : f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) (ix x)) (lam : ℕ → Ql l)
    (hlam : ∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) :
    ∃ v ∈ H.W x, baseChangeToForms 𝒜 Q n eM v = f ∧ ∀ k : Fin (m + 1),
      (act (MvPolynomial.X (Sum.inl (Sum.inr k)))).baseChange (Ql l) v = lam k • v := by
  obtain ⟨v, hv, rfl⟩ := pre hrng hix x f hf
  refine ⟨v, hv, rfl, fun k => hinj ?_⟩
  rw [baseChangeToForms_iwahoriOperatorU 𝒜 w ϖ Q n H act eM hL k v, map_smul]
  exact hlam k (Nat.lt_succ_iff.1 k.2)
end FramedDeformation.EigenvaluePullback
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.UnipotentBaseChange
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.HeckeModuleExtensionStatements FramedDeformation.IwahoriOperatorCoefficients FramedDeformation.EichlerShimuraPolynomialAction FramedDeformation.EndomorphismPowerBaseChange FramedDeformation.EigenvaluePullback
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ}
  {H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)}
  {act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M}
  {eM : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n)} {ix : H.Xc → 𝒜.A.X} {U₀ : Set (Ideal Zb)} {u : ℕ → Ql l} {φ : G} {e : ℕ}

theorem stabAll (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hQ : Q.Ok l n D.F D.L D.T) (hL : LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM)
    (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (hext : ∀ p, act (MvPolynomial.rename (Sum.map Sum.inl id) p) = H.act p)
    (p : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1))) (x : H.Xc) :
    ∀ v ∈ H.W x, (act p).baseChange (Ql l) v ∈ H.W x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro v hv
    have e0 : (MvPolynomial.C a : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1))) =
        rU E q m (PlacesAwayFromTaylorWiles D Q) (MvPolynomial.C a) := (MvPolynomial.rename_C _ _).symm
    rw [e0, act_C]
    exact Submodule.smul_mem _ _ hv
  | add p p' hp hp' =>
    intro v hv
    rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hp v hv) (hp' v hv)
  | mul_X p s hp =>
    intro v hv
    rw [map_mul, LinearMap.baseChange_mul, Module.End.mul_apply]
    apply hp
    rcases s with (i | k) | z
    · have e0 := hext (MvPolynomial.X (Sum.inl i))
      rw [MvPolynomial.rename_X] at e0
      simp only [Sum.map_inl] at e0
      rw [e0]
      exact H.stab _ x v hv
    · rw [(hix x).2]
      show baseChangeToForms 𝒜 Q n eM _ ∈ 𝒜.A.V (ix x)
      rw [baseChangeToForms_iwahoriOperatorU 𝒜 w ϖ Q n H act eM hL k v]
      exact hW.stab q Q n hQ (ix x) k _ (comparison_map_mem_component hrng hix x v hv)
    · have e0 := hext (MvPolynomial.X (Sum.inr z))
      rw [MvPolynomial.rename_X] at e0
      simp only [Sum.map_inr, id] at e0
      rw [e0]
      exact H.stab _ x v hv

theorem natCast_baseChange_apply (k : ℕ) (v : Ql l ⊗[OE E] H.M) :
    ((k : Module.End (OE E) H.M)).baseChange (Ql l) v = (k : Ql l) • v := by
  have hk : (k : Module.End (OE E) H.M) = (k : OE E) • (1 : Module.End (OE E) H.M) := by
    ext y; simp [Nat.cast_smul_eq_nsmul]
  rw [hk, LinearMap.baseChange_smul, LinearMap.baseChange_one, LinearMap.smul_apply, Module.End.one_apply,
    ← algebraMap_smul (Ql l), map_natCast]

theorem baseChange_trace_sub_rank_pow_eq_zero (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hQ : Q.Ok l n D.F D.L D.T) (hL : LevelActionRealisesUVia 𝒜 w ϖ Q n H act eM)
    (hinj : Function.Injective (baseChangeToForms 𝒜 Q n eM))
    (hrng : LinearMap.range (baseChangeToForms 𝒜 Q n eM) = FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)))
    (hix : ∀ x, H.r x = 𝒜.A.r (ix x) ∧ H.W x = (𝒜.A.V (ix x)).comap (baseChangeToForms 𝒜 Q n eM))
    (hstab : ∀ p x, ∀ v ∈ H.W x, (act p).baseChange (Ql l) v ∈ H.W x)
    (x : H.Xc) (hirr : Irr (Gal D.L) (gen (H.r x))) (P : Ideal Zb) (hP : P ∈ U₀) (s : G)
    (hs : s ∈ Ine P ⊓ Gal D.L) :
    ∀ v ∈ H.W x, ((act (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV k) * (H.t s - (m : Module.End (OE E) H.M))) ^ e).baseChange
      (Ql l) v = 0 := by
  have hirr' : Irr (Gal D.L) (gen (𝒜.A.r (ix x))) := by rw [← (hix x).1]; exact hirr
  obtain ⟨T₀, hT₀, hT₀e⟩ := act_op 𝒜 w ϖ Q n H act eM hL (∏ k : Fin (m + 1), MvPolynomial.X k)
  have hsG : s ∈ Gal D.L := (Subgroup.mem_inf.1 hs).2
  set tr := (gen (H.r x) s).val.trace with htrdef
  have htr : ∀ v ∈ H.W x, (H.t s).baseChange (Ql l) v = tr • v := fun v hv => H.tr s hsG x v hv
  have hΦ : ∀ v ∈ H.W x, (act (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV k) * (H.t s - (m : Module.End (OE E) H.M))).baseChange
      (Ql l) v = (tr - m) • (act (rU E q m (PlacesAwayFromTaylorWiles D Q) (∏ k : Fin (m + 1), MvPolynomial.X k))).baseChange (Ql l) v := by
    intro v hv
    rw [LinearMap.baseChange_mul, Module.End.mul_apply, LinearMap.baseChange_sub, LinearMap.sub_apply, htr v hv,
      natCast_baseChange_apply, ← sub_smul tr (m : Ql l) v, map_smul, prod_iwahoriVariables]
  refine nilpotent_baseChange_of_intertwining hW hQ hinj hrng hix x hirr' _ ((tr - m) • T₀) (Subalgebra.smul_mem _ hT₀ _) ?_ ?_
  · intro v hv
    rw [hΦ v hv]
    refine ⟨Submodule.smul_mem _ _ (hstab _ x v hv), ?_⟩
    rw [map_smul, hT₀e, LinearMap.smul_apply]
  · intro f hf lam hlam
    obtain ⟨v, hv, rfl, hev⟩ := eigPull hL hinj hrng hix x f hf lam hlam
    rw [LinearMap.smul_apply, ← hT₀e, act_eig act (fun k => lam k) v hev, map_smul, smul_smul]
    by_cases hall : ∀ j ≤ m, lam j ≠ 0
    · by_cases hv0 : baseChangeToForms 𝒜 Q n eM v = 0
      · rw [hv0, smul_zero]
      have hU := hW.uni q Q n hQ (ix x) hirr' _ hf hv0 lam (fun j hj => ⟨hall j hj, hlam j hj⟩) P hP
      have ht : tr = m := by
        rw [htrdef, (hix x).1]
        exact trace_unip _ (hU s hs)
      rw [ht, sub_self, zero_mul, zero_smul]
    · push_neg at hall
      obtain ⟨j, hj, h0⟩ := hall
      have hz : MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun k : Fin (m + 1) => lam k)
          (∏ k : Fin (m + 1), MvPolynomial.X k) = 0 := by
        rw [MvPolynomial.eval₂_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, by omega⟩) (by simpa using h0)
      rw [hz, mul_zero, zero_smul]
end FramedDeformation.UnipotentBaseChange
end
end
