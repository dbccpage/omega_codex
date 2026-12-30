import Gln.Motives.Shtukas.AbelianVarieties.Statement.TateModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory Limits

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace AbelianVariety

instance instIsCommMonObjOverSchemeSpecOfX_motives (A : AbelianVariety K) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

instance instIsClosedUnderIsomorphismsSchemeIsIntegral : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme) AlgebraicGeometry.IsIntegral :=
  ⟨fun e _ => .of_isIso e.hom⟩

theorem geometricallyIntegral_comp {X Y S : Scheme} (f : X ⟶ Y) (g : Y ⟶ S) [GeometricallyIntegral f] [Flat f]
    [UniversallyOpen f] [GeometricallyIntegral g] [LocallyOfFiniteType g] : GeometricallyIntegral (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun k _ y => ?_⟩
  have : IsIntegral (pullback g y) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback g y) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g y)
  exact .of_isIso (pullbackRightPullbackFstIso g y f).hom

def prod (A B : AbelianVariety K) : AbelianVariety K where
  X := A.X ⊗ B.X
  proper := by dsimp; infer_instance
  integral := geometricallyIntegral_comp (pullback.fst A.X.hom B.X.hom) A.X.hom

variable (K) in
def zero : AbelianVariety K where
  X := 𝟙_ _
  proper := inferInstanceAs (IsProper (𝟙 _))
  integral := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun _ _ y => .of_isIso (inv (pullback.snd (𝟙 _) y))⟩

end AbelianVariety

variable {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]
  {A B : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V} {τ : Representation ℚ_[ℓ] Gal(L/K) W}

namespace TateModule

@[simp] theorem point_zero (S : TateModule A ρ) : S.point 0 = 1 := by
  simpa using (S.point_add 0 0).symm

theorem finite (S : TateModule A ρ) : FiniteDimensional ℚ_[ℓ] V := by
  obtain ⟨n, b, -⟩ := S.kernel
  exact .of_basis b

def congr (S : TateModule A ρ) (e : W ≃ₗ[ℚ_[ℓ]] V) (h : ∀ σ a, e (τ σ a) = ρ σ (e a)) : TateModule A τ where
  point a := S.point (e a)
  point_add a b := by rw [map_add, S.point_add]
  range P := by rw [← S.range, e.surjective.exists]
  kernel := by
    obtain ⟨n, b, hb⟩ := S.kernel
    exact ⟨n, b.map e.symm, fun a => by simp [hb]⟩
  galois σ a := by rw [h, S.galois]

def prod (S : TateModule A ρ) (T : TateModule B τ) : TateModule (A.prod B) (ρ.prod τ) := by
  have mul (P P' : specOver K L ⟶ A.X) (Q Q' : specOver K L ⟶ B.X) :
      lift (P * P') (Q * Q') = lift P Q * lift P' Q' := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp]
  let e : (specOver K L ⟶ A.X) × (specOver K L ⟶ B.X) ≃* (specOver K L ⟶ A.X ⊗ B.X) :=
    { toFun P := lift P.1 P.2
      invFun P := (P ≫ fst _ _, P ≫ snd _ _)
      left_inv P := by simp
      right_inv P := by simp
      map_mul' P Q := mul .. }
  refine ⟨fun a => e (S.point a.1, T.point a.2), fun a b => ?_, fun P => ?_, ?_, fun σ a => ?_⟩
  · rw [Prod.fst_add, Prod.snd_add, S.point_add, T.point_add]
    exact mul ..
  · obtain ⟨⟨P, Q⟩, rfl⟩ := e.surjective P
    have pow (n : ℕ) : e (P, Q) ^ n = 1 ↔ P ^ n = 1 ∧ Q ^ n = 1 := by
      rw [← map_pow, e.map_eq_one_iff]; simp
    constructor
    · rintro ⟨a, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective h)
      obtain ⟨m, hm⟩ := (S.range P).1 ⟨_, h1⟩
      obtain ⟨n, hn⟩ := (T.range Q).1 ⟨_, h2⟩
      exact ⟨m + n, (pow _).2 ⟨by rw [pow_add, pow_mul, hm, one_pow], by rw [pow_add, pow_mul', hn, one_pow]⟩⟩
    · rintro ⟨n, h⟩
      obtain ⟨a, rfl⟩ := (S.range P).2 ⟨n, ((pow _).1 h).1⟩
      obtain ⟨b, rfl⟩ := (T.range Q).2 ⟨n, ((pow _).1 h).2⟩
      exact ⟨(a, b), rfl⟩
  · obtain ⟨m, b, hb⟩ := S.kernel
    obtain ⟨n, c, hc⟩ := T.kernel
    refine ⟨m + n, (b.prod c).reindex finSumFinEquiv, fun a => e.map_eq_one_iff.trans ?_⟩
    rw [finSumFinEquiv.surjective.forall]
    simp [hb, hc]
  · change lift (S.point (ρ σ a.1)) (T.point (τ σ a.2)) = specAut σ ≫ lift _ _
    rw [S.galois, T.galois, comp_lift]

def zero [Subsingleton V] (ρ : Representation ℚ_[ℓ] Gal(L/K) V) : TateModule (.zero K) ρ :=
  have : Subsingleton (specOver K L ⟶ (AbelianVariety.zero K).X) := inferInstanceAs (Subsingleton (specOver K L ⟶ 𝟙_ _))
  { point _ := 1
    point_add _ _ := Subsingleton.elim _ _
    range _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    kernel := ⟨0, .empty _, by simp⟩
    galois _ _ := Subsingleton.elim _ _ }

end TateModule

def IsTate (ρ : Representation ℚ_[ℓ] Gal(L/K) V) : Prop := ∃ A : AbelianVariety K, Nonempty (TateModule A ρ)

theorem IsTate.congr (h : IsTate ρ) (e : W ≃ₗ[ℚ_[ℓ]] V) (he : ∀ σ a, e (τ σ a) = ρ σ (e a)) : IsTate τ :=
  h.imp fun _ S => S.map (·.congr e he)

theorem IsTate.prod (h : IsTate ρ) (h' : IsTate τ) : IsTate (ρ.prod τ) := by
  obtain ⟨A, ⟨S⟩⟩ := h
  obtain ⟨B, ⟨T⟩⟩ := h'
  exact ⟨_, ⟨S.prod T⟩⟩

@[simps] def piRep {k G κ : Type} [Field k] [Monoid G] {U : κ → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    (ρ : ∀ i, Representation k G (U i)) : Representation k G (∀ i, U i) where
  toFun g := LinearMap.pi fun i => ρ i g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun i => by simp

theorem IsTate.pi {κ : Type} [Finite κ] {U : κ → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ_[ℓ] (U i)]
    {ρ : ∀ i, Representation ℚ_[ℓ] Gal(L/K) (U i)} (h : ∀ i, IsTate (ρ i)) : IsTate (piRep ρ) := by
  revert U
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro U _ _ ρ h
    exact (ih fun i => h (e i)).congr (LinearEquiv.piCongrLeft _ U e).symm fun _ _ => rfl
  | h_empty => exact fun _ => ⟨_, ⟨.zero _⟩⟩
  | h_option ih =>
    intro U _ _ ρ h
    exact ((h none).prod (ih fun i => h (some i))).congr (LinearEquiv.piOptionEquivProd _) fun _ _ => rfl

theorem IsTate.exists_fin (h : IsTate ρ) : ∃ (A : AbelianVariety K) (n : ℕ)
    (τ : Representation ℚ_[ℓ] Gal(L/K) (Fin n → ℚ_[ℓ])) (e : V ≃ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ]),
    Nonempty (TateModule A τ) ∧ ∀ σ a, e (ρ σ a) = τ σ (e a) := by
  obtain ⟨A, ⟨S⟩⟩ := h
  obtain ⟨n, b, -⟩ := S.kernel
  let e := b.equivFun
  let τ : Representation ℚ_[ℓ] Gal(L/K) (Fin n → ℚ_[ℓ]) := e.conjRingEquiv.toMonoidHom.comp ρ
  have hτ (σ a) : τ σ a = e (ρ σ (e.symm a)) := rfl
  exact ⟨A, n, τ, e, ⟨S.congr e.symm fun σ a => by rw [hτ, e.symm_apply_apply]⟩,
    fun σ a => by rw [hτ, e.symm_apply_apply]⟩

end ShtukaTheory.Abelian
