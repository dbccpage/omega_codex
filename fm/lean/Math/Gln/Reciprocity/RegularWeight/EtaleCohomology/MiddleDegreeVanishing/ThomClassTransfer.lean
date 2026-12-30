import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.SupportFactorisation
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ThTr : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃V Γ G₁ G₂ : SmallScheme₂⦄ [IsQuasiCompactSeparated V] [IsQuasiCompactSeparated G₁] [IsQuasiCompactSeparated G₂] (f : V ⟶ Sp κ)
  [LocallyOfFiniteType f] (p₁ : G₁ ⟶ V) (p₂ : G₂ ⟶ V) [IsProper p₁] [IsProper p₂], UniversalPushforwardBaseChange Λ p₁ → UniversalPushforwardBaseChange Λ p₂ →
  ∀ (j₁ : Γ ⟶ G₁) (j₂ : Γ ⟶ G₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂] [QuasiCompact j₁], j₁ ≫ p₁ = j₂ ≫ p₂ →
  (∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ j₁ ≫ p₁ = x}.Finite) →
  ∀ ⦃J₁ : D Λ G₁⦄ ⦃J₂ : D Λ G₂⦄ (e₁ : DerivedArrowOver j₁ 0 (done Λ Γ) J₁) (e₂ : DerivedArrowOver j₂ 0 (done Λ Γ) J₂), e₁.IsExt0 → e₂.IsExt0 →
  ∀ ⦃P₁ P₂ : D Λ V⦄ (φ₁ : DerivedArrowOver p₁ 0 J₁ P₁) (φ₂ : DerivedArrowOver p₂ 0 J₂ P₂), φ₁.IsPush → φ₂.IsPush →
  ∀ (u₁ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₁) (u₂ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₂),
    (∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → ∃ m : (Sp κ ⟶ Γ) → Λ,
      IsStalkWeight j₁ e₁ φ₁ u₁ x (DerivedArrowOver.u x) m ∧ IsStalkWeight j₂ e₂ φ₂ u₂ x (DerivedArrowOver.u x) m) →
  ∀ ⦃Q : D Λ Γ⦄ (b : DerivedArrowOver (𝟙 Γ) 2 (done Λ Γ) Q), Bdd Q → ∀ ⦃Q₁ : D Λ G₁⦄ ⦃Q₂ : D Λ G₂⦄ (eQ₁ : DerivedArrowOver j₁ 0 Q Q₁) (eQ₂ : DerivedArrowOver j₂ 0 Q Q₂),
    eQ₁.IsExt0 → eQ₂.IsExt0 → ∀ (θG₁ : DerivedArrowOver (𝟙 G₁) 2 J₁ Q₁) (θG₂ : DerivedArrowOver (𝟙 G₂) 2 J₂ Q₂),
    b.comp eQ₁ j₁ 2 = e₁.comp θG₁ j₁ 2 → b.comp eQ₂ j₂ 2 = e₂.comp θG₂ j₂ 2 →
  ∀ ⦃Z₁ Z₂ : D Λ V⦄ (φZ₁ : DerivedArrowOver p₁ 0 Q₁ Z₁) (φZ₂ : DerivedArrowOver p₂ 0 Q₂ Z₂), φZ₁.IsPush → φZ₂.IsPush →
  ∀ (θ₁ : DerivedArrowOver (𝟙 V) 2 P₁ Z₁) (θ₂ : DerivedArrowOver (𝟙 V) 2 P₂ Z₂), φ₁.comp θ₁ p₁ 2 = θG₁.comp φZ₁ p₁ 2 →
    φ₂.comp θ₂ p₂ 2 = θG₂.comp φZ₂ p₂ 2 → u₂.comp θ₂ (𝟙 V) 2 = 0 → u₁.comp θ₁ (𝟙 V) 2 = 0
def CsVan : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k), S.us.comp S.θ (𝟙 _) 2 = 0 →
  ∀ ⦃Cs : SmallScheme₂⦄ (g : Cs ⟶ γ.C.M) (p : Cs ⟶ S.Vs), IsPullback g p γ.c₂ (S.jse ≫ V.ι) →
  ∀ (jC : S.Γs ⟶ Cs) [IsOpenImmersion jC] (hg : jC ≫ g = S.iΓ ≫ (γ.Γo V' V).ι), jC ≫ p = S.q₂s →
  ∀ ⦃J₁ : D Λ Cs⦄ (e₁ : DerivedArrowOver jC 0 (done Λ S.Γs) J₁), e₁.IsExt0 → ∀ (ψ : DerivedArrowOver g 0 J₁ L.JC),
    e₁.comp ψ (jC ≫ g) 0 = (DerivedArrowOver.u S.iΓ).comp L.eC (jC ≫ g) 0 hg.symm →
  ∀ ⦃P₁ : D Λ S.Vs⦄ (φ₁ : DerivedArrowOver p 0 J₁ P₁) (χ₁ : DerivedArrowOver (S.jse ≫ V.ι) 0 P₁ (chosenDerivedPush γ.c₂ L.JC)), IsBC φ₁ (derivedPushArrow γ.c₂ L.JC) ψ χ₁ →
  ∀ (ε : DerivedArrowOver (S.jse ≫ V.ι) 0 (done Λ S.Vs) (A.Ψ Λ)), ε.comp (A.eta Λ) (S.jse ≫ V.ι) 0 = DerivedArrowOver.u (S.jse ≫ V.ι) →
  ∀ (u₁ : DerivedArrowOver (𝟙 S.Vs) 0 (done Λ S.Vs) P₁), u₁.comp χ₁ (S.jse ≫ V.ι) 0 =
    ε.comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ L.κC) (𝟙 _) 0) (S.jse ≫ V.ι) 0 →
  ∀ ⦃Q₁ : D Λ Cs⦄ (eQ₁ : DerivedArrowOver jC 0 S.QΓ Q₁), eQ₁.IsExt0 → ∀ (θG₁ : DerivedArrowOver (𝟙 Cs) 2 J₁ Q₁),
    (kummerGysinArrow (l ^ k) S.hζΓ (fn S.q₁s S.t') S.hρΓ).comp eQ₁ jC 2 = e₁.comp θG₁ jC 2 →
  ∀ ⦃Z₁ : D Λ S.Vs⦄ (φZ₁ : DerivedArrowOver p 0 Q₁ Z₁), φZ₁.IsPush → ∀ (θ₁ : DerivedArrowOver (𝟙 S.Vs) 2 P₁ Z₁),
    φ₁.comp θ₁ p 2 = θG₁.comp φZ₁ p 2 → u₁.comp θ₁ (𝟙 _) 2 = 0
def OpU : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → s.t = spP A → γ.Adm s s →
  ∃ (ϖ : DerivedArrowOver s.Y.ι 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (A.Ψ Λ))
    (ω : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (done Λ s.Y.toScheme)),
    ω.comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = ϖ.comp (A.eta Λ) s.Y.ι 0 ∧ IsRes (s.Y.ι.base ⁻¹' A.sp) ω ∧
    ∀ (Γ : γ.C.M.Opens) (q : Γ.toScheme ⟶ s.Y.toScheme) (hq : q ≫ s.Y.ι = Γ.ι ≫ γ.c₁), Γ ≤ γ.c₂ ⁻¹ᵁ s.Y →
    ∀ ⦃JC : D Λ γ.C.M⦄ (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
      IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
    ∀ (ρ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) JC)
      (β : DerivedArrowOver (𝟙 Γ.toScheme) 0 ((derivedEtalePullback Λ Γ.ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) (done Λ Γ.toScheme))
      (τ : DerivedArrowOver q 0 ((derivedEtalePullback Λ Γ.ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))),
      τ.comp (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))) (Γ.ι ≫ γ.c₁) 0 hq =
        (DerivedArrowOver.cartesianArrow Γ.ι _).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) (Γ.ι ≫ γ.c₁) 0 →
      τ.comp ω q 0 = β.comp (DerivedArrowOver.u q) q 0 → (DerivedArrowOver.cartesianArrow Γ.ι _).comp ρ Γ.ι 0 = β.comp eC Γ.ι 0 →
      (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ ρ) (𝟙 _) 0) s.Y.ι 0 =
        ϖ.comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) s.Y.ι 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def PartB : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k), S.us.comp S.θ (𝟙 _) 2 = 0 →
  ∀ ⦃JF : D Λ γ.C.M⦄ (e : DerivedArrowOver (γ.Γo V' V).ι 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj N)) JF), e.IsExt0 →
  ∀ κ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj N) JF,
    (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj N)).comp κ (γ.Γo V' V).ι 0 = e →
    (DerivedArrowOver.cartesianArrow (S.jse ≫ V.ι) (s.ob (A.Ψ Λ))).comp
      ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ ((pullbackArrow₃ γ.c₁ ι).comp κ (𝟙 _) 0)) (𝟙 _) 0) (S.jse ≫ V.ι) 0 = 0
def PartRed : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N) ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, s.Y.ι (x (closedPoint _)) ∈ Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → s.Y.ι (x (closedPoint _)) ∈ V →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k),
  ∀ ⦃JF : D Λ γ.C.M⦄ (e : DerivedArrowOver (γ.Γo V' V).ι 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj N)) JF), e.IsExt0 →
  ∀ κ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj N) JF,
    (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj N)).comp κ (γ.Γo V' V).ι 0 = e →
    (DerivedArrowOver.cartesianArrow (S.jse ≫ V.ι) (s.ob (A.Ψ Λ))).comp
      ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ ((pullbackArrow₃ γ.c₁ ι).comp κ (𝟙 _) 0)) (𝟙 _) 0) (S.jse ≫ V.ι) 0 = 0 →
    (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ s.Y.ι).obj N)).comp (a.comp (pullbackArrow₃ s.Y.ι (chosenDerivedPushMap γ.c₂ κ)) (𝟙 _) 0) x 0 = 0
theorem partIdent_of (hB : PartB Λ l) (hR : PartRed Λ l) : PartIdent Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hι a ha x _ hxZ V V' hV hV' aV aV' hxV L S hθ JF e he κ hκ
  exact hR k O K hl hL A γ n s Z hY ι hι a ha x hxZ V V' hV hV' hxV L S e he κ hκ
    (hB k O K hl hL A γ n s Z hY ι hι V V' hV hV' aV aV' L S hθ e he κ hκ)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FrameUniqueness
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem eta_spec (A : IntegralModel₂ O K) (hP : (A.φΨ Λ).IsPush) : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := by
  have h := hP.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) (done Λ A.M)
  exact Classical.epsilon_spec (p := fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) (h.2 _)

theorem frm_uniq (A : IntegralModel₂ O K) {V : SmallScheme₂} (v : V ⟶ A.M) (hv : ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp (A.eta Λ) v 0).IsCartesianOfDegree)
    {Ω : Type} [Field Ω] (xM : Sp Ω ⟶ A.M) (xV : Sp Ω ⟶ V) (hx : xV ≫ v = xM) (e₁ e₂ : DerivedArrowOver xM 0 (done Λ (Sp Ω)) (A.Ψ Λ))
    (h : e₁.comp (A.eta Λ) xM 0 = e₂.comp (A.eta Λ) xM 0) : e₁ = e₂ := by
  have hb := (DerivedArrowOver.cart_isCartesianOfDegree v (A.Ψ Λ)).bij xV xM hx 0 0 (add_zero 0) (done Λ (Sp Ω))
  obtain ⟨r₁, hr₁⟩ := hb.2 e₁
  obtain ⟨r₂, hr₂⟩ := hb.2 e₂
  simp only at hr₁ hr₂
  subst hr₁ hr₂
  have key : ∀ r : DerivedArrowOver xV 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ v).obj (A.Ψ Λ)),
      (r.comp (DerivedArrowOver.cartesianArrow v (A.Ψ Λ)) xM 0 hx).comp (A.eta Λ) xM 0 =
        r.comp ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp (A.eta Λ) v 0) xM 0 hx := fun r =>
    PushforwardActionBijective.comp_assoc_degree_zero r _ _ hx (Category.comp_id v) (Category.comp_id xM) hx
  rw [key, key] at h
  rw [(hv.bij xV xM hx 0 0 (add_zero 0) (done Λ (Sp Ω))).1 h]

theorem frm_eq (A : IntegralModel₂ O K) (hP : (A.φΨ Λ).IsPush) {V : SmallScheme₂} (v : V ⟶ A.M)
    (hv : ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp (A.eta Λ) v 0).IsCartesianOfDegree) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.G) (xV : Sp Ω ⟶ V)
    (hx : xV ≫ v = x ≫ A.g) : A.frm Λ (x ≫ A.g) = (DerivedArrowOver.u x).comp (A.φΨ Λ) (x ≫ A.g) 0 rfl := by
  have h0 : ((DerivedArrowOver.u x).comp (A.φΨ Λ) (x ≫ A.g) 0 rfl).comp (A.eta Λ) (x ≫ A.g) 0 = DerivedArrowOver.u (x ≫ A.g) := by
    rw [PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u x) (A.φΨ Λ) (A.eta Λ) rfl (Category.comp_id _) (Category.comp_id _) rfl, eta_spec A hP,
      u_comp_u₂]
  have hs : (A.frm Λ (x ≫ A.g)).comp (A.eta Λ) (x ≫ A.g) 0 = DerivedArrowOver.u (x ≫ A.g) :=
    Classical.epsilon_spec (p := fun e : DerivedArrowOver (x ≫ A.g) 0 (done Λ (Sp Ω)) (A.Ψ Λ) =>
      e.comp (A.eta Λ) (x ≫ A.g) 0 = DerivedArrowOver.u (x ≫ A.g)) ⟨_, h0⟩
  exact frm_uniq A v hv (x ≫ A.g) xV hx _ _ (hs.trans h0.symm)

end FrameUniqueness
end NearbyCycles
end
end
section
open CategoryTheory MvPolynomial
noncomputable section
namespace NearbyCycles
namespace DenominatorPrime
section den
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (t : O)

theorem den_exists (z : NaiveChartFamily A s t) : ∃ (N : ℕ) (r : A),
    NaiveChartRingTower.inc s t (∏ j, s j) ^ N * z = NaiveChartRingTower.inc s t r := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, a, by simp [NaiveChartRingTower.inc]⟩
  | add p q hp hq =>
    obtain ⟨N₁, r₁, h₁⟩ := hp
    obtain ⟨N₂, r₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, (∏ j, s j) ^ N₂ * r₁ + (∏ j, s j) ^ N₁ * r₂, ?_⟩
    rw [map_add, mul_add, map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨N, r, h⟩ := hp
    refine ⟨N + 1, r * ((∏ j ∈ Finset.univ.erase i, s j) * algebraMap O A t), ?_⟩
    have hg := NaiveChartRingTower.gen_rel s t i
    have hprod : (∏ j, s j) = s i * ∏ j ∈ Finset.univ.erase i, s j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hX : (Ideal.Quotient.mk _ (X i) : NaiveChartFamily A s t) = NaiveChartRingTower.gen s t i := rfl
    rw [map_mul, map_mul, hX, pow_succ, map_mul, ← hg, ← h, hprod, map_mul]
    ring

theorem prime_eq (p q : Ideal (NaiveChartFamily A s t)) [p.IsPrime] [q.IsPrime]
    (h : p.comap (NaiveChartRingTower.inc s t) = q.comap (NaiveChartRingTower.inc s t)) (hs : (∏ j, s j) ∉ p.comap (NaiveChartRingTower.inc s t)) :
    p = q := by
  have hs' : (∏ j, s j) ∉ q.comap (NaiveChartRingTower.inc s t) := h ▸ hs
  have key : ∀ (p : Ideal (NaiveChartFamily A s t)) [p.IsPrime], (∏ j, s j) ∉ p.comap (NaiveChartRingTower.inc s t) →
      ∀ z, z ∈ p ↔ ∃ (N : ℕ) (r : A), NaiveChartRingTower.inc s t (∏ j, s j) ^ N * z = NaiveChartRingTower.inc s t r ∧
        r ∈ p.comap (NaiveChartRingTower.inc s t) := by
    intro p _ hp z
    constructor
    · intro hz
      obtain ⟨N, r, hr⟩ := den_exists s t z
      refine ⟨N, r, hr, ?_⟩
      show NaiveChartRingTower.inc s t r ∈ p
      rw [← hr]; exact p.mul_mem_left _ hz
    · rintro ⟨N, r, hr, hrp⟩
      have : NaiveChartRingTower.inc s t (∏ j, s j) ^ N * z ∈ p := by rw [hr]; exact hrp
      rcases (Ideal.IsPrime.mem_or_mem ‹_› this) with h1 | h1
      · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› N h1) hp
      · exact h1
  ext z
  constructor
  · intro hz
    obtain ⟨N, r, hr, hrp⟩ := (key p hs z).1 hz
    exact (key q hs' z).2 ⟨N, r, hr, h ▸ hrp⟩
  · intro hz
    obtain ⟨N, r, hr, hrp⟩ := (key q hs' z).1 hz
    exact (key p hs z).2 ⟨N, r, hr, h.symm ▸ hrp⟩
end den
end DenominatorPrime
end NearbyCycles
end
end
