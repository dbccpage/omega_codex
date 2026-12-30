import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family Same)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BaseFibresOverModuli

def Param {g N : ℕ} (Y : Framed g N ℂ) (θ : AppellHumbert₂.E g → Fin (N + 1) → ℂ) : Prop :=
  ∃ q : AppellHumbert₂.E g → SchemeHomOver (𝟙 _) Y.f, Function.Surjective q ∧ q 0 = Y.L.one _ ∧
    ∀ w, IsCoords ((q w).1 ≫ Y.frame.toProj) (θ w)

theorem mul_congr {R : Type} [CommRing R] {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f)
    {t t' : T ⟶ Spec (.of R)} (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  obtain rfl : t = t' := by rw [← x.2, hx, x'.2]
  rw [Subtype.ext hx, Subtype.ext hy]

theorem eq_one_of_mul_self {R : Type} [CommRing R] {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f)
    {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t f) (h : L.mul t x x = x) : x = L.one t := by
  have := L.mul_assoc t (L.inv t x) x x
  rwa [h, L.inv_mul_cancel, L.one_mul] at this

theorem ne_zero {R : Type} [CommRing R] {n : ℕ} {y : Spec (.of ℂ) ⟶ PP R n} {P : Fin (n + 1) → ℂ} (h : IsCoords y P) : P ≠ 0 := by
  obtain ⟨i, -, -, h, -⟩ := h
  exact fun h0 => h.ne_zero (congrFun h0 i)

theorem eq_iff_same (hC : VersalFamily.LCoords) {R : Type} [CommRing R] {n : ℕ} {y y' : Spec (.of ℂ) ⟶ PP R n} {P P' : Fin (n + 1) → ℂ}
    (h : IsCoords y P) (h' : IsCoords y' P') (hπ : y ≫ ProjSpace.π R n = y' ≫ ProjSpace.π R n) : y = y' ↔ Same P P' := by
  rw [(hC R ℂ n).2.2.2 y y' P P' h h' hπ]
  refine ⟨fun ⟨c, hc⟩ => ⟨ne_zero h, c, hc⟩, fun ⟨h0, c, hc⟩ => ⟨Units.mk0 c ?_, hc⟩⟩
  rintro rfl
  exact h0 (hc.trans (zero_smul _ _))

theorem comp_π {g N : ℕ} (Y : Framed g N ℂ) (x : SchemeHomOver (𝟙 _) Y.f) : (x.1 ≫ Y.frame.toProj) ≫ ProjSpace.π ℂ N = 𝟙 _ := by
  rw [Category.assoc, Y.frame.toProj_π, x.2]

theorem param_of_isPullback (hP : SPoints) {g N : ℕ} {R : Type} [CommRing R] {𝒜 : Framed g N R} {φ : R →+* ℂ} {Y : Framed g N ℂ}
    (hY : FramedPolarisedAbelianScheme.IsPullback φ 𝒜 Y) {θ : AppellHumbert₂.E g → Fin (N + 1) → ℂ}
    (p : AppellHumbert₂.E g → SchemeHomOver (sp φ) 𝒜.f) (hs : Function.Surjective p) (h0 : 𝒜.L.mul _ (p 0) (p 0) = p 0)
    (hc : ∀ w, IsCoords ((p w).1 ≫ 𝒜.frame.toProj) (θ w)) : Param Y θ := by
  obtain ⟨G, hG, hmul, -, -, hfr⟩ := hY
  have hw (w) : (p w).1 ≫ 𝒜.f = 𝟙 _ ≫ sp φ := (p w).2.trans (Category.id_comp _).symm
  obtain ⟨q, hq⟩ : ∃ q : AppellHumbert₂.E g → SchemeHomOver (𝟙 _) Y.f, ∀ w, (q w).1 ≫ G = (p w).1 :=
    ⟨fun w => ⟨hG.lift (p w).1 (𝟙 _) (hw w), hG.lift_snd _ _ _⟩, fun w => hG.lift_fst _ _ _⟩
  have hinj (x y : SchemeHomOver (𝟙 _) Y.f) (h : x.1 ≫ G = y.1 ≫ G) : x = y :=
    Subtype.ext (hG.hom_ext h (x.2.trans y.2.symm))
  refine ⟨q, fun x => ?_, eq_one_of_mul_self _ _ (hinj _ _ ?_), fun w => ?_⟩
  · obtain ⟨w, hw⟩ := hs ⟨x.1 ≫ G, by rw [Category.assoc, hG.w, ← Category.assoc, x.2, Category.id_comp]⟩
    exact ⟨w, hinj _ _ ((hq w).trans (congrArg Subtype.val hw))⟩
  · exact (hmul _ _ _).trans ((mul_congr 𝒜.L _ _ (p 0) (p 0) (hq 0) (hq 0)).trans ((congrArg Subtype.val h0).trans (hq 0).symm))
  · have hfr' : Y.frame.toProj ≫ pmap φ N = G ≫ 𝒜.frame.toProj := hfr
    rw [hP.2.1 R ℂ ℂ N φ, Category.assoc, hfr', ← Category.assoc, hq]
    exact hc w

theorem sub_of_param (hC : VersalFamily.LCoords) {g N : ℕ} {Y : Framed g N ℂ} {θ θ' : AppellHumbert₂.E g → Fin (N + 1) → ℂ} (h : Param Y θ)
    (h' : Param Y θ') : (∀ w, ∃ w', Same (θ w) (θ' w')) ∧ Same (θ 0) (θ' 0) := by
  obtain ⟨q, -, h0, hc⟩ := h
  obtain ⟨q', hs, h0', hc'⟩ := h'
  have key (w w') (e : q w = q' w') : Same (θ w) (θ' w') :=
    (eq_iff_same hC (hc w) (hc' w') (by rw [e])).1 (by rw [e])
  refine ⟨fun w => ?_, key 0 0 (h0.trans h0'.symm)⟩
  obtain ⟨w', e⟩ := hs (q w)
  exact ⟨w', key w w' e.symm⟩

theorem vanishingForms_subset_of_points (hC : VersalFamily.LCoords) (hP : SPoints) {g N : ℕ} {Y Y' : Framed g N ℂ} {θ θ' : AppellHumbert₂.E g → Fin (N + 1) → ℂ}
    (h : Param Y θ) (h' : Param Y' θ') (hs : ∀ w, ∃ w', Same (θ w) (θ' w')) (D : ℕ) :
    vanishingForms Y'.frame.toProj D ⊆ vanishingForms Y.frame.toProj D := by
  obtain ⟨q, hq, -, hc⟩ := h
  obtain ⟨q', -, -, hc'⟩ := h'
  intro F hF
  refine hP.2.2 g N D ℂ Y F hF.choose fun y => ?_
  obtain ⟨w, rfl⟩ := hq y
  obtain ⟨w', e⟩ := hs w
  have e' := (eq_iff_same hC (hc w) (hc' w') ((comp_π Y _).trans (comp_π Y' _).symm)).2 e
  exact ⟨θ w, hc w, (hP.1 ℂ ℂ N D Y'.A Y'.frame.toProj (RingHom.id ℂ) _ (θ w) Y'.frame_isClosedImmersion
    ((comp_π Y _).trans (Spec.map_id (.of ℂ)).symm) (hc w)).1 ⟨_, e'.symm⟩ D le_rfl F hF⟩

theorem iso_of_param (hC : VersalFamily.LCoords) (hH : HilbertDegreeExists) (hP : SPoints) {g N : ℕ} {Y Y' : Framed g N ℂ}
    {θ θ' : AppellHumbert₂.E g → Fin (N + 1) → ℂ} (h : Param Y θ) (h' : Param Y' θ') (hs : ∀ w, ∃ w', Same (θ w) (θ' w'))
    (hs' : ∀ w', ∃ w, Same (θ' w') (θ w)) (h0 : Same (θ 0) (θ' 0)) : Y.Iso Y' := by
  obtain ⟨D, -, hD⟩ := hH g N
  refine hD.iso Y Y' ((vanishingForms_subset_of_points hC hP h' h hs' D).antisymm (vanishingForms_subset_of_points hC hP h h' hs D)) ?_
  obtain ⟨q, -, e, hc⟩ := h
  obtain ⟨q', -, e', hc'⟩ := h'
  have := (eq_iff_same hC (hc 0) (hc' 0) ((comp_π Y _).trans (comp_π Y' _).symm)).2 h0
  rwa [e, e'] at this

theorem isCoords_smul {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {y : Spec (.of S) ⟶ PP R n} {P : Fin (n + 1) → S}
    (hP : IsCoords y P) {c : S} (hc : IsUnit c) : IsCoords y (c • P) := by
  obtain ⟨i, ψ, h1, h2, h3⟩ := hP
  refine ⟨i, ψ, h1, hc.mul h2, fun j => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← h3 j]
  ring

section
variable {g d : ℕ} {U : Univ g d} (W : Versal U)

theorem cl_pullback {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) {X : Framed g U.N S} {Y : Framed g U.N T}
    (hY : FramedPolarisedAbelianScheme.IsPullback h X Y) : W.pt.cl Y = sp h ≫ W.pt.cl X :=
  W.fine.pt_pullback S T h _ _ (specZIsTerminal.hom_ext _ _) X Y hY

theorem isPullback_of_cl (hI : VersalFamily.LInvariant) {S T : Type} [CommRing S] [CommRing T] [IsLocalRing T] (h : S →+* T)
    {X : Framed g U.N S} {Y : Framed g U.N T} (hY : sp h ≫ W.pt.cl X = W.pt.cl Y) :
    FramedPolarisedAbelianScheme.IsPullback h X Y := by
  obtain ⟨Z, hZ⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback h X
  refine (hI g U.N d S X).2.2 T h Z Y hZ (W.fine.pt_injective T (sp (Int.castRingHom T)) Y Z (Subtype.ext ?_))
  exact hY.symm.trans (cl_pullback W h hZ).symm

theorem cover_point (φ : U.R →+* ℂ) (x : Fin U.m → ℂ) (hx : U.co φ = x) : ⊤ ≤ (sp φ ≫ W.pt.cl U.𝒜) ⁻¹ᵁ W.V ∧
    IsCoords ((sp φ ≫ W.pt.cl U.𝒜) ≫ W.em) (x ∘ W.e ∘ .inl) ∧ ∑ i, x (W.e (.inr i)) * aeval (x ∘ W.e ∘ .inl) (W.f i) = 1 := by
  subst hx
  exact (W.cover.points ℂ _ (U.co φ ∘ W.e ∘ .inl) fun j => U.co φ (W.e (.inr j))).1 ⟨φ, rfl, fun i => by cases i <;> rfl⟩

theorem cover_move (φ : U.R →+* ℂ) (x : Fin U.m → ℂ) (hx : U.co φ = x) {c : ℂ} (hc : c ≠ 0) (y : Fin W.r → ℂ)
    (hy : ∑ i, y i * aeval (c • x ∘ W.e ∘ .inl) (W.f i) = 1) : ∃ φ' : U.R →+* ℂ, sp φ' ≫ W.pt.cl U.𝒜 = sp φ ≫ W.pt.cl U.𝒜 ∧
      ∀ x', U.co φ' = x' → x' ∘ W.e = Sum.elim (c • x ∘ W.e ∘ .inl) y := by
  obtain ⟨hV, h, -⟩ := cover_point W φ x hx
  obtain ⟨φ', h₁, h₂⟩ := (W.cover.points ℂ _ _ y).2 ⟨hV, isCoords_smul h (IsUnit.mk0 c hc), hy⟩
  refine ⟨φ', h₁, ?_⟩
  rintro _ rfl
  exact funext h₂
end

theorem param_link (hP : SPoints) {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} {D : Data ℓ U ζ ε}
    {Φ : Frames D.family d} (L : Link Φ) (z : Pts D.family) {Y : Framed g U.N ℂ}
    (hY : FramedPolarisedAbelianScheme.IsPullback (L.φ z) U.𝒜 Y) : Param Y (Φ.fr z).θ :=
  param_of_isPullback hP hY (L.pt z) (L.surj z) (by rw [← L.add, add_zero]) (L.coords z)

end BaseFibresOverModuli
open BaseFibresOverModuli

theorem sFibres : VersalFamilyInputs → HilbertDegreeExists → SPoints → SFibres := by
  rintro ⟨hC, -, -, hI, -, -⟩ hH hP ℓ _ g d U ζ ε D Φ W L
  refine ⟨⟨W.n, W.r, W.f, W.e, fun z => (cover_point W _ _ (L.co z)).2.2, fun z c y hc hy => ?_, fun z z' h => ?_⟩⟩
  · obtain ⟨φ, hφ, hφ'⟩ := cover_move W _ _ (L.co z) hc y hy
    obtain ⟨z', rfl⟩ := L.φ.surjective φ
    obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (L.φ z) U.𝒜
    have p := param_link hP L z hY
    have p' := param_link hP L z' (isPullback_of_cl W hI _ (hφ.trans (cl_pullback W _ hY).symm))
    exact ⟨z', hφ' _ (L.co z'),
      (sub_of_param hC p p').1, (sub_of_param hC p' p).1, (sub_of_param hC p p').2⟩
  · obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (L.φ z) U.𝒜
    obtain ⟨Y', hY'⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (L.φ z') U.𝒜
    have hi := iso_of_param hC hH hP (param_link hP L z hY) (param_link hP L z' hY') h.1 h.2.1 h.2.2
    have e : W.pt.cl Y = W.pt.cl Y' := congrArg Subtype.val (W.fine.pt_iso ℂ _ Y Y' hi)
    rw [cl_pullback W _ hY, cl_pullback W _ hY'] at e
    exact (eq_iff_same hC (cover_point W _ _ (L.co z)).2.1 (cover_point W _ _ (L.co z')).2.1
      (specZIsTerminal.hom_ext _ _)).1 (by rw [e])

end AbelianMotives.ClassicalResults₂.SiegelFamily
