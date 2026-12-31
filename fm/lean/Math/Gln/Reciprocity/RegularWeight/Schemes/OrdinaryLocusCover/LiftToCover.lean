import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UniformisedCompactification UniformisedCompactification.IntegralSectionsRestriction
noncomputable section
namespace UnitaryCusps
namespace CoverLiftGeneralForm

theorem basic_tr {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {W V : Y.Opens} (hc : IsCompact (W : Set Y)) (b : Γ(Y, W))
    (e : Y.basicOpen b = V) (m : V ≤ W) (w : Γ(Y, V)) : ∃ β : Γ(Y, W), Y.basicOpen β = Y.basicOpen w := by
  have hL := loc_res hc (IsQuasiSeparated.of_quasiSeparatedSpace _) b e m
  let _ := (restrictionRingHom₃ m).toAlgebra
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (S := Γ(Y, V)) b w
  have hx' : w * restrictionRingHom₃ m b ^ n = restrictionRingHom₃ m x := hx
  refine ⟨b * x, ?_⟩
  have h1 : Y.basicOpen (restrictionRingHom₃ m x) = V ⊓ Y.basicOpen x := Scheme.basicOpen_res _ _ _
  have h2 : Y.basicOpen (restrictionRingHom₃ m b ^ n) = V := Scheme.basicOpen_of_isUnit _ ((unit_res b e m).pow n)
  rw [Scheme.basicOpen_mul, e, ← h1, ← hx', Scheme.basicOpen_mul, h2]
  exact inf_eq_left.2 (Y.basicOpen_le w)

theorem comp_le {P W Z : SmallScheme₂} (f : P ⟶ W) (g : W ⟶ Z) {k : P ⟶ Z} (h : f ≫ g = k) {U : Z.Opens} {V : W.Opens}
    {O : P.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : O ≤ f ⁻¹ᵁ V) (e₃ : O ≤ k ⁻¹ᵁ U) :
    (f.appLE V O e₂).hom.comp (g.appLE U V e₁).hom = (k.appLE U O e₃).hom := by
  subst h
  rw [← Scheme.Hom.appLE_comp_appLE f g U V O e₁ e₂]
  rfl

theorem app_eq {W Z : SmallScheme₂} (g : W ⟶ Z) (U : Z.Opens) : (g.app U).hom = (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom := by
  rw [Scheme.Hom.appLE_eq_app]

theorem pre_le {P W Y Z : SmallScheme₂} {ψ : P ⟶ Y} {e : P ⟶ W} {π : Y ⟶ Z} {q : W ⟶ Z} (w : ψ ≫ π = e ≫ q)
    {U : Z.Opens} {V : W.Opens} (le : V ≤ q ⁻¹ᵁ U) : e ⁻¹ᵁ V ≤ ψ ⁻¹ᵁ (π ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, w, Scheme.Hom.comp_preimage]
  exact e.preimage_mono le

theorem sq_comm {P W Y Z : SmallScheme₂} {ψ : P ⟶ Y} {e : P ⟶ W} {π : Y ⟶ Z} {q : W ⟶ Z} (w : ψ ≫ π = e ≫ q)
    {U : Z.Opens} {V : W.Opens} (le : V ≤ q ⁻¹ᵁ U) :
    (ψ.appLE _ _ (pre_le w le)).hom.comp (π.app U).hom = (e.app V).hom.comp (q.appLE U V le).hom := by
  have h : e ⁻¹ᵁ V ≤ (e ≫ q) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]
    exact e.preimage_mono le
  rw [app_eq π, app_eq e, comp_le ψ π w _ _ h, comp_le e q rfl _ _ h]

theorem lift_to_cover_aux (hD : LiftDescendsToInvariants) (hS : CoverFunctionRing) {Z W Y P : SmallScheme₂} [IsQuasiCompactSeparated Z] (π : Y ⟶ Z) (U₀ U : Z.Opens)
    (G : Finset Γ(Z, U)) (η : Γ(Z, U)) (hπ : CovOf π U₀) (hq : IsAffineBasicOpenCover U G) (hη : Z.basicOpen η = U ⊓ U₀)
    (q₁ q₂ : W ⟶ Z) [IsFinite q₁] [IsFinite q₂] {Δ : Type} [Group Δ] [Finite Δ] (σ : Δ → (W ⟶ W))
    (H : Subgroup Δ) (ovr : ∀ δ, σ δ ≫ q₁ = q₁) (e : P ⟶ W) (ψ₁ ψ₂ : P ⟶ Y) (pb₁ : IsPullback ψ₁ e π q₁)
    (pb₂ : IsPullback ψ₂ e π q₂)
    (hτ : ∀ δ ∈ H, ∀ τ : P ⟶ P, τ ≫ e = e ≫ σ δ → τ ≫ ψ₁ = ψ₁ → τ ≫ ψ₂ = ψ₂)
    (V : W.Opens) (m₁ : V ≤ q₁ ⁻¹ᵁ U) (m₂ : V ≤ q₂ ⁻¹ᵁ U) (β₁ : Γ(W, q₁ ⁻¹ᵁ U)) (β₂ : Γ(W, q₂ ⁻¹ᵁ U))
    (e₁ : W.basicOpen β₁ = V) (e₂ : W.basicOpen β₂ = V) (st : ∀ δ ∈ H, V ≤ σ δ ⁻¹ᵁ V)
    {T : Type} [CommRing T] (p₁ p₂ : Γ(Z, U) →+* T) (ι : T →+* Γ(W, V)) (inj : Function.Injective ι)
    (rng : ι.range = invariantSubring₂ H (actV σ V)) (fl : p₁.Flat) (i₁ : ι.comp p₁ = (q₁.appLE U V m₁).hom)
    (i₂ : ι.comp p₂ = (q₂.appLE U V m₂).hom) : HasCocartesianLift (π.app U).hom G p₁ p₂ := by
  obtain ⟨k1, k2, k3, k4⟩ := hS Z Y π U₀ U G η hπ hq hη
  obtain ⟨s₁, t₁⟩ := k4 W P q₁ e ψ₁ pb₁ V β₁ m₁ (pre_le pb₁.w m₁) e₁
  obtain ⟨-, t₂⟩ := k4 W P q₂ e ψ₂ pb₂ V β₂ m₂ (pre_le pb₂.w m₂) e₂
  let τ : Δ → (P ⟶ P) := fun δ => pb₁.lift ψ₁ (e ≫ σ δ) (by rw [Category.assoc, ovr, pb₁.w])
  have τ₁ : ∀ δ, τ δ ≫ ψ₁ = ψ₁ := fun δ => pb₁.lift_fst _ _ _
  have τe : ∀ δ, τ δ ≫ e = e ≫ σ δ := fun δ => pb₁.lift_snd _ _ _
  have τ₂ : ∀ δ ∈ H, τ δ ≫ ψ₂ = ψ₂ := fun δ hδ => hτ δ hδ _ (τe δ) (τ₁ δ)
  have stP : ∀ δ ∈ H, e ⁻¹ᵁ V ≤ τ δ ⁻¹ᵁ (e ⁻¹ᵁ V) := fun δ hδ => pre_le (τe δ) (st δ hδ)
  refine hD Δ Γ(Z, U) Γ(Y, π ⁻¹ᵁ U) T Γ(W, V) Γ(P, e ⁻¹ᵁ V) H (actV σ V) (actV τ (e ⁻¹ᵁ V)) (π.app U).hom G p₁ p₂ ι
    (e.app V).hom (ψ₁.appLE _ _ (pre_le pb₁.w m₁)).hom (ψ₂.appLE _ _ (pre_le pb₂.w m₂)).hom inj rng
    (fun δ hδ => ?_) fl k1 k2 k3 ?_ ?_ ?_ ?_
  · rw [actionOnOpen_eq_of_le (stP δ hδ), actionOnOpen_eq_of_le (st δ hδ)]
    exact ⟨sq_comm (τe δ) (st δ hδ), comp_le _ _ (τ₁ δ) _ _ _, comp_le _ _ (τ₂ δ hδ) _ _ _⟩
  · rw [i₁]; exact s₁
  · rw [i₁]; exact sq_comm pb₁.w m₁
  · rw [i₂]; exact sq_comm pb₂.w m₂
  · intro g hg
    rw [i₁, i₂]
    exact ⟨t₁ g hg, t₂ g hg⟩
end CoverLiftGeneralForm
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UniformisedCompactification UniformisedCompactification.IntegralSectionsRestriction
noncomputable section
namespace UnitaryCusps
namespace CoverLiftGeneralForm

theorem core_gen (hDe : LiftDescendsToInvariants) (hC : CoverFunctionRing) (hG : GaloisCoverSectionInvariants) (hR : LocalisedInvariantsComparison) (hY : InvariantSectionsSchemeProperties) (hH : HartogsDepthOfQuasiAffineRing) (hD : RDepth) (hS : InvariantNeighbourhoodExists)
    {Z Y Y' : SmallScheme₂} [IsQuasiCompactSeparated Z] (q₁ q₂ : Y ⟶ Z) [IsFinite q₁] [Etale q₁] [Surjective q₁] [IsFinite q₂] [Etale q₂]
    [Surjective q₂] (q : Y' ⟶ Y) [IsFinite q] [Etale q] [Surjective q] {Δ Γ' : Type} [Group Δ] [Finite Δ]
    [Group Γ'] [Finite Γ'] (σ : Δ → (Y ⟶ Y)) (σ' : Γ' → (Y' ⟶ Y')) (H : Subgroup Δ) (U : Z.Opens)
    (G : Finset Γ(Z, U)) (l : ℕ) (κ : Type) [Field κ] (hord : ¬ l ∣ Nat.card Γ') (gal : IsGal q₁ σ)
    (gal' : IsGal (q ≫ q₂) σ') (inv₂ : ∀ δ ∈ H, σ δ ≫ q₂ = q₂) (hq : IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U))
    (V : Y.Opens) (le₁ : V ≤ q₁ ⁻¹ᵁ U) (le₂ : V ≤ q₂ ⁻¹ᵁ U) (β₁ : Γ(Y, q₁ ⁻¹ᵁ U)) (β₂ : Γ(Y, q₂ ⁻¹ᵁ U))
    (e₁ : Y.basicOpen β₁ = V) (e₂ : Y.basicOpen β₂ = V)
    (hint : ∀ g ∈ G, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set Γ(Z, U))).map (q₁.appLE U V le₁).hom) 2 (q₂.appLE U V le₂ g))
    (hfree : ∀ δ, δ ∉ H → ∃ t : Γ(Y, q₁ ⁻¹ᵁ U), IsUnit (restrictSection₂ le₁
      ((σ δ).appLE (q₁ ⁻¹ᵁ U) (q₁ ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, gal.ovr]) t - t)))
    (k : κ →+* Γ(Z, U)) (χ : Γ(Z, U) →+* κ) (hk : χ.comp k = RingHom.id κ) (χ' : Γ(Y, V) →+* κ)
    (h₁ : χ'.comp (q₁.appLE U V le₁).hom = χ) (h₂ : χ'.comp (q₂.appLE U V le₂).hom = χ) (η : Γ(Z, U))
    (hassoc : ∀ (V' : Y.Opens) (m₁ : V' ≤ q₁ ⁻¹ᵁ U) (m₂ : V' ≤ q₂ ⁻¹ᵁ U), ∃ u : Γ(Y, V'), IsUnit u ∧
      q₁.appLE U V' m₁ η = u * q₂.appLE U V' m₂ η)
    {Yc P : SmallScheme₂} (π : Yc ⟶ Z) (U₀ : Z.Opens) (hπ : CovOf π U₀) (hη : Z.basicOpen η = U ⊓ U₀)
    (e : P ⟶ Y) (ψ₁ ψ₂ : P ⟶ Yc) (pb₁ : IsPullback ψ₁ e π q₁) (pb₂ : IsPullback ψ₂ e π q₂)
    (hτ : ∀ δ ∈ H, ∀ τ : P ⟶ P, τ ≫ e = e ≫ σ δ → τ ≫ ψ₁ = ψ₁ → τ ≫ ψ₂ = ψ₂) :
    ∃ e : ℕ, 0 < e ∧ HypCoreL l (π.app U).hom G (Ideal.span (G : Set Γ(Z, U))) (η ^ e) χ := by
  have hQY : IsQuasiCompactSeparated Y := EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom q₁
  have hUc := isCompact_of_affineBasicOpenCover hq
  have c₁ : IsCompact (q₁ ⁻¹ᵁ U : Set Y) := pre_compact q₁ hUc
  have c₂ : IsCompact (q₂ ⁻¹ᵁ U : Set Y) := pre_compact q₂ hUc
  obtain ⟨V', m₁, m₂, b₁, b₂, d, hb₁, hb₂, f₁, f₂, hd₁, hd₂⟩ :=
    hS Z Y q₁ q₂ Δ σ H U κ V β₁ β₂ le₁ le₂ χ' c₁ c₂ gal.one gal.mul gal.ovr inv₂ e₁ e₂
  have cV' : IsCompact (V' : Set Y) := f₁ ▸ isCompact_basicOpen Y c₁ b₁
  have st₁ : ∀ δ, q₁ ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q₁ ⁻¹ᵁ U) := fun δ => stable_pre q₁ U (gal.ovr δ)
  have st₂ : ∀ δ ∈ H, q₂ ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q₂ ⁻¹ᵁ U) := fun δ hδ => stable_pre q₂ U (inv₂ δ hδ)
  have stV : ∀ δ ∈ H, V' ≤ σ δ ⁻¹ᵁ V' := fun δ hδ => by
    have h3 := stable_basic b₁ (st₁ δ) (mem_inv.1 hb₁ δ hδ)
    rwa [f₁] at h3
  have A₁ : IsAct ⊤ (actV σ (q₁ ⁻¹ᵁ U)) := isAct_actionOnOpen₂ σ _ ⊤ gal.one gal.mul fun δ _ => st₁ δ
  have A₂ : IsAct H (actV σ (q₂ ⁻¹ᵁ U)) := isAct_actionOnOpen₂ σ _ H gal.one gal.mul st₂
  have AC : IsAct H (actV σ V') := isAct_actionOnOpen₂ σ _ H gal.one gal.mul stV
  let alg₁ : Algebra Γ(Y, q₁ ⁻¹ᵁ U) Γ(Y, V') := (restrictionRingHom₃ m₁).toAlgebra
  let alg₂ : Algebra Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, V') := (restrictionRingHom₃ m₂).toAlgebra
  have l₁ : IsLocalization.Away b₁ Γ(Y, V') := loc_res c₁ (IsQuasiSeparated.of_quasiSeparatedSpace _) b₁ f₁ m₁
  have l₂ : IsLocalization.Away b₂ Γ(Y, V') := loc_res c₂ (IsQuasiSeparated.of_quasiSeparatedSpace _) b₂ f₂ m₂
  let p₂' : Γ(Z, U) →+* invariantSubring₂ H (actionOnPreimageSections q₂ U σ) := (q₂.app U).hom.codRestrict (invariantSubring₂ H (actionOnPreimageSections q₂ U σ))
    fun x => mem_inv.2 fun δ hδ => act_app q₂ U (inv₂ δ hδ) x
  have hp₂' : (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype.comp p₂' = (q₂.app U).hom := rfl
  obtain ⟨g1, g2, -⟩ := hG Z Y q₁ Δ σ gal U
  have hrange : (q₁.app U).hom.range = invariantSubring₂ ⊤ (actionOnPreimageSections q₁ U σ) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_inv.2 fun δ _ => act_app q₁ U (gal.ovr δ) x
    · intro hy
      obtain ⟨x, hx⟩ := g2 y fun δ => by
        have h3 := mem_inv.1 hy δ trivial
        rw [actionOnPreimageSections_eq, actionOnOpen_eq_of_le (st₁ δ)] at h3
        exact h3
      exact ⟨x, hx⟩
  have hfree' : ∀ δ, δ ∉ H → (d.comp (restrictionRingHom₃ m₁)).comp (actionOnPreimageSections q₁ U σ δ) ≠ d.comp (restrictionRingHom₃ m₁) := by
    intro δ hδ heq
    obtain ⟨t, ht⟩ := hfree δ hδ
    have h3 := congrArg (fun φ => φ t) heq
    simp only [RingHom.comp_apply] at h3
    rw [actionOnPreimageSections_eq, actionOnOpen_eq_of_le (st₁ δ)] at h3
    have h4 := hd₁ (((σ δ).appLE _ _ (st₁ δ)).hom t)
    have h5 := hd₁ t
    have h7 : χ' (restrictionRingHom₃ le₁ (((σ δ).appLE _ _ (st₁ δ)).hom t - t)) = 0 := by
      rw [map_sub (restrictionRingHom₃ le₁), map_sub χ']
      exact sub_eq_zero.2 (h4.symm.trans (h3.trans h5))
    have h6 : IsUnit (χ' (restrictionRingHom₃ le₁ (((σ δ).appLE _ _ (st₁ δ)).hom t - t))) := ht.map χ'
    rw [h7] at h6
    exact not_isUnit_zero h6
  have hχ₁ : (d.comp (restrictionRingHom₃ m₁)).comp (q₁.app U).hom = χ := by
    ext x
    rw [← h₁]
    exact hd₁ _ |>.trans (congrArg χ' (congrFun (congrArg DFunLike.coe (rfl : (restrictionRingHom₃ le₁).comp (q₁.app U).hom = _)) x))
  have hχ₂ : (d.comp (restrictionRingHom₃ m₂)).comp (q₂.app U).hom = χ := by
    ext x
    rw [← h₂]
    exact hd₂ _ |>.trans (congrArg χ' (congrFun (congrArg DFunLike.coe (rfl : (restrictionRingHom₃ le₂).comp (q₂.app U).hom = _)) x))
  obtain ⟨N, hN'⟩ := int_clause le₁ le₂ m₁ m₂ β₁ e₁ cV' hint
  have hdβ : d (restrictionRingHom₃ m₁ β₁ ^ N) ≠ 0 := by
    rw [map_pow]
    refine pow_ne_zero _ ?_
    rw [hd₁ β₁]
    exact ((unit_res β₁ e₁ le₁).map χ').ne_zero
  obtain ⟨u, hu, hue⟩ := hassoc V' m₁ m₂
  have hrad := rad_clause hq m₁ m₂ b₁ f₁ cV'
  obtain ⟨b, p, z, pe, c1, c2, c3, c4, c5, c6⟩ := hR Δ Γ(Z, U) Γ(Y, q₁ ⁻¹ᵁ U) Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, V') κ H
    (actionOnPreimageSections q₁ U σ) (actionOnPreimageSections q₂ U σ) (actV σ V') (q₁.app U).hom (q₂.app U).hom p₂' b₁ b₂ d
    (Ideal.span (G : Set Γ(Z, U))) η (restrictionRingHom₃ m₁ β₁ ^ N) u k (by
      change ((d.comp (restrictionRingHom₃ m₁)).comp (q₁.app U).hom).comp k = _
      rw [hχ₁, hk]) A₁ A₂ AC hb₁ hb₂
    (fun δ hδ => act_res σ m₁ δ (st₁ δ) (stV δ hδ)) (fun δ hδ => act_res σ m₂ δ (st₂ δ hδ) (stV δ hδ))
    g1 hrange hp₂' hfree' (hχ₁.trans hχ₂.symm) hdβ hN' hrad hu hue
  have hL : HasCocartesianLift (π.app U).hom G p ((algebraMap _ (Localization.Away b)).comp p₂') := by
    let w : Γ(Y, V') := restrictionRingHom₃ m₂ b.1
    have lw : Y.basicOpen w ≤ V' := Y.basicOpen_le w
    have stw : ∀ δ ∈ H, Y.basicOpen w ≤ σ δ ⁻¹ᵁ Y.basicOpen w := fun δ hδ =>
      stable_basic w (stV δ hδ) ((congrArg (fun φ => φ b.1) (act_res σ m₂ δ (st₂ δ hδ) (stV δ hδ))).trans
        (congrArg (restrictionRingHom₃ m₂) (mem_inv.1 b.2 δ hδ)))
    let alg₃ : Algebra Γ(Y, V') Γ(Y, Y.basicOpen w) := (restrictionRingHom₃ lw).toAlgebra
    have l₃ : IsLocalization.Away w Γ(Y, Y.basicOpen w) :=
      loc_res cV' (IsQuasiSeparated.of_quasiSeparatedSpace _) w rfl lw
    obtain ⟨ι, j1, j2, j3, j4⟩ := @c6 Γ(Y, Y.basicOpen w) _ alg₃ l₃ (actV σ (Y.basicOpen w))
      fun δ hδ => act_res σ lw δ (stV δ hδ) (stw δ hδ)
    obtain ⟨γ₁, hγ₁⟩ := basic_tr c₁ b₁ f₁ m₁ w
    obtain ⟨γ₂, hγ₂⟩ := basic_tr c₂ b₂ f₂ m₂ w
    refine lift_to_cover_aux hDe hC π U₀ U G η hπ hq hη q₁ q₂ σ H gal.ovr e ψ₁ ψ₂ pb₁ pb₂ hτ (Y.basicOpen w)
      (lw.trans m₁) (lw.trans m₂) γ₁ γ₂ hγ₁ hγ₂ stw _ _ ι j1 j2 (RingHom.Etale.iff_flat_and_formallyUnramified.1 pe).1 ?_ ?_
    · rw [j4]
      exact res_appLE q₁ m₁ lw
    · rw [← RingHom.comp_assoc, j3]
      exact res_appLE q₂ m₂ lw
  obtain ⟨pf, C', Q, τ, r1, r2, r3, r4, r5, r6⟩ := hY Z Y Y' q₁ q₂ q Δ Γ' σ σ' H U G p₂' gal gal' inv₂ hq hN hp₂'
  obtain ⟨a1, ha1, a2, ha2, s1, s2⟩ := hD Γ(Z, U) (Ideal.span (G : Set Γ(Z, U)))
    (hH Z U G hq.1 hq.2).1 (hH Z U G hq.1 hq.2).2
  exact ⟨Nat.card H, Nat.card_pos, a1, a2, invariantSubring₂ H (actionOnPreimageSections q₂ U σ), inferInstance, p₂', b, p, z, Γ', inferInstance,
    inferInstance, C', Q, τ, hL, ha1, ha2, s1, s2, pf, pe, c1, c2.trans hχ₁, c3, c4, c5, hord, r1, r2, r3, r4, r5, r6⟩
end CoverLiftGeneralForm

theorem aCoreL (hD : LiftDescendsToInvariants) (hR : LocalisedInvariantsComparison) (hS : CoverFunctionRing) : ACoreL := by
  intro l n R _ X _ f _ ω 𝒞 c κ _ ρ Z h a k m s t η G U₀ Yc π hpb hks hmt hcomp hrat hq hN hC hπ hη hcc χ hχ1 hχ0
  obtain ⟨N, _, x, y, d, hcov⟩ := hC
  obtain ⟨ν, χ', h1, h2⟩ := hcov χ hχ1 hχ0
  obtain ⟨pb₁, pb₂, gal, inv₂, Y', q, σ', fq, eq, sq, gal'⟩ := galoisDataBaseChange_holds l n R X f ω 𝒞 c (x ν) κ ρ Z h a (y ν) hpb
  have : IsAffineHom a := MorphismProperty.of_isPullback (P := @IsAffineHom) hpb.flip inferInstance
  have : IsQuasiCompactSeparated Z := EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom a
  have : IsFinite (y ν).q₁ := MorphismProperty.of_isPullback (P := @IsFinite) pb₁ (c (x ν)).fin₁
  have : Etale (y ν).q₁ := MorphismProperty.of_isPullback (P := @Etale) pb₁ (c (x ν)).et₁
  have : Surjective (y ν).q₁ := MorphismProperty.of_isPullback (P := @Surjective) pb₁ (c (x ν)).surjective_fst₂
  have : IsFinite (y ν).q₂ := MorphismProperty.of_isPullback (P := @IsFinite) pb₂ (c (x ν)).fin₂
  have : Etale (y ν).q₂ := MorphismProperty.of_isPullback (P := @Etale) pb₂ (c (x ν)).et₂
  have : Surjective (y ν).q₂ := MorphismProperty.of_isPullback (P := @Surjective) pb₂ (c (x ν)).surjective_snd
  obtain ⟨P, e, ψ₁, ψ₂, w₁, w₂, hτ⟩ := hcc (x ν) (y ν)
  exact CoverLiftGeneralForm.core_gen hD hS galois_cover_sections_invariants_finite hR (schemeHypothesis_of_galois_free_etale galois_cover_sections_invariants_finite rFree_holds etaleDescentForRings_holds) DerivedPatching.hartogsDepthOfQuasiAffineRing_holds DerivedPatching.ring_depth_holds ModularityOverCMFields.invariantNeighbourhoodExists_holds
    (y ν).q₁ (y ν).q₂ q (y ν).σ σ' (c (x ν)).Δ' _ G l κ (c (x ν)).ord gal gal'
    inv₂ hq hN (d ν).V (d ν).le₁ (d ν).le₂ (d ν).β₁ (d ν).β₂ (d ν).e₁ (d ν).e₂ (d ν).int (d ν).free (sectionsStructureHom h _) χ hχ1
    χ' h1 h2 η (fun V' m₁ m₂ => ModularityOverCMFields.galoisCover_auxStatement_holds l n R X f ω 𝒞 c (x ν) κ ρ Z h a (y ν) k m s t η V' m₁ m₂ hpb hks hmt (hcomp _) hrat)
    π U₀ hπ hη e ψ₁ ψ₂ w₁ w₂ hτ
end UnitaryCusps
end
end
section
open Polynomial Finset
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps
open UniformisedCompactification EtaleDuality EtaleDuality.IntegralClosureOfIdeal EtaleDuality.IntegralDependenceIteration UniformisedCompactification.InvariantRingLocalisation

namespace CoverLiftInvariantLocal

theorem inv_loc {Δ E C C' : Type} [Group Δ] [Finite Δ] [CommRing E] [CommRing C] [CommRing C'] [Algebra E C]
    [Algebra C C'] (H : Subgroup Δ) (a : Δ → E →+* E) (aC : Δ → C →+* C) (aC' : Δ → C' →+* C') (b₂ : E)
    [IsLocalization.Away b₂ C] (hb₂ : b₂ ∈ invariantSubring₂ H a) (b : invariantSubring₂ H a)
    [IsLocalization.Away (algebraMap E C b.1) C']
    (c₂ : ∀ δ ∈ H, (aC δ).comp (algebraMap E C) = (algebraMap E C).comp (a δ))
    (c' : ∀ δ ∈ H, (aC' δ).comp (algebraMap C C') = (algebraMap C C').comp (aC δ))
    (ψ : invariantSubring₂ H aC →+* Localization.Away b)
    (hψ : ψ.comp (invariantSubringMap (aF := aC) (algebraMap E C) c₂) = algebraMap _ _) :
    ∃ ι : Localization.Away b →+* C', Function.Injective ι ∧ ι.range = invariantSubring₂ H aC' ∧
      ι.comp (algebraMap _ _) = ((algebraMap C C').comp (algebraMap E C)).comp (invariantSubring₂ H a).subtype ∧
      ι.comp ψ = (algebraMap C C').comp (invariantSubring₂ H aC).subtype := by
  haveI : Finite H := inferInstance
  set g := algebraMap E C with hg
  set t := algebraMap C C' with ht
  have cG : ∀ δ ∈ H, (aC' δ).comp (t.comp g) = (t.comp g).comp (a δ) := fun δ hδ => by
    rw [← RingHom.comp_assoc, c' δ hδ, RingHom.comp_assoc, c₂ δ hδ, RingHom.comp_assoc]
  have lg : LA g b₂ := LA.of_away b₂
  have lt : LA t (g b.1) := LA.of_away (g b.1)
  have lG : LA (t.comp g) (b₂ * b.1) := LA.comp lg lt
  have hbb : b₂ * b.1 ∈ invariantSubring₂ H a := mul_mem hb₂ b.2
  let θ₂ : invariantSubring₂ H a →+* invariantSubring₂ H aC := invariantSubringMap g c₂
  let θ : invariantSubring₂ H a →+* invariantSubring₂ H aC' := invariantSubringMap (t.comp g) cG
  let τ : invariantSubring₂ H aC →+* invariantSubring₂ H aC' := invariantSubringMap t c'
  have l₂ : LA θ₂ ⟨b₂, hb₂⟩ := localization_invariantSubringMap g b₂ hb₂ lg c₂
  have lθ : LA θ ⟨b₂ * b.1, hbb⟩ := localization_invariantSubringMap (t.comp g) _ hbb lG cG
  have lb : LA (algebraMap (invariantSubring₂ H a) (Localization.Away b)) b := LA.of_away b
  have hu₂ : IsUnit (algebraMap (invariantSubring₂ H a) (Localization.Away b) ⟨b₂, hb₂⟩) := by
    rw [← hψ]
    exact l₂.unit.map ψ
  have eb : (⟨b₂ * b.1, hbb⟩ : invariantSubring₂ H a) = ⟨b₂, hb₂⟩ * b := rfl
  have hθb : IsUnit (θ b) := by
    have := lθ.unit
    rw [eb, map_mul] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨j, hj⟩ := lb.lift θ hθb
  have hjx : ∀ y, j (algebraMap _ _ y) = θ y := fun y => RingHom.congr_fun hj y
  have hji : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun x hx => ?_
    obtain ⟨y, n, hy⟩ := lb.surj x
    have h0 : θ y = 0 := by rw [← hjx, ← hy, map_mul, hx, zero_mul]
    obtain ⟨m, hm⟩ := lθ.ker y h0
    have h1 := congrArg (algebraMap (invariantSubring₂ H a) (Localization.Away b)) hm
    rw [map_mul, map_pow, eb, map_mul, map_zero] at h1
    have h2 : algebraMap (invariantSubring₂ H a) (Localization.Away b) y = 0 :=
      (((hu₂.mul lb.unit).pow m).mul_right_eq_zero).1 h1
    rw [h2] at hy
    exact ((lb.unit.pow n).mul_left_eq_zero).1 hy
  have hjs : Function.Surjective j := by
    intro w
    obtain ⟨y, n, hy⟩ := lθ.surj w
    have hu : IsUnit (algebraMap (invariantSubring₂ H a) (Localization.Away b) ⟨b₂ * b.1, hbb⟩ ^ n) := by
      rw [eb, map_mul]
      exact (hu₂.mul lb.unit).pow n
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine ⟨algebraMap _ _ y * v, ?_⟩
    rw [map_mul, hjx, ← hy, mul_assoc, ← hjx, ← map_pow, ← map_mul, hv, map_one, mul_one]
  have hjψ : j.comp ψ = τ := by
    ext1 w
    obtain ⟨y, n, hy⟩ := l₂.surj w
    have e1 : ∀ y, (j.comp ψ) (θ₂ y) = τ (θ₂ y) := fun y => by
      have := RingHom.congr_fun hψ y
      simp only [RingHom.comp_apply] at this ⊢
      change j (ψ (θ₂ y)) = _
      rw [show ψ (θ₂ y) = algebraMap _ _ y from this, hjx]
      rfl
    have h1 := congrArg (j.comp ψ) hy
    have h2 := congrArg τ hy
    rw [map_mul, map_pow] at h1 h2
    rw [e1, e1, ← h2] at h1
    exact ((l₂.unit.map τ).pow n).mul_right_cancel h1
  refine ⟨(invariantSubring₂ H aC').subtype.comp j, ?_, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp hji
  · ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact (j x).2
    · intro hw
      obtain ⟨x, hx⟩ := hjs ⟨w, hw⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  · ext y
    change ((j (algebraMap _ _ y) : invariantSubring₂ H aC') : C') = _
    rw [hjx]
    rfl
  · ext w
    change ((j (ψ w) : invariantSubring₂ H aC') : C') = _
    rw [show j (ψ w) = τ w from RingHom.congr_fun hjψ w]
    rfl

end CoverLiftInvariantLocal

theorem localisedInvariantsComparison₂ : LocalisedInvariantsComparison := by
  intro Δ A E₁ E₂ C κ _ _ _ _ _ _ _ H a₁ a₂ aC p₁ p₂ p₂' _ _ b₁ b₂ _ _ d I η β u k hk act₁ act₂ actC hb₁ hb₂
    c₁ c₂ inj rng fac hstab hfix hβ hint hrad hu hη
  haveI : Finite H := inferInstance
  set g₁ := algebraMap E₁ C with hg₁
  set g₂ := algebraMap E₂ C with hg₂
  have hp₁ : ∀ x, p₁ x ∈ invariantSubring₂ H a₁ := fun x => by
    have h0 : p₁ x ∈ invariantSubring₂ ⊤ a₁ := rng ▸ ⟨x, rfl⟩
    exact mem_invariantSubring.2 fun δ _ => mem_invariantSubring.1 h0 δ trivial
  let p' : A →+* invariantSubring₂ H a₁ := p₁.codRestrict _ hp₁
  obtain ⟨e, hde, het⟩ := UniformisedCompactification.rEt_holds Δ A E₁ κ H a₁ p₁ p' (d.comp g₁) k hk act₁ inj rng (by ext; rfl) hstab
  let θ₁ : invariantSubring₂ H a₁ →+* invariantSubring₂ H aC := invariantSubringMap g₁ c₁
  let θ₂ : invariantSubring₂ H a₂ →+* invariantSubring₂ H aC := invariantSubringMap g₂ c₂
  have l₁ : LA θ₁ ⟨b₁, hb₁⟩ := localization_invariantSubringMap g₁ b₁ hb₁ (LA.of_away b₁) c₁
  have l₂ : LA θ₂ ⟨b₂, hb₂⟩ := localization_invariantSubringMap g₂ b₂ hb₂ (LA.of_away b₂) c₂
  let S := (invariantSubring₂ H aC).subtype
  obtain ⟨c, hc, hdc, hcJ⟩ := exists_coeff actC d β hβ
  obtain ⟨b, ψ, z, hψ, hz, huc, hE⟩ := core θ₁ θ₂ _ _ l₁ l₂ p' e (algebraMap _ (Localization.Away e))
    (LA.of_away e) het (d.comp S) ⟨c, hc⟩ hde hdc
  let φ₁ : A →+* invariantSubring₂ H aC := θ₁.comp p'
  let φ₂ : A →+* invariantSubring₂ H aC := θ₂.comp p₂'
  have hS₁ : S.comp φ₁ = g₁.comp p₁ := by ext; rfl
  have hS₂ : S.comp φ₂ = g₂.comp p₂ := by
    rw [← fac]; ext; rfl
  have hSi : Function.Injective S := Subtype.val_injective
  have hSt : S.IsIntegral := invariantSubring_isIntegral actC
  have hal : ∀ x, algebraMap _ (Localization.Away b) (p₂' x) = ψ (φ₂ x) := fun x => by
    rw [← hψ]; rfl
  have hS₁x : ∀ x, g₁ (p₁ x) = S (φ₁ x) := fun x => (RingHom.congr_fun hS₁ x).symm
  have hS₂x : ∀ x, g₂ (p₂ x) = S (φ₂ x) := fun x => (RingHom.congr_fun hS₂ x).symm
  have hzψ : ∀ y, z (ψ y) = d (S y) := fun y => RingHom.congr_fun hz y
  refine ⟨b, ψ.comp φ₁, z, hE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [RingHom.comp_apply, hal, hzψ]
    rw [← hS₂x, ← hS₁x]
    exact RingHom.congr_fun hfix x
  · ext x
    simp only [RingHom.comp_apply, hzψ]
    rw [← hS₁x]
  · intro x hx
    have h1 : IsIntegralOverIdealPow (I.map (g₁.comp p₁)) 2 ((c : C) * g₂ (p₂ x)) := by
      refine int_orbit (H := H) (a := aC) _ β _ (fun δ => ?_) (fun δ => ?_) (hint x hx) c hcJ
      · rw [Ideal.map_map]
        have e1 : (aC δ).comp (g₁.comp p₁) = g₁.comp p₁ := by
          ext y
          simp only [RingHom.comp_apply]
          rw [hS₁x]
          exact mem_invariantSubring.1 (φ₁ y).2 δ δ.2
        rw [e1]
      · rw [hS₂x]
        exact mem_invariantSubring.1 (φ₂ x).2 δ δ.2
    have h2 : IsIntegralOverIdealPow ((I.map φ₁).map S) 2 (S (⟨c, hc⟩ * φ₂ x)) := by
      rw [Ideal.map_map, hS₁, map_mul, ← hS₂x]
      exact h1
    have h3 := desc S hSi hSt _ 2 _ h2
    have h4 : IsIntegralOverIdealPow (I.map (ψ.comp φ₁)) 2 (ψ (⟨c, hc⟩ * φ₂ x)) :=
      map_int ψ _ _ 2 _ (by rw [Ideal.map_map]) h3
    obtain ⟨v, hv⟩ := huc.exists_right_inv
    have h5 := mul_int (of_mem (I := I.map (ψ.comp φ₁)) (M := 0) (a := v) (by simp)) h4
    rw [hal]
    have e5 : v * ψ (⟨c, hc⟩ * φ₂ x) = ψ (φ₂ x) := by
      rw [map_mul, ← mul_assoc, mul_comm v, hv, one_mul]
    rw [e5] at h5
    simpa using h5
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have h1 : S (φ₁ x) ∈ ((I.map φ₂).map S).radical := by
      rw [Ideal.map_map, hS₂, ← hS₁x]
      exact hrad (Ideal.mem_map_of_mem _ hx)
    obtain ⟨n, hn⟩ := rad_desc S hSi hSt _ _ h1
    have e2 : (algebraMap _ (Localization.Away b)).comp p₂' = ψ.comp φ₂ := by
      ext y; exact hal y
    rw [Ideal.mem_comap, e2]
    refine ⟨n, ?_⟩
    have := Ideal.mem_map_of_mem ψ hn
    rw [Ideal.map_map, map_pow] at this
    exact this
  · have hin₁ : g₁ (p₁ η) ∈ invariantSubring₂ H aC := by rw [hS₁x]; exact (φ₁ η).2
    have hin₂ : g₂ (p₂ η) ∈ invariantSubring₂ H aC := by rw [hS₂x]; exact (φ₂ η).2
    obtain ⟨v, hv, hvu, hvr⟩ := norm_rel actC _ _ u hin₁ hin₂ hη hu
    have hvu' : IsUnit (⟨v, hv⟩ : invariantSubring₂ H aC) := unit_inv hvu
    have e3 : φ₁ (η ^ Nat.card H) = ⟨v, hv⟩ * φ₂ (η ^ Nat.card H) := by
      apply hSi
      rw [map_mul, map_pow, map_pow, map_pow, map_pow, ← hS₁x, ← hS₂x]
      exact hvr
    rw [hal]
    change Associated (ψ (φ₂ _)) (ψ (φ₁ _))
    rw [e3, map_mul, mul_comm (ψ _)]
    exact associated_mul_unit_right _ _ (hvu'.map ψ)
  · intro C' _ _ _ aC' hC'
    obtain ⟨ι, hi, hr, ha, hp⟩ := CoverLiftInvariantLocal.inv_loc H a₂ aC aC' b₂ hb₂ b c₂ hC' ψ hψ
    refine ⟨ι, hi, hr, ha, ?_⟩
    ext x
    have h1 := RingHom.congr_fun hp (φ₁ x)
    simp only [RingHom.comp_apply] at h1 ⊢
    rw [h1, hS₁x]

end UnitaryCusps
end
end
