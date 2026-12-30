import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.ActionOnSections
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTransitions
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem appLE_eq_of_eq {X Y : SmallScheme₃} (f g : X ⟶ Y) (h : f = g) (U : Y.Opens) (V : X.Opens) (e e') :
    f.appLE U V e = g.appLE U V e' := by subst h; rfl

theorem isQuotientOnSections_comp_iso {Y Q Q' : SmallScheme₃} (q : Y ⟶ Q) (e : Q ⟶ Q') [IsIso e] {G : Type} (σ : G → (Y ⟶ Y))
    (h : IsQuotientOnSections q σ) : IsQuotientOnSections (q ≫ e) σ where
  inv a := by rw [← Category.assoc, h.inv a]
  inj V := fun x y hxy => (ConcreteCategory.bijective_of_isIso (e.app V)).1 (h.inj _ (by exact hxy))
  desc V s hs := by
    obtain ⟨t, ht⟩ := h.desc (e ⁻¹ᵁ V) s hs
    obtain ⟨t', rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.app V)).2 t
    exact ⟨t', ht⟩

theorem isQuotientOnSections_iso_comp {Y Y' Q : SmallScheme₃} (q : Y ⟶ Q) (e : Y' ≅ Y) {G : Type} (σ : G → (Y ⟶ Y)) (σ' : G → (Y' ⟶ Y'))
    (hσ : ∀ a, σ' a ≫ e.hom = e.hom ≫ σ a) (h : IsQuotientOnSections q σ) : IsQuotientOnSections (e.hom ≫ q) σ' where
  inv a := by rw [← Category.assoc, hσ a, Category.assoc, h.inv a]
  inj V := fun x y hxy => h.inj V ((ConcreteCategory.bijective_of_isIso (e.hom.app (q ⁻¹ᵁ V))).1 (by exact hxy))
  desc V s hs := by
    obtain ⟨s₀, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app (q ⁻¹ᵁ V))).2 s
    have hs₀ : ∀ a, (σ a).appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, h.inv a]) s₀ = s₀ := by
      intro a
      have h3 : e.hom ⁻¹ᵁ (q ⁻¹ᵁ V) ≤ e.hom ⁻¹ᵁ (q ⁻¹ᵁ V) := le_rfl
      have hW : e.hom ⁻¹ᵁ (q ⁻¹ᵁ V) ≤ σ' a ⁻¹ᵁ (e.hom ⁻¹ᵁ (q ⁻¹ᵁ V)) := by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Category.assoc, hσ a, Category.assoc,
          h.inv a]
      have h2 : q ⁻¹ᵁ V ≤ σ a ⁻¹ᵁ (q ⁻¹ᵁ V) := by rw [← Scheme.Hom.comp_preimage, h.inv a]
      have hA : e.hom.appLE (q ⁻¹ᵁ V) (e.hom ⁻¹ᵁ (q ⁻¹ᵁ V)) h3 ≫ (σ' a).appLE _ _ hW =
          (σ a).appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) h2 ≫ e.hom.appLE (q ⁻¹ᵁ V) (e.hom ⁻¹ᵁ (q ⁻¹ᵁ V)) h3 := by
        rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        exact appLE_eq_of_eq _ _ (hσ a) _ _ _ _
      have hB := congrArg (fun φ => φ s₀) hA
      simp only [ConcreteCategory.comp_apply] at hB
      have hs' : (σ' a).appLE _ _ hW (e.hom.appLE (q ⁻¹ᵁ V) (e.hom ⁻¹ᵁ (q ⁻¹ᵁ V)) h3 s₀) =
          e.hom.appLE (q ⁻¹ᵁ V) (e.hom ⁻¹ᵁ (q ⁻¹ᵁ V)) h3 s₀ := by
        rw [← Scheme.Hom.app_eq_appLE]; exact hs a
      apply (ConcreteCategory.bijective_of_isIso (e.hom.app (q ⁻¹ᵁ V))).1
      rw [Scheme.Hom.app_eq_appLE]
      exact hB.symm.trans hs'
    obtain ⟨t, ht⟩ := h.desc V s₀ hs₀
    exact ⟨t, by rw [← ht]; rfl⟩


variable (M : Model T E₀ K ψ) (sK : T.sm K) [hq : Fact QcR] [hfl : Fact NormalisationFlatNormal] [hs : Fact NormalisationSwap] [hr : Fact ConjugatorCorrespondence]

theorem t_congr' (g g' : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (a : T.sm J') (b : T.sm J) (e e')
    (hg : g = g') : T.t g J' J a b e = T.t g' J' J a b e' := by subst hg; rfl

theorem t_cancel (a : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s' : T.sm J') (s : T.sm J) (ha : a ∈ J) (le : J' ≤ J)
    (hσ : ∀ b ∈ J', a⁻¹ * b * a ∈ J') (h1 : ∀ b ∈ J', (1 : UnitarySimilitudeGroupType B C)⁻¹ * b * 1 ∈ J) :
    T.t a J' J' s' s' hσ ≫ T.t 1 J' J s' s h1 = T.t 1 J' J s' s h1 := by
  have hA1 : ∀ x ∈ J', (a * 1)⁻¹ * x * (a * 1) ∈ J := fun x hx => le (by rw [mul_one]; exact hσ x hx)
  have hAJ : ∀ x ∈ J, a⁻¹ * x * a ∈ J := fun x hx => J.mul_mem (J.mul_mem (J.inv_mem ha) hx) ha
  have h1a : ∀ x ∈ J', (1 * a)⁻¹ * x * (1 * a) ∈ J := fun x hx => by rw [one_mul]; exact le (hσ x hx)
  rw [T.t_comp a 1 J' J' J s' s' s hσ h1 hA1, t_congr' (a * 1) (1 * a) J' J s' s hA1 h1a (by rw [mul_one, one_mul]),
    ← T.t_comp 1 a J' J J s' s s h1 hAJ h1a, T.t_mem a J s hAJ ha, Category.comp_id]

def psi (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s' : T.sm J') (s : T.sm J) (h : ∀ a ∈ J', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ J)
    (hJ : Ok T K J) : LevelNormalisation M sK J' ≅ (tb M sK 1 J' J s' s h hJ.2).normalization :=
  eqToIso (Zg_eq_Nm_of_ok M sK (admissibleLevel_of_conj s' h hJ)) ≪≫
    asIso (phi M sK J' (gR K J') (1 * gR K J) s' (conjugatesInto_chosen_conjugator (admissibleLevel_of_conj s' h hJ).2) (conjugatesInto_mul h (conjugatesInto_chosen_conjugator hJ.2))
      (tb M sK 1 J' J s' s h hJ.2) (tb_eq_rho_mul M sK 1 J' J s' s h hJ.2))

theorem psi_j (J' J s' s h hJ) : genericFibreInclusion M sK J' ≫ (psi M sK J' J s' s h hJ).hom =
    (tb M sK 1 J' J s' s h hJ.2).toNormalization := by
  rw [jz_eq_toNormalization_of_ok M sK (admissibleLevel_of_conj s' h hJ)]; simp [psi, phi_spec]

theorem τz_one (J' J s' s h) (hJ : Ok T K J) : τz M sK 1 J' J s' s h = (psi M sK J' J s' s h hJ).hom ≫
    (tb M sK 1 J' J s' s h hJ.2).normalizationDesc
      (T.t 1 J' J s' s h ≫ (rho M sK J _ s (conjugatesInto_chosen_conjugator hJ.2)).toNormalization)
      (rho M sK J _ s (conjugatesInto_chosen_conjugator hJ.2)).fromNormalization
      (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]; rfl) ≫
    eqToHom (Zg_eq_Nm_of_ok M sK hJ).symm := by
  unfold τz; rw [dif_pos hJ]; simp [psi]

variable [hni : Fact NormInv] [hgal : Fact GalGen]

theorem isQuotientOnSections_transition (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s' : T.sm J') (s : T.sm J) (le : J' ≤ J)
    (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J') (hex : ∃ g : UnitarySimilitudeGroupType B C, ∀ a ∈ J, g⁻¹ * a * g ∈ K) :
    IsQuotientOnSections (τz M sK 1 J' J s' s (fun a ha => by simpa using le ha))
      (fun a : J => τz M sK a J' J' s' s' (fun b hb => by simpa using nm a⁻¹ (J.inv_mem a.2) b hb)) := by
  have hJ : Ok T K J := ⟨s, hex⟩
  have h1 : ∀ a ∈ J', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ J := fun a ha => by simpa using le ha
  have hJ' : Ok T K J' := admissibleLevel_of_conj s' h1 hJ
  have hσ : ∀ a : J, ∀ b ∈ J', (a : UnitarySimilitudeGroupType B C)⁻¹ * b * a ∈ J' := fun a b hb => by
    simpa using nm (a : UnitarySimilitudeGroupType B C)⁻¹ (J.inv_mem a.2) b hb
  have hpj := psi_j M sK J' J s' s h1 hJ
  let ν : J → ((tb M sK 1 J' J s' s h1 hJ.2).normalization ⟶ (tb M sK 1 J' J s' s h1 hJ.2).normalization) :=
    fun a => (psi M sK J' J s' s h1 hJ).inv ≫ τz M sK a J' J' s' s' (hσ a) ≫ (psi M sK J' J s' s h1 hJ).hom
  have e1 : ∀ a : J, T.t a J' J' s' s' (hσ a) ≫ tb M sK 1 J' J s' s h1 hJ.2 = tb M sK 1 J' J s' s h1 hJ.2 := by
    intro a
    unfold tb
    rw [← Category.assoc, t_cancel (a : UnitarySimilitudeGroupType B C) J' J s' s a.2 le (hσ a) h1]
  have hN := hni.out M.X (T.S J) (T.S J') (rho M sK J (gR K J) s (conjugatesInto_chosen_conjugator hJ.2)) (T.t 1 J' J s' s h1) J
    (fun a : J => T.t a J' J' s' s' (hσ a)) ν
    ((tb M sK 1 J' J s' s h1 hJ.2).normalizationDesc
      (T.t 1 J' J s' s h1 ≫ (rho M sK J _ s (conjugatesInto_chosen_conjugator hJ.2)).toNormalization)
      (rho M sK J _ s (conjugatesInto_chosen_conjugator hJ.2)).fromNormalization
      (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]; rfl))
    (hgal.out k B N C I T J' J s' s le nm)
    (fun a => by
      show (tb M sK 1 J' J s' s h1 hJ.2).toNormalization ≫ ν a = T.t a J' J' s' s' (hσ a) ≫
        (tb M sK 1 J' J s' s h1 hJ.2).toNormalization
      simp only [ν]
      rw [← hpj, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, τz_j, Category.assoc, hpj])
    (fun a => by
      show ν a ≫ (tb M sK 1 J' J s' s h1 hJ.2).fromNormalization = (tb M sK 1 J' J s' s h1 hJ.2).fromNormalization
      have hc : τz M sK a J' J' s' s' (hσ a) ≫ (psi M sK J' J s' s h1 hJ).hom ≫
          (tb M sK 1 J' J s' s h1 hJ.2).fromNormalization =
          (psi M sK J' J s' s h1 hJ).hom ≫ (tb M sK 1 J' J s' s h1 hJ.2).fromNormalization := by
        haveI := sepX M
        apply levelNormalisation_hom_ext M sK hJ'
        rw [← Category.assoc, τz_j, Category.assoc, ← Category.assoc (genericFibreInclusion M sK J'), hpj,
          Scheme.Hom.toNormalization_fromNormalization, e1]
      simp only [ν, Category.assoc, hc, Iso.inv_hom_id_assoc])
    (Scheme.Hom.toNormalization_normalizationDesc _ _ _ _)
    (Scheme.Hom.normalizationDesc_comp _ _ _ _)
  rw [τz_one M sK J' J s' s _ hJ]
  exact isQuotientOnSections_iso_comp _ (psi M sK J' J s' s h1 hJ) ν _ (fun a => by simp [ν]) (isQuotientOnSections_comp_iso _ _ _ hN)

end SmallLevelTransitions
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

open SmallLevelTransitions in
theorem smallEx : SmallEx := by
  intro hSw hRo hQc hFin hGen hFl hSelf _ hNI hGal k E₀ _ _ B _ _ _ _ N _ C I T K w ψ M sK
  haveI : Fact QcR := ⟨hQc⟩
  haveI : Fact NormalisationSwap := ⟨hSw⟩
  haveI : Fact ConjugatorCorrespondence := ⟨hRo⟩
  haveI : Fact NormalisationInCoverFinite := ⟨hFin⟩
  haveI : Fact NormalisationGenericFibre := ⟨hGen⟩
  haveI : Fact NormalisationFlatNormal := ⟨hFl⟩
  haveI : Fact NormalisationInGenericFibreSelf := ⟨hSelf⟩
  haveI : Fact NormInv := ⟨hNI⟩
  haveI : Fact GalGen := ⟨hGal⟩
  exact ⟨{
    Z := LevelNormalisation M sK
    j := genericFibreInclusion M sK
    p := pz M sK
    p_j := fun J g s _ e => jz_comp_pz M sK J g s e
    p_K := fun J g c s e e' hc => pz_mul_of_mem M sK J g c s e e' hc
    fin := fun J g s e => isFinite_normalisation_proj M sK J g s e
    flat := fun J g s e => flat_normalisation_structure_map M sK J g s e
    red := fun J s hex => isReduced_levelNormalisation M sK ⟨s, hex⟩
    norm := fun J g s e => normW_normalisation_structure_map M sK J g s e
    pb := fun J g s e => pbZ M sK J g s e
    τ := τz M sK
    τ_j := fun g J' J s₁ s₂ h => τz_j M sK g J' J s₁ s₂ h
    τ_p := fun g J' J s₁ s₂ h g₀ e e' => τz_p M sK g J' J s₁ s₂ h g₀ e e'
    τ_fin := fun g J' J s₁ s₂ h hex => τz_fin M sK g J' J s₁ s₂ h hex
    τ_comp := fun g h J'' J' J s₀ s₁ s₂ h₃ h₄ h₅ => τz_comp M sK g h J'' J' J s₀ s₁ s₂ h₃ h₄ h₅
    τ_mem := fun g J s h hg => τz_mem M sK g J s h hg
    inv := fun J' J s' s le nm hex => isQuotientOnSections_transition M sK J' J s' s le nm hex
    e := eZ M sK
    e_j := jz_comp_eZ_hom M sK
    e_p := fun s r => pz_one_eq_eZ_hom M sK s r }⟩

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace TransitionFiniteEtale
set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {C : AdConj k}

theorem mulLCont (a : TensorProduct k (Ad k) B) : Continuous (fun x : TensorProduct k (Ad k) B => a * x) := by
  have : IsModuleTopology (Ad k) (TensorProduct k (Ad k) B) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd (Ad k) (TensorProduct k (Ad k) B)
  have := IsModuleTopology.toContinuousSMul (Ad k) (TensorProduct k (Ad k) B)
  exact IsModuleTopology.continuous_of_linearMap (LinearMap.mulLeft (Ad k) a)

theorem mulRCont (a : TensorProduct k (Ad k) B) : Continuous (fun x : TensorProduct k (Ad k) B => x * a) := by
  have : IsModuleTopology (Ad k) (TensorProduct k (Ad k) B) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd (Ad k) (TensorProduct k (Ad k) B)
  have := IsModuleTopology.toContinuousSMul (Ad k) (TensorProduct k (Ad k) B)
  exact IsModuleTopology.continuous_of_linearMap (LinearMap.mulRight (Ad k) a)

theorem continuous_mul_left_unitarySimilitude (a : UnitarySimilitudeGroupType B C) : Continuous (fun x : UnitarySimilitudeGroupType B C => a * x) := by
  have hv : Continuous (fun x : UnitarySimilitudeGroupType B C => ((x : UnitaryTraceComparison.FiniteAdelicUnits k B) : TensorProduct k (Ad k) B)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hi : Continuous (fun x : UnitarySimilitudeGroupType B C => (((x : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B) : TensorProduct k (Ad k) B)) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (mulLCont _).comp hv
  · have := (mulRCont ((((a : UnitaryTraceComparison.FiniteAdelicUnits k B))⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B) : TensorProduct k (Ad k) B)).comp hi
    refine this.congr fun x => ?_
    simp [_root_.mul_inv_rev]

theorem cosFin {L K₁ : Subgroup (UnitarySimilitudeGroupType B C)} (hL : IsOpen (L : Set (UnitarySimilitudeGroupType B C))) (hK : IsCompact (K₁ : Set (UnitarySimilitudeGroupType B C))) :
    ∃ t : Finset (UnitarySimilitudeGroupType B C), ∀ a ∈ K₁, ∃ c ∈ t, c⁻¹ * a ∈ L := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c : UnitarySimilitudeGroupType B C => (fun x => c⁻¹ * x) ⁻¹' (L : Set (UnitarySimilitudeGroupType B C)))
    (fun c => hL.preimage (continuous_mul_left_unitarySimilitude c⁻¹)) (fun a _ => Set.mem_iUnion.2 ⟨a, by simp [L.one_mem]⟩)
  refine ⟨t, fun a ha => ?_⟩
  have h := ht ha
  simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at h
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h⟩
end TransitionFiniteEtale
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

abbrev ConjugatesIntoSubgroup (K J : Subgroup (UnitarySimilitudeGroupType B C)) (g : UnitarySimilitudeGroupType B C) : Prop := ∀ a ∈ J, g⁻¹ * a * g ∈ K
abbrev NormalisesSubgroup₄ (J L : Subgroup (UnitarySimilitudeGroupType B C)) : Prop := ∀ a ∈ J, ∀ b ∈ L, a * b * a⁻¹ ∈ L

theorem nmC {J L : Subgroup (UnitarySimilitudeGroupType B C)} (h : NormalisesSubgroup₄ J L) (a : UnitarySimilitudeGroupType B C) (ha : a ∈ J) : ∀ b ∈ L, a⁻¹ * b * a ∈ L :=
  fun b hb => by simpa using h a⁻¹ (J.inv_mem ha) b hb

theorem conj_le_of_le {K J L : Subgroup (UnitarySimilitudeGroupType B C)} {g : UnitarySimilitudeGroupType B C} (h : ConjugatesIntoSubgroup K J g) (le : L ≤ J) : ConjugatesIntoSubgroup K L g := fun a ha => h a (le ha)

def sg (S : SmallT M) (L G : Subgroup (UnitarySimilitudeGroupType B C)) (sL : T.sm L) (nm : NormalisesSubgroup₄ G L) (a : G) : S.Z L ⟶ S.Z L :=
  S.τ a L L sL sL (nmC nm a a.2)

theorem pCg (S : SmallT M) (L : Subgroup (UnitarySimilitudeGroupType B C)) (g₁ g₂ : UnitarySimilitudeGroupType B C) (s : T.sm L) (e₁ : ConjugatesIntoSubgroup K L g₁) (e₂ : ConjugatesIntoSubgroup K L g₂)
    (h : g₁ = g₂) : S.p L g₁ s e₁ = S.p L g₂ s e₂ := by subst h; rfl

theorem τCg (S : SmallT M) (g₁ g₂ : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s₁ : T.sm J') (s₂ : T.sm J) (e₁ : ConjugatesIntoSubgroup J J' g₁)
    (e₂ : ConjugatesIntoSubgroup J J' g₂) (h : g₁ = g₂) : S.τ g₁ J' J s₁ s₂ e₁ = S.τ g₂ J' J s₁ s₂ e₂ := by subst h; rfl

theorem finite_range_level_action (S : SmallT M) (L G K₁ : Subgroup (UnitarySimilitudeGroupType B C)) (sL : T.sm L) (s₁ : T.sm K₁) (le : G ≤ K₁) (hLG : L ≤ G)
    (nm : NormalisesSubgroup₄ G L) : (Set.range (sg S L G sL nm)).Finite := by
  obtain ⟨t, ht⟩ := TransitionFiniteEtale.cosFin (T.small_isOpen_isCompact L sL).1 (T.small_isOpen_isCompact K₁ s₁).2
  have key : ∀ a b : G, (a : UnitarySimilitudeGroupType B C)⁻¹ * b ∈ L → sg S L G sL nm a = sg S L G sL nm b := by
    intro a b hab
    have hb : (a : UnitarySimilitudeGroupType B C) * ((a : UnitarySimilitudeGroupType B C)⁻¹ * b) = b := by group
    have h4 : ∀ x ∈ L, ((a : UnitarySimilitudeGroupType B C)⁻¹ * b)⁻¹ * x * ((a : UnitarySimilitudeGroupType B C)⁻¹ * b) ∈ L :=
      fun x hx => L.mul_mem (L.mul_mem (L.inv_mem hab) hx) hab
    have h5 : ∀ x ∈ L, ((a : UnitarySimilitudeGroupType B C) * ((a : UnitarySimilitudeGroupType B C)⁻¹ * b))⁻¹ * x * ((a : UnitarySimilitudeGroupType B C) * ((a : UnitarySimilitudeGroupType B C)⁻¹ * b)) ∈ L :=
      fun x hx => by rw [hb]; exact nmC nm b b.2 x hx
    have e := S.τ_comp (a : UnitarySimilitudeGroupType B C) ((a : UnitarySimilitudeGroupType B C)⁻¹ * b) L L L sL sL sL (nmC nm a a.2) h4 h5
    rw [S.τ_mem _ L sL _ hab, Category.comp_id] at e
    simp only [sg]
    exact e.trans (τCg S _ _ L L sL sL h5 _ hb)
  refine (t.image (fun c => if h : ∃ a' : G, c⁻¹ * (a' : UnitarySimilitudeGroupType B C) ∈ L then sg S L G sL nm (Classical.choose h)
    else sg S L G sL nm 1)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hca⟩ := ht a (le a.2)
  have h : ∃ a' : G, c⁻¹ * (a' : UnitarySimilitudeGroupType B C) ∈ L := ⟨a, hca⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, hc, ?_⟩)
  simp only [dif_pos h]
  apply key
  have hs := Classical.choose_spec h
  have e : ((Classical.choose h : G) : UnitarySimilitudeGroupType B C)⁻¹ * a = (c⁻¹ * ((Classical.choose h : G) : UnitarySimilitudeGroupType B C))⁻¹ * (c⁻¹ * a) := by
    group
  rw [e]; exact L.mul_mem (L.inv_mem hs) hca

theorem act_level_action (S : SmallT M) (sK : T.sm K) (L G : Subgroup (UnitarySimilitudeGroupType B C)) (sL : T.sm L) (nm : NormalisesSubgroup₄ G L) (hLG : L ≤ G)
    (g : UnitarySimilitudeGroupType B C) (r : ConjugatesIntoSubgroup K G g) : Act (S.p L g sL (conj_le_of_le r hLG)) G (sg S L G sL nm) where
  ovr a := by
    have e' : ConjugatesIntoSubgroup K L (a.1 * g) := fun b hb => by
      have := r _ (G.mul_mem (G.mul_mem (G.inv_mem a.2) (hLG hb)) a.2)
      simp only [_root_.mul_inv_rev, mul_assoc] at this ⊢; exact this
    have e₂ : ConjugatesIntoSubgroup K L (g * (g⁻¹ * a.1 * g)) := by
      simpa only [show g * (g⁻¹ * a.1 * g) = a.1 * g by group] using e'
    exact (S.τ_p _ _ _ _ _ _ g _ e').trans ((pCg S L _ _ sL e' e₂ (by group)).trans
      (S.p_K L g _ sL _ _ (r a a.2)))
  one := by simp only [sg]; exact S.τ_mem 1 L sL _ (L.one_mem)
  mul a b := by simp only [sg]; exact (S.τ_comp a b L L L sL sL sL _ _ _).symm
  fin := by
    refine finite_range_level_action S L G (K.map (MulAut.conj g).toMonoidHom) sL (T.sm_conj K g sK) (fun a ha => ?_) hLG nm
    exact ⟨g⁻¹ * a * g, r a ha, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem quotient_universal_property (hC : QuotCat) (hF : QuotFin) (hO : QuotOrb) {X Y Q : SmallScheme₃} (h : Y ⟶ X) (q : Y ⟶ Q) (p : Q ⟶ X) {G : Type}
    [Group G] (σ : G → (Y ⟶ Y)) (ha : Act h G σ) (hp : IsAffineHom p) (hq : q ≫ p = h) (hi : IsQuotientOnSections q σ) (hf : IsFinite h)
    (hX : IsLocallyNoetherian X) : (∀ (W : SmallScheme₃) (f₁ : Y ⟶ W), (∀ a, σ a ≫ f₁ = f₁) → ∃! d : Q ⟶ W, q ≫ d = f₁) ∧
      ∀ (W : SmallScheme₃) (u v : Q ⟶ W), q ≫ u = q ≫ v → u = v := by
  obtain ⟨_, hint, hsurj⟩ := hF X Y Q h q p G σ ha hp hq hi hf hX
  have horb := (hO X Y Q h q p G σ ha hp hq hi inferInstance (AlgebraicClosure ℚ)).2.2
  have c1 := fun W f₁ hf₁ => hC Y Q q G σ hi hint hsurj horb W f₁ hf₁
  refine ⟨c1, fun W u v huv => ?_⟩
  have inv : ∀ a, σ a ≫ q ≫ u = q ≫ u := fun a => by rw [← Category.assoc, hi.inv a]
  exact (c1 W (q ≫ u) inv).unique rfl huv.symm

structure Dat (M : Model T E₀ K ψ) (S : SmallT M) : Type 1 where
  L : Subgroup (UnitarySimilitudeGroupType B C)
  g : UnitarySimilitudeGroupType B C
  Q : SmallScheme₃
  q : S.Z L ⟶ Q
  p : Q ⟶ M.X

structure Base (S : SmallT M) (d : Dat M S) : Prop where
  sL : T.sm d.L
  rL : ConjugatesIntoSubgroup K d.L d.g
  compEqTransition : d.q ≫ d.p = S.p d.L d.g sL rL

structure Good (S : SmallT M) (J : Subgroup (UnitarySimilitudeGroupType B C)) (d : Dat M S) : Prop where
  sL : T.sm d.L
  le : d.L ≤ J
  nm : NormalisesSubgroup₄ J d.L
  rt : ConjugatesIntoSubgroup K J d.g
  aff : IsAffineHom d.p
  compEqTransitionOfLe : d.q ≫ d.p = S.p d.L d.g sL (conj_le_of_le rt le)
  inv : IsQuotientOnSections d.q (sg S d.L J sL nm)

theorem Good.base {S : SmallT M} {J : Subgroup (UnitarySimilitudeGroupType B C)} {d : Dat M S} (h : Good S J d) : Base S d := ⟨h.sL, _, h.compEqTransitionOfLe⟩

theorem goodEx (S : SmallT M) (sK : T.sm K) (hE : QuotEx) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) :
    ∃ d : Dat M S, Good S J d := by
  obtain ⟨hop, -, g, r⟩ := hJ
  obtain ⟨L, hL, sL, nmK⟩ := T.small_cofinal _ J (T.sm_conj K g sK) hop
  have leK : J ≤ K.map (MulAut.conj g).toMonoidHom := fun a ha =>
    ⟨g⁻¹ * a * g, r a ha, by simp [MulAut.conj_apply, mul_assoc]⟩
  have le : L ≤ J := hL.trans inf_le_right
  have nm : NormalisesSubgroup₄ J L := fun a ha b hb => nmK a (leK ha) b hb
  have := S.fin L g sL (conj_le_of_le r le)
  obtain ⟨Q, q, p, hp, hq, hi⟩ := hE M.X (S.Z L) _ J (sg S L J sL nm) (act_level_action S sK L J sL nm le g r) inferInstance
  exact ⟨⟨L, g, Q, q, p⟩, sL, le, nm, r, hp, hq, hi⟩

def dat (S : SmallT M) (sK : T.sm K) (hE : QuotEx) (J : Subgroup (UnitarySimilitudeGroupType B C)) : Dat M S :=
  if h : IsOpenCompactConjugateInto K J then Classical.choose (goodEx S sK hE J h)
  else ⟨K, 1, S.Z K, 𝟙 _, S.p K 1 sK (fun a ha => by simpa using ha)⟩

theorem good_quotient_datum (S : SmallT M) (sK : T.sm K) (hE : QuotEx) (J : Subgroup (UnitarySimilitudeGroupType B C)) (h : IsOpenCompactConjugateInto K J) :
    Good S J (dat S sK hE J) := by
  rw [dat, dif_pos h]; exact Classical.choose_spec (goodEx S sK hE J h)

theorem base_quotient_datum (S : SmallT M) (sK : T.sm K) (hE : QuotEx) (J : Subgroup (UnitarySimilitudeGroupType B C)) : Base S (dat S sK hE J) := by
  by_cases h : IsOpenCompactConjugateInto K J
  · exact (good_quotient_datum S sK hE J h).base
  · rw [dat, dif_neg h]; exact ⟨sK, _, Category.id_comp _⟩

theorem structureMap_independent_of_route (hU : GenericFibreExtensionUnique) (S : SmallT M) (sK : T.sm K) (L : Subgroup (UnitarySimilitudeGroupType B C)) (sL : T.sm L) (g₁ g₂ : UnitarySimilitudeGroupType B C)
    (r₁ : ConjugatesIntoSubgroup K L g₁) (r₂ : ConjugatesIntoSubgroup K L g₂) : S.p L g₁ sL r₁ ≫ M.f = S.p L g₂ sL r₂ ≫ M.f := by
  have hj : ∀ g r, S.j L ≫ S.p L g sL r ≫ M.f = T.f L ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
    intro g r; rw [← Category.assoc, S.p_j L g sL sK r, Category.assoc, M.pb.w, ← Category.assoc, T.t_over]
  let a : Sp (LocalizedIntegers w) ⟶ Sp ℤ := spectrumMap₂ (algebraMap ℤ (LocalizedIntegers w))
  have ht : ∀ (u v : S.Z L ⟶ Sp ℤ), u = v := fun u v => specZIsTerminal.hom_ext u v
  have key := hU k w (S.Z L) (pullback a a) (T.S L) (S.p L g₁ sL r₁ ≫ M.f) (pullback.fst a a) (T.f L) (S.j L)
    (pullback.lift (S.p L g₁ sL r₁ ≫ M.f) (S.p L g₁ sL r₁ ≫ M.f) (ht _ _))
    (pullback.lift (S.p L g₁ sL r₁ ≫ M.f) (S.p L g₂ sL r₂ ≫ M.f) (ht _ _)) (S.flat L g₁ sL r₁)
    (S.red L sL ⟨g₁, r₁⟩) inferInstance (S.pb L g₁ sL r₁) (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    (by apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, hj])
  have := congrArg (· ≫ pullback.snd a a) key
  simp only [pullback.lift_snd] at this
  exact this

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

structure QuotientStepHypotheses : Prop where
  E : QuotEx
  C : QuotCat
  F : QuotFin
  O : QuotOrb
  Fl : QuotFlat
  St : QStage
  V : PtV
  PointLifting₂ : PtLift
  U : GenericFibreExtensionUnique
  D : PtDense
  Et : QuotEt

theorem xNoeth (M : Model T E₀ K ψ) : IsLocallyNoetherian M.X := by
  have : Smooth M.f := M.sp.1.smooth
  exact LocallyOfFiniteType.isLocallyNoetherian M.f

theorem appCg {Y : SmallScheme₃} {U : Y.Opens} (x y : Y ⟶ Y) (hxy : x = y) (h₁ : U ≤ x ⁻¹ᵁ U) (h₂ : U ≤ y ⁻¹ᵁ U)
    (s : Γ(Y, U)) : x.appLE U U h₁ s = y.appLE U U h₂ s := by subst hxy; rfl

theorem invRe {Y Q : SmallScheme₃} {q : Y ⟶ Q} {G G' : Type} {σ : G → (Y ⟶ Y)} {σ' : G' → (Y ⟶ Y)} (h : IsQuotientOnSections q σ)
    (e₁ : ∀ a, ∃ b, σ' a = σ b) (e₂ : ∀ b, ∃ a, σ b = σ' a) : IsQuotientOnSections q σ' where
  inv a := by obtain ⟨b, hb⟩ := e₁ a; rw [hb]; exact h.inv b
  inj := h.inj
  desc V s hs := h.desc V s fun b => by
    obtain ⟨a, ha⟩ := e₂ b
    exact (appCg _ _ ha _ _ s).trans (hs a)

theorem admEx (S : SmallT M) (sK : T.sm K) (hE : QuotEx) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J)
    (U : Subgroup (UnitarySimilitudeGroupType B C)) (hU : IsOpen (U : Set (UnitarySimilitudeGroupType B C))) :
    ∃ L, T.sm L ∧ L ≤ (dat S sK hE J).L ∧ L ≤ U ∧ NormalisesSubgroup₄ J L := by
  have G := good_quotient_datum S sK hE J hJ
  have hop : IsOpen (((dat S sK hE J).L ⊓ U : Subgroup (UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeGroupType B C)) :=
    (T.small_isOpen_isCompact _ G.sL).1.inter hU
  obtain ⟨L, hL, sL, nmK⟩ := T.small_cofinal _ _ (T.sm_conj K (dat S sK hE J).g sK) hop
  have h3 := fun x (hx : x ∈ L) => Subgroup.mem_inf.1 (Subgroup.mem_inf.1 (hL hx)).2
  refine ⟨L, sL, fun x hx => (h3 x hx).1, fun x hx => (h3 x hx).2, fun a ha b hb => nmK a ⟨_, G.rt a ha, ?_⟩ b hb⟩
  simp [MulAut.conj_apply, mul_assoc]

theorem transition_comp_quotient_universal (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (nm : NormalisesSubgroup₄ J L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) :
    (∀ (W : SmallScheme₃) (f₁ : S.Z L ⟶ W), (∀ a, sg S L J sL nm a ≫ f₁ = f₁) →
      ∃! d : (dat S sK H.E J).Q ⟶ W, S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q ≫ d = f₁) ∧
    ∀ (W : SmallScheme₃) (u v : (dat S sK H.E J).Q ⟶ W), S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q ≫ u =
      S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q ≫ v → u = v := by
  have G := good_quotient_datum S sK H.E J hJ
  have le' : L ≤ J := le.trans G.le
  have hq : (S.τ 1 L _ sL G.sL t1 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p = S.p L _ sL (conj_le_of_le G.rt le') := by
    rw [Category.assoc, G.compEqTransitionOfLe, S.τ_p _ _ _ _ _ _ _ _ (by simpa using conj_le_of_le G.rt le')]
    exact pCg S L _ _ sL _ _ (one_mul _)
  have inv1 : IsQuotientOnSections (S.τ 1 L _ sL G.sL t1) (fun a : (dat S sK H.E J).L.subgroupOf J => sg S L J sL nm a) := by
    refine invRe (S.inv L _ sL G.sL le (fun a ha b hb => nm a (G.le ha) b hb) ⟨_, conj_le_of_le G.rt G.le⟩) ?_ ?_
    · intro a; exact ⟨⟨a.1.1, a.2⟩, rfl⟩
    · intro b; exact ⟨⟨⟨b.1, G.le b.2⟩, b.2⟩, rfl⟩
  have comm : ∀ a, sg S L J sL nm a ≫ S.τ 1 L _ sL G.sL t1 = S.τ 1 L _ sL G.sL t1 ≫ sg S _ J G.sL G.nm a := by
    intro a
    have p1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (a.1 * 1) := fun b hb => by simpa using le (nmC nm a a.2 b hb)
    have p2 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (1 * a.1) := fun b hb => by simpa using le (nmC nm a a.2 b hb)
    exact (S.τ_comp _ _ _ _ _ _ _ _ _ _ p1).trans ((τCg S _ _ _ _ _ _ _ _ (by group)).trans
      (S.τ_comp _ _ _ _ _ _ _ _ _ _ p2).symm)
  have act := act_level_action S sK L J sL nm le' _ G.rt
  have hi := H.St (S.Z L) (S.Z _) _ (S.τ 1 L _ sL G.sL t1) (dat S sK H.E J).q J ((dat S sK H.E J).L.subgroupOf J)
    (sg S L J sL nm) (sg S _ J G.sL G.nm) inv1 comm G.inv
  have := S.fin L _ sL (conj_le_of_le G.rt le')
  have hq' := quotient_universal_property H.C H.F H.O _ _ _ (sg S L J sL nm) act G.aff hq hi inferInstance (xNoeth M)
  simpa only [Category.assoc] using hq'

theorem small_transition_universal (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (L₃ L₂ : Subgroup (UnitarySimilitudeGroupType B C)) (s₃ : T.sm L₃) (s₂ : T.sm L₂)
    (le : L₃ ≤ L₂) (nm : NormalisesSubgroup₄ L₂ L₃) (g : UnitarySimilitudeGroupType B C) (r : ConjugatesIntoSubgroup K L₂ g) (t1 : ConjugatesIntoSubgroup L₂ L₃ 1) :
    (∀ (W : SmallScheme₃) (f₁ : S.Z L₃ ⟶ W), (∀ a, sg S L₃ L₂ s₃ nm a ≫ f₁ = f₁) →
      ∃! d : S.Z L₂ ⟶ W, S.τ 1 L₃ L₂ s₃ s₂ t1 ≫ d = f₁) ∧
    ∀ (W : SmallScheme₃) (u v : S.Z L₂ ⟶ W), S.τ 1 L₃ L₂ s₃ s₂ t1 ≫ u = S.τ 1 L₃ L₂ s₃ s₂ t1 ≫ v → u = v := by
  have hq : S.τ 1 L₃ L₂ s₃ s₂ t1 ≫ S.p L₂ g s₂ r = S.p L₃ g s₃ (conj_le_of_le r le) :=
    (S.τ_p _ _ _ _ _ _ _ _ (by simpa using conj_le_of_le r le)).trans (pCg S L₃ _ _ s₃ _ _ (one_mul _))
  have := S.fin L₂ g s₂ r
  have := S.fin L₃ g s₃ (conj_le_of_le r le)
  exact quotient_universal_property H.C H.F H.O _ _ _ (sg S L₃ L₂ s₃ nm) (act_level_action S sK L₃ L₂ s₃ nm le g r) inferInstance hq
    (S.inv L₃ L₂ s₃ s₂ le nm ⟨g, r⟩) inferInstance (xNoeth M)

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

def Spc (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J)
    (d : (dat S sK H.E J').Q ⟶ (dat S sK H.E J).Q) : Prop :=
  ∀ L (sL : T.sm L), L ≤ (dat S sK H.E J').L → NormalisesSubgroup₄ J' L → ∀ (hg : ConjugatesIntoSubgroup (dat S sK H.E J).L L g)
    (t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1),
    S.τ 1 L _ sL (good_quotient_datum S sK H.E J' h₁).sL t1 ≫ (dat S sK H.E J').q ≫ d =
      S.τ g L _ sL (good_quotient_datum S sK H.E J h₂).sL hg ≫ (dat S sK H.E J).q

theorem psiInv (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₂ : IsOpenCompactConjugateInto K J)
    (h₃ : ConjugatesIntoSubgroup J J' g) (L : Subgroup (UnitarySimilitudeGroupType B C)) (sL : T.sm L) (nm : NormalisesSubgroup₄ J' L) (hg : ConjugatesIntoSubgroup (dat S sK H.E J).L L g) (a : J') :
    sg S L J' sL nm a ≫ S.τ g L _ sL (good_quotient_datum S sK H.E J h₂).sL hg ≫ (dat S sK H.E J).q =
      S.τ g L _ sL (good_quotient_datum S sK H.E J h₂).sL hg ≫ (dat S sK H.E J).q := by
  have G := good_quotient_datum S sK H.E J h₂
  have c2 : g⁻¹ * a.1 * g ∈ J := h₃ a a.2
  have p1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (a.1 * g) := fun b hb => by
    have := hg _ (nmC nm a a.2 b hb); simpa [_root_.mul_inv_rev, mul_assoc] using this
  have p2 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (g * (g⁻¹ * a.1 * g)) := by
    simpa only [show g * (g⁻¹ * a.1 * g) = a.1 * g by group] using p1
  rw [← Category.assoc, sg, S.τ_comp _ _ _ _ _ _ _ _ _ _ p1, τCg S _ _ _ _ _ _ p1 p2 (by group),
    ← S.τ_comp _ _ _ _ _ _ _ _ hg (nmC G.nm _ c2) p2, Category.assoc]
  congr 1
  exact G.inv.inv ⟨_, c2⟩

theorem exists_admissible_small_level (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J')
    (h₂ : IsOpenCompactConjugateInto K J) (U : Subgroup (UnitarySimilitudeGroupType B C)) (hU : IsOpen (U : Set (UnitarySimilitudeGroupType B C))) :
    ∃ L, T.sm L ∧ L ≤ (dat S sK H.E J').L ∧ L ≤ U ∧ NormalisesSubgroup₄ J' L ∧ ConjugatesIntoSubgroup (dat S sK H.E J).L L g := by
  have G := good_quotient_datum S sK H.E J h₂
  have hV : IsOpen (((dat S sK H.E J).L.map (MulAut.conj g).toMonoidHom ⊓ U : Subgroup (UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeGroupType B C)) :=
    (T.small_isOpen_isCompact _ (T.sm_conj _ g G.sL)).1.inter hU
  obtain ⟨L, sL, le, lU, nm⟩ := admEx S sK H.E J' h₁ _ hV
  refine ⟨L, sL, le, fun x hx => (Subgroup.mem_inf.1 (lU hx)).2, nm, fun b hb => ?_⟩
  obtain ⟨x, hx, e⟩ := (Subgroup.mem_inf.1 (lU hb)).1
  subst e; simpa [MulAut.conj_apply, mul_assoc] using hx

theorem tauEx (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J')
    (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) : ∃ d, Spc H S sK g J' J h₁ h₂ d := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  obtain ⟨L₀, s₀, le₀, -, nm₀, hg₀⟩ := exists_admissible_small_level H S sK g J' J h₁ h₂ ⊤ isOpen_univ
  have t₀ : ConjugatesIntoSubgroup (dat S sK H.E J').L L₀ 1 := fun b hb => by simpa using le₀ hb
  obtain ⟨d, hd, -⟩ := (transition_comp_quotient_universal H S sK J' h₁ L₀ s₀ le₀ nm₀ t₀).1 _ _ (psiInv H S sK g J' J h₂ h₃ L₀ s₀ nm₀ hg₀)
  refine ⟨d, fun L sL le nm hg t1 => ?_⟩
  have hop : IsOpen ((L ⊓ L₀ : Subgroup (UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeGroupType B C)) := (T.small_isOpen_isCompact _ sL).1.inter (T.small_isOpen_isCompact _ s₀).1
  obtain ⟨L₃, s₃, -, l3, nm₃⟩ := admEx S sK H.E J' h₁ _ hop
  have l3L : L₃ ≤ L := fun x hx => (Subgroup.mem_inf.1 (l3 hx)).1
  have l30 : L₃ ≤ L₀ := fun x hx => (Subgroup.mem_inf.1 (l3 hx)).2
  have leJ : L ≤ J' := le.trans G'.le
  have u1 : ConjugatesIntoSubgroup L L₃ 1 := fun b hb => by simpa using l3L hb
  have u0 : ConjugatesIntoSubgroup L₀ L₃ 1 := fun b hb => by simpa using l30 hb
  have w1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L₃ (1 * 1) := fun b hb => by simpa using le (l3L hb)
  have w2 : ConjugatesIntoSubgroup (dat S sK H.E J).L L₃ (1 * g) := fun b hb => by simpa using hg b (l3L hb)
  refine (small_transition_universal H S sK L₃ L s₃ sL l3L (fun a ha b hb => nm₃ a (leJ ha) b hb) _ (conj_le_of_le G'.rt leJ) u1).2 _ _ _ ?_
  calc S.τ 1 L₃ L s₃ sL u1 ≫ S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q ≫ d
      = S.τ (1 * 1) L₃ _ s₃ G'.sL w1 ≫ (dat S sK H.E J').q ≫ d := by
        rw [← Category.assoc (S.τ 1 L₃ L s₃ sL u1), S.τ_comp _ _ _ _ _ _ _ _ _ _ w1]
    _ = S.τ 1 L₃ L₀ s₃ s₀ u0 ≫ S.τ 1 L₀ _ s₀ G'.sL t₀ ≫ (dat S sK H.E J').q ≫ d := by
        rw [← Category.assoc (S.τ 1 L₃ L₀ s₃ s₀ u0), S.τ_comp _ _ _ _ _ _ _ _ _ _ w1]
    _ = S.τ 1 L₃ L₀ s₃ s₀ u0 ≫ S.τ g L₀ _ s₀ G.sL hg₀ ≫ (dat S sK H.E J).q := by rw [hd]
    _ = S.τ (1 * g) L₃ _ s₃ G.sL w2 ≫ (dat S sK H.E J).q := by
        rw [← Category.assoc (S.τ 1 L₃ L₀ s₃ s₀ u0), S.τ_comp _ _ _ _ _ _ _ _ _ _ w2]
    _ = S.τ 1 L₃ L s₃ sL u1 ≫ S.τ g L _ sL G.sL hg ≫ (dat S sK H.E J).q := by
        rw [← Category.assoc (S.τ 1 L₃ L s₃ sL u1), S.τ_comp _ _ _ _ _ _ _ _ _ _ w2]

def tau (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J')
    (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) : (dat S sK H.E J').Q ⟶ (dat S sK H.E J).Q :=
  Classical.choose (tauEx H S sK g J' J h₁ h₂ h₃)

theorem tau_spec₂ (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J')
    (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) : Spc H S sK g J' J h₁ h₂ (tau H S sK g J' J h₁ h₂ h₃) :=
  Classical.choose_spec (tauEx H S sK g J' J h₁ h₂ h₃)

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

theorem flat_isReduced_normW_quotient_level (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) :
    Flat ((dat S sK H.E J).p ≫ M.f) ∧ IsReduced (dat S sK H.E J).Q ∧ IsIntegrallyClosedInGenericFibre ((dat S sK H.E J).p ≫ M.f) := by
  have G := good_quotient_datum S sK H.E J hJ
  have r := conj_le_of_le G.rt G.le
  have := S.fin _ _ G.sL r
  exact H.Fl k w M.X (S.Z _) _ M.f _ _ _ J _ (act_level_action S sK _ J G.sL G.nm G.le _ G.rt) G.aff G.compEqTransitionOfLe G.inv inferInstance
    (S.flat _ _ G.sL r) (S.red _ G.sL ⟨_, r⟩) (S.norm _ _ G.sL r)

theorem isProj_quotient_level (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) :
    IsProj ((dat S sK H.E J).p ≫ M.f) := by
  have G := good_quotient_datum S sK H.E J hJ
  have r := conj_le_of_le G.rt G.le
  have := S.fin _ _ G.sL r
  obtain ⟨hp, -, -⟩ := H.F M.X (S.Z _) _ _ _ _ J _ (act_level_action S sK _ J G.sL G.nm G.le _ G.rt) G.aff G.compEqTransitionOfLe G.inv
    inferInstance (xNoeth M)
  obtain ⟨n, i, hi, hπ⟩ := M.sp.2
  exact ⟨n, (dat S sK H.E J).p ≫ i, inferInstance, by rw [Category.assoc, hπ]⟩

theorem tauComp (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g h : UnitarySimilitudeGroupType B C) (J'' J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₀ : IsOpenCompactConjugateInto K J'')
    (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J' J'' g) (h₄ : ConjugatesIntoSubgroup J J' h) (h₅ : ConjugatesIntoSubgroup J J'' (g * h)) :
    tau H S sK g J'' J' h₀ h₁ h₃ ≫ tau H S sK h J' J h₁ h₂ h₄ = tau H S sK (g * h) J'' J h₀ h₂ h₅ := by
  have G'' := good_quotient_datum S sK H.E J'' h₀
  have G' := good_quotient_datum S sK H.E J' h₁
  obtain ⟨L₁, s₁, le₁, -, nm₁, hg₁⟩ := exists_admissible_small_level H S sK h J' J h₁ h₂ ⊤ isOpen_univ
  obtain ⟨L, sL, le, lU, nm, hg⟩ := exists_admissible_small_level H S sK g J'' J' h₀ h₁ _ (T.small_isOpen_isCompact _ (T.sm_conj _ g s₁)).1
  have gL : ConjugatesIntoSubgroup L₁ L g := fun b hb => by
    obtain ⟨x, hx, e⟩ := lU hb; subst e; simpa [MulAut.conj_apply, mul_assoc] using hx
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J'').L L 1 := fun b hb => by simpa using le hb
  have t₁ : ConjugatesIntoSubgroup (dat S sK H.E J').L L₁ 1 := fun b hb => by simpa using le₁ hb
  have hgh : ConjugatesIntoSubgroup (dat S sK H.E J).L L (g * h) := fun b hb => by
    have := hg₁ _ (gL b hb); simpa [_root_.mul_inv_rev, mul_assoc] using this
  have g1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L (g * 1) := fun b hb => by simpa using hg b hb
  apply (transition_comp_quotient_universal H S sK J'' h₀ L sL le nm t1).2
  calc S.τ 1 L _ sL G''.sL t1 ≫ (dat S sK H.E J'').q ≫ tau H S sK g J'' J' h₀ h₁ h₃ ≫ tau H S sK h J' J h₁ h₂ h₄
      = (S.τ 1 L _ sL G''.sL t1 ≫ (dat S sK H.E J'').q ≫ tau H S sK g J'' J' h₀ h₁ h₃) ≫
          tau H S sK h J' J h₁ h₂ h₄ := by simp only [Category.assoc]
    _ = (S.τ g L _ sL G'.sL hg ≫ (dat S sK H.E J').q) ≫ tau H S sK h J' J h₁ h₂ h₄ := by
        rw [tau_spec₂ H S sK g J'' J' h₀ h₁ h₃ L sL le nm hg t1]
    _ = S.τ g L L₁ sL s₁ gL ≫ (S.τ 1 L₁ _ s₁ G'.sL t₁ ≫ (dat S sK H.E J').q ≫ tau H S sK h J' J h₁ h₂ h₄) := by
        rw [τCg S g (g * 1) _ _ _ _ hg g1 (mul_one g).symm, ← S.τ_comp g 1 L L₁ _ sL s₁ G'.sL gL t₁ g1]
        simp only [Category.assoc]
    _ = S.τ g L L₁ sL s₁ gL ≫ (S.τ h L₁ _ s₁ (good_quotient_datum S sK H.E J h₂).sL hg₁ ≫ (dat S sK H.E J).q) := by
        rw [tau_spec₂ H S sK h J' J h₁ h₂ h₄ L₁ s₁ le₁ nm₁ hg₁ t₁]
    _ = S.τ (g * h) L _ sL (good_quotient_datum S sK H.E J h₂).sL hgh ≫ (dat S sK H.E J).q := by
        rw [← Category.assoc, S.τ_comp _ _ _ _ _ _ _ _ _ _ hgh]
    _ = _ := (tau_spec₂ H S sK (g * h) J'' J h₀ h₂ h₅ L sL le nm hgh t1).symm

theorem tauMem (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J)
    (h₃ : ConjugatesIntoSubgroup J J g) (hgJ : g ∈ J) : tau H S sK g J J h₁ h₁ h₃ = 𝟙 _ := by
  have G := good_quotient_datum S sK H.E J h₁
  obtain ⟨L, sL, le, -, nm, hg⟩ := exists_admissible_small_level H S sK g J J h₁ h₁ ⊤ isOpen_univ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1 := fun b hb => by simpa using le hb
  have g1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (1 * g) := fun b hb => by simpa using hg b hb
  apply (transition_comp_quotient_universal H S sK J h₁ L sL le nm t1).2
  rw [tau_spec₂ H S sK g J J h₁ h₁ h₃ L sL le nm hg t1, Category.comp_id, τCg S g (1 * g) _ _ _ _ hg g1 (one_mul g).symm,
    ← S.τ_comp _ _ _ _ _ _ _ _ t1 (nmC G.nm g hgJ) g1, Category.assoc]
  congr 1
  exact G.inv.inv ⟨g, hgJ⟩

theorem tauOver (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J')
    (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) :
    tau H S sK g J' J h₁ h₂ h₃ ≫ (dat S sK H.E J).p ≫ M.f = (dat S sK H.E J').p ≫ M.f := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  obtain ⟨L, sL, le, -, nm, hg⟩ := exists_admissible_small_level H S sK g J' J h₁ h₂ ⊤ isOpen_univ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using le hb
  have leJ : L ≤ J' := le.trans G'.le
  have r1 : ConjugatesIntoSubgroup K L (g * (dat S sK H.E J).g) := fun b hb => by
    have := G.rt _ (G.le (hg b hb)); simpa [_root_.mul_inv_rev, mul_assoc] using this
  have r2 : ConjugatesIntoSubgroup K L (1 * (dat S sK H.E J').g) := fun b hb => by simpa using G'.rt b (leJ hb)
  apply (transition_comp_quotient_universal H S sK J' h₁ L sL le nm t1).2
  calc S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q ≫ tau H S sK g J' J h₁ h₂ h₃ ≫ (dat S sK H.E J).p ≫ M.f
      = (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q ≫ tau H S sK g J' J h₁ h₂ h₃) ≫ (dat S sK H.E J).p ≫ M.f := by
        simp only [Category.assoc]
    _ = S.τ g L _ sL G.sL hg ≫ ((dat S sK H.E J).q ≫ (dat S sK H.E J).p) ≫ M.f := by
        rw [tau_spec₂ H S sK g J' J h₁ h₂ h₃ L sL le nm hg t1]; simp only [Category.assoc]
    _ = S.p L _ sL r1 ≫ M.f := by rw [G.compEqTransitionOfLe, ← Category.assoc, S.τ_p _ _ _ _ _ _ _ _ r1]
    _ = S.p L _ sL r2 ≫ M.f := structureMap_independent_of_route H.U S sK L sL _ _ r1 r2
    _ = S.τ 1 L _ sL G'.sL t1 ≫ ((dat S sK H.E J').q ≫ (dat S sK H.E J').p) ≫ M.f := by
        rw [G'.compEqTransitionOfLe, ← Category.assoc, S.τ_p _ _ _ _ _ _ _ _ r2]
    _ = _ := by simp only [Category.assoc]

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

theorem iotaEx (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    ∃ d : S.Z J ⟶ (dat S sK H.E J).Q, S.τ 1 _ J (good_quotient_datum S sK H.E J hJ).sL sJ
      (fun b hb => by simpa using (good_quotient_datum S sK H.E J hJ).le hb) ≫ d = (dat S sK H.E J).q := by
  have G := good_quotient_datum S sK H.E J hJ
  exact ((small_transition_universal H S sK _ J G.sL sJ G.le G.nm _ G.rt _).1 _ _ G.inv.inv).exists

def iota (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    S.Z J ⟶ (dat S sK H.E J).Q := Classical.choose (iotaEx H S sK J sJ hJ)

theorem kapEx (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    ∃ d : (dat S sK H.E J).Q ⟶ S.Z J, (dat S sK H.E J).q ≫ d = S.τ 1 _ J (good_quotient_datum S sK H.E J hJ).sL sJ
      (fun b hb => by simpa using (good_quotient_datum S sK H.E J hJ).le hb) := by
  have G := good_quotient_datum S sK H.E J hJ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L (dat S sK H.E J).L 1 := fun b hb => by simpa using hb
  have u1 : ConjugatesIntoSubgroup J (dat S sK H.E J).L 1 := fun b hb => by simpa using G.le hb
  obtain ⟨d, hd, -⟩ := (transition_comp_quotient_universal H S sK J hJ _ G.sL le_rfl G.nm t1).1 _ (S.τ 1 _ J G.sL sJ u1) (fun a => by
    have p1 : ConjugatesIntoSubgroup J (dat S sK H.E J).L (a.1 * 1) := fun b hb => by simpa using G.le (nmC G.nm a a.2 b hb)
    have p2 : ConjugatesIntoSubgroup J (dat S sK H.E J).L (1 * a.1) := fun b hb => by simpa using G.le (nmC G.nm a a.2 b hb)
    rw [sg, S.τ_comp _ _ _ _ _ _ _ _ _ _ p1, τCg S _ _ _ _ _ _ p1 p2 (by group),
      ← S.τ_comp _ _ _ _ _ _ _ _ u1 (nmC (fun x hx y hy => J.mul_mem (J.mul_mem hx hy) (J.inv_mem hx)) a a.2) p2,
      S.τ_mem _ _ _ _ a.2, Category.comp_id])
  refine ⟨d, ?_⟩
  rwa [S.τ_mem _ _ _ _ (Subgroup.one_mem _), Category.id_comp] at hd

theorem transition_comp_iota (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    S.τ 1 _ J (good_quotient_datum S sK H.E J hJ).sL sJ (fun b hb => by simpa using (good_quotient_datum S sK H.E J hJ).le hb) ≫
      iota H S sK J sJ hJ = (dat S sK H.E J).q := Classical.choose_spec (iotaEx H S sK J sJ hJ)

def kap (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    (dat S sK H.E J).Q ⟶ S.Z J := Classical.choose (kapEx H S sK J sJ hJ)

theorem quotient_map_comp_kap (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    (dat S sK H.E J).q ≫ kap H S sK J sJ hJ = S.τ 1 _ J (good_quotient_datum S sK H.E J hJ).sL sJ
      (fun b hb => by simpa using (good_quotient_datum S sK H.E J hJ).le hb) := Classical.choose_spec (kapEx H S sK J sJ hJ)

def smallLevelIsoQuotient (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (sJ : T.sm J) (hJ : IsOpenCompactConjugateInto K J) :
    S.Z J ≅ (dat S sK H.E J).Q where
  hom := iota H S sK J sJ hJ
  inv := kap H S sK J sJ hJ
  hom_inv_id := by
    have G := good_quotient_datum S sK H.E J hJ
    apply (small_transition_universal H S sK _ J G.sL sJ G.le G.nm _ G.rt (fun b hb => by simpa using G.le hb)).2
    rw [← Category.assoc, transition_comp_iota, Category.comp_id, quotient_map_comp_kap]
  inv_hom_id := by
    have G := good_quotient_datum S sK H.E J hJ
    have t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L (dat S sK H.E J).L 1 := fun b hb => by simpa using hb
    apply (transition_comp_quotient_universal H S sK J hJ _ G.sL le_rfl G.nm t1).2
    rw [S.τ_mem _ _ _ _ (Subgroup.one_mem _), Category.id_comp, Category.id_comp, Category.comp_id,
      ← Category.assoc, quotient_map_comp_kap, transition_comp_iota]

theorem lvK (sK : T.sm K) : IsOpenCompactConjugateInto K K :=
  ⟨(T.small_isOpen_isCompact K sK).1, (T.small_isOpen_isCompact K sK).2, 1, fun a ha => by simpa using ha⟩

theorem isProj_small_level (S : SmallT M) (L : Subgroup (UnitarySimilitudeGroupType B C)) (g : UnitarySimilitudeGroupType B C) (sL : T.sm L) (r : ConjugatesIntoSubgroup K L g) :
    IsProj (S.p L g sL r ≫ M.f) := by
  have := S.fin L g sL r
  obtain ⟨n, i, hi, hπ⟩ := M.sp.2
  exact ⟨n, S.p L g sL r ≫ i, inferInstance, by rw [Category.assoc, hπ]⟩

theorem ptEx (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (p : T.Pt) :
    ∃ y : Pts (S.p _ _ (base_quotient_datum S sK H.E J).sL (base_quotient_datum S sK H.E J).rL ≫ M.f) v.toO,
      spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = (T.pt _ p).1 ≫ S.j _ :=
  ((H.V k w v _ _ _ _ _ (isProj_small_level S _ _ _ _) (S.pb _ _ _ _)).1 (T.pt _ p)).exists

def pt (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (p : T.Pt) :
    Pts ((dat S sK H.E J).p ≫ M.f) v.toO :=
  ⟨(Classical.choose (ptEx H S sK J v p)).1 ≫ (dat S sK H.E J).q, by
    rw [Category.assoc, ← Category.assoc (dat S sK H.E J).q, (base_quotient_datum S sK H.E J).compEqTransition]
    exact (Classical.choose (ptEx H S sK J v p)).2⟩

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
