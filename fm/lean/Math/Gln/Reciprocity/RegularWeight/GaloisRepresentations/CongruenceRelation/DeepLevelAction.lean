import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.DeepNormalLevel
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}

theorem deep (K : Subgroup (UnitarySimilitudeGroupType B C)) (hK : T.sm K) (X : Finset (UnitarySimilitudeGroupType B C)) :
    ∃ K' : Subgroup (UnitarySimilitudeGroupType B C), K' ≤ K ∧ T.sm K' ∧ (∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K') ∧
      ∀ x ∈ X, ∀ a ∈ K', x⁻¹ * a * x ∈ K := by
  have hU : IsOpen (((⨅ x ∈ X, K.map (MulAut.conj x).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C))) :
      Set (UnitarySimilitudeGroupType B C)) := by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ => (T.small_isOpen_isCompact _ (T.sm_conj K x hK)).1
  obtain ⟨L, hL, hs, hn⟩ := T.small_cofinal K _ hK hU
  refine ⟨L, fun x hx => (hL hx).1, hs, hn, fun x hx a ha => ?_⟩
  have h1 : a ∈ (⨅ x ∈ X, K.map (MulAut.conj x).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C)) :=
    (Subgroup.mem_inf.1 (hL ha)).2
  rw [Subgroup.mem_iInf] at h1
  have h2 := h1 x
  rw [Subgroup.mem_iInf] at h2
  exact mem_map_conj_iff_inv_mul_mul_mem.1 (h2 hx)

theorem t_congr {g g' : UnitarySimilitudeGroupType B C} {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (e : g = g') (h₁ : T.sm K') (h₂ : T.sm K)
    (h : ∀ a ∈ K', g⁻¹ * a * g ∈ K) (h' : ∀ a ∈ K', g'⁻¹ * a * g' ∈ K) :
    T.t g K' K h₁ h₂ h = T.t g' K' K h₁ h₂ h' := by
  subst e; rfl

theorem t_right {g c : UnitarySimilitudeGroupType B C} {K' : Subgroup (UnitarySimilitudeGroupType B C)} (hc : c ∈ K') (h₁ : T.sm K')
    (h : ∀ a ∈ K', (g * c)⁻¹ * a * (g * c) ∈ K') (h' : ∀ a ∈ K', g⁻¹ * a * g ∈ K') :
    T.t (g * c) K' K' h₁ h₁ h = T.t g K' K' h₁ h₁ h' := by
  have h3 : ∀ a ∈ K', c⁻¹ * a * c ∈ K' := fun a ha =>
    K'.mul_mem (K'.mul_mem (K'.inv_mem hc) ha) hc
  rw [← T.t_comp g c K' K' K' h₁ h₁ h₁ h' h3 h, T.t_mem c K' h₁ h3 hc, Category.comp_id]

theorem t_left {g : UnitarySimilitudeGroupType B C} {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (hg : g ∈ K) (h₁ : T.sm K') (h₂ : T.sm K)
    (h : ∀ a ∈ K', g⁻¹ * a * g ∈ K) (h' : ∀ a ∈ K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K) :
    T.t g K' K h₁ h₂ h = T.t 1 K' K h₁ h₂ h' := by
  have h3 : ∀ a ∈ K, g⁻¹ * a * g ∈ K := fun a ha => K.mul_mem (K.mul_mem (K.inv_mem hg) ha) hg
  rw [t_congr (one_mul g).symm h₁ h₂ h (by simpa using h), ← T.t_comp 1 g K' K K h₁ h₂ h₂ h' h3,
    T.t_mem g K h₂ h3 hg, Category.comp_id]

theorem normal_of {K K' : Subgroup (UnitarySimilitudeGroupType B C)} (hn : ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K') :
    (K'.subgroupOf K).Normal :=
  ⟨fun b hb a => by
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at *
    exact hn a a.2 b hb⟩
end EichlerShimuraIwahori.DeepNormalLevel
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.LevelQuotientAction
open EichlerShimuraIwahori.DeepNormalLevel
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}

section
variable {K K' : Subgroup (UnitarySimilitudeGroupType B C)} (hK' : T.sm K') (hn : ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K')

include hn in
theorem cmem {x : UnitarySimilitudeGroupType B C} (hx : x ∈ K) : ∀ a ∈ K', x⁻¹ * a * x ∈ K' := fun a ha => by
  simpa using hn _ (K.inv_mem hx) a ha

def levelQuotientAct (q : ↥K ⧸ K'.subgroupOf K) : T.S K' ⟶ T.S K' :=
  T.t ((q.out : ↥K) : UnitarySimilitudeGroupType B C) K' K' hK' hK' (cmem hn q.out.2)

theorem levelQuotientAct_mul [(K'.subgroupOf K).Normal] (q q' : ↥K ⧸ K'.subgroupOf K) :
    levelQuotientAct hK' hn (q * q') = levelQuotientAct hK' hn q ≫ levelQuotientAct hK' hn q' := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf K) (q.out * q'.out)
  have e : (QuotientGroup.mk (q.out * q'.out) : ↥K ⧸ K'.subgroupOf K) = q * q' := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  rw [e] at hc
  have hc' : (((q * q').out : ↥K) : UnitarySimilitudeGroupType B C) = ((q.out : ↥K) : UnitarySimilitudeGroupType B C) * (q'.out : ↥K) * ((c : ↥K) : UnitarySimilitudeGroupType B C) := by
    rw [hc]; simp
  have hx : ((q.out : ↥K) : UnitarySimilitudeGroupType B C) * (q'.out : ↥K) ∈ K := K.mul_mem q.out.2 q'.out.2
  unfold levelQuotientAct
  rw [T.t_comp _ _ K' K' K' hK' hK' hK' (cmem hn q.out.2) (cmem hn q'.out.2) (cmem hn hx),
    t_congr hc' hK' hK' _ (cmem hn (K.mul_mem hx (c : ↥K).2)),
    t_right (Subgroup.mem_subgroupOf.1 c.2) hK' _ (cmem hn hx)]

theorem levelQuotientAct_comp_projection (hK : T.sm K) (hle : K' ≤ K) (h1 : ∀ a ∈ K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K)
    (q : ↥K ⧸ K'.subgroupOf K) : levelQuotientAct hK' hn q ≫ T.t 1 K' K hK' hK h1 = T.t 1 K' K hK' hK h1 := by
  unfold levelQuotientAct
  rw [T.t_comp _ 1 K' K' K hK' hK' hK (cmem hn q.out.2) h1
      (by simpa using fun a ha => hle (cmem hn q.out.2 a ha)),
    t_congr (mul_one _) hK' hK _ (fun a ha => hle (cmem hn q.out.2 a ha)), t_left q.out.2 hK' hK _ h1]

def levelQuotientFintype (hK : T.sm K) : Fintype (↥K ⧸ K'.subgroupOf K) :=
  @Fintype.ofFinite _ (finIdx hK (T.small_isOpen_isCompact K' hK').1)
end
end EichlerShimuraIwahori.LevelQuotientAction
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.DeepLevelPointSurjective
open EichlerShimuraIwahori.DeepNormalLevel EichlerShimuraIwahori.LevelQuotientAction
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}

section
variable {K : Subgroup (UnitarySimilitudeGroupType B C)}

abbrev HeckeSupportIndex (E : ℕ) (φ : ℕ → UnitarySimilitudeGroupType B C → ℤ) (hφ : ∀ e, HFn K (φ e)) : Type :=
  Σ e : Fin E, ↥(HeckeSupportCosets₂ (φ e) (hφ e))

variable (T) in
structure Deep (K : Subgroup (UnitarySimilitudeGroupType B C)) (E : ℕ) (φ : ℕ → UnitarySimilitudeGroupType B C → ℤ) (hφ : ∀ e, HFn K (φ e)) where
  K' : Subgroup (UnitarySimilitudeGroupType B C)
  le : K' ≤ K
  sm : T.sm K'
  nor : ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K'
  adm : ∀ x : HeckeSupportIndex E φ hφ, ∀ b ∈ K', (x.2.1.out)⁻¹ * b * x.2.1.out ∈ K

theorem deep_ex (hK : T.sm K) (E : ℕ) (φ : ℕ → UnitarySimilitudeGroupType B C → ℤ) (hφ : ∀ e, HFn K (φ e)) :
    Nonempty (Deep T K E φ hφ) := by
  obtain ⟨K', h1, h2, h3, h4⟩ := deep (T := T) K hK (Finset.univ.image fun x : HeckeSupportIndex E φ hφ => x.2.1.out)
  exact ⟨⟨K', h1, h2, h3, fun x => h4 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩⟩

variable {E : ℕ} {φ : ℕ → UnitarySimilitudeGroupType B C → ℤ} {hφ : ∀ e, HFn K (φ e)}

def heckeSupportIndexTranslate (a : UnitarySimilitudeGroupType B C) (ha : a ∈ K) : HeckeSupportIndex E φ hφ ≃ HeckeSupportIndex E φ hφ where
  toFun x := ⟨x.1, ⟨a⁻¹ • x.2.1, (mem_Fs (hφ x.1) _).2 (by
    rw [phi_smul (hφ x.1) (K.inv_mem ha)]; exact (mem_Fs (hφ x.1) _).1 x.2.2)⟩⟩
  invFun x := ⟨x.1, ⟨a • x.2.1, (mem_Fs (hφ x.1) _).2 (by
    rw [phi_smul (hφ x.1) ha]; exact (mem_Fs (hφ x.1) _).1 x.2.2)⟩⟩
  left_inv x := by rcases x with ⟨e, δ, hδ⟩; simp
  right_inv x := by rcases x with ⟨e, δ, hδ⟩; simp

theorem sig_fst (a : UnitarySimilitudeGroupType B C) (ha : a ∈ K) (x : HeckeSupportIndex E φ hφ) : (heckeSupportIndexTranslate a ha x).1 = x.1 := rfl
theorem sig_out (a : UnitarySimilitudeGroupType B C) (ha : a ∈ K) (x : HeckeSupportIndex E φ hφ) : (heckeSupportIndexTranslate a ha x).2.1 = a⁻¹ • x.2.1 := rfl
end

section pts
variable {K' : Subgroup (UnitarySimilitudeGroupType B C)}

theorem ptSurj (hK' : T.sm K') (y : Sp Qb ⟶ T.S K') (hy : y ≫ T.f K' = spectrumMap₂ (algebraMap k Qb)) :
    ∃ p, y = (T.pt K' p).1 := by
  obtain ⟨p, hp⟩ := T.pt_surj K' hK' ⟨y, hy⟩
  exact ⟨p, by rw [hp]⟩

theorem pt_in {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : T.sm K) {p : T.Pt} {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) :
    T.pt K (T.act p a) = T.pt K p :=
  ((T.pt_eq K p (T.act p a) hK).2 ⟨a, ha, rfl⟩).symm
end pts
end EichlerShimuraIwahori.DeepLevelPointSurjective
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CorrespondencePointPermutation
open EichlerShimuraIwahori.DeepNormalLevel EichlerShimuraIwahori.LevelQuotientAction EichlerShimuraIwahori.DeepLevelPointSurjective
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {E : ℕ} {φ : ℕ → UnitarySimilitudeGroupType B C → ℤ} {hφ : ∀ e, HFn K (φ e)}

theorem one_adm (L : Deep T K E φ hφ) : ∀ a ∈ L.K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by
  simpa using L.le ha

variable (M : Model T E₀ K ψ) (hK : T.sm K) (L : Deep T K E φ hφ)

def levelHeckeCorrespondence (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ L.K', g⁻¹ * a * g ∈ K) : IntegralCorrespondence M.f :=
  (M.corr g L.K' L.sm hK (one_adm L) hg).choose
def levelHeckeCorrespondenceMap (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ L.K', g⁻¹ * a * g ∈ K) : T.S L.K' ⟶ (levelHeckeCorrespondence M hK L g hg).C :=
  (M.corr g L.K' L.sm hK (one_adm L) hg).choose_spec.choose
theorem cSpec (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ L.K', g⁻¹ * a * g ∈ K) :
    IsPullback (levelHeckeCorrespondenceMap M hK L g hg) (T.f L.K') (levelHeckeCorrespondence M hK L g hg).g (spectrumMap₂ (LocalizedIntegers.toK w)) ∧
    levelHeckeCorrespondenceMap M hK L g hg ≫ (levelHeckeCorrespondence M hK L g hg).c₂ = T.t 1 L.K' K L.sm hK (one_adm L) ≫ M.j ∧
    levelHeckeCorrespondenceMap M hK L g hg ≫ (levelHeckeCorrespondence M hK L g hg).c₁ = T.t g L.K' K L.sm hK hg ≫ M.j :=
  (M.corr g L.K' L.sm hK (one_adm L) hg).choose_spec.choose_spec

theorem surjP (x : Pts (T.f K) (algebraMap k Qb)) :
    ∃ y : Pts (T.t 1 L.K' K L.sm hK (one_adm L) ≫ T.f K) (algebraMap k Qb),
      y.1 ≫ T.t 1 L.K' K L.sm hK (one_adm L) = x.1 := by
  obtain ⟨p, rfl⟩ := T.pt_surj K hK x
  refine ⟨⟨(T.pt L.K' p).1, by rw [T.t_over]; exact (T.pt L.K' p).2⟩, ?_⟩
  show (T.pt L.K' p).1 ≫ _ = _
  rw [T.pt_t, T.act_one]

theorem yPoint (y : Pts (T.t 1 L.K' K L.sm hK (one_adm L) ≫ T.f K) (algebraMap k Qb)) :
    ∃ p, y.1 = (T.pt L.K' p).1 :=
  ptSurj L.sm y.1 (by rw [← T.t_over 1 L.K' K L.sm hK (one_adm L)]; exact y.2)

theorem eqLevK {p p' : T.Pt} (h : (T.pt L.K' p).1 ≫ T.t 1 L.K' K L.sm hK (one_adm L) =
    (T.pt L.K' p').1 ≫ T.t 1 L.K' K L.sm hK (one_adm L)) : ∃ a ∈ K, p' = T.act p a := by
  rw [T.pt_t, T.pt_t, T.act_one, T.act_one] at h
  exact (T.pt_eq K p p' hK).1 (Subtype.ext h)

theorem point_act_eq_comp_levelQuotientAct {p : T.Pt} {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) :
    (T.pt L.K' (T.act p a)).1 = (T.pt L.K' p).1 ≫ levelQuotientAct L.sm L.nor (QuotientGroup.mk ⟨a, ha⟩) := by
  unfold levelQuotientAct
  rw [T.pt_t]
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (L.K'.subgroupOf K) ⟨a, ha⟩
  have e : (((QuotientGroup.mk ⟨a, ha⟩ : ↥K ⧸ L.K'.subgroupOf K).out : ↥K) : UnitarySimilitudeGroupType B C) =
      a * ((c : ↥K) : UnitarySimilitudeGroupType B C) := by rw [hc]; rfl
  rw [e, T.act_mul, pt_in L.sm (Subgroup.mem_subgroupOf.1 c.2)]

theorem transP (y y' : Pts (T.t 1 L.K' K L.sm hK (one_adm L) ≫ T.f K) (algebraMap k Qb))
    (h : y.1 ≫ T.t 1 L.K' K L.sm hK (one_adm L) = y'.1 ≫ T.t 1 L.K' K L.sm hK (one_adm L)) :
    ∃ g, y'.1 = y.1 ≫ levelQuotientAct L.sm L.nor g := by
  obtain ⟨p, hp⟩ := yPoint hK L y
  obtain ⟨p', hp'⟩ := yPoint hK L y'
  rw [hp, hp'] at h ⊢
  obtain ⟨a, ha, rfl⟩ := eqLevK hK L h
  exact ⟨_, point_act_eq_comp_levelQuotientAct L ha⟩

theorem exists_perm_heckeSupportIndex_correspondence (y y' : Pts (T.t 1 L.K' K L.sm hK (one_adm L) ≫ T.f K) (algebraMap k Qb))
    (h : y.1 ≫ T.t 1 L.K' K L.sm hK (one_adm L) = y'.1 ≫ T.t 1 L.K' K L.sm hK (one_adm L)) :
    ∃ σ : HeckeSupportIndex E φ hφ ≃ HeckeSupportIndex E φ hφ, ∀ x,
      y'.1 ≫ levelHeckeCorrespondenceMap M hK L (σ x).2.1.out (L.adm (σ x)) ≫ (levelHeckeCorrespondence M hK L (σ x).2.1.out (L.adm (σ x))).c₁ =
        y.1 ≫ levelHeckeCorrespondenceMap M hK L x.2.1.out (L.adm x) ≫ (levelHeckeCorrespondence M hK L x.2.1.out (L.adm x)).c₁ ∧
      φ (σ x).1 (σ x).2.1.out = φ x.1 x.2.1.out ∧ ((σ x).1 : ℕ) = x.1 := by
  obtain ⟨p, hp⟩ := yPoint hK L y
  obtain ⟨p', hp'⟩ := yPoint hK L y'
  rw [hp, hp'] at h ⊢
  obtain ⟨a, ha, rfl⟩ := eqLevK hK L h
  refine ⟨heckeSupportIndexTranslate a ha, fun x => ⟨?_, phi_smul (hφ x.1) (K.inv_mem ha) x.2.1, rfl⟩⟩
  rw [(cSpec M hK L _ _).2.2, (cSpec M hK L _ _).2.2, ← Category.assoc, ← Category.assoc, T.pt_t, T.pt_t,
    sig_out]
  obtain ⟨c, hc, e⟩ := out_smul a⁻¹ x.2.1
  have e2 : a * (a⁻¹ * x.2.1.out * c) = x.2.1.out * c := by group
  rw [e, ← T.act_mul, e2, T.act_mul, pt_in hK hc]
end EichlerShimuraIwahori.CorrespondencePointPermutation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckeOperatorGenericFibre
open EichlerShimuraIwahori.DeepNormalLevel EichlerShimuraIwahori.LevelQuotientAction EichlerShimuraIwahori.DeepLevelPointSurjective EichlerShimuraIwahori.CorrespondencePointPermutation
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {E : ℕ} {φ : ℕ → UnitarySimilitudeGroupType B C → ℤ} {hφ : ∀ e, HFn K (φ e)}
variable (M : Model T E₀ K ψ) (hK : T.sm K) (L : Deep T K E φ hφ)

include hK in
theorem admissible_heckeSupportIndex (x : HeckeSupportIndex E φ hφ) : Adm T x.2.1.out L.K' K := ⟨L.sm, hK, L.adm x⟩

def iso0 : GeometricLevelVariety T L.K' ≅ bc (levelHeckeCorrespondence M hK L 1 (one_adm L)).g (LocalizedIntegers.toQ w) :=
  isoGen (cSpec M hK L 1 (one_adm L)).1
def kappa0 : bc (levelHeckeCorrespondence M hK L 1 (one_adm L)).g (LocalizedIntegers.toQ w) ⟶ T.S L.K' := (iso0 M hK L).inv ≫ pullback.fst _ _
def gamma0 (x : HeckeSupportIndex E φ hφ) : bc (levelHeckeCorrespondence M hK L 1 (one_adm L)).g (LocalizedIntegers.toQ w) ⟶ bc M.f (LocalizedIntegers.toQ w) :=
  (iso0 M hK L).inv ≫ tK T x.2.1.out L.K' K (admissible_heckeSupportIndex hK L x) ≫ (eKM (K := ⟨K, hK⟩) M).hom

theorem kap_spec : kappa0 M hK L ≫ levelHeckeCorrespondenceMap M hK L 1 (one_adm L) = pullback.fst _ _ := by
  rw [kappa0, Category.assoc, Iso.inv_comp_eq, iso0, isoGen_fst]

theorem gam_fst (x : HeckeSupportIndex E φ hφ) : gamma0 M hK L x ≫ pullback.fst _ _ =
    kappa0 M hK L ≫ levelHeckeCorrespondenceMap M hK L x.2.1.out (L.adm x) ≫ (levelHeckeCorrespondence M hK L x.2.1.out (L.adm x)).c₁ := by
  rw [gamma0, kappa0, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  rw [eKM, isoGen_fst, ← Category.assoc, tK_comp_fst, Category.assoc, (cSpec M hK L _ _).2.2]

theorem gam_snd (x : HeckeSupportIndex E φ hφ) : gamma0 M hK L x ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [gamma0, Category.assoc, Category.assoc, Iso.inv_comp_eq, eKM, isoGen_snd, towerTransition_comp_structureMap, iso0, isoGen_snd]

variable {l : ℕ} [Fact l.Prime] {W : Coh l} (hW : WeilCoh W) (K₀ : SmallLevel₂ T) {i : ℕ}

def HeckeOpGenericFibre (e : ℕ) : Module.End ℚ_[l] (W.H (bc M.f (LocalizedIntegers.toQ w)) i) :=
  (Th hW K₀ (K := ⟨K, hK⟩) M).symm.toLinearMap ∘ₗ
    (hk K (RR hW K₀) (φ e)).restrict (fun x hx => heckeAction_mem_towerFixedVectors hW K₀ (K := ⟨K, hK⟩) M
      (nonempty_heckeCorrespondenceFamily (K := ⟨K, hK⟩) M (φ e) (hφ e)).some x hx) ∘ₗ (Th hW K₀ (K := ⟨K, hK⟩) M).toLinearMap

theorem heckeAction_deepLevel_compat (e : ℕ) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ (K := ⟨K, hK⟩) M (HeckeOpGenericFibre M hK hW K₀ (hφ := hφ) e u) : TowerCohomology₂ T W i) =
      hk K (RR hW K₀) (φ e) (Th hW K₀ (K := ⟨K, hK⟩) M u : TowerCohomology₂ T W i) := by
  simp [HeckeOpGenericFibre]
end EichlerShimuraIwahori.HeckeOperatorGenericFibre
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckeTermIdentity
open EichlerShimuraIwahori.DeepNormalLevel EichlerShimuraIwahori.LevelQuotientAction EichlerShimuraIwahori.DeepLevelPointSurjective EichlerShimuraIwahori.CorrespondencePointPermutation EichlerShimuraIwahori.HeckeOperatorGenericFibre
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {E : ℕ} {φ : ℕ → UnitarySimilitudeGroupType B C → ℤ} {hφ : ∀ e, HFn K (φ e)}
variable (M : Model T E₀ K ψ) (hK : T.sm K) (L : Deep T K E φ hφ)
variable {l : ℕ} [Fact l.Prime] {W : Coh l} (hW : WeilCoh W) (K₀ : SmallLevel₂ T) {i : ℕ}

theorem term (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) (x : HeckeSupportIndex E φ hφ) :
    ofK T W i ⟨L.K', L.sm⟩ (W.pull (iso0 M hK L).hom i (W.pull (gamma0 M hK L x) i u)) =
      RR hW K₀ x.2.1.out (Th hW K₀ (K := ⟨K, hK⟩) M u : TowerCohomology₂ T W i) := by
  rw [← LinearMap.comp_apply (W.pull _ i) (W.pull _ i), ← hW.pull_comp, gamma0, Iso.hom_inv_id_assoc,
    hW.pull_comp, LinearMap.comp_apply, Th_apply, towerRep_ofLevel₂ hW K₀ _ ⟨K, hK⟩ ⟨L.K', L.sm⟩ (admissible_heckeSupportIndex hK L x)]

theorem ident (e : ℕ) (he : e < E) :
    W.pull (bcMap (LocalizedIntegers.toQ w) (levelHeckeCorrespondence M hK L 1 (one_adm L)).c₂ (levelHeckeCorrespondence M hK L 1 (one_adm L)).h₂) i ∘ₗ
      HeckeOpGenericFibre M hK hW K₀ (hφ := hφ) e =
      ∑ x : HeckeSupportIndex E φ hφ, (if (x.1 : ℕ) = e then φ x.1 x.2.1.out else 0) • W.pull (gamma0 M hK L x) i := by
  have inj : Function.Injective (fun y => ofK T W i ⟨L.K', L.sm⟩ (W.pull (iso0 M hK L).hom i y)) :=
    (ofLevel_injective₂ hW ⟨L.K', L.sm⟩).comp (pullEq hW (iso0 M hK L) i).injective
  apply LinearMap.ext; intro u
  apply inj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  simp_rw [term M hK L hW K₀ u]
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (W.pull _ i) (W.pull _ i), ← hW.pull_comp, iso0,
    isoGen_bcMap M.pb (cSpec M hK L 1 (one_adm L)).1 _ _ _ (T.t_over 1 L.K' K L.sm hK (one_adm L))
      (cSpec M hK L 1 (one_adm L)).2.1, hW.pull_comp, LinearMap.comp_apply]
  show ofK T W i ⟨L.K', L.sm⟩ (fT T W i ⟨K, hK⟩ ⟨L.K', L.sm⟩ L.le
    (W.pull (eKM (K := ⟨K, hK⟩) M).hom i (HeckeOpGenericFibre M hK hW K₀ (hφ := hφ) e u))) = _
  rw [ofLevel_transitionMap₂, ← Th_apply, heckeAction_deepLevel_compat, heckeAction_apply_eq_sum_supportCosets _ (hφ e), Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem (⟨e, he⟩ : Fin E) (Finset.mem_univ _)]
  · refine (Finset.sum_coe_sort (HeckeSupportCosets₂ (φ e) (hφ e)) (fun δ => φ e δ.out •
      RR hW K₀ δ.out (Th hW K₀ (K := ⟨K, hK⟩) M u : TowerCohomology₂ T W i))).symm.trans
      (Finset.sum_congr rfl fun δ _ => ?_)
    rw [if_pos rfl]
  · intro b _ hb
    refine Finset.sum_eq_zero fun δ _ => ?_
    rw [if_neg (fun h => hb (Fin.ext h)), zero_smul]
end EichlerShimuraIwahori.HeckeTermIdentity
end
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CyclotomicPeriodAction
variable {p : ℕ} [Fact p.Prime]

theorem psi_cM (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (G : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p)
    (a2 : ∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b)) (y : Acris p) :
    G (cM p _ y) = 1 ⊗ₜ eA good_φ y := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  exact C_ext ht (fun _ => haus_dvd _) (G.comp (cM p _))
    ((Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := OE E)).toRingHom.comp (eA good_φ).toRingHom)
    (fun a => by
      change G (cM p _ (algebraMap _ _ a)) = 1 ⊗ₜ eA good_φ (aC a)
      rw [cM_alg, a2, eA_aC_eq_aC_map]) y


def tPer : BQ p := (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (tC p)

theorem isUnit_tPer : IsUnit (tPer (p := p)) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi (p := p) (⊥ : PadicCoeffField p)
  obtain ⟨o, ho⟩ : ∃ o : OE (⊥ : PadicCoeffField p) ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE (⊥ : PadicCoeffField p)).val cB).toRingHom, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE (⊥ : PadicCoeffField p)) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE (⊥ : PadicCoeffField p))) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  have hu : IsUnit (F (tB p _)) := by
    rw [((t_mu (A := OE (⊥ : PadicCoeffField p))).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  have e : F (tB p _) = (p : BQ p) * tPer := by
    rw [tB, show F (algebraMap (AmaxWithCoefficients p _) _ _) = _ from hF _, psi_cM (⊥ : PadicCoeffField p) G (fun b => a2 b), ho]
    show (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA good_φ (tC p)) = _
    rw [extA_frobenius_tC_eq_p_mul, map_mul, map_natCast, tPer]
    rw [show (1 : Qp p) ⊗ₜ[ℤ_[p]] ((p : Bcris p) * cB (tC p)) =
      ((1 : Qp p) ⊗ₜ[ℤ_[p]] (p : Bcris p)) * ((1 : Qp p) ⊗ₜ cB (tC p)) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    congr 1
    exact map_natCast (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p) (B := Bcris p)) p
  rw [e] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem one_tmul_alg (r : ℤ_[p]) (y : Bcris p) : (1 : Qp p) ⊗ₜ[ℤ_[p]] (algebraMap ℤ_[p] (Bcris p) r * y) =
    algebraMap (Qp p) (BQ p) (algebraMap ℤ_[p] (Qp p) r) * ((1 : Qp p) ⊗ₜ[ℤ_[p]] y) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one r, smul_mul_assoc, one_mul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  simp

theorem galois_tPer_eq_cyclotomic_mul (g : Γ p) : coeffTensorMap (Qp p) (σB g) tPer = algebraMap (Qp p) (BQ p) (epsL g : Qp p) * tPer := by
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] extB (good_σ g) (cB (tC p)) = _
  rw [extendBcris_acrisToBcris]
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA (good_σ g) (tC p)) = _
  rw [extA_galois_tC_eq_cyclotomicCharacter_mul, map_mul]
  exact one_tmul_alg _ _

theorem frobenius_tPer : coeffTensorMap (Qp p) (φB (p := p)) tPer = (p : BQ p) * tPer := by
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] extB good_φ (cB (tC p)) = _
  rw [extendBcris_acrisToBcris]
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA good_φ (tC p)) = _
  rw [extA_frobenius_tC_eq_p_mul, map_mul, map_natCast, show ((p : Bcris p)) = algebraMap ℤ_[p] (Bcris p) p from (map_natCast _ p).symm,
    one_tmul_alg, map_natCast, map_natCast]
  rfl

end EichlerShimuraIwahori.CyclotomicPeriodAction
end
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W EichlerShimuraIwahori.CyclotomicPeriodAction
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.KilledTateTwist
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def prk (k : ℕ) : BQ p →ₐ[Qp p] BQ p := (coeffTensorMap (Qp p) (φB (p := p))) ^ k
theorem bcrisComponentPow_eq_frobenius_apply (k : ℕ) (y : BQ p) : prk k y = (coeffTensorMap (Qp p) (φB (p := p)))^[k] y := by
  rw [prk, AlgHom.coe_pow]

theorem phi_smul (k : ℕ) (b : BQ p) (x : Fin n → BQ p) : phi k (b • x) = prk k b • phi k x := by
  funext l
  simp only [phi, Pi.smul_apply, smul_eq_mul, ← bcrisComponentPow_eq_frobenius_apply, map_mul]

def primeUnit₃ : (Qp p)ˣ := Units.mk0 (p : Qp p) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
def periodUnit : (BQ p)ˣ := (isUnit_tPer (p := p)).unit

theorem prk_tPer (k : ℕ) : prk k (tPer (p := p)) = (p : BQ p) ^ k * tPer := by
  rw [bcrisComponentPow_eq_frobenius_apply]
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, frobenius_tPer, pow_succ, mul_assoc]

theorem frobeniusIterate_periodUnit_zpow (k : ℕ) (z : ℤ) : prk k ((periodUnit ^ z : (BQ p)ˣ) : BQ p) =
    algebraMap (Qp p) (BQ p) (((primeUnit₃ ^ k) ^ z : (Qp p)ˣ) : Qp p) * ((periodUnit ^ z : (BQ p)ˣ) : BQ p) := by
  have e1 : Units.map (prk k).toRingHom.toMonoidHom periodUnit =
      Units.map (algebraMap (Qp p) (BQ p)).toMonoidHom (primeUnit₃ ^ k) * periodUnit := Units.ext (by
    rw [Units.val_mul, Units.coe_map, Units.coe_map]
    change prk k ((periodUnit (p := p) : (BQ p)ˣ) : BQ p) = algebraMap (Qp p) (BQ p) ((primeUnit₃ ^ k : (Qp p)ˣ) : Qp p) * ((periodUnit (p := p) : (BQ p)ˣ) : BQ p)
    rw [show ((periodUnit (p := p) : (BQ p)ˣ) : BQ p) = tPer from IsUnit.unit_spec _, prk_tPer, Units.val_pow_eq_pow_val, map_pow, primeUnit₃, Units.val_mk0,
      map_natCast])
  have := congrArg (fun w => ((w ^ z : (BQ p)ˣ) : BQ p)) e1
  rw [← map_zpow, mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map, Units.coe_map] at this
  exact this

theorem σ_u (g : Γ p) (z : ℤ) : coeffTensorMap (Qp p) (σB g) ((periodUnit ^ z : (BQ p)ˣ) : BQ p) =
    algebraMap (Qp p) (BQ p) ((epsL g ^ z : (Qp p)ˣ) : Qp p) * ((periodUnit ^ z : (BQ p)ˣ) : BQ p) := by
  have e1 : Units.map (coeffTensorMap (Qp p) (σB g)).toRingHom.toMonoidHom periodUnit =
      Units.map (algebraMap (Qp p) (BQ p)).toMonoidHom (epsL g) * periodUnit := Units.ext (by
    rw [Units.val_mul, Units.coe_map, Units.coe_map]
    change coeffTensorMap (Qp p) (σB g) ((periodUnit (p := p) : (BQ p)ˣ) : BQ p) = algebraMap (Qp p) (BQ p) (epsL g : Qp p) * ((periodUnit (p := p) : (BQ p)ˣ) : BQ p)
    rw [show ((periodUnit (p := p) : (BQ p)ˣ) : BQ p) = tPer from IsUnit.unit_spec _, galois_tPer_eq_cyclotomic_mul])
  have := congrArg (fun w => ((w ^ z : (BQ p)ˣ) : BQ p)) e1
  rw [← map_zpow, mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map, Units.coe_map] at this
  exact this

theorem periodUnit_zpow_smul_mem_dcris_twist {H : Subgroup (Γ p)} {ρ τ : LRep p n} {c : ℤ}
    (hτ : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) {x : Fin n → BQ p}
    (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) : ((periodUnit ^ (-c) : (BQ p)ˣ) : BQ p) • x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H τ := by
  intro g hg
  have h1 := hx g hg
  set v : BQ p := ((periodUnit ^ (-c) : (BQ p)ˣ) : BQ p) with hv
  have e1 : (fun l => coeffTensorMap (Qp p) (σB g) ((v • x) l)) =
      coeffTensorMap (Qp p) (σB g) v • fun l => coeffTensorMap (Qp p) (σB g) (x l) := by
    funext l; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  have e2 : (τ g).val.map (algebraMap (Qp p) (BQ p)) = algebraMap (Qp p) (BQ p) ((epsL g ^ c : (Qp p)ˣ) : Qp p) •
      (ρ g).val.map (algebraMap (Qp p) (BQ p)) := by
    rw [hτ g hg]; ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have e3 : coeffTensorMap (Qp p) (σB g) v * algebraMap (Qp p) (BQ p) ((epsL g ^ c : (Qp p)ˣ) : Qp p) = v := by
    rw [hv, σ_u, mul_comm, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, map_one, one_mul]
  show (τ g).val.map _ *ᵥ _ = _
  rw [e1, e2, Matrix.mulVec_smul, Matrix.smul_mulVec, h1, smul_smul, e3]

theorem scalarFrobeniusSumKills_cyclotomic_twist {H : Subgroup (Γ p)} {ρ τ : LRep p n} {c : ℤ}
    (hτ : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) {f E : ℕ} {a : ℕ → Qp p}
    (h : EichlerShimuraIwahori.ScalarFrobeniusSumKills H τ f E a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E (fun e => a e * (((primeUnit₃ ^ (f * e)) ^ (-c) : (Qp p)ˣ) : Qp p)) := by
  intro x hx
  have h0 := h _ (periodUnit_zpow_smul_mem_dcris_twist hτ hx)
  set v : (BQ p)ˣ := periodUnit ^ (-c) with hv
  have e1 : ∀ e, a e • phi (f * e) ((v : BQ p) • x) =
      (v : BQ p) • ((a e * (((primeUnit₃ ^ (f * e)) ^ (-c) : (Qp p)ˣ) : Qp p)) • phi (f * e) x) := by
    intro e
    rw [phi_smul, hv, frobeniusIterate_periodUnit_zpow]
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [Finset.sum_congr rfl fun e _ => e1 e, ← Finset.smul_sum] at h0
  have := congrArg (fun w => ((v⁻¹ : (BQ p)ˣ) : BQ p) • w) h0
  simpa [smul_smul] using this

end EichlerShimuraIwahori.KilledTateTwist
end
end
section
open scoped TensorProduct Matrix
open PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.KilledConjugatePeriodRing
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def coefficientConjBcris (s : Qp p ≃ₐ[ℚ_[p]] Qp p) : BQ p →+* BQ p :=
  (Algebra.TensorProduct.map ((s : Qp p →ₐ[ℚ_[p]] Qp p).restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (Bcris p))).toRingHom

theorem conjB_tmul (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (a : Qp p) (b : Bcris p) : coefficientConjBcris s (a ⊗ₜ[ℤ_[p]] b) = s a ⊗ₜ[ℤ_[p]] b := rfl

theorem conjB_algebraMap (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (q : Qp p) :
    coefficientConjBcris s (algebraMap (Qp p) (BQ p) q) = algebraMap (Qp p) (BQ p) (s q) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply, conjB_tmul]; rfl

theorem conjB_smul (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (q : Qp p) (y : BQ p) : coefficientConjBcris s (q • y) = s q • coefficientConjBcris s y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, conjB_algebraMap]

theorem conjB_cmap_comm (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (f : Bcris p →ₐ[ℤ_[p]] Bcris p) (y : BQ p) :
    coefficientConjBcris s (coeffTensorMap (Qp p) f y) = coeffTensorMap (Qp p) f (coefficientConjBcris s y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem conjB_conjB_symm (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (y : BQ p) : coefficientConjBcris s (coefficientConjBcris s.symm y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [conjB_tmul, conjB_tmul, AlgEquiv.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem conjB_frobenius_iterate (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (k : ℕ) (y : BQ p) :
    coefficientConjBcris s ((coeffTensorMap (Qp p) (φB (p := p)))^[k] y) = (coeffTensorMap (Qp p) (φB (p := p)))^[k] (coefficientConjBcris s y) :=
  (Function.Commute.iterate_right (f := coefficientConjBcris s) (g := coeffTensorMap (Qp p) (φB (p := p))) (fun y => conjB_cmap_comm s _ y) k) y

def conjugateLocalRep (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (ρ : LRep p n) : LRep p n := fun g =>
  Matrix.GeneralLinearGroup.map (s : Qp p →+* Qp p) (ρ g)

theorem conjugateLocalRep_val (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (ρ : LRep p n) (g : Γ p) : (conjugateLocalRep s ρ g).val = (ρ g).val.map s := rfl

theorem conjB_map_mulVec (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (M : Matrix (Fin n) (Fin n) (Qp p)) (v : Fin n → BQ p) :
    (fun l => coefficientConjBcris s ((M.map (algebraMap _ (BQ p)) *ᵥ v) l)) =
      (M.map s).map (algebraMap _ (BQ p)) *ᵥ fun l => coefficientConjBcris s (v l) := by
  funext l; simp [Matrix.mulVec, dotProduct, map_sum, map_mul, conjB_tmul]

theorem conjB_mem_dsp_conjR (s : Qp p ≃ₐ[ℚ_[p]] Qp p) {H : Subgroup (Γ p)} {ρ : LRep p n} {x : Fin n → BQ p}
    (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) : (fun l => coefficientConjBcris s (x l)) ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H (conjugateLocalRep s ρ) := by
  intro g hg
  have e : (fun l => coeffTensorMap (Qp p) (σB g) (coefficientConjBcris s (x l))) = fun l => coefficientConjBcris s (coeffTensorMap (Qp p) (σB g) (x l)) :=
    funext fun l => (conjB_cmap_comm s _ _).symm
  show (conjugateLocalRep s ρ g).val.map _ *ᵥ _ = _
  rw [conjugateLocalRep_val, e, ← conjB_map_mulVec, hx g hg]

theorem conjugateLocalRep_symm_cancel (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (ρ : LRep p n) : conjugateLocalRep s.symm (conjugateLocalRep s ρ) = ρ :=
  funext fun g => Units.ext (by ext i j; simp [conjugateLocalRep_val])

theorem kilC_conjR (s : Qp p ≃ₐ[ℚ_[p]] Qp p) {H : Subgroup (Γ p)} {ρ : LRep p n} {f E : ℕ} {a : ℕ → Qp p}
    (h : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H (conjugateLocalRep s ρ) f E (fun e => s (a e)) := by
  intro y hy
  have hx := conjB_mem_dsp_conjR s.symm hy
  rw [conjugateLocalRep_symm_cancel] at hx
  have h0 := h _ hx
  funext l
  have h1 := congrArg (fun v : Fin n → BQ p => coefficientConjBcris s (v l)) h0
  simp only [Pi.zero_apply, map_zero] at h1 ⊢
  rw [← h1]
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, conjB_smul, phi, conjB_frobenius_iterate, conjB_conjB_symm]

end EichlerShimuraIwahori.KilledConjugatePeriodRing
end
end
section
open scoped TensorProduct Matrix
open PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.DeterminantNonvanishingKilling
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  have h : ‖algebraMap ℤ_[p] (Qp p) p‖ = ‖(p : ℤ_[p])‖ := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; exact (PadicAlgCl.norm_extends p _).trans (by simp)
  rw [map_natCast] at h
  rw [h, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem ex_pow (x : Qp p) : ∃ N : ℕ, ‖(p : Qp p) ^ N * x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 h)) (norm_p_lt (p := p))
  refine ⟨N, ?_⟩
  rw [norm_mul, norm_pow]
  have := mul_lt_mul_of_pos_right hN (norm_pos_iff.2 h)
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)] at this
  exact this.le

theorem pow_mono (x : Qp p) {N M : ℕ} (h : N ≤ M) (hx : ‖(p : Qp p) ^ N * x‖ ≤ 1) : ‖(p : Qp p) ^ M * x‖ ≤ 1 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) norm_p_lt.le) (norm_nonneg _) hx

theorem ex_pow_fin {d : ℕ} (x : Fin d → Qp p) : ∃ N : ℕ, ∀ k, ‖(p : Qp p) ^ N * x k‖ ≤ 1 := by
  choose N hN using fun k => ex_pow (x k)
  exact ⟨∑ k, N k, fun k => pow_mono _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) (hN k)⟩

variable {E : PadicCoeffField p} {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E))

def evE (k : Fin d) : E := ⟨(e k : Qp p), (e k).2.1⟩

theorem linearIndependent_evE : LinearIndependent ℚ_[p] (evE e) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq k
  have hq' : ∑ k, algebraMap ℚ_[p] (Qp p) (q k) * (e k : Qp p) = 0 := by
    have := congrArg (fun y : E => (y : Qp p)) hq
    simpa [evE, Algebra.smul_def] using this
  obtain ⟨N, hN⟩ := ex_pow_fin fun k => algebraMap ℚ_[p] (Qp p) (q k)
  have hz : ∀ k, ∃ z : ℤ_[p], algebraMap ℤ_[p] (Qp p) z = (p : Qp p) ^ N * algebraMap ℚ_[p] (Qp p) (q k) := by
    intro k
    refine ⟨(⟨(p : ℚ_[p]) ^ N * q k, ?_⟩ : ℤ_[p]), ?_⟩
    · have := hN k
      rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), ← map_pow, ← map_mul, PadicAlgCl.norm_extends] at this
      exact this
    · refine (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) _).trans ?_
      show algebraMap ℚ_[p] (Qp p) ((p : ℚ_[p]) ^ N * q k) = _
      rw [map_mul, map_pow, map_natCast]
  choose z hz using hz
  have h0 : ∑ k, z k • e k = 0 := by
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    rw [show ((∑ k, z k • e k : OE E) : Qp p) = ∑ k, algebraMap ℤ_[p] (Qp p) (z k) * (e k : Qp p) by simp [Algebra.smul_def]]
    simp only [hz, mul_assoc, ← Finset.mul_sum, hq', mul_zero]
  have hzk := (Fintype.linearIndependent_iff.1 e.linearIndependent) z h0 k
  have := hz k
  rw [hzk, map_zero] at this
  have hp : (p : Qp p) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  exact (algebraMap ℚ_[p] (Qp p)).injective (by rw [map_zero]; exact ((mul_eq_zero.1 this.symm).resolve_left hp))

theorem top_le_span_range_evE : ⊤ ≤ Submodule.span ℚ_[p] (Set.range (evE e)) := by
  rintro x -
  obtain ⟨N, hN⟩ := ex_pow (x : Qp p)
  let y : OE E := ⟨(p : Qp p) ^ N * x, ⟨mul_mem (pow_mem (IntermediateField.natCast_mem E p) N) x.2, hN⟩⟩
  have hy : ∑ k, algebraMap ℤ_[p] (Qp p) (e.repr y k) * (e k : Qp p) = (p : Qp p) ^ N * x := by
    have := congrArg (OE E).val (e.sum_repr y)
    simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact this
  have hx : x = (((p : ℚ_[p]) ^ N)⁻¹ : ℚ_[p]) • ∑ k, (algebraMap ℤ_[p] ℚ_[p] (e.repr y k)) • evE e k := by
    apply (IntermediateField.val E).injective
    have hp : (p : Qp p) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Algebra.smul_def, map_mul, map_sum, map_inv₀, map_pow, map_natCast]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    simp_rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
    change (x : Qp p) = _ * ∑ k, _ * (e k : Qp p)
    rw [hy, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

def basisOverPadicField : Module.Basis (Fin d) ℚ_[p] E := Module.Basis.mk (linearIndependent_evE e) (top_le_span_range_evE e)

theorem basisOverPadicField_apply (k : Fin d) : basisOverPadicField e k = evE e k := Module.Basis.mk_apply _ _ _

variable [FiniteDimensional ℚ_[p] E]

theorem card_emb (e : Module.Basis (Fin d) ℤ_[p] (OE E)) : Fintype.card (E →ₐ[ℚ_[p]] Qp p) = d := by
  rw [AlgHom.card ℚ_[p] E (Qp p), Module.finrank_eq_card_basis (basisOverPadicField e), Fintype.card_fin]

def embeddingEnumeration (e : Module.Basis (Fin d) ℤ_[p] (OE E)) : Fin d ≃ (E →ₐ[ℚ_[p]] Qp p) := (Fintype.equivFinOfCardEq (card_emb e)).symm

theorem det_ne : (Algebra.embeddingsMatrixReindex ℚ_[p] (Qp p) (basisOverPadicField e) (embeddingEnumeration e)).det ≠ 0 := by
  intro h0
  apply Algebra.discr_not_zero_of_basis ℚ_[p] (basisOverPadicField e)
  apply (algebraMap ℚ_[p] (Qp p)).injective
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ_[p] (Qp p) (basisOverPadicField e) (embeddingEnumeration e), h0]; simp

theorem kill {B : Type} [CommRing B] [Algebra (Qp p) B] (v : Fin d → B)
    (h : ∀ τ : E →ₐ[ℚ_[p]] Qp p, ∑ k, algebraMap (Qp p) B (τ (evE e k)) * v k = 0) : v = 0 := by
  set M := (Algebra.embeddingsMatrixReindex ℚ_[p] (Qp p) (basisOverPadicField e) (embeddingEnumeration e))ᵀ with hM
  have hu : IsUnit M.det := by rw [hM, Matrix.det_transpose]; exact (det_ne e).isUnit
  have h1 : M.map (algebraMap (Qp p) B) *ᵥ v = 0 := by
    funext j
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, Pi.zero_apply]
    simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, basisOverPadicField_apply] using h (embeddingEnumeration e j)
  have h2 : (M⁻¹).map (algebraMap (Qp p) B) * M.map (algebraMap (Qp p) B) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  calc v = ((M⁻¹).map (algebraMap (Qp p) B) * M.map (algebraMap (Qp p) B)) *ᵥ v := by rw [h2, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

end EichlerShimuraIwahori.DeterminantNonvanishingKilling
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IntegralKilledSum
variable {p : ℕ} [Fact p.Prime]

theorem gB_apply_aB (g : Γ p) (a : ℤ_[p]) : gB ℤ_[p] g (aB (p := p) ℤ_[p] a) = aB (p := p) ℤ_[p] a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
theorem fB_apply_aB₂ (a : ℤ_[p]) : fB (p := p) ℤ_[p] (aB (p := p) ℤ_[p] a) = aB (p := p) ℤ_[p] a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]
theorem fB_iterate_padicInt (k : ℕ) (a : ℤ_[p]) : (fB (p := p) ℤ_[p])^[k] (aB (p := p) ℤ_[p] a) = aB (p := p) ℤ_[p] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, fB_apply_aB₂]
theorem p_unit : IsUnit (p : BmaxPlusWithCoefficients p ℤ_[p]) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p ℤ_[p]) (p : AmaxWithCoefficients p ℤ_[p])

theorem map_mul_left {a b c : ℕ} (φ : BmaxPlusWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p ℤ_[p]) (hφ : ∀ z, φ (aB (p := p) ℤ_[p] z) = aB (p := p) ℤ_[p] z)
    (X : Matrix (Fin a) (Fin b) ℤ_[p]) (x : Matrix (Fin b) (Fin c) (BmaxPlusWithCoefficients p ℤ_[p])) :
    ((X.map (aB (p := p) ℤ_[p]) : Matrix (Fin a) (Fin b) (BmaxPlusWithCoefficients p ℤ_[p])) * x).map φ =
      (X.map (aB (p := p) ℤ_[p]) : Matrix (Fin a) (Fin b) (BmaxPlusWithCoefficients p ℤ_[p])) * x.map φ := by
  rw [Matrix.map_mul]; congr 1; ext i j; exact hφ _

theorem iter_mul_left {a b c : ℕ} (k : ℕ) (X : Matrix (Fin a) (Fin b) ℤ_[p]) (x : Matrix (Fin b) (Fin c) (BmaxPlusWithCoefficients p ℤ_[p])) :
    ((X.map (aB (p := p) ℤ_[p]) : Matrix (Fin a) (Fin b) (BmaxPlusWithCoefficients p ℤ_[p])) * x).map (fB (p := p) ℤ_[p])^[k] =
      (X.map (aB (p := p) ℤ_[p]) : Matrix (Fin a) (Fin b) (BmaxPlusWithCoefficients p ℤ_[p])) * x.map (fB (p := p) ℤ_[p])^[k] := by
  have h : (fB (p := p) ℤ_[p])^[k] = ⇑((fB (p := p) ℤ_[p]) ^ k) := (RingHom.coe_pow _ k).symm
  rw [h]
  exact map_mul_left _ (fun z => by rw [← h]; exact fB_iterate_padicInt k z) X x

theorem map_aB_prime_pow_smul_one {n : ℕ} (k : ℕ) : ((p : ℤ_[p]) ^ k • (1 : Matrix (Fin n) (Fin n) ℤ_[p])).map (aB (p := p) ℤ_[p]) =
    ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k) • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem integralFrobeniusSumKills_of_intertwining {n : ℕ} {H : Subgroup (Γ p)} {σ σ' : Γ p → GL (Fin n) ℤ_[p]} {f E k : ℕ}
    {T T' : ℕ → Matrix (Fin n) (Fin n) ℤ_[p]} {X Y : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hX : ∀ g ∈ H, (σ g).val * X = X * (σ' g).val) (hYX : Y * X = (p : ℤ_[p]) ^ k • 1)
    (hT : ∀ e < E, T e * X = X * T' e) (h : EichlerShimuraIwahori.IntegralFrobeniusSumKills H σ f E T) : EichlerShimuraIwahori.IntegralFrobeniusSumKills H σ' f E T' := by
  intro x hx
  have hinv : BreuilKisin.Inv H σ ((X.map (aB (p := p) ℤ_[p]) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])) * x) := by
    intro g hg
    rw [map_mul_left _ (gB_apply_aB g) X x, ← Matrix.mul_assoc, ← Matrix.map_mul, hX g hg, Matrix.map_mul,
      Matrix.mul_assoc, hx g hg]
  have h0 := h _ hinv
  have e1 : ∀ e ∈ Finset.range E, (T e).map (aB (p := p) ℤ_[p]) * ((X.map (aB (p := p) ℤ_[p]) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])) * x).map (fB (p := p) ℤ_[p])^[f * e] =
      X.map (aB (p := p) ℤ_[p]) * ((T' e).map (aB (p := p) ℤ_[p]) * x.map (fB (p := p) ℤ_[p])^[f * e]) := fun e he => by
    rw [iter_mul_left, ← Matrix.mul_assoc, ← Matrix.map_mul, hT e (Finset.mem_range.1 he), Matrix.map_mul,
      Matrix.mul_assoc]
  rw [Finset.sum_congr rfl e1, ← Matrix.mul_sum] at h0
  have h1 := congrArg (fun M => Y.map (aB (p := p) ℤ_[p]) * M) h0
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, hYX, Matrix.mul_zero, map_aB_prime_pow_smul_one, Matrix.smul_mul,
    Matrix.one_mul] at h1
  exact ((p_unit (p := p)).pow k).smul_eq_zero.1 h1

theorem map_sum' {J : Type} [Fintype J] {a b : ℕ} (M : J → Matrix (Fin a) (Fin b) ℤ_[p]) :
    (∑ j, M j).map (aB (p := p) ℤ_[p]) = ∑ j, (M j).map (aB (p := p) ℤ_[p]) := by
  ext i l; simp [Matrix.sum_apply]

theorem kilZ_sum_of_intertwiners {J : Type} [Fintype J] {n : J → ℕ} {s : ℕ} {H : Subgroup (Γ p)} {σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]}
    {τ : Γ p → GL (Fin s) ℤ_[p]} {I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p]} {R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p]}
    {f E : ℕ} {T : ∀ j, ℕ → Matrix (Fin (n j)) (Fin (n j)) ℤ_[p]}
    (hR : ∀ j g, R j * (τ g).val = (σ j g).val * R j) (h : ∀ j, EichlerShimuraIwahori.IntegralFrobeniusSumKills H (σ j) f E (T j)) :
    EichlerShimuraIwahori.IntegralFrobeniusSumKills H τ f E fun e => ∑ j, I j * T j e * R j := by
  intro x hx
  have hinv : ∀ j, BreuilKisin.Inv H (σ j) (((R j).map (aB (p := p) ℤ_[p]) : Matrix (Fin (n j)) (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) * x) := fun j g hg => by
    rw [map_mul_left _ (gB_apply_aB g) (R j) x, ← Matrix.mul_assoc, ← Matrix.map_mul, ← hR j g, Matrix.map_mul,
      Matrix.mul_assoc, hx g hg]
  have e1 : ∀ e ∈ Finset.range E, (∑ j, I j * T j e * R j).map (aB (p := p) ℤ_[p]) * x.map (fB (p := p) ℤ_[p])^[f * e] =
      ∑ j, (I j).map (aB (p := p) ℤ_[p]) * ((T j e).map (aB (p := p) ℤ_[p]) * (((R j).map (aB (p := p) ℤ_[p]) : Matrix (Fin (n j)) (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) * x).map (fB (p := p) ℤ_[p])^[f * e]) :=
    fun e _ => by
      rw [map_sum', Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iter_mul_left, Matrix.map_mul, Matrix.map_mul]
      simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Matrix.mul_sum, h j _ (hinv j), Matrix.mul_zero]

end EichlerShimuraIwahori.IntegralKilledSum
end
end
