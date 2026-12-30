import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.TwistedReductionFrobenius
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Charts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrameFactors
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FamilyValuations
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def levExt (i j : Lev D) : Lev D where
  n := i.n
  t := i.t
  r := i.r + j.r
  m := i.m * j.m
  x := Fin.append i.x j.x
  hn := i.hn
  ht := i.ht
  hm := Nat.mul_pos i.hm j.hm
  hx := fun s => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) s
    · rw [Fin.append_left, mul_comm, mul_smul]; exact nsmul_mem (i.hx a) _
    · rw [Fin.append_right, mul_smul]; exact nsmul_mem (j.hx a) _

def objAdd {i : Lev D} (j : Lev D) {T : Type} [CommRing T] (v : NaiveModuliObject₂ i T) (q : Fin j.r → v.X.Pt (𝟙 _))
    (hq : ∀ s, (i.m * j.m) • q s = 0) : NaiveModuliObject₂ (levExt i j) T where
  u := v.u
  theta := v.theta
  ι := v.ι
  nrm := v.nrm
  ros := v.ros
  Q := Fin.append v.Q q
  Q_tors s := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) s
    · rw [Fin.append_left]
      show (i.m * j.m) • v.Q a = 0
      rw [mul_comm, mul_smul, v.Q_tors, smul_zero]
    · rw [Fin.append_right]
      exact hq a

abbrev forgetLevelObject {j : Lev D} {T : Type} [CommRing T] (u : NaiveModuliObject₂ j T) {t : ℕ} (hk : KEq u.X u.u.pol t) : PObj D t T :=
  ⟨u.X, u.ι, u.u.pol, u.u.pol_isInvertible, hk, u.nrm, u.ros⟩
end

def TorExt : Prop := ∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] [Algebra R R']
  [IsIntegrallyClosedIn R R'] (g : ℕ) (X : AbS R g) (X' : AbS R' g) (gA : X'.A ⟶ X.A) (m : ℕ) (x' : X'.Pt (𝟙 _)),
  IsBC (algebraMap R R') X X' gA → 0 < m → m • x' = 0 →
  ∃ x : X.Pt (𝟙 _), m • x = 0 ∧ x'.1 ≫ gA = UnitaryShimuraModels.spm (algebraMap R R') ≫ x.1

def Chart : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (Z Y : UnitaryShimuraModels.SmallScheme₄) (f : Z ⟶ UnitaryShimuraModels.Sp (LocalizedIntegers w)) (g : Y ⟶ UnitaryShimuraModels.Sp k)
  (j : Y ⟶ Z) (V : Z.Opens) (v : Over k w) (y y' : UnitarySimilitudeShimura.Pts f v.toO) (σ : primeResidueField v.P →+* primeResidueField v.P),
  LocallyOfFiniteType f → IsReduced Z → IsIntegrallyClosedInGenericFibre f → IsPullback j g f (UnitaryShimuraModels.spm (LocalizedIntegers.toK w)) → ⊤ ≤ y.1 ⁻¹ᵁ V →
  UnitaryShimuraModels.spm (residue _) ≫ y'.1 = UnitaryShimuraModels.spm σ ≫ UnitaryShimuraModels.spm (residue _) ≫ y.1 →
  ∃ (A A' : Type) (_ : CommRing A) (_ : CommRing A') (_ : Algebra A A') (ρ : LocalizedIntegers w →+* A) (s : k →+* A')
    (ι : UnitaryShimuraModels.Sp A ⟶ Z) (x : UnitaryShimuraModels.Sp A' ⟶ Y) (β β' : A →+* ClosureValuationRing v.P) (γ γ' : A' →+* Qb),
    ρ.FiniteType ∧ IsIntegrallyClosedIn A A' ∧ ι ≫ f = UnitaryShimuraModels.spm ρ ∧ ⊤ ≤ ι ⁻¹ᵁ V ∧ x ≫ g = UnitaryShimuraModels.spm s ∧
    x ≫ j = UnitaryShimuraModels.spm (algebraMap A A') ≫ ι ∧ s.comp (LocalizedIntegers.toK w) = (algebraMap A A').comp ρ ∧
    (∀ a : A', a ≠ 0 → ∃ φ : A' →+* Qb, φ a ≠ 0 ∧ φ.comp s = algebraMap k Qb) ∧
    UnitaryShimuraModels.spm β ≫ ι = y.1 ∧ UnitaryShimuraModels.spm β' ≫ ι = y'.1 ∧ β.comp ρ = v.toO ∧ β'.comp ρ = v.toO ∧
    (residue _).comp β' = σ.comp ((residue _).comp β) ∧
    γ.comp (algebraMap A A') = (ClosureValuationRing.toQ v.P).comp β ∧ γ'.comp (algebraMap A A') = (ClosureValuationRing.toQ v.P).comp β' ∧
    γ.comp s = algebraMap k Qb ∧ γ'.comp s = algebraMap k Qb

def GenSec : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (i j : Lev c.D) (R : Type) [CommRing R]
  (S : UnitaryShimuraModels.Mod i R) (r : R →+* c.k) (a : T.S (c.b.K (levExt i j)) ⟶ S.M) (A : Type) [CommRing A] (s : c.k →+* A)
  (x : UnitaryShimuraModels.Sp A ⟶ T.S (c.b.K (levExt i j))) (u : NaiveModuliObject₂ i A), ReductionValuativeLifting.Hy →
  (∀ p o, UnitaryShimuraModels.IsImageAtLevel₂ i p o → (T.pt _ (L.cls p)).1 ≫ a = S.pt ((algebraMap c.k Qb).comp r) o) →
  x ≫ T.f _ = UnitaryShimuraModels.spm s → (∀ b : A, b ≠ 0 → ∃ φ : A →+* Qb, φ b ≠ 0 ∧ φ.comp s = algebraMap c.k Qb) →
  x ≫ a = S.pt (s.comp r) u →
  ∃ (q : Fin j.r → u.X.Pt (𝟙 _)) (hq : ∀ b, (i.m * j.m) • q b = 0), ∀ (φ : A →+* Qb) (p : InfiniteLevelPoint₂ c.D (sQ c.k))
    (o : NaiveModuliObject₂ (levExt i j) Qb) (g : o.X.A ⟶ (objAdd j u q hq).X.A), φ.comp s = algebraMap c.k Qb →
    UnitaryShimuraModels.spm φ ≫ x = (T.pt _ (L.cls p)).1 → (objAdd j u q hq).IsNaiveObjectBaseChange₂ φ o g → UnitaryShimuraModels.IsImageAtLevel₂ (levExt i j) p o

def ChartObj : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (j : Lev c.D) (A : Type) [CommRing A] (ρ : h.R →+* A) (u : NaiveModuliObject₂ j A)
  (hk : KEq u.X u.u.pol c.t) (β : A →+* c.𝒪) (B : c.B) (p : c.P) (M : c.M B p) (o : NaiveModuliObject₂ j c.Ω)
  (go : o.X.A ⟶ u.X.A), ReductionValuativeLifting.Hy → j.t = c.t → ρ.FiniteType → β.comp ρ = h.r →
  KottwitzCondition₂ c.D (ρ.comp h.s₀) u.X u.ι → u.IsNaiveObjectBaseChange₂ (c.𝒪.subtype.comp β) o go → UnitaryShimuraModels.IsImageAtLevel₂ j p o →
  ∃ g : M.v.X.A ⟶ u.X.A, (forgetLevelObject u hk).IsPolarisedObjectBaseChange ((residue _).comp β) M.v g ∧
    (∀ b, (M.sp ((j.n : ℚ)⁻¹ • c.D.e b)).1 ≫ g = UnitaryShimuraModels.spm ((residue _).comp β) ≫ (u.u.P b).1) ∧
    ∀ b, (M.sp (j.x b)).1 ≫ g = UnitaryShimuraModels.spm ((residue _).comp β) ≫ (u.Q b).1

def ChartFr : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (j : Lev c.D) (A : Type) [CommRing A] (ρ : h.R →+* A) (u : NaiveModuliObject₂ j A)
  (β β' : A →+* c.𝒪) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (σ : c.κ →+* c.κ)
  (o o' : NaiveModuliObject₂ j c.Ω) (go : o.X.A ⟶ u.X.A) (go' : o'.X.A ⟶ u.X.A), ReductionValuativeLifting.Hy → j.t = c.t → ρ.FiniteType →
  β.comp ρ = h.r → β'.comp ρ = h.r → KEq u.X u.u.pol c.t → KottwitzCondition₂ c.D (ρ.comp h.s₀) u.X u.ι →
  u.IsNaiveObjectBaseChange₂ (c.𝒪.subtype.comp β) o go → UnitaryShimuraModels.IsImageAtLevel₂ j p o → u.IsNaiveObjectBaseChange₂ (c.𝒪.subtype.comp β') o' go' → UnitaryShimuraModels.IsImageAtLevel₂ j p' o' →
  (residue _).comp β' = σ.comp ((residue _).comp β) → M.FrMatch M' σ j.Pts

def TorLevEx : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (j : Lev c.D) (v : Over c.k w) (q q' : T.Pt), c.b.K j ≤ c.b.K i →
    Z.rd (c.b.K j) v q = Z.rd (c.b.K j) v q' →
    ∃ θ, IntegralPointModel.Match ((Cx.fam (X v) hi S hp L H hN).M q) ((Cx.fam (X v) hi S hp L H hN).M q')
      (fun y => i.Pts y ∨ j.Pts y) θ
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS

theorem sec_of_finite {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] [IsIntegrallyClosedIn R R'] {Y : UnitaryShimuraModels.SmallScheme₄}
    (f : Y ⟶ UnitaryShimuraModels.Sp R) [IsFinite f] (y : UnitaryShimuraModels.Sp R' ⟶ Y) (hy : y ≫ f = UnitaryShimuraModels.spm (algebraMap R R')) :
    ∃ x : UnitaryShimuraModels.Sp R ⟶ Y, x ≫ f = 𝟙 _ ∧ UnitaryShimuraModels.spm (algebraMap R R') ≫ x = y := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  have hU : IsAffineOpen (⊤ : Y.Opens) := isAffineOpen_top Y
  let ρ : R →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ ⊤ le_top).hom
  have hf : hU.fromSpec ≫ f = UnitaryShimuraModels.spm ρ := ShimuraModelExistence.fromSpec_f f hU
  have H : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; exact fun _ _ => trivial
  have hψ : ∃ ψ : Γ(Y, ⊤) →+* R', y = UnitaryShimuraModels.spm ψ ≫ hU.fromSpec :=
    ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec y H)).hom, (IsOpenImmersion.lift_fac hU.fromSpec y H).symm.trans (by
      congr 1; exact (Spec.map_preimage _).symm)⟩
  obtain ⟨ψ, hψ⟩ := hψ
  have hψρ : ψ.comp ρ = algebraMap R R' := by
    have e : UnitaryShimuraModels.spm (ψ.comp ρ) = UnitaryShimuraModels.spm (algebraMap R R') := by
      rw [AbS.specMap_comp₂₈, ← hf, ← Category.assoc, ← hψ, hy]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hfin : ρ.Finite := by
    have h1 : (f.appLE ⊤ ⊤ le_top).hom.Finite := by
      have := f.finite_appTop
      rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app] at this
      exact this
    exact h1.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  have hint : ∀ b, ∃ a : R, algebraMap R R' a = ψ b := fun b => by
    refine IsIntegrallyClosedIn.isIntegral_iff.1 ?_
    have h1 : ρ.IsIntegralElem b := hfin.to_isIntegral b
    have h2 := RingHom.IsIntegralElem.map h1 ψ
    rw [hψρ] at h2
    exact h2
  have hinj : Function.Injective (algebraMap R R') := IsIntegralClosure.algebraMap_injective R R R'
  choose χ hχ using hint
  let χ' : Γ(Y, ⊤) →+* R :=
    { toFun := χ
      map_one' := hinj (by rw [hχ, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hχ, map_mul, map_mul, hχ, hχ])
      map_zero' := hinj (by rw [hχ, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hχ, map_add, map_add, hχ, hχ]) }
  have e1 : (algebraMap R R').comp χ' = ψ := RingHom.ext hχ
  have e2 : χ'.comp ρ = RingHom.id R := RingHom.ext fun a => hinj (by
    exact (hχ _).trans (RingHom.congr_fun hψρ a))
  refine ⟨UnitaryShimuraModels.spm χ' ≫ hU.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, hf, ← AbS.specMap_comp₂₈, e2, AbS.specMap_id₁₀]
  · rw [← Category.assoc, ← AbS.specMap_comp₂₈, e1, hψ]

theorem torExt_holds : TorExt := by
  intro R R' _ _ _ _ _ g X X' gA m x' hb hm hx
  have hfin : IsFinite (Hom.m (m • Hom.id X)) :=
    (isogOf_holds R g X X (m • Hom.id X) (Hom.id X) m hm (Hom.id_comp _)).1.1
  let y₀ : X.Pt (UnitaryShimuraModels.spm (algebraMap R R')) := Obj.pu hb (𝟙 _) _ (Category.id_comp _) x'
  have hy₀ : m • y₀ = 0 := by
    show m • Obj.pu hb (𝟙 _) _ (Category.id_comp _) x' = 0
    rw [← map_nsmul, hx, map_zero]
  have h1 : y₀.1 ≫ Hom.m (m • Hom.id X) = UnitaryShimuraModels.spm (algebraMap R R') ≫ Cl.e0 X := by
    have := congrArg Subtype.val ((Cl.app_nsmul_id m _ y₀).trans hy₀)
    exact this.trans (Cl.zero_val X _)
  obtain ⟨x, hx1, hx2⟩ := sec_of_finite (pullback.snd (Hom.m (m • Hom.id X)) (Cl.e0 X))
    (pullback.lift _ _ h1) (pullback.lift_snd _ _ _)
  have hov : (x ≫ pullback.fst (Hom.m (m • Hom.id X)) (Cl.e0 X)) ≫ X.f = 𝟙 _ := by
    refine (congrArg ((x ≫ pullback.fst _ _) ≫ ·) (Hom.over (m • Hom.id X)).symm).trans ?_
    show (x ≫ pullback.fst _ _) ≫ Hom.m (m • Hom.id X) ≫ X.f = _
    rw [Category.assoc, pullback.condition_assoc, Cl.e0_f, Category.comp_id, hx1]
  refine ⟨⟨_, hov⟩, ?_, ?_⟩
  · refine (Cl.app_nsmul_id m _ _).symm.trans (Subtype.ext ?_)
    show (x ≫ pullback.fst _ _) ≫ Hom.m (m • Hom.id X) = Cl.e0 X
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx1, Category.id_comp]
  · show y₀.1 = UnitaryShimuraModels.spm _ ≫ x ≫ pullback.fst _ _
    rw [← Category.assoc, hx2, pullback.lift_fst]

theorem chartFr_of (co : ChartObj) : ChartFr := by
  intro c h j A _ ρ u β β' B B' p p' M M' σ o o' go go' H ht hft e e' hk hK b l b' l' hσ
  have k1 := co c h j A ρ u hk β B p M o go H ht hft e hK b l
  have k2 := co c h j A ρ u hk β' B' p' M' o' go' H ht hft e' hK b' l'
  obtain ⟨g, hg, gP, gQ⟩ := k1
  obtain ⟨g', hg', gP', gQ'⟩ := k2
  rw [hσ] at hg' gP' gQ'
  have w' : g' ≫ u.X.f = (M'.v.X.f ≫ UnitaryShimuraModels.spm σ) ≫ UnitaryShimuraModels.spm ((residue _).comp β) := by
    rw [Category.assoc, ← AbS.specMap_comp₂₈]; exact hg'.1.pb.w
  let a : M'.v.X.A ⟶ M.v.X.A := hg.1.pb.lift g' (M'.v.X.f ≫ UnitaryShimuraModels.spm σ) w'
  have a1 : a ≫ g = g' := hg.1.pb.lift_fst _ _ _
  have a2 : a ≫ M.v.X.f = M'.v.X.f ≫ UnitaryShimuraModels.spm σ := hg.1.pb.lift_snd _ _ _
  refine ⟨a, ReductionValuativeLifting.baseChange_of_baseChange_comp hg (a1 ▸ hg') a2, fun y hy => ?_⟩
  have key : ∀ ζ : UnitaryShimuraModels.Sp A ⟶ u.X.A, ReductionValuativeLifting.spv M y ≫ g = UnitaryShimuraModels.spm ((residue _).comp β) ≫ ζ →
      ReductionValuativeLifting.spv M' y ≫ g' = UnitaryShimuraModels.spm (σ.comp ((residue _).comp β)) ≫ ζ →
      ReductionValuativeLifting.spv M' y ≫ a = UnitaryShimuraModels.spm σ ≫ ReductionValuativeLifting.spv M y := fun ζ h1 h2 => by
    apply hg.1.pb.hom_ext
    · rw [Category.assoc, a1, h2, Category.assoc, h1, AbS.specMap_comp₂₈ _ σ, Category.assoc]
    · rw [Category.assoc, a2, ← Category.assoc, ReductionValuativeLifting.specialization_comp_structureMap, Category.assoc, ReductionValuativeLifting.specialization_comp_structureMap, Category.id_comp,
        Category.comp_id]
  rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact key _ (gP b) (gP' b)
  · exact key _ (gQ b) (gQ' b)
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem mem_levExt {i j : Lev D} (δ : D.G) :
    δ ∈ (levExt i j).K ↔ δ ∈ i.K ∧ ∀ s, δ • j.x s - j.x s ∈ D.Λ := by
  show (_ ∧ _ ∧ ∀ s : Fin (i.r + j.r), δ • Fin.append i.x j.x s - Fin.append i.x j.x s ∈ D.Λ) ↔ (_ ∧ _ ∧ _) ∧ _
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  tauto

theorem n_pos (j : Lev D) : 0 < j.n := by have := j.hn; omega

theorem mem_levFull {i j : Lev D} (δ : D.G) : δ ∈ (levExt i (j.full j.n (n_pos j))).K ↔ δ ∈ i.K ∧ δ ∈ j.K := by
  rw [mem_levExt]
  show (_ ∧ ∀ s : Fin (j.r + 2 * D.g), δ • Fin.append j.x (fun b => (j.n : ℚ)⁻¹ • D.e b) s -
    Fin.append j.x (fun b => (j.n : ℚ)⁻¹ • D.e b) s ∈ D.Λ) ↔ _ ∧ _ ∧ _ ∧ _
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  exact ⟨fun h => ⟨h.1, h.1.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2.2, h.2.2.1⟩⟩

theorem pts_levFull {i j : Lev D} {y : D.V} (h : i.Pts y ∨ j.Pts y) : (levExt i (j.full j.n (n_pos j))).Pts y := by
  rcases h with (⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact .inl ⟨b, rfl⟩
  · exact .inr ⟨Fin.castAdd _ b, (Fin.append_left _ _ _).symm⟩
  · exact .inr ⟨Fin.natAdd _ (Fin.natAdd _ b), ((Fin.append_right i.x (j.full j.n (n_pos j)).x _).trans
      (Fin.append_right j.x (fun b => (j.n : ℚ)⁻¹ • D.e b) b)).symm⟩
  · exact .inr ⟨Fin.natAdd _ (Fin.castAdd _ b), ((Fin.append_right i.x (j.full j.n (n_pos j)).x _).trans
      (Fin.append_left j.x (fun b => (j.n : ℚ)⁻¹ • D.e b) b)).symm⟩

theorem levelObject_baseChange_comp {i : Lev D} {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {φ : T →+* T'}
    {ψ : T' →+* T''} {u : NaiveModuliObject₂ i T} {u' : NaiveModuliObject₂ i T'} {u'' : NaiveModuliObject₂ i T''} {a : u'.X.A ⟶ u.X.A} {b : u''.X.A ⟶ u'.X.A}
    (h : u.IsNaiveObjectBaseChange₂ φ u' a) (h' : u'.IsNaiveObjectBaseChange₂ ψ u'' b) : u.IsNaiveObjectBaseChange₂ (ψ.comp φ) u'' (b ≫ a) := by
  have key : ∀ (x : UnitaryShimuraModels.Sp T ⟶ u.X.A) (x' : UnitaryShimuraModels.Sp T' ⟶ u'.X.A) (x'' : UnitaryShimuraModels.Sp T'' ⟶ u''.X.A),
      x' ≫ a = UnitaryShimuraModels.spm φ ≫ x → x'' ≫ b = UnitaryShimuraModels.spm ψ ≫ x' → x'' ≫ b ≫ a = UnitaryShimuraModels.spm (ψ.comp φ) ≫ x := fun x x' x'' e e' => by
    rw [← Category.assoc, e', Category.assoc, e, AbS.specMap_comp₂₈, Category.assoc]
  refine ⟨h.1.comp h'.1, fun c => by rw [reassoc_of% h'.2.1 c, h.2.1, Category.assoc], ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨e1⟩ := ReductionValuativeLifting.pullback_pullback_iso b a _ rfl u.u.pol_isInvertible
    obtain ⟨e2⟩ := h.2.2.1
    obtain ⟨e3⟩ := h'.2.2.1
    exact ⟨e1.symm ≪≫ (Scheme.Modules.pullback b).mapIso e2 ≪≫ e3⟩
  · exact key _ _ _ (h.2.2.2.1 s) (h'.2.2.2.1 s)
  · exact key _ _ _ (h.2.2.2.2 s) (h'.2.2.2.2 s)

theorem baseChange_objAdd {i j : Lev D} {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'} {u : NaiveModuliObject₂ i T}
    {u' : NaiveModuliObject₂ i T'} {a : u'.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange₂ φ u' a) (q : Fin j.r → u.X.Pt (𝟙 _)) (hq)
    (q' : Fin j.r → u'.X.Pt (𝟙 _)) (hq') (e : ∀ b, (q' b).1 ≫ a = UnitaryShimuraModels.spm φ ≫ (q b).1) :
    (objAdd j u q hq).IsNaiveObjectBaseChange₂ φ (objAdd j u' q' hq') a := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun s => ?_⟩
  refine Fin.addCases (fun b => ?_) (fun b => ?_) s
  · exact (congrArg (fun z : u'.X.Pt (𝟙 _) => z.1 ≫ a) (Fin.append_left u'.Q q' b)).trans ((h.2.2.2.2 b).trans
      (congrArg (fun z : u.X.Pt (𝟙 _) => UnitaryShimuraModels.spm φ ≫ z.1) (Fin.append_left u.Q q b)).symm)
  · exact (congrArg (fun z : u'.X.Pt (𝟙 _) => z.1 ≫ a) (Fin.append_right u'.Q q' b)).trans ((e b).trans
      (congrArg (fun z : u.X.Pt (𝟙 _) => UnitaryShimuraModels.spm φ ≫ z.1) (Fin.append_right u.Q q b)).symm)
end

theorem res_tw {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {v : Over c.k w} (X : Cx l v) (σ : primeResidueField v.P →+* primeResidueField v.P)
    {A : Type} [CommRing A] (β β' : A →+* ClosureValuationRing v.P) (h : (residue _).comp β' = σ.comp ((residue _).comp β)) :
    (residue X.𝒪).comp (X.e.toRingHom.comp β') = (twRes X σ).comp ((residue X.𝒪).comp (X.e.toRingHom.comp β)) := by
  have e : ∀ z : ClosureValuationRing v.P, X.ρ (residue X.𝒪 (X.e z)) = residue _ z := fun z =>
    (RingHom.congr_fun X.ρ_res (X.e z)).trans (congrArg (residue _) (X.e.symm_apply_apply z))
  refine RingHom.ext fun a => X.ρ.injective ?_
  show X.ρ (residue X.𝒪 (X.e (β' a))) = X.ρ (X.ρ.symm (σ (X.ρ (residue X.𝒪 (X.e (β a))))))
  rw [RingEquiv.apply_symm_apply, e, e]
  exact RingHom.congr_fun h a

theorem torLev_core (ch : Chart) (gs : GenSec) (te : TorExt) (cf : ChartFr) {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I}
    {L : ShimuraTowerIdentification₂ c T} {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w} {i : Lev c.D} {hi : l.Good i} {S : Sh i (sW w)}
    {hp : IsProper S.f} {X : ∀ v, Cx l v} {H : PointsWithModels.Hy} {hN : HNd l} {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ}
    (hff : FromFam L hi S hp X H hN M) (Z : ITower M) (j : Lev c.D) (v : Over c.k w) (q q' : T.Pt)
    (σ : primeResidueField v.P →+* primeResidueField v.P)
    (hrd : Z.rd (c.b.K (levExt i j)) v q' = UnitaryShimuraModels.spm σ ≫ Z.rd (c.b.K (levExt i j)) v q) :
    IntegralPointModel.FrMatch ((Cx.fam (X v) hi S hp L H hN).M q) ((Cx.fam (X v) hi S hp L H hN).M q') (twRes (X v) σ)
      (levExt i j).Pts := by
  have sK := smK L i
  have sJ := smK L (levExt i j)
  have h1 : ∀ a ∈ c.b.K (levExt i j), (1 : UnitarySimilitudeGroupType c.B c.C)⁻¹ * a * 1 ∈ c.b.K i := fun a ha => by
    obtain ⟨δ, hδ, rfl⟩ := ha
    rw [inv_one, one_mul, mul_one]
    exact ⟨δ, ((mem_levExt δ).1 hδ).1, rfl⟩
  have lK : IwahoriLevelModel₂.IsOpenCompactConjugateInto (c.b.K i) (c.b.K i) := ⟨(T.small_isOpen_isCompact _ sK).1, (T.small_isOpen_isCompact _ sK).2, 1, fun a ha => by simpa using ha⟩
  have lJ : IwahoriLevelModel₂.IsOpenCompactConjugateInto (c.b.K i) (c.b.K (levExt i j)) := ⟨(T.small_isOpen_isCompact _ sJ).1, (T.small_isOpen_isCompact _ sJ).2, 1, h1⟩
  have hiso := hff.iso
  obtain ⟨e, e1, e2, -⟩ := hiso
  have hπ : ∃ π : Z.Z (c.b.K (levExt i j)) ⟶ S.X, π ≫ S.f = Z.f _ ∧ ∀ p o, UnitaryShimuraModels.IsImageAtLevel₂ i p o →
      (T.pt (c.b.K (levExt i j)) (L.cls p)).1 ≫ (Z.j _ sJ lJ ≫ π ≫ S.c) =
        S.pt ((algebraMap c.k Qb).comp (LocalizedIntegers.toK w)) o := by
    refine ⟨Z.τ 1 _ _ lJ lK h1 ≫ Z.e.hom ≫ e.hom, ?_, fun p o l => Eq.trans ?_ (e2 p o l)⟩
    · rw [Category.assoc, Category.assoc, ← e1, Z.e_over, Z.τ_over]
    · simp only [Category.assoc]
      rw [reassoc_of% (Z.j_t 1 _ _ sJ sK lJ lK h1), reassoc_of% (T.pt_t 1 _ _ sJ sK h1), T.act_one,
        reassoc_of% (Z.j_K sK lK)]
  obtain ⟨π, hπ, ha⟩ := hπ
  have hU := ReductionValuativeLifting.exists_affine ((Z.pt (c.b.K (levExt i j)) v q).1 ≫ π)
  obtain ⟨U, hU, hyU⟩ := hU
  have hpr := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj (Z.proj _ lJ)
  have hc := ch c.k w _ _ (Z.f _) (T.f _) (Z.j _ sJ lJ) (π ⁻¹ᵁ U) v (Z.pt _ v q) (Z.pt _ v q') σ inferInstance
    (Z.red _ lJ) (Z.norm _ lJ) (Z.j_isPullback _ sJ lJ) hyU hrd
  obtain ⟨A, A', _, _, _, ρ, s, ι, x, β, β', γ, γ', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    c16, c17⟩ := hc
  have hu := S.pt_surj ρ (ι ≫ π ≫ S.c) (by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (ι ≫ ·) hπ).trans c3)
  obtain ⟨u, hu⟩ := hu
  have := localRing_dvr w
  have hKK := ((H.rd.sh c.k c.D i (LocalizedIntegers w) (sW w) (toLocalRing_injective w) (ReductionValuativeLifting.ok ((X v).primeProjectiveModelSetting hi S hp))).2 S).2 A ρ u (ι ≫ π) U hU
    c4 (by rw [hu, Category.assoc])
  have hb := (H.rd.ob c.k c.D A A' (algebraMap A A')).1 i u
  obtain ⟨u', g, hb⟩ := hb
  have hx : x ≫ (Z.j _ sJ lJ ≫ π ≫ S.c) = S.pt (s.comp (LocalizedIntegers.toK w)) u' := by
    rw [c7, S.pt_bc ρ _ u u' g hb, hu, ← Category.assoc, c6, Category.assoc]
  have hg := gs c T L i j (LocalizedIntegers w) S.toMod (LocalizedIntegers.toK w) _ A' s x u' H.rd ha c5 c8 hx
  obtain ⟨q₁, hq₁, hlv⟩ := hg
  have : IsNoetherianRing A := by
    let _ := ρ.toAlgebra
    have : Algebra.FiniteType (LocalizedIntegers w) A := c1
    exact Algebra.FiniteType.isNoetherianRing (LocalizedIntegers w) A
  choose q₀ hq₀ hq₀' using fun b => te A A' _ u.X u'.X g (i.m * j.m) (q₁ b) hb.1 (Nat.mul_pos i.hm j.hm) (hq₁ b)
  have hb' := baseChange_objAdd hb q₀ hq₀ q₁ hq₁ hq₀'
  have side : ∀ (r : T.Pt) (β : A →+* ClosureValuationRing v.P) (γ : A' →+* Qb), UnitaryShimuraModels.spm β ≫ ι = (Z.pt _ v r).1 →
      γ.comp (algebraMap A A') = (ClosureValuationRing.toQ v.P).comp β → γ.comp s = algebraMap c.k Qb →
      ∃ (o : NaiveModuliObject₂ (levExt i j) Qb) (go : o.X.A ⟶ (objAdd j u q₀ hq₀).X.A),
        (objAdd j u q₀ hq₀).IsNaiveObjectBaseChange₂ ((X v).𝒪.subtype.comp ((X v).e.toRingHom.comp β)) o go ∧
        UnitaryShimuraModels.IsImageAtLevel₂ (levExt i j) (Cx.sec L r) o := by
    intro r β γ a1 a2 a3
    have ho := (H.rd.ob c.k c.D A' Qb γ).1 _ (objAdd j u' q₁ hq₁)
    obtain ⟨o, g', hbo⟩ := ho
    have hpt : UnitaryShimuraModels.spm γ ≫ x = (T.pt (c.b.K (levExt i j)) (L.cls (Cx.sec L r))).1 := by
      rw [Cx.cls_sec]
      apply (Z.j_isPullback _ sJ lJ).hom_ext
      · rw [Category.assoc, c6, ← Category.assoc, ← AbS.specMap_comp₂₈, a2, AbS.specMap_comp₂₈, Category.assoc, a1]
        exact Z.pt_j _ sJ lJ v r
      · rw [Category.assoc, c5, ← AbS.specMap_comp₂₈, a3]
        exact (T.pt _ r).2.symm
    have e3 : (X v).𝒪.subtype.comp ((X v).e.toRingHom.comp β) = γ.comp (algebraMap A A') := by
      rw [a2]; exact RingHom.ext fun a => (X v).val _
    exact ⟨o, g' ≫ g, e3 ▸ levelObject_baseChange_comp hb' hbo, hlv γ (Cx.sec L r) o g' a3 hpt hbo⟩
  have s1 := side q β γ c9 c14 c16
  have s2 := side q' β' γ' c10 c15 c17
  obtain ⟨o, go, b1, l1⟩ := s1
  obtain ⟨o', go', b2, l2⟩ := s2
  exact cf ((X v).ctx hi) ((X v).primeProjectiveModelSetting hi S hp) (levExt i j) A ρ (objAdd j u q₀ hq₀) ((X v).e.toRingHom.comp β)
    ((X v).e.toRingHom.comp β') _ _ _ _ _ _ (twRes (X v) σ) o o' go go' H.rd rfl c1
    (congrArg (X v).e.toRingHom.comp c11) (congrArg (X v).e.toRingHom.comp c12) hKK.2 hKK.1 b1 l1 b2 l2
    (res_tw (X v) σ β β' c13)

theorem torLevF_of (ch : Chart) (gs : GenSec) (te : TorExt) (cf : ChartFr) : TorLevF := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z j a v q q' σ hjK hσ hrd
  have hK : c.b.K j = c.b.K (levExt i (j.full j.n (n_pos j))) := by
    ext g
    obtain ⟨δ, rfl⟩ := c.b.eG.surjective g
    rw [mem_K, mem_K, mem_levFull]
    exact (and_iff_right_of_imp fun h => mem_K.1 (hjK (mem_K.2 h))).symm
  have hrd' : Z.rd (c.b.K (levExt i (j.full j.n (n_pos j)))) v q' =
      UnitaryShimuraModels.spm σ ≫ Z.rd (c.b.K (levExt i (j.full j.n (n_pos j)))) v q := hK ▸ hrd
  have h := torLev_core ch gs te cf hff Z _ v q q' σ hrd'
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, h1, fun y hy => h2 y (pts_levFull hy)⟩
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS FrameDeterminantsIsogenyFactors

structure IsFramedModel (c : Ctx) {s' : 𝓞 c.k →+* c.Ω} {X : AbS c.Ω c.D.g} {i : c.D.O →+* End X} (F : LieFr c.D s' X i)
    (B : c.B) (Y : AbS B.O c.D.g) (iY : c.D.O →+* End Y) (gY : X.A ⟶ Y.A) (d : Y.Lie) (b : Fin c.D.N → d.V) : Prop where
  bc : IsBC B.O.subtype Y X gY
  lin : ∀ a, Hom.m (End.h (i a)) ≫ gY = gY ≫ Hom.m (End.h (iY a))
  fr : Om.Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp iY (c.D.a : c.D.O)) (B.s₀ (c.D.τ c.D.a))
  tan : IsTangentBaseChange B.O.subtype d F.d gY b (fun j => (F.e j).1)

def IntFr (c : Ctx) {s' : 𝓞 c.k →+* c.Ω} {X : AbS c.Ω c.D.g} {i : c.D.O →+* End X} (F : LieFr c.D s' X i) : Prop :=
  ∃ B Y iY gY d b, IsFramedModel c F B Y iY gY d b

def DetGenericFibreEqDetDifferential : Prop := ∀ (c : Ctx) (s' : 𝓞 c.k →+* c.Ω) (X X' : AbS c.Ω c.D.g) (i : c.D.O →+* End X)
  (i' : c.D.O →+* End X') (F : LieFr c.D s' X i) (F' : LieFr c.D s' X' i') (φ : Hom X X') (hφ : IsOrderLinearHom i i' φ) (B : c.B)
  (Y Y' : AbS B.O c.D.g) (gY : X.A ⟶ Y.A) (gY' : X'.A ⟶ Y'.A) (d : Y.Lie) (d' : Y'.Lie) (φ₀ : Hom Y Y')
  (Dφ : d.V →ₗ[B.O] d'.V) (P : Submodule B.O d.V) (P' : Submodule B.O d'.V) (e : Module.Basis (Fin c.D.N) B.O P)
  (e' : Module.Basis (Fin c.D.N) B.O P') (hmap : ∀ x ∈ P, Dφ x ∈ P'), IsBC B.O.subtype Y' X' gY' →
  Hom.m φ ≫ gY' = gY ≫ Hom.m φ₀ → Lie.IsDifferentialOf d d' φ₀ Dφ → IsTangentBaseChange B.O.subtype d F.d gY (fun j => (e j).1) (fun j => (F.e j).1) →
  IsTangentBaseChange B.O.subtype d' F'.d gY' (fun j => (e' j).1) (fun j => (F'.e j).1) →
  detF F F' φ hφ = ((LinearMap.toMatrix e e' (Dφ.restrict hmap)).det : B.O)

def FramedModelBaseChange : Prop := ∀ (c : Ctx) (s' : 𝓞 c.k →+* c.Ω) (X : AbS c.Ω c.D.g) (i : c.D.O →+* End X) (F : LieFr c.D s' X i)
  (B B₃ : c.B), B.O ≤ B₃.O → (∃ Y iY gY d b, IsFramedModel c F B Y iY gY d b) → ∃ Y iY gY d b, IsFramedModel c F B₃ Y iY gY d b

def IntDet : Prop := ∀ (c : Ctx) (s' : 𝓞 c.k →+* c.Ω) (X X' : AbS c.Ω c.D.g) (i : c.D.O →+* End X)
  (i' : c.D.O →+* End X') (F : LieFr c.D s' X i) (F' : LieFr c.D s' X' i') (φ : Hom X X') (hφ : IsOrderLinearHom i i' φ),
  IntFr c F → IntFr c F' → detF F F' φ hφ ∈ c.𝒪

def ModelIntegralFrame : Prop := ∀ (c : Ctx) (B : c.B) (p : c.P) (M : c.M B p),
  ∃ (d : M.u.X.Lie) (b : Fin c.D.N → d.V) (F : LieFr c.D (c.𝒪.subtype.comp c.s) p.X p.i), IsFramedModel c F B M.u.X M.u.i M.gA d b

def CenDet : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₂ D s) (F : LieFr D s p.X p.i) (z : D.Z) (hz : IsOrderLinearHom p.i p.i (End.h (p.i z))),
  detF F F (End.h (p.i z)) hz = s (D.τ z) ^ D.N

def IsogCen : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (p p' : InfiniteLevelPoint₂ D s) (δ : D.G) (z : D.Z) (φ : Hom p.X p'.X), Rel δ p p' → Rel δ⁻¹ p' p → z ≠ 0 →
  (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η ((z : D.O) • y)) →
  ∃ hφ : IsOrderLinearHom p.i p'.i φ, HasQuasiInverse φ ∧ ∀ (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i),
    detF F F' φ hφ = isogenyFactor F F' δ * s (D.τ z) ^ D.N

def IsReps {k : Type} [Field k] [NumberField k] {w : FinitePlace₂ k} {N : ℕ} (A : Matrix (Fin N) (Fin N) (Kw w))
    (Fs : Finset (Fin N → Kw w)) : Prop :=
  (∀ y ∈ Fs, IntV (A *ᵥ y)) ∧ (∀ y ∈ Fs, ∀ y' ∈ Fs, IntV (y - y') → y = y') ∧
    ∀ y, IntV (A *ᵥ y) → ∃ y' ∈ Fs, IntV (y - y')

def RepsEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) [NeZero D.N] (w : FinitePlace₂ k) (l : Loc D w) (δ : D.G),
  ∃ Fs, IsReps (l.cw δ⁻¹) Fs

def ValRel : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G)
  (F : LieFr c.D (c.𝒪.subtype.comp c.s) p.X p.i) (F' : LieFr c.D (c.𝒪.subtype.comp c.s) p'.X p'.i)
  (Fs : Finset (Fin c.D.N → Kw c.w)), IsNormalisedRealValuation c ν → Rel δ p p' → Rel δ⁻¹ p' p → IsIntegralMatrix₅ (c.l.cw δ⁻¹) → IntFr c F →
  IntFr c F' → IsReps (c.l.cw δ⁻¹) Fs → ν (isogenyFactor F F' δ) = c.D.N * ∑ y ∈ Fs, zv c ν M (c.l.col y)

open UnitarySimilitudeShimura UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def ChartInt : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (v : Over c.k w)
  (X : Cx l v) (H : PointsWithModels.Hy) (hN : HNd l) (M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ) (ob : UnitaryShimuraModels.ModuliObjectBaseChange)
  (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u) (e : M.X ≅ S.X)
  (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
  (ω : UnitaryShimuraModels.Coc S.X) (om : UnitaryShimuraModels.HodgeBundleData S ω) (p : T.Pt) (a : ω.I),
  ⊤ ≤ (Cx.red X hi S hp L H hN p).1 ⁻¹ᵁ ω.U a →
  ∃ h : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a, IntFr (X.ctx hi) (frameAt L e ω en hLv l ob om a p h)

def IsogK : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u) (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
    ∀ (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u),
    (∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1) →
    ∀ (ω : UnitaryShimuraModels.Coc S.X) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
      (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω (a0 x)) (ν : Over c.k w → Qb → ℝ), NuAx ν →
    ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    ∀ p x, x ∈ c.b.K i → FrameDeterminantsIsogenyFactors.isogFam L e ω en hLv l ob om a0 ha0 p x = 1

def IsogVal : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u) (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
    ∀ (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u),
    (∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1) →
    ∀ (ω : UnitaryShimuraModels.Coc S.X) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
      (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω (a0 x)) (ν : Over c.k w → Qb → ℝ), NuAx ν →
    ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    ∀ v p δ a a', UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω a →
      ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω a' →
      ν v (FrameDeterminantsIsogenyFactors.isogFam L e ω en hLv l ob om a0 ha0 p δ) =
        (c.D.N : ℝ) * ∑ᶠ x ∈ kerS ψ δ, torsionPointValuation L hi S hp X H hN ν v p x +
        ν v (FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) (T.act p δ)).1 ≫ M.j) a') -
        ν v (FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a)
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om FrameDeterminantsIsogenyFactors

theorem detGenericFibreEqDetDifferential_holds : DetGenericFibreEqDetDifferential := by
  intro c s' X X' i i' F F' φ hφ B Y Y' gY gY' d d' φ₀ Dφ P P' e e' hmap hb hc hD ht ht'
  let m : Fin c.D.N → Fin c.D.N → B.O := fun j l => LinearMap.toMatrix e e' (Dφ.restrict hmap) l j
  have hm : ∀ j, Dφ (e j).1 = ∑ l, m j l • (e' l).1 := fun j => by
    have h1 := (e'.sum_repr (Dφ.restrict hmap (e j))).symm
    have h2 := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.trans (Finset.sum_congr rfl fun l _ => ?_)
    simp only [m, LinearMap.toMatrix_apply]
  have t1 : IsTangentBaseChange B.O.subtype d' F'.d gY' (fun j => Dφ (e j).1) (fun j => dOf F F' φ (F.e j).1) :=
    tangentBaseChange_iff_forall.2 fun j => tan_D hc hD (dOf_spec F F' φ) (tangentBaseChange_iff_forall.1 ht j)
  have t2 := tan_lin hb t1 ht' m hm
  unfold detF
  rw [detIn_eq]
  have e3 : LinearMap.toMatrix F.e F'.e ((dOf F F' φ).restrict
      (d_plus hφ (dOf_spec F F' φ) F.hD F'.hD (c.D.a : c.D.O) _)) =
      B.O.subtype.mapMatrix (LinearMap.toMatrix e e' (Dφ.restrict hmap)) := by
    ext l j
    rw [LinearMap.toMatrix_apply]
    have h3 : (dOf F F' φ).restrict (d_plus hφ (dOf_spec F F' φ) F.hD F'.hD (c.D.a : c.D.O) _) (F.e j) =
        ∑ r, B.O.subtype (m j r) • F'.e r := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact t2 j
    rw [h3, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [e3, ← RingHom.map_det]
  rfl

theorem cenDet_holds : CenDet := by
  intro k _ _ D Ω _ _ _ s p F z hz
  obtain ⟨d, Dv, hD, hc, -⟩ := p.kott
  obtain ⟨L, hL, -⟩ := lieD_holds Ω D.g D.g p.X p.X F.d d (Hom.id p.X)
  obtain ⟨L', hL', -⟩ := lieD_holds Ω D.g D.g p.X p.X d F.d (Hom.id p.X)
  have hLL : L' ∘ₗ L = LinearMap.id := by
    have := isDifferential_comp hL hL'
    rw [Hom.comp_id] at this
    exact isDifferential_unique₂ this (isDifferential_id F.d)
  have hinj : Function.Injective L := fun x y h => by
    have h1 := LinearMap.congr_fun hLL x
    have h2 := LinearMap.congr_fun hLL y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, h]
  have cm := d_comm (orderLinear_id₂ p.i) hL F.hD hD
  have key : ∀ x ∈ LinearMap.ker (F.Dv (D.a : D.O) - s (D.τ D.a) • (1 : Module.End Ω F.d.V)),
      F.Dv (z : D.O) x = s (D.τ z) • x := fun x hx => by
    have h1 := d_plus (orderLinear_id₂ p.i) hL F.hD hD (D.a : D.O) _ x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
    have h2 := hc z (L x) h1
    apply hinj
    rw [map_smul, ← h2]
    exact LinearMap.congr_fun (cm (z : D.O)) x
  have e1 : dOf F F (End.h (p.i z)) = F.Dv (z : D.O) := isDifferential_unique₂ (dOf_spec F F _) (F.hD _)
  unfold detF
  rw [detIn_eq]
  have e2 : (dOf F F (End.h (p.i z))).restrict (d_plus hz (dOf_spec F F _) F.hD F.hD (D.a : D.O) (s (D.τ D.a))) =
      s (D.τ z) • LinearMap.id := by
    ext x
    rw [LinearMap.restrict_coe_apply, e1, key x.1 x.2]
    rfl
  rw [e2, map_smul, LinearMap.toMatrix_id, det_smul, det_one, mul_one, Fintype.card_fin]
end IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om FrameDeterminantsIsogenyFactors

theorem framedModelBaseChange_holds : FramedModelBaseChange := by
  intro c s' X i F B B₃ h hY
  obtain ⟨Y, iY, gY, d, b, hb0, hl0, hf0, ht0⟩ := hY
  have h1 := bcEx_holds _ _ (Subring.inclusion h) _ Y
  obtain ⟨Y₃, g₃, hb⟩ := h1
  have h2 := Obj.exists_endRingHom_baseChange bcHom_holds hb
  obtain ⟨e, he⟩ := h2
  have w : gY ≫ Y.f = (X.f ≫ spm B₃.O.subtype) ≫ spm (Subring.inclusion h) := by
    rw [hb0.pb.w, Category.assoc, ← specMap_comp₂₈]; rfl
  have hg : hb.pb.lift _ _ w ≫ g₃ = gY := hb.pb.lift_fst _ _ w
  have hf : hb.pb.lift _ _ w ≫ Y₃.f = X.f ≫ spm B₃.O.subtype := hb.pb.lift_snd _ _ w
  have hb₃ : IsBC B₃.O.subtype Y₃ X (hb.pb.lift _ _ w) := IsBC.cancel hb (by rw [hg]; exact hb0) hf
  have h3 := (lieEx_holds B₃.O _ Y₃).1
  obtain ⟨d₃⟩ := h3
  have h4 := tan_ex hb d d₃ b
  obtain ⟨b₃, hb₃t⟩ := h4
  have hs : (Subring.inclusion h).comp B.s₀ = B₃.s₀ := RingHom.ext fun x => Subtype.ext (by
    have e1 := congrArg (fun f : 𝓞 c.k →+* c.𝒪 => (f x : c.Ω)) B.s_eq
    have e2 := congrArg (fun f : 𝓞 c.k →+* c.𝒪 => (f x : c.Ω)) B₃.s_eq
    simp only [RingHom.comp_apply, B.inc_val, B₃.inc_val] at e1 e2
    exact e1.trans e2.symm)
  refine ⟨Y₃, e.comp iY, hb.pb.lift _ _ w, d₃, b₃, hb₃, fun a => ?_, ?_, ?_⟩
  · apply hb.pb.hom_ext
    · rw [Category.assoc, hg, hl0, Category.assoc, RingHom.comp_apply, he, ← Category.assoc, hg]
    · rw [Category.assoc, hf, ← Category.assoc, Hom.over, Category.assoc, Hom.over, hf]
  · have := isEigenspaceFrame_baseChange hb (fun a => he (iY a)) (Adm.isD_Dv d lieD_holds (iY c.D.a))
      (Adm.isD_Dv d₃ lieD_holds ((e.comp iY) c.D.a)) B.s₀ (GaloisDescentOfHomomorphisms.isUnit_structureMap_dis c B) hf0 hb₃t
    rw [← hs]
    exact this
  · exact tan_cancel hb hb₃ hb₃t (by rw [hg]; exact ht0)

theorem desc_lin (dbc : ModelUniquenessDescent) (c : Ctx) {X X' : AbS c.Ω c.D.g} {i : c.D.O →+* End X} {i' : c.D.O →+* End X'}
    {B : c.B} (hSH : B.IsStrictlyHenselianSubring) {Y Y' : AbS B.O c.D.g} {iY : c.D.O →+* End Y} {iY' : c.D.O →+* End Y'} {gY : X.A ⟶ Y.A}
    {gY' : X'.A ⟶ Y'.A} (hb : IsBC B.O.subtype Y X gY) (hb' : IsBC B.O.subtype Y' X' gY')
    (hl : ∀ a, Hom.m (End.h (i a)) ≫ gY = gY ≫ Hom.m (End.h (iY a)))
    (hl' : ∀ a, Hom.m (End.h (i' a)) ≫ gY' = gY' ≫ Hom.m (End.h (iY' a))) (φ : Hom X X') (hφ : IsOrderLinearHom i i' φ) :
    ∃ φ₀ : Hom Y Y', Hom.m φ ≫ gY' = gY ≫ Hom.m φ₀ ∧ IsOrderLinearHom iY iY' φ₀ := by
  have h := (dbc c).2.2.2 B _ _ Y Y' X X' gY gY' φ hSH hb hb'
  obtain ⟨φ₀, h0⟩ := h
  refine ⟨φ₀, h0, fun a => ReductionValuativeLifting.hom_gen rigid_holds₂ _ Subtype.val_injective hb _ _ ?_⟩
  have e := congrArg Hom.m (hφ a)
  simp only [Hom.comp_m] at e ⊢
  rw [← Category.assoc, ← hl, Category.assoc, ← h0, ← Category.assoc, e, Category.assoc, hl', ← Category.assoc, h0,
    Category.assoc]

def frB {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] {N : ℕ} {f : Fin N → V} {A : Module.End T V} {a : T}
    (h : Fr f A a) : Module.Basis (Fin N) T (LinearMap.ker (A - a • (1 : Module.End T V))) :=
  (Module.Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)

theorem frB_val {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] {N : ℕ} {f : Fin N → V} {A : Module.End T V}
    {a : T} (h : Fr f A a) : (fun j => (frB h j).1) = f := by
  funext j
  simp [frB, Module.Basis.span_apply]

theorem intDet_of (dbc : ModelUniquenessDescent) : IntDet := by
  intro c s' X X' i i' F F' φ hφ hF hF'
  obtain ⟨B, hB⟩ := hF
  obtain ⟨B', hB'⟩ := hF'
  have h := (dbc c).1 B B' ∅
  obtain ⟨B₃, hSH, h1, h2, -⟩ := h
  have u := framedModelBaseChange_holds c s' X i F B B₃ h1 hB
  have u' := framedModelBaseChange_holds c s' X' i' F' B' B₃ h2 hB'
  obtain ⟨Y, iY, gY, d, b, m⟩ := u
  obtain ⟨Y', iY', gY', d', b', m'⟩ := u'
  have h3 := desc_lin dbc c hSH m.bc m'.bc m.lin m'.lin φ hφ
  obtain ⟨φ₀, h0, hl⟩ := h3
  have h4 := (lieD_holds B₃.O _ _ Y Y' d d' φ₀).exists
  obtain ⟨Dφ, hD⟩ := h4
  have hmap := d_plus hl hD (Dv := (Adm.LieDifferentialRingHom d lieD_holds).comp iY) (Dv' := (Adm.LieDifferentialRingHom d' lieD_holds).comp iY')
    (fun a => Adm.isD_Dv d lieD_holds (iY a)) (fun a => Adm.isD_Dv d' lieD_holds (iY' a)) (c.D.a : c.D.O)
    (B₃.s₀ (c.D.τ c.D.a))
  have key := detGenericFibreEqDetDifferential_holds c s' X X' i i' F F' φ hφ B₃ Y Y' gY gY' d d' φ₀ Dφ _ _ (frB m.fr) (frB m'.fr) hmap m'.bc h0 hD
    (by rw [frB_val]; exact m.tan) (by rw [frB_val]; exact m'.tan)
  rw [key, ← B₃.inc_val]
  exact (B₃.inc _).2

theorem modelIntegralFrame_holds : ModelIntegralFrame := by
  intro c B p M
  have h := M.kott
  obtain ⟨d, Dv, hD, -, hr⟩ := h
  let P := LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))
  have : Module.Free B.O d.V := Module.free_of_flat_of_isLocalRing
  have : Module.Finite B.O P := Module.IsNoetherian.finite B.O P
  have : Module.Free B.O P := Module.free_of_finite_type_torsion_free'
  have hN : Module.finrank B.O P = c.D.N := by
    have := hr ⊥
    rw [Module.rankAtStalk_eq_finrank_of_free] at this
    exact this
  let e : Module.Basis (Fin c.D.N) B.O P := Module.finBasisOfFinrankEq B.O P hN
  have eD : Dv c.D.a = (Adm.LieDifferentialRingHom d lieD_holds).comp M.u.i (c.D.a : c.D.O) :=
    isDifferential_unique₂ (hD _) (Adm.isD_Dv d lieD_holds (M.u.i c.D.a))
  have hf : Fr (fun j => (e j).1) (Dv c.D.a) (B.s₀ (c.D.τ c.D.a)) := by
    refine ⟨e.linearIndependent.map' P.subtype (Submodule.ker_subtype P), ?_⟩
    have := congrArg (Submodule.map P.subtype) e.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
    exact this
  have h3 := (lieEx_holds c.Ω _ p.X).1
  obtain ⟨d₁⟩ := h3
  have h4 := tan_ex M.bc d d₁ (fun j => (e j).1)
  obtain ⟨b₁, ht⟩ := h4
  have hs : B.O.subtype.comp B.s₀ = c.𝒪.subtype.comp c.s := RingHom.ext fun x => by
    have e1 := congrArg (fun f : 𝓞 c.k →+* c.𝒪 => (f x : c.Ω)) B.s_eq
    simp only [RingHom.comp_apply, B.inc_val] at e1
    exact e1
  have hf₁ : Fr b₁ ((Adm.LieDifferentialRingHom d₁ lieD_holds).comp p.i (c.D.a : c.D.O)) ((c.𝒪.subtype.comp c.s) (c.D.τ c.D.a)) := by
    rw [← RingHom.congr_fun hs]
    exact isEigenspaceFrame_baseChange M.bc M.lin (hD _) (Adm.isD_Dv d₁ lieD_holds (p.i c.D.a)) B.s₀ (GaloisDescentOfHomomorphisms.isUnit_structureMap_dis c B) hf ht
  refine ⟨d, fun j => (e j).1, frOf c.D _ p.i d₁ b₁ hf₁, M.bc, M.lin, eD ▸ hf, ?_⟩
  have : (fun j => ((frOf c.D (c.𝒪.subtype.comp c.s) p.i d₁ b₁ hf₁).e j).1) = b₁ :=
    funext fun j => frOf_e p.i d₁ b₁ hf₁ j
  rw [this]
  exact ht
end IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om FrameDeterminantsIsogenyFactors

theorem nu_unit {c : Ctx} {ν : c.Ω → ℝ} (hν : IsNormalisedRealValuation c ν) {a b : c.Ω} (ha : a ∈ c.𝒪) (hb : b ∈ c.𝒪) (h : a * b = 1) :
    ν a = 0 := by
  have h1 : ν 1 = 0 := by
    have := hν.mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at this
    linarith
  have a0 : a ≠ 0 := left_ne_zero_of_mul_eq_one h
  have b0 : b ≠ 0 := right_ne_zero_of_mul_eq_one h
  have h2 := hν.mul a b a0 b0
  rw [h, h1] at h2
  have h3 := (hν.int a a0).2 ha
  have h4 := (hν.int b b0).2 hb
  linarith

theorem valuation_frameRatio_eq_zero (idt : IntDet) {c : Ctx} {ν : c.Ω → ℝ} (hν : IsNormalisedRealValuation c ν) {s' : 𝓞 c.k →+* c.Ω} {X : AbS c.Ω c.D.g}
    {i : c.D.O →+* End X} {F G : LieFr c.D s' X i} (hF : IntFr c F) (hG : IntFr c G) : ν (frR F G) = 0 :=
  nu_unit hν (idt c s' X X i i F G _ (orderLinear_id₂ i) hF hG) (idt c s' X X i i G F _ (orderLinear_id₂ i) hG hF)
    ((frameRatio_mul G F G).trans (frameRatio_self G))

theorem ker_iff (c : Ctx) {B : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B p') (φ : Hom p.X p'.X)
    (φ₃ : Hom M.u.X M'.u.X) (h0 : Hom.m φ ≫ M'.gA = M.gA ≫ Hom.m φ₃) (y : c.D.V) :
    (∀ z, IsIntegralExtensionPoint c M y z → Hom.app φ₃ _ z = 0) ↔ Hom.app φ _ (p.μ.η y) = 0 := by
  have push : ∀ z, IsIntegralExtensionPoint c M y z →
      spm c.𝒪.subtype ≫ (Hom.app φ₃ _ z).1 = (Hom.app φ _ (p.μ.η y)).1 ≫ M'.gA := fun z hz => by
    have hz' : spm c.𝒪.subtype ≫ z.1 = (p.μ.η y).1 ≫ M.gA := hz
    rw [Hom.app_val, Hom.app_val, ← Category.assoc, hz', Category.assoc, Category.assoc, h0]
  have z0 : spm c.𝒪.subtype ≫ (0 : M'.u.X.Pt (spm B.inc)).1 = (p'.μ.η 0).1 ≫ M'.gA :=
    FamilyZeroSectionValuation.isIntegralExtensionPoint_zero c M' 0 c.D.Λ.zero_mem
  rw [map_zero] at z0
  constructor
  · intro H
    have h1 := ZeroSectionValuation.exists_isIntegralExtensionPoint c M y
    obtain ⟨z, hz⟩ := h1
    have h2 := push z hz
    rw [H z hz, z0] at h2
    exact Subtype.ext (M'.bc.pb.hom_ext h2.symm ((Hom.app φ _ (p.μ.η y)).2.trans (0 : p'.X.P c.Ω).2.symm))
  · intro H z hz
    have h2 := push z hz
    rw [H] at h2
    refine ZeroSectionValuation.integral_point_unique c B p' M' 0 _ _ ?_ (FamilyZeroSectionValuation.isIntegralExtensionPoint_zero c M' 0 c.D.Λ.zero_mem)
    show spm c.𝒪.subtype ≫ _ = (p'.μ.η 0).1 ≫ M'.gA
    rw [map_zero]
    exact h2

theorem col_iff {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    (y : Fin D.N → Kw w) : l.col y ∈ D.Λ ↔ IntV y :=
  ⟨fun h i => by
    have := (l.ι_mem _).1 h i 0
    simp only [Matrix.of_apply, ↓reduceIte] at this
    exact this, TorsionValuationIsogeny.col_mem' l y⟩

theorem ker_col {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w) {Ω : Type}
    [Field Ω] {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint₂ D s} {δ : D.G} {z : D.Z} (hz : Valued.v (integersToCompletion w (D.τ z)) = 1)
    {φ : Hom p.X p'.X} (hφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η ((z : D.O) • y)) (y : Fin D.N → Kw w) :
    Hom.app φ _ (p.μ.η (l.col y)) = 0 ↔ IntV (l.cw δ⁻¹ *ᵥ y) := by
  have e : l.col y = δ • l.col (l.cw δ⁻¹ *ᵥ y) := by
    rw [TorsionValuationIsogeny.col_mul, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  rw [e, hφ, TorsionValuationIsogeny.col_z, p'.μ.ker, col_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hz, one_mul]

theorem valRel_of (ldk : LieDetKer) (dbc : ModelUniquenessDescent) (isog : IsogOf) (fac : Factor) (db : DetGenericFibreEqDetDifferential) (idt : IntDet)
    (mf : ModelIntegralFrame) (ic : IsogCen) : ValRel := by
  intro c ν B B' p p' M M' δ F F' Fs hν h h' hI hF hF' hR
  have g1 := c.D.G_commensurable δ⁻¹
  obtain ⟨m, hm, hmΛ⟩ := g1
  have g2 := TorsionValuationIsogeny.arith_core c.l δ m hm hmΛ hI 1
  obtain ⟨z, hz1, hz⟩ := g2
  have hzw : c.D.τ z ∉ c.w.asIdeal := fun hw => c.w.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have := c.w.asIdeal.sub_mem hw (pow_one c.w.asIdeal ▸ hz1 : c.D.τ z - 1 ∈ c.w.asIdeal)
    rwa [sub_sub_cancel] at this))
  have hz0 : z ≠ 0 := fun e => hzw (by rw [e, map_zero]; exact zero_mem _)
  have hzv : Valued.v (integersToCompletion c.w (c.D.τ z)) = 1 := by
    have h1 := TorsionValuationIsogeny.val_mem_pow hz1
    have h2 : Valued.v (integersToCompletion c.w (c.D.τ z - 1)) < 1 := h1.trans_lt (by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
    have h3 := Valuation.map_one_add_of_lt Valued.v h2
    rwa [map_sub, map_one, add_sub_cancel] at h3
  have g3 := TorsionValuationIsogeny.hom_z isog fac h z hz
  obtain ⟨φ, hη⟩ := g3
  have g4 := ic c.k c.D c.Ω _ p p' δ z φ h h' hz0 hη
  obtain ⟨hφ, ⟨ψ, n, hn, hψ⟩, hdet⟩ := g4
  have g5 := (dbc c).1 B B' ∅
  obtain ⟨B₃, hSH, h1, h2, -⟩ := g5
  have g6 := (dbc c).2.1 B B₃ p M h1
  obtain ⟨M₃, -, -⟩ := g6
  have g7 := (dbc c).2.1 B' B₃ p' M' h2
  obtain ⟨M₃', -, -⟩ := g7
  have g8 := desc_lin dbc c hSH M₃.bc M₃'.bc M₃.lin M₃'.lin φ hφ
  obtain ⟨φ₃, h0, hl⟩ := g8
  have g9 := (dbc c).2.2.2 B₃ _ _ M₃'.u.X M₃.u.X p'.X p.X M₃'.gA M₃.gA ψ hSH M₃'.bc M₃.bc
  obtain ⟨ψ₃, hψ₃⟩ := g9
  have hq : HasQuasiInverse φ₃ := ⟨ψ₃, n, hn, ReductionValuativeLifting.hom_gen rigid_holds₂ _ Subtype.val_injective M₃.bc _ _ (by
    have e := congrArg Hom.m hψ
    rw [Hom.comp_m] at e
    rw [Hom.comp_m, ← Category.assoc, ← h0, Category.assoc, ← hψ₃, ← Category.assoc, e]
    exact IntegralPointsContraction.baseChange_nsmul_id_comm M₃.bc n)⟩
  have g10 := mf c B₃ p M₃
  obtain ⟨d, b, G, mG⟩ := g10
  have g11 := mf c B₃ p' M₃'
  obtain ⟨d', b', G', mG'⟩ := g11
  have g12 := (lieD_holds B₃.O _ _ M₃.u.X M₃'.u.X d d' φ₃).exists
  obtain ⟨Dφ, hD⟩ := g12
  have hDv : ∀ a, Lie.IsDifferentialOf d d (End.h (M₃.u.i a)) ((Adm.LieDifferentialRingHom d lieD_holds).comp M₃.u.i a) :=
    fun a => Adm.isD_Dv d lieD_holds (M₃.u.i a)
  have hDv' : ∀ a, Lie.IsDifferentialOf d' d' (End.h (M₃'.u.i a)) ((Adm.LieDifferentialRingHom d' lieD_holds).comp M₃'.u.i a) :=
    fun a => Adm.isD_Dv d' lieD_holds (M₃'.u.i a)
  have hmap := d_plus hl hD hDv hDv' (c.D.a : c.D.O) (B₃.s₀ (c.D.τ c.D.a))
  have key := db c _ p.X p'.X p.i p'.i G G' φ hφ B₃ M₃.u.X M₃'.u.X M₃.gA M₃'.gA d d' φ₃ Dφ _ _ (frB mG.fr)
    (frB mG'.fr) hmap M₃'.bc h0 hD (by rw [frB_val]; exact mG.tan) (by rw [frB_val]; exact mG'.tan)
  have K : ∀ y, (∀ x, IsIntegralExtensionPoint c M₃ (c.l.col y) x → Hom.app φ₃ _ x = 0) ↔ IntV (c.l.cw δ⁻¹ *ᵥ y) := fun y =>
    (ker_iff c M₃ M₃' φ φ₃ h0 _).trans (ker_col c.l hzv hη y)
  have L := ldk c ν B₃ p p' M₃ M₃' φ₃ d d' _ _ Dφ (frB mG.fr) (frB mG'.fr) hmap Fs hν hDv hDv' hD hl hq
    (fun y hy => (K y).2 (hR.1 y hy)) hR.2.1 (fun y hy => hR.2.2 y ((K y).1 hy))
  rw [← key, hdet] at L
  have hG : IntFr c G := ⟨_, _, _, _, _, _, mG⟩
  have hG' : IntFr c G' := ⟨_, _, _, _, _, _, mG'⟩
  have hu := (ReductionValuativeLifting.unit_of_not_w hzw).pow c.D.N
  obtain ⟨u, hu⟩ := hu
  have u0 : ν ((c.𝒪.subtype.comp c.s) (c.D.τ z) ^ c.D.N) = 0 := by
    have e : (c.𝒪.subtype.comp c.s) (c.D.τ z) ^ c.D.N = ((u : c.𝒪) : c.Ω) := by rw [hu]; simp
    rw [e]
    exact nu_unit hν (u : c.𝒪).2 (↑u⁻¹ : c.𝒪).2 (by rw [← Subring.coe_mul, Units.mul_inv]; rfl)
  have u1 : (c.𝒪.subtype.comp c.s) (c.D.τ z) ^ c.D.N ≠ 0 :=
    (((ReductionValuativeLifting.unit_of_not_w hzw).map c.𝒪.subtype).pow _).ne_zero
  have w0 := isogenyFactor_ne_zero G G' (relBy_of h) (relBy_of h')
  rw [hν.mul _ _ w0 u1, u0, add_zero] at L
  rw [isogenyFactor_eq_frameRatio_mul_mul G F G' F' (relBy_of h), hν.mul _ _ (mul_ne_zero (frameRatio_ne_zero _ _) w0) (frameRatio_ne_zero _ _),
    hν.mul _ _ (frameRatio_ne_zero _ _) w0, valuation_frameRatio_eq_zero idt hν hG' hF', valuation_frameRatio_eq_zero idt hν hF hG, zero_add, add_zero, L]
  congr 1
  exact Finset.sum_congr rfl fun y _ => TorsionValuationIsogeny.torsionValuationModelIndep_of dbc bcEx_holds c ν B₃ B p M₃ M _ hν
end IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open NumberField
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Cl UnitaryShimuraModels.HeckeRelationCalculus FrameDeterminantsIsogenyFactors

theorem isogCen_of (cd : CenDet) : IsogCen := by
  intro k _ _ D Ω _ _ _ s p p' δ z φ h h' hz0 hφη
  obtain ⟨φ₀, m, hr⟩ := relBy_of h
  obtain ⟨ψ, m', hr'⟩ := relBy_of h'
  have zc : ∀ b : D.O, b * (z : D.O) = (z : D.O) * b := fun b => Subring.mem_center_iff.1 z.2 b
  have hol : IsOrderLinearHom p.i p'.i φ := fun b => ptDet rigid_holds₂ _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    obtain ⟨u, rfl⟩ : ∃ u, y = δ • u := ⟨δ⁻¹ • y, (smul_inv_smul δ y).symm⟩
    have l1 := p.μ.lin b (δ • u)
    have l2 := p'.μ.lin b ((z : D.O) • u)
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, ← l1, ← D.G_lin, hφη, hφη, ← l2]
    congr 1
    rw [smul_smul, smul_smul, zc]
  have hkey : m • φ = Hom.comp φ₀ (End.h (p.i (z : D.O))) := ptDet rigid_holds₂ _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    obtain ⟨u, rfl⟩ : ∃ u, y = δ • u := ⟨δ⁻¹ • y, (smul_inv_smul δ y).symm⟩
    have l1 := p.μ.lin (z : D.O) (δ • u)
    simp only [orderActionOnPoints] at l1
    rw [app_nsmul_hom, hφη, Hom.comp_app, ← l1, ← D.G_lin, hr.2.2, ← map_nsmul]
  have hzl : IsOrderLinearHom p.i p.i (End.h (p.i (z : D.O))) := fun b => ptDet rigid_holds₂ _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have l1 := p.μ.lin b y
    have l2 := p.μ.lin (z : D.O) y
    have l3 := p.μ.lin b ((z : D.O) • y)
    have l4 := p.μ.lin (z : D.O) (b • y)
    simp only [orderActionOnPoints] at l1 l2 l3 l4
    rw [Hom.comp_app, Hom.comp_app, ← l1, ← l4, ← l2, ← l3]
    congr 1
    rw [smul_smul, smul_smul, zc]
  have hz1 : (z : D.O) ≠ 0 := fun e => hz0 (Subtype.ext e)
  obtain ⟨b', M, hM, hb⟩ := SpecialisationDegrees.exists_mul_eq_nat hz1
  refine ⟨hol, ⟨Hom.comp ψ (End.h (p'.i b')), m' * M, Nat.mul_pos hr'.1 hM,
    ptDet rigid_holds₂ _ _ fun x n hn hx => ?_⟩, fun F F' => ?_⟩
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    obtain ⟨u, rfl⟩ : ∃ u, y = δ • u := ⟨δ⁻¹ • y, (smul_inv_smul δ y).symm⟩
    have l2 := p'.μ.lin b' ((z : D.O) • u)
    simp only [orderActionOnPoints] at l2
    have e : b' • (z : D.O) • u = δ⁻¹ • ((M : D.O) • δ • u) := by
      rw [smul_smul, zc, hb, ← D.G_lin, inv_smul_smul]
    rw [Hom.comp_app, Hom.comp_app, hφη, ← l2, e, hr'.2.2, app_nsmul_id, Nat.cast_smul_eq_nsmul, smul_smul,
      map_nsmul]
  · have h1 := frameDet_nsmul F F' hol m
    have h2 := frameDet_comp F F F' hzl hr.2.1
    have h3 := frameDet_congr F F' hkey (FrameDeterminantsIsogenyFactors.oLin_nsmul hol m) (FrameDeterminantsIsogenyFactors.orderLinear_comp₂ hzl hr.2.1)
    have hm : (m : Ω) ≠ 0 := by exact_mod_cast hr.1.ne'
    rw [cd k D Ω s p F z hzl] at h2
    rw [isogenyFactor_eq F F' hr, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hm)]
    linear_combination h3 + h2 - h1
end IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
end
end
