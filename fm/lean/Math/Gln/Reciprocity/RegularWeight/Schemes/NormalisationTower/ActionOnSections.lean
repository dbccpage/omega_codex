import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.QuotientStep
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.IntermediateStatements
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace RootOrbitSections

theorem appLE_eqOf {X Y : Scheme} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ f' ⁻¹ᵁ U) : f.appLE U V e = f'.appLE U V e' := by subst h; rfl

section act
variable {Y Q : Scheme} (q : Y ⟶ Q) {G : Type} [Group G] (σ : G → (Y ⟶ Y)) (hI : IsQuotientOnSections q σ) (W : Q.Opens)
include hI

omit [Group G] in

theorem preLe (a : G) : q ⁻¹ᵁ W ≤ σ a ⁻¹ᵁ (q ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, hI.inv a]

def actionOnSections (a : G) : Γ(Y, q ⁻¹ᵁ W) →+* Γ(Y, q ⁻¹ᵁ W) := ((σ a).appLE _ _ (preLe q σ hI W a)).hom

theorem actionOnSections_mul (hmul : ∀ a b, σ (a * b) = σ a ≫ σ b) (a b : G) (x : Γ(Y, q ⁻¹ᵁ W)) :
    actionOnSections q σ hI W (a * b) x = actionOnSections q σ hI W a (actionOnSections q σ hI W b x) := by
  have h2 : (σ (a * b)).appLE _ _ (preLe q σ hI W (a * b)) =
      (σ b).appLE _ _ (preLe q σ hI W b) ≫ (σ a).appLE _ _ (preLe q σ hI W a) := by
    rw [Scheme.Hom.appLE_comp_appLE]; exact appLE_eqOf (hmul a b) _ _ _ _
  exact congrArg (fun f => f.hom x) h2

theorem actionOnSections_one (hone : σ 1 = 𝟙 Y) (x : Γ(Y, q ⁻¹ᵁ W)) : actionOnSections q σ hI W 1 x = x := by
  have h2 : (σ 1).appLE _ _ (preLe q σ hI W 1) = 𝟙 _ := by
    rw [appLE_eqOf hone (q ⁻¹ᵁ W) (q ⁻¹ᵁ W) (preLe q σ hI W 1) le_rfl]
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Y.presheaf.map_id _
  exact congrArg (fun f => f.hom x) h2

omit [Group G] in
theorem actionOnSections_app (a : G) (t : Γ(Q, W)) : actionOnSections q σ hI W a (q.app W t) = q.app W t := by
  have h2 : q.app W ≫ (σ a).appLE _ _ (preLe q σ hI W a) = q.app W := by
    rw [← Scheme.Hom.comp_appLE (σ a) q W (q ⁻¹ᵁ W) (preLe q σ hI W a)]
    exact (appLE_eqOf (hI.inv a) W (q ⁻¹ᵁ W) _ le_rfl).trans (Scheme.Hom.appLE_eq_app q)
  exact congrArg (fun f => f.hom t) h2

variable (hone : σ 1 = 𝟙 Y) (hmul : ∀ a b, σ (a * b) = σ a ≫ σ b)
include hone hmul

def actionOnSectionsHom : G →* RingAut Γ(Y, q ⁻¹ᵁ W) where
  toFun a := RingEquiv.ofRingHom (actionOnSections q σ hI W a) (actionOnSections q σ hI W a⁻¹)
    (RingHom.ext fun x => by
      change actionOnSections q σ hI W a (actionOnSections q σ hI W a⁻¹ x) = x
      rw [← actionOnSections_mul q σ hI W hmul, mul_inv_cancel, actionOnSections_one q σ hI W hone])
    (RingHom.ext fun x => by
      change actionOnSections q σ hI W a⁻¹ (actionOnSections q σ hI W a x) = x
      rw [← actionOnSections_mul q σ hI W hmul, inv_mul_cancel, actionOnSections_one q σ hI W hone])
  map_one' := RingEquiv.ext fun x => actionOnSections_one q σ hI W hone x
  map_mul' a b := RingEquiv.ext fun x => actionOnSections_mul q σ hI W hmul a b x

theorem actionOnSectionsHom_apply (a : G) (x : Γ(Y, q ⁻¹ᵁ W)) : actionOnSectionsHom q σ hI W hone hmul a x = actionOnSections q σ hI W a x := rfl

theorem finite_range_actionOnSectionsHom (hfin : (Set.range σ).Finite) : Finite (actionOnSectionsHom q σ hI W hone hmul).range := by
  have : Finite (Set.range σ) := hfin
  have hs : ((actionOnSectionsHom q σ hI W hone hmul).range : Set (RingAut Γ(Y, q ⁻¹ᵁ W))) ⊆
      Set.range (fun f : Set.range σ => actionOnSectionsHom q σ hI W hone hmul (Classical.choose f.2)) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨⟨σ a, a, rfl⟩, RingEquiv.ext fun x => ?_⟩
    have hc : σ (Classical.choose (⟨σ a, a, rfl⟩ : Set.range σ).2) = σ a :=
      Classical.choose_spec (⟨σ a, a, rfl⟩ : Set.range σ).2
    rw [actionOnSectionsHom_apply, actionOnSectionsHom_apply]
    exact congrArg (fun f => f.hom x) (appLE_eqOf hc (q ⁻¹ᵁ W) (q ⁻¹ᵁ W) (preLe q σ hI W _) (preLe q σ hI W a))
  exact ((Set.finite_range _).subset hs).to_subtype

theorem exists_smul_eq_actionOnSections (g : (actionOnSectionsHom q σ hI W hone hmul).range) (x : Γ(Y, q ⁻¹ᵁ W)) :
    ∃ a, g • x = actionOnSections q σ hI W a x ∧ g⁻¹ • x = actionOnSections q σ hI W a⁻¹ x := by
  obtain ⟨a, ha⟩ := g.2
  refine ⟨a, ?_, ?_⟩
  · change g.1 x = _
    rw [← ha]; rfl
  · change (g.1)⁻¹ x = _
    rw [← ha, ← map_inv]; rfl

theorem locData (hfin : (Set.range σ).Finite) :
    letI := (q.app W).hom.toAlgebra
    Finite (actionOnSectionsHom q σ hI W hone hmul).range ∧
    SMulCommClass (actionOnSectionsHom q σ hI W hone hmul).range Γ(Q, W) Γ(Y, q ⁻¹ᵁ W) ∧
    Algebra.IsInvariant Γ(Q, W) Γ(Y, q ⁻¹ᵁ W) (actionOnSectionsHom q σ hI W hone hmul).range := by
  let _ := (q.app W).hom.toAlgebra
  refine ⟨finite_range_actionOnSectionsHom q σ hI W hone hmul hfin, ⟨fun g t x => ?_⟩, ⟨fun x hx => ?_⟩⟩
  · rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    obtain ⟨a, ha, -⟩ := exists_smul_eq_actionOnSections q σ hI W hone hmul g (algebraMap _ _ t)
    rw [ha]
    exact actionOnSections_app q σ hI W a t
  · refine hI.desc W x (fun a => ?_)
    have := hx ⟨actionOnSectionsHom q σ hI W hone hmul a, a, rfl⟩
    exact this

end act
section loc
variable {Y Q : Scheme} (q : Y ⟶ Q) {G : Type} [Group G] (σ : G → (Y ⟶ Y)) (hI : IsQuotientOnSections q σ) (W : Q.Opens)
  (hone : σ 1 = 𝟙 Y) (hmul : ∀ a b, σ (a * b) = σ a ≫ σ b) (hfin : (Set.range σ).Finite)
include hI hone hmul hfin

theorem locOrb {Ω : Type*} [Field Ω] (φ φ' : Γ(Y, q ⁻¹ᵁ W) →+* Ω)
    (e : φ.comp (q.app W).hom = φ'.comp (q.app W).hom) : ∃ a : G, ∀ b, φ' b = φ (actionOnSections q σ hI W a b) := by
  let _ := (q.app W).hom.toAlgebra
  obtain ⟨h1, h2, h3⟩ := locData q σ hI W hone hmul hfin
  obtain ⟨g, hg⟩ := homOrb (H := (actionOnSectionsHom q σ hI W hone hmul).range) φ φ' e
  obtain ⟨a, ha⟩ := g.2
  refine ⟨a, fun b => (hg b).trans ?_⟩
  congr 1
  change g.1 b = _
  rw [← ha]; rfl

theorem locLift {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (χ : Γ(Q, W) →+* Ω) :
    ∃ φ : Γ(Y, q ⁻¹ᵁ W) →+* Ω, φ.comp (q.app W).hom = χ := by
  let _ := (q.app W).hom.toAlgebra
  obtain ⟨h1, h2, h3⟩ := locData q σ hI W hone hmul hfin
  have : Algebra.IsIntegral Γ(Q, W) Γ(Y, q ⁻¹ᵁ W) :=
    Algebra.IsInvariant.isIntegral Γ(Q, W) Γ(Y, q ⁻¹ᵁ W) (actionOnSectionsHom q σ hI W hone hmul).range
  exact homLift (hI.inj W) χ

theorem locPrime (P P' : Ideal Γ(Y, q ⁻¹ᵁ W)) [P.IsPrime] [P'.IsPrime]
    (hu : P.comap (q.app W).hom = P'.comap (q.app W).hom) : ∃ a : G, P' = P.comap (actionOnSections q σ hI W a) := by
  let _ := (q.app W).hom.toAlgebra
  obtain ⟨h1, h2, h3⟩ := locData q σ hI W hone hmul hfin
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq Γ(Q, W) Γ(Y, q ⁻¹ᵁ W)
    (actionOnSectionsHom q σ hI W hone hmul).range P P' hu
  obtain ⟨a, ha⟩ := g.2
  refine ⟨a⁻¹, ?_⟩
  rw [hg]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap]
  have : g⁻¹ • x = actionOnSections q σ hI W a⁻¹ x := by
    change (g.1)⁻¹ x = _
    rw [← ha, ← map_inv]; rfl
  rw [this]

end loc
end RootOrbitSections
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace RootOrbitSections

theorem eq_isoSpec_comp_specMap_comp_fromSpec {T Y : Scheme} [IsAffine T] (f : T ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V) (e : ⊤ ≤ f ⁻¹ᵁ V) :
    f = T.isoSpec.hom ≫ Spec.map (f.appLE V ⊤ e) ≫ hV.fromSpec := by
  rw [IsAffineOpen.SpecMap_appLE_fromSpec f hV (isAffineOpen_top T) e, IsAffineOpen.fromSpec_top,
    Iso.hom_inv_id_assoc]

theorem topLe {Ω : Type} [Field Ω] {Y : Scheme} (f : Sp Ω ⟶ Y) (U : Y.Opens) (x : Sp Ω) (hx : f.base x ∈ U) :
    ⊤ ≤ f ⁻¹ᵁ U := fun x' _ => by rw [Subsingleton.elim x' x]; exact hx

end RootOrbitSections
open RootOrbitSections

theorem quotOrb : QuotOrb := by
  intro X Y Q h q p G _ σ hA hp hqp hI hh Ω _ _
  have : IsIntegralHom (q ≫ p) := hqp ▸ hh
  have : IsIntegralHom q := IsIntegralHom.of_comp q p
  have hone := hA.one
  have hmul := hA.mul
  have hfin := hA.fin
  let gam := Scheme.ΓSpecIso (CommRingCat.of Ω)
  refine ⟨fun y y' hyy => ?_, fun z => ?_, fun y y' hyy => ?_⟩
  · let pt : Sp Ω := default
    obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := q.base (y.base pt)) (U := ⊤) trivial
    have hV : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
    have ey : ⊤ ≤ y ⁻¹ᵁ (q ⁻¹ᵁ W) := topLe y _ pt hzW
    have ey' : ⊤ ≤ y' ⁻¹ᵁ (q ⁻¹ᵁ W) := topLe y' _ pt
      (hyy ▸ (hzW : (y ≫ q).base pt ∈ W) : (y' ≫ q).base pt ∈ W)
    have k : q.app W ≫ y.appLE _ ⊤ ey = q.app W ≫ y'.appLE _ ⊤ ey' := by
      rw [← Scheme.Hom.comp_appLE y q W ⊤ ey, ← Scheme.Hom.comp_appLE y' q W ⊤ ey']; exact appLE_eqOf hyy _ _ _ _
    obtain ⟨a, ha⟩ := locOrb q σ hI W hone hmul hfin (y.appLE _ ⊤ ey ≫ gam.hom).hom
      (y'.appLE _ ⊤ ey' ≫ gam.hom).hom (RingHom.ext fun t => congrArg (fun f => (f ≫ gam.hom).hom t) k)
    have eya : ⊤ ≤ (y ≫ σ a) ⁻¹ᵁ (q ⁻¹ᵁ W) := topLe _ _ pt (by
      show (σ a ≫ q).base (y.base pt) ∈ W
      rw [hI.inv a]; exact hzW)
    have k2 : y'.appLE _ ⊤ ey' = (y ≫ σ a).appLE _ ⊤ eya := by
      rw [← Scheme.Hom.appLE_comp_appLE y (σ a) (q ⁻¹ᵁ W) (q ⁻¹ᵁ W) ⊤ (preLe q σ hI W a) ey]
      refine (cancel_mono gam.hom).mp ?_
      ext b
      exact ha b
    refine ⟨a, ?_⟩
    rw [eq_isoSpec_comp_specMap_comp_fromSpec y' hV ey', eq_isoSpec_comp_specMap_comp_fromSpec (y ≫ σ a) hV eya, k2]
  · let pt : Sp Ω := default
    obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := z.base pt) (U := ⊤) trivial
    have hV : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
    have ez : ⊤ ≤ z ⁻¹ᵁ W := topLe z W pt hzW
    obtain ⟨φ, hφ⟩ := locLift q σ hI W hone hmul hfin (z.appLE W ⊤ ez ≫ gam.hom).hom
    let ψ : Γ(Y, q ⁻¹ᵁ W) ⟶ Γ(Sp Ω, ⊤) := CommRingCat.ofHom φ ≫ gam.inv
    refine ⟨(Sp Ω).isoSpec.hom ≫ Spec.map ψ ≫ hV.fromSpec, ?_⟩
    have k : q.app W ≫ ψ = z.appLE W ⊤ ez := by
      refine (cancel_mono gam.hom).mp ?_
      ext t
      simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg (fun f => f t) hφ
    rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec q hW hV le_rfl,
      Scheme.Hom.appLE_eq_app, ← Category.assoc (Spec.map ψ), ← Spec.map_comp, k]
    exact (eq_isoSpec_comp_specMap_comp_fromSpec z hW ez).symm
  · obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := q.base y) (U := ⊤) trivial
    have hV : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
    have hy : y ∈ q ⁻¹ᵁ W := hzW
    have hy' : y' ∈ q ⁻¹ᵁ W := by show q.base y' ∈ W; rw [← hyy]; exact hzW
    have e1 : hV.fromSpec.base (hV.primeIdealOf ⟨y, hy⟩) = y := hV.fromSpec_primeIdealOf _
    have e2 : hV.fromSpec.base (hV.primeIdealOf ⟨y', hy'⟩) = y' := hV.fromSpec_primeIdealOf _
    generalize hV.primeIdealOf ⟨y, hy⟩ = P at e1
    generalize hV.primeIdealOf ⟨y', hy'⟩ = P' at e2
    have hsq := IsAffineOpen.SpecMap_appLE_fromSpec q hW hV le_rfl
    rw [Scheme.Hom.appLE_eq_app] at hsq
    have hq := fun x => congrArg (fun f => f.base x) hsq
    have h1 : hW.fromSpec.base ((Spec.map (q.app W)).base P) = hW.fromSpec.base ((Spec.map (q.app W)).base P') :=
      calc hW.fromSpec.base ((Spec.map (q.app W)).base P) = q.base (hV.fromSpec.base P) := hq P
        _ = q.base y := congrArg q.base e1
        _ = q.base y' := hyy
        _ = q.base (hV.fromSpec.base P') := congrArg q.base e2.symm
        _ = _ := (hq P').symm
    have hPP := hW.fromSpec.isOpenEmbedding.injective h1
    obtain ⟨a, ha⟩ := locPrime q σ hI W hone hmul hfin P.asIdeal P'.asIdeal (congrArg PrimeSpectrum.asIdeal hPP)
    refine ⟨a, ?_⟩
    have hs := IsAffineOpen.SpecMap_appLE_fromSpec (σ a) hV hV (preLe q σ hI W a)
    calc (σ a).base y = (σ a).base (hV.fromSpec.base P) := congrArg _ e1.symm
      _ = hV.fromSpec.base ((Spec.map ((σ a).appLE _ _ (preLe q σ hI W a))).base P) :=
        (congrArg (fun f => f.base P) hs).symm
      _ = hV.fromSpec.base P' := congrArg _ (PrimeSpectrum.ext ha.symm)
      _ = y' := e2

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace QuotientIntegrality

lemma finOfInj {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [IsNoetherianRing R]
    (f : R →+* A) (g : A →+* B) (hg : Function.Injective g) (hfin : (g.comp f).Finite) : f.Finite := by
  let := f.toAlgebra; let := g.toAlgebra; let := (g.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite R B := hfin
  have := isNoetherian_of_injective (IsScalarTower.toAlgHom R A B).toLinearMap hg
  exact (inferInstance : Module.Finite R A)

variable {Y Q : SmallScheme₃} (q : Y ⟶ Q) (V : Q.Opens)

lemma preLe (f : Y ⟶ Y) (hf : f ≫ q = q) : q ⁻¹ᵁ V ≤ f ⁻¹ᵁ (q ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, hf]

def act (f : Y ⟶ Y) : Γ(Y, q ⁻¹ᵁ V) → Γ(Y, q ⁻¹ᵁ V) :=
  if hf : f ≫ q = q then fun s => f.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (preLe q V f hf) s else id

lemma act_eq (f : Y ⟶ Y) (hf : f ≫ q = q) (s : Γ(Y, q ⁻¹ᵁ V)) :
    act q V f s = f.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (preLe q V f hf) s := by
  simp only [act, dif_pos hf]

lemma act_comp (f g : Y ⟶ Y) (hf : f ≫ q = q) (hg : g ≫ q = q) (s : Γ(Y, q ⁻¹ᵁ V)) :
    act q V (f ≫ g) s = act q V f (act q V g s) := by
  have hfg : (f ≫ g) ≫ q = q := by rw [Category.assoc, hg, hf]
  rw [act_eq q V _ hfg, act_eq q V _ hf, act_eq q V _ hg,
    ← Scheme.Hom.appLE_comp_appLE f g _ _ _ (preLe q V g hg) (preLe q V f hf)]
  rfl

lemma act_id (s : Γ(Y, q ⁻¹ᵁ V)) : act q V (𝟙 Y) s = s := by
  rw [act_eq q V _ (Category.id_comp q)]
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
  have e : (homOfLE (preLe q V (𝟙 Y) (Category.id_comp q))).op = 𝟙 _ := Subsingleton.elim _ _
  rw [e]
  erw [Y.presheaf.map_id]
  rfl


def orbitPolynomial₂ (S : Finset (Y ⟶ Y)) (s : Γ(Y, q ⁻¹ᵁ V)) : Γ(Y, q ⁻¹ᵁ V)[X] := ∏ f ∈ S, (X - C (act q V f s))

lemma integral {G : Type} [Group G] (σ : G → (Y ⟶ Y)) (one : σ 1 = 𝟙 Y)
    (mul : ∀ a b, σ (a * b) = σ a ≫ σ b) (fin : (Set.range σ).Finite) (hI : IsQuotientOnSections q σ) :
    (q.app V).hom.IsIntegral := by
  intro s
  set S := fin.toFinset with hS
  have memS : ∀ f, f ∈ S ↔ ∃ a, σ a = f := by intro f; simp [hS]
  have qS : ∀ f ∈ S, f ≫ q = q := by
    intro f hf; obtain ⟨b, rfl⟩ := (memS f).1 hf; exact hI.inv b
  have inv : ∀ a, (orbitPolynomial₂ q V S s).map ((σ a).appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (preLe q V _ (hI.inv a))).hom =
      orbitPolynomial₂ q V S s := by
    intro a
    simp only [orbitPolynomial₂, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_nbij' (fun f => σ a ≫ f) (fun f => σ a⁻¹ ≫ f) ?_ ?_ ?_ ?_ ?_
    · intro f hf; obtain ⟨b, rfl⟩ := (memS f).1 hf; exact (memS _).2 ⟨a * b, mul a b⟩
    · intro f hf; obtain ⟨b, rfl⟩ := (memS f).1 hf; exact (memS _).2 ⟨a⁻¹ * b, mul _ b⟩
    · intro f _; rw [← Category.assoc, ← mul, inv_mul_cancel, one, Category.id_comp]
    · intro f _; rw [← Category.assoc, ← mul, mul_inv_cancel, one, Category.id_comp]
    · intro f hf
      rw [act_comp q V _ _ (hI.inv a) (qS f hf), act_eq q V _ (hI.inv a)]
  have coef : ∀ n, (orbitPolynomial₂ q V S s).coeff n ∈ Set.range (q.app V).hom := by
    intro n
    obtain ⟨t, ht⟩ := hI.desc V ((orbitPolynomial₂ q V S s).coeff n) (fun a => by
      have := congrArg (fun P => Polynomial.coeff P n) (inv a)
      simpa [Polynomial.coeff_map] using this)
    exact ⟨t, ht⟩
  have mon : (orbitPolynomial₂ q V S s).Monic := monic_prod_of_monic _ _ (fun f _ => monic_X_sub_C _)
  have root : (orbitPolynomial₂ q V S s).eval s = 0 := by
    rw [orbitPolynomial₂, eval_prod]
    apply Finset.prod_eq_zero ((memS _).2 ⟨1, one⟩)
    rw [act_id]; simp
  rcases subsingleton_or_nontrivial Γ(Y, q ⁻¹ᵁ V) with hB | hB
  · exact ⟨X, monic_X, Subsingleton.elim _ _⟩
  · obtain ⟨P, hP, -, hm⟩ := lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts _).2 coef) mon
    exact ⟨P, hm, by rw [eval₂_eq_eval_map, hP, root]⟩

end QuotientIntegrality

theorem quotFin : QuotFin := by
  intro X Y Q h q p G _ σ hA hp hqp hI hh hX
  subst hqp
  have hqa : IsAffineHom q :=
    MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) q p inferInstance inferInstance
  have hqi : IsIntegralHom q :=
    { toIsAffineHom := hqa, isIntegral_app := fun V _ => QuotientIntegrality.integral q V σ hA.one hA.mul hA.fin hI }
  refine ⟨{ toIsAffineHom := hp, finite_app := fun U hU => ?_ }, hqi, ?_⟩
  · have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have hf := (q ≫ p).finite_app U hU
    rw [Scheme.Hom.comp_app] at hf
    exact QuotientIntegrality.finOfInj (p.app U).hom (q.app _).hom (hI.inj _) hf
  · refine ⟨fun z => ?_⟩
    by_contra hz
    push_neg at hz
    let W : Q.Opens := ⟨(Set.range q)ᶜ, q.isClosedMap.isClosed_range.isOpen_compl⟩
    have hW : q ⁻¹ᵁ W = ⊥ := by ext y; simp [W]
    have : Subsingleton Γ(Y, q ⁻¹ᵁ W) := by rw [hW]; infer_instance
    have : Subsingleton Γ(Q, W) := (hI.inj W).subsingleton
    have : Nonempty W := ⟨⟨z, by simpa [W] using hz⟩⟩
    exact false_of_nontrivial_of_subsingleton Γ(Q, W)

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace RegularElementFlatness
open UnitarySimilitudeShimura

section alg
variable {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)

lemma reg_pow (b : B) (hreg : ∀ x : B, b * x = 0 → x = 0) (n : ℕ) : ∀ x : B, b ^ n * x = 0 → x = 0 := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih => intro x hx; exact ih x (hreg _ (by rw [← hx]; ring))

lemma inv_cl (hι : Function.Injective ι) (G : Type) (σ : G → B →+* B) (hfix : ∀ g x, σ g (ι x) = ι x)
    (hdesc : ∀ s, (∀ g, σ g s = s) → ∃ t, ι t = s) (a : A) (b : B) (hb : ι a = b)
    (hreg : ∀ x : B, b * x = 0 → x = 0) (hB : IsIntegrallyClosedIn B (Localization.Away b))
    (R : Type) [CommRing R] [Algebra A R] [IsLocalization.Away a R] : IsIntegrallyClosedIn A R := by
  subst hb
  have hinjA : Function.Injective (algebraMap A R) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨⟨_, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a) R x).mp hx
    refine hι ?_
    rw [map_zero]
    exact reg_pow (ι a) hreg n (ι x) (by rw [← map_pow, ← map_mul, hm, map_zero])
  rw [isIntegrallyClosedIn_iff] at hB ⊢
  refine ⟨hinjA, fun {r} hr => ?_⟩
  let φ : R →+* Localization.Away (ι a) := IsLocalization.Away.map R (Localization.Away (ι a)) ι a
  have hφ : ∀ y, φ (algebraMap A R y) = algebraMap B _ (ι y) := fun y => by simp only [φ]; exact IsLocalization.map_eq _ _
  have hr' : IsIntegral B (φ r) := IsIntegral.map_of_comp_eq ι φ (by ext y; exact (hφ y).symm) hr
  obtain ⟨s, hs⟩ := hB.2 hr'
  obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers a) r
  have e1 : s * ι a ^ n = ι x := by
    apply hB.1
    rw [map_mul, hs, map_pow, ← hφ, ← hφ, ← map_pow, ← map_mul, ← map_pow, hx]
  have hinv : ∀ g, σ g s = s := by
    intro g
    have e2 : σ g s * ι a ^ n = ι x := by
      have := congrArg (σ g) e1
      rwa [map_mul, map_pow, hfix, hfix] at this
    have : ι a ^ n * (σ g s - s) = 0 := by rw [mul_sub, mul_comm, e2, mul_comm, e1, sub_self]
    exact sub_eq_zero.mp (reg_pow (ι a) hreg n _ this)
  obtain ⟨t, ht⟩ := hdesc s hinv
  have e3 : t * a ^ n = x := hι (by rw [map_mul, map_pow, ht, e1])
  refine ⟨t, ?_⟩
  have hu : IsUnit (algebraMap A R (a ^ n)) := IsLocalization.map_units R (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)
  refine hu.mul_left_injective ?_
  simp only at hx
  change algebraMap A R t * algebraMap A R (a ^ n) = r * algebraMap A R (a ^ n)
  rw [← map_mul, e3, hx]
end alg

section geo
lemma appLE_eq {X Y : SmallScheme₃} {g g' : X ⟶ Y} (h : g = g') (U : Y.Opens) (V : X.Opens) (e : V ≤ g ⁻¹ᵁ U)
    (e' : V ≤ g' ⁻¹ᵁ U) : g.appLE U V e = g'.appLE U V e' := by subst h; rfl

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {w : AutomorphyLiftingStatement.Pl k}

lemma reg_flat {Z : SmallScheme₃} (F : Z ⟶ Sp (LocalizedIntegers w)) (hF : Flat F) (V : Z.Opens) (hV : IsAffineOpen V) (a : LocalizedIntegers w)
    (ha : a ≠ 0) (x : Γ(Z, V)) (hx : (F.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a) * x = 0) :
    x = 0 := by
  have h1 := HasRingHomProperty.appLE (P := @Flat) F hF ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  have h2 := RingHom.Flat.respectsIso.right (F.appLE ⊤ V le_top).hom
    (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).symm.commRingCatIsoToRingEquiv h1
  let ψ := (F.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom
  let _ := ψ.toAlgebra
  have hψ : Module.Flat (LocalizedIntegers w) Γ(Z, V) := h2
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff] at hψ
  have hmem : x ∈ Submodule.torsion (LocalizedIntegers w) Γ(Z, V) := by
    refine (Submodule.mem_torsion_iff x).mpr ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def]
    exact hx
  exact (Submodule.mem_bot _).mp (hψ hmem)

lemma flat_reg {Z : SmallScheme₃} (F : Z ⟶ Sp (LocalizedIntegers w)) (hr : ∀ U : Z.Opens, IsAffineOpen U → ∀ a : LocalizedIntegers w, a ≠ 0 → ∀ x,
    (F.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a) * x = 0 → x = 0) : Flat F := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun U : Z.affineOpens => U)
    (iSup_affineOpens_eq_top Z) fun U => ?_
  let ψ := (F.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom
  have hψ : RingHom.Flat ψ := by
    let _ := ψ.toAlgebra
    change Module.Flat (LocalizedIntegers w) Γ(Z, U)
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
    rw [Submonoid.smul_def, Algebra.smul_def] at hax
    exact (Submodule.mem_bot _).mpr (hr U U.2 a (nonZeroDivisors.ne_zero ha) x hax)
  have := RingHom.Flat.respectsIso.right ψ (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).commRingCatIsoToRingEquiv hψ
  convert this using 1
  ext t
  simp only [ψ, RingHom.comp_apply]
  congr 1
  change t = ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).hom ≫ (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv).hom t
  simp

variable {X Y Q : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) (q : Y ⟶ Q) (p : Q ⟶ X)

omit [NumberField k] in
lemma elt (U : Q.Opens) (a : LocalizedIntegers w) :
    ((q ≫ p ≫ f).appLE ⊤ (q ⁻¹ᵁ U) le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a) =
      (q.app U).hom (((p ≫ f).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a)) := by
  have e : (p ≫ f).appLE ⊤ U le_top ≫ q.app U = (q ≫ p ≫ f).appLE ⊤ (q ⁻¹ᵁ U) le_top := by
    rw [Scheme.Hom.app_eq_appLE]; exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  rw [← e]; rfl
end geo

end RegularElementFlatness
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura RegularElementFlatness

theorem quotFlat : QuotFlat := by
  intro k _ w X Y Q f h q p G _ σ _ hp hqp hinv hh hfl hred hN
  subst hqp
  have : IsSeparated p := inferInstance
  have hq : IsAffineHom q := IsAffineHom.of_comp q p
  have hfl' : Flat (q ≫ p ≫ f) := by simpa using hfl
  have hN' : IwahoriModel.IwahoriLevelModel₂.IsIntegrallyClosedInGenericFibre (q ≫ p ≫ f) := by simpa using hN
  have hreg : ∀ U : Q.Opens, IsAffineOpen U → ∀ a : LocalizedIntegers w, a ≠ 0 → ∀ x,
      ((p ≫ f).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a) * x = 0 → x = 0 := by
    intro U hU a ha x hx
    refine hinv.inj U ?_
    rw [map_zero]
    refine reg_flat _ hfl' _ (hU.preimage q) a ha _ ?_
    rw [elt, ← map_mul]
    rw [hx, map_zero]
  refine ⟨flat_reg _ hreg, ⟨fun U => isReduced_of_injective (q.app U).hom (hinv.inj U)⟩, ?_⟩
  intro U hU a ha R _ _ _
  have hV := hU.preimage q
  let τ : G → Γ(Y, q ⁻¹ᵁ U) →+* Γ(Y, q ⁻¹ᵁ U) := fun g =>
    ((σ g).appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, hinv.inv g])).hom
  have hfix : ∀ g x, τ g ((q.app U).hom x) = (q.app U).hom x := by
    intro g x
    have e : q.app U ≫ (σ g).appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, hinv.inv g]) =
        q.app U := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_eq (hinv.inv g) _ _ _ _
    exact congrArg (fun φ => φ.hom x) e
  exact inv_cl (q.app U).hom (hinv.inj U) G τ hfix (fun s hs => hinv.desc U s hs) _ _ (elt f q p U a).symm
    (reg_flat _ hfl' _ hV a ha) (hN' _ hV a ha _) R

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}

structure SmallT (M : Model T E₀ K ψ) : Type 1 where
  Z : Subgroup (UnitarySimilitudeGroupType B C) → SmallScheme₃
  j : ∀ J, T.S J ⟶ Z J
  p : ∀ J (g : UnitarySimilitudeGroupType B C), T.sm J → (∀ a ∈ J, g⁻¹ * a * g ∈ K) → (Z J ⟶ M.X)
  p_j : ∀ J g (s : T.sm J) (sK : T.sm K) (e : ∀ a ∈ J, g⁻¹ * a * g ∈ K), j J ≫ p J g s e = T.t g J K s sK e ≫ M.j
  p_K : ∀ J g c s e e', c ∈ K → p J (g * c) s e' = p J g s e
  fin : ∀ J g s e, IsFinite (p J g s e)
  flat : ∀ J g s e, Flat (p J g s e ≫ M.f)
  red : ∀ J, T.sm J → (∃ g : UnitarySimilitudeGroupType B C, ∀ a ∈ J, g⁻¹ * a * g ∈ K) → IsReduced (Z J)
  norm : ∀ J g s e, IsIntegrallyClosedInGenericFibre (p J g s e ≫ M.f)
  pb : ∀ J g s e, IsPullback (j J) (T.f J) (p J g s e ≫ M.f) (spectrumMap₂ (LocalizedIntegers.toK w))
  τ : ∀ (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)), T.sm J' → T.sm J → (∀ a ∈ J', g⁻¹ * a * g ∈ J) → (Z J' ⟶ Z J)
  τ_j : ∀ g J' J s₁ s₂ h, j J' ≫ τ g J' J s₁ s₂ h = T.t g J' J s₁ s₂ h ≫ j J
  τ_p : ∀ g J' J s₁ s₂ h g₀ e e', τ g J' J s₁ s₂ h ≫ p J g₀ s₂ e = p J' (g * g₀) s₁ e'
  τ_fin : ∀ g J' J s₁ s₂ h, (∃ g₀ : UnitarySimilitudeGroupType B C, ∀ a ∈ J, g₀⁻¹ * a * g₀ ∈ K) → IsFinite (τ g J' J s₁ s₂ h)
  τ_comp : ∀ g h J'' J' J s₀ s₁ s₂ h₃ h₄ h₅, τ g J'' J' s₀ s₁ h₃ ≫ τ h J' J s₁ s₂ h₄ = τ (g * h) J'' J s₀ s₂ h₅
  τ_mem : ∀ g J s h, g ∈ J → τ g J J s s h = 𝟙 _
  inv : ∀ J' J (s' : T.sm J') (s : T.sm J) (le : J' ≤ J) (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J'),
    (∃ g : UnitarySimilitudeGroupType B C, ∀ a ∈ J, g⁻¹ * a * g ∈ K) →
    IsQuotientOnSections (τ 1 J' J s' s (fun a ha => by simpa using le ha))
      (fun a : J => τ a J' J' s' s' (fun b hb => by simpa using nm a⁻¹ (J.inv_mem a.2) b hb))
  e : Z K ≅ M.X
  e_j : j K ≫ e.hom = M.j
  e_p : ∀ s r, p K 1 s r = e.hom

def SmallEx : Prop := NormalisationSwap → ConjugatorCorrespondence → QcR → NormalisationInCoverFinite → NormalisationGenericFibre → NormalisationFlatNormal → NormalisationInGenericFibreSelf → GenericFibreExtensionUnique → NormInv → GalGen →
  ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k)
  (ψ : Spl B N w) (M : Model T E₀ K ψ), T.sm K → Nonempty (SmallT M)

def PtDense : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (Z S : SmallScheme₃) (f : Z ⟶ Sp (LocalizedIntegers w)) (fS : S ⟶ Sp k)
  (j : S ⟶ Z) (U : Z.Opens) (s s' : Γ(Z, U)), Flat f → IsReduced Z → LocallyOfFiniteType f →
  IsPullback j fS f (spectrumMap₂ (LocalizedIntegers.toK w)) →
  (∀ (x : Pts fS (algebraMap k Qb)) (h : ⊤ ≤ (x.1 ≫ j) ⁻¹ᵁ U), (x.1 ≫ j).appLE U ⊤ h s = (x.1 ≫ j).appLE U ⊤ h s') →
  s = s'

def QuotEt : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (Y Q : SmallScheme₃) (g : Q ⟶ Sp (LocalizedIntegers w)) (q : Y ⟶ Q) (G : Type)
  [Group G] (σ : G → (Y ⟶ Y)), Act q G σ → IsQuotientOnSections q σ → IsFinite q → LocallyOfFiniteType g →
  (∀ (x : Pts (q ≫ g) (LocalizedIntegers.toQ w)) a, x.1 ≫ σ a = x.1 → σ a = 𝟙 Y) →
  Etale (bcMap (f := q ≫ g) (f' := g) (LocalizedIntegers.toK w) q rfl)

def QuotStep : Prop := QuotEx → QuotCat → QuotFin → QuotOrb → QuotFlat → QStage → PtV → PtLift → GenericFibreExtensionUnique → PtDense →
  QuotEt →
  ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k)
  (ψ : Spl B N w) (M : Model T E₀ K ψ), T.sm K → SmallT M → Nonempty (ITower M)

end UnitaryCusps.NormalisationTower
end
end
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

abbrev ConjugatesInto (K J : Subgroup (UnitarySimilitudeGroupType B C)) (g : UnitarySimilitudeGroupType B C) : Prop := ∀ a ∈ J, g⁻¹ * a * g ∈ K

def Ok (T : Tower C I) (K J : Subgroup (UnitarySimilitudeGroupType B C)) : Prop := T.sm J ∧ ∃ g, ConjugatesInto K J g

def gR (K J : Subgroup (UnitarySimilitudeGroupType B C)) : UnitarySimilitudeGroupType B C := if J ≤ K then 1 else if h : ∃ g, ConjugatesInto K J g then h.choose else 1

theorem conjugatesInto_chosen_conjugator {K J : Subgroup (UnitarySimilitudeGroupType B C)} (h : ∃ g, ConjugatesInto K J g) : ConjugatesInto K J (gR K J) := by
  unfold gR; split_ifs with h1
  · intro a ha; simpa using h1 ha
  · exact h.choose_spec

theorem chosen_conjugator_self (K : Subgroup (UnitarySimilitudeGroupType B C)) : gR K K = 1 := by simp [gR]

theorem conjugatesInto_mul {K J' J : Subgroup (UnitarySimilitudeGroupType B C)} {g g₀ : UnitarySimilitudeGroupType B C} (h : ∀ a ∈ J', g⁻¹ * a * g ∈ J) (e : ConjugatesInto K J g₀) :
    ConjugatesInto K J' (g * g₀) := fun a ha => by
  have := e _ (h a ha); simpa [mul_assoc, _root_.mul_inv_rev] using this

theorem admissibleLevel_of_conj {K J' J : Subgroup (UnitarySimilitudeGroupType B C)} {g : UnitarySimilitudeGroupType B C} (s₁ : T.sm J') (h : ∀ a ∈ J', g⁻¹ * a * g ∈ J)
    (hJ : Ok T K J) : Ok T K J' := ⟨s₁, _, conjugatesInto_mul h (conjugatesInto_chosen_conjugator hJ.2)⟩

instance tFin (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s₁ s₂ h) : IsFinite (T.t g J' J s₁ s₂ h) :=
  (T.transition_finiteEtale₂ g J' J s₁ s₂ h).1

variable (M : Model T E₀ K ψ) (sK : T.sm K)

def rho (J : Subgroup (UnitarySimilitudeGroupType B C)) (g : UnitarySimilitudeGroupType B C) (s : T.sm J) (e : ConjugatesInto K J g) : T.S J ⟶ M.X :=
  T.t g J K s sK e ≫ M.j

variable [hq : Fact QcR]

instance rhoQc (J g s e) : QuasiCompact (rho M sK J g s e) :=
  (hq.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t g J K s sK e) M.pb (T.transition_finiteEtale₂ _ _ _ _ _ _).1).1

instance quasiSeparated_rho (J g s e) : QuasiSeparated (rho M sK J g s e) :=
  (hq.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t g J K s sK e) M.pb (T.transition_finiteEtale₂ _ _ _ _ _ _).1).2

abbrev NormalisationAlong (J : Subgroup (UnitarySimilitudeGroupType B C)) (g : UnitarySimilitudeGroupType B C) (s : T.sm J) (e : ConjugatesInto K J g) : SmallScheme₃ := (rho M sK J g s e).normalization

def LevelNormalisation (J : Subgroup (UnitarySimilitudeGroupType B C)) : SmallScheme₃ :=
  if h : Ok T K J then NormalisationAlong M sK J (gR K J) h.1 (conjugatesInto_chosen_conjugator h.2) else Sp ℤ

theorem Zg_eq_Nm_of_ok {J : Subgroup (UnitarySimilitudeGroupType B C)} (h : Ok T K J) : LevelNormalisation M sK J = NormalisationAlong M sK J (gR K J) h.1 (conjugatesInto_chosen_conjugator h.2) := dif_pos h

theorem Zg_eq_Sp_of_not_ok {J : Subgroup (UnitarySimilitudeGroupType B C)} (h : ¬ Ok T K J) : LevelNormalisation M sK J = Sp ℤ := dif_neg h

def genericFibreInclusion (J : Subgroup (UnitarySimilitudeGroupType B C)) : T.S J ⟶ LevelNormalisation M sK J :=
  if h : Ok T K J then (rho M sK J _ h.1 (conjugatesInto_chosen_conjugator h.2)).toNormalization ≫ eqToHom (Zg_eq_Nm_of_ok M sK h).symm
  else specZIsTerminal.from _ ≫ eqToHom (Zg_eq_Sp_of_not_ok M sK h).symm

theorem jz_eq_toNormalization_of_ok {J : Subgroup (UnitarySimilitudeGroupType B C)} (h : Ok T K J) :
    genericFibreInclusion M sK J = (rho M sK J _ h.1 (conjugatesInto_chosen_conjugator h.2)).toNormalization ≫ eqToHom (Zg_eq_Nm_of_ok M sK h).symm := dif_pos h


theorem isSeparated_model_structure_map : IsSeparated M.f := by
  have := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj M.sp.2; infer_instance

theorem smF : Smooth M.f := by
  haveI := M.sp.1; exact SmoothOfRelativeDimension.smooth (N - 1) M.f

variable [hs : Fact NormalisationSwap] [hr : Fact ConjugatorCorrespondence]

theorem swapEx (J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ h₂ : UnitarySimilitudeGroupType B C) (s : T.sm J) (e₁ : ConjugatesInto K J h₁) (e₂ : ConjugatesInto K J h₂)
    (b : T.S J ⟶ M.X) [QuasiCompact b] [QuasiSeparated b] (hb : b = rho M sK J h₂ s e₂) :
    ∃ φ : (rho M sK J h₁ s e₁).normalization ⟶ b.normalization,
      IsIso φ ∧ (rho M sK J h₁ s e₁).toNormalization ≫ φ = b.toNormalization := by
  obtain ⟨Cs, j', c₁, c₂, hf, hc, h2, h1⟩ := hr.out k E₀ B N C I T K w ψ M sK J s h₁ h₂ e₁ e₂
  obtain ⟨Cs', j₂, c₁', c₂', hf', hc', h2', h1'⟩ := hr.out k E₀ B N C I T K w ψ M sK J s h₂ h₁ e₂ e₁
  exact hs.out (T.S J) M.X (Sp (LocalizedIntegers w)) Cs Cs' M.f (rho M sK J h₁ s e₁) b j' c₁ c₂ j₂ c₁' c₂' (isSeparated_model_structure_map M)
    (by haveI := hf; infer_instance) (by haveI := hf'; infer_instance) hc hc' h2 (by rw [hb]; exact h1)
    (by rw [hb]; exact h2') h1'

def phi (J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ h₂ : UnitarySimilitudeGroupType B C) (s : T.sm J) (e₁ : ConjugatesInto K J h₁) (e₂ : ConjugatesInto K J h₂)
    (b : T.S J ⟶ M.X) [QuasiCompact b] [QuasiSeparated b] (hb : b = rho M sK J h₂ s e₂) :
    (rho M sK J h₁ s e₁).normalization ⟶ b.normalization := (swapEx M sK J h₁ h₂ s e₁ e₂ b hb).choose

instance phi_iso (J h₁ h₂ s e₁ e₂) (b : T.S J ⟶ M.X) [QuasiCompact b] [QuasiSeparated b] (hb) :
    IsIso (phi M sK J h₁ h₂ s e₁ e₂ b hb) := (swapEx M sK J h₁ h₂ s e₁ e₂ b hb).choose_spec.1

@[reassoc]
theorem phi_spec (J h₁ h₂ s e₁ e₂) (b : T.S J ⟶ M.X) [QuasiCompact b] [QuasiSeparated b] (hb) :
    (rho M sK J h₁ s e₁).toNormalization ≫ phi M sK J h₁ h₂ s e₁ e₂ b hb = b.toNormalization :=
  (swapEx M sK J h₁ h₂ s e₁ e₂ b hb).choose_spec.2

def pz (J : Subgroup (UnitarySimilitudeGroupType B C)) (g : UnitarySimilitudeGroupType B C) (s : T.sm J) (e : ConjugatesInto K J g) : LevelNormalisation M sK J ⟶ M.X :=
  eqToHom (Zg_eq_Nm_of_ok M sK (J := J) ⟨s, g, e⟩) ≫
    phi M sK J (gR K J) g s (conjugatesInto_chosen_conjugator ⟨g, e⟩) e (rho M sK J g s e) rfl ≫ (rho M sK J g s e).fromNormalization

def tb (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s₁ : T.sm J') (s₂ : T.sm J) (h : ∀ a ∈ J', g⁻¹ * a * g ∈ J)
    (hJ : ∃ g₀, ConjugatesInto K J g₀) : T.S J' ⟶ M.X :=
  T.t g J' J s₁ s₂ h ≫ rho M sK J (gR K J) s₂ (conjugatesInto_chosen_conjugator hJ)

instance quasiCompact_transition (g J' J s₁ s₂ h hJ) : QuasiCompact (tb M sK g J' J s₁ s₂ h hJ) := by
  unfold tb; infer_instance

instance quasiSeparated_transition (g J' J s₁ s₂ h hJ) : QuasiSeparated (tb M sK g J' J s₁ s₂ h hJ) := by
  unfold tb; infer_instance

theorem tb_eq_rho_mul (g J' J s₁ s₂ h hJ) :
    tb M sK g J' J s₁ s₂ h hJ = rho M sK J' (g * gR K J) s₁ (conjugatesInto_mul h (conjugatesInto_chosen_conjugator hJ)) := by
  unfold tb rho; rw [← Category.assoc, T.t_comp g (gR K J) J' J K s₁ s₂ sK h (conjugatesInto_chosen_conjugator hJ) (conjugatesInto_mul h (conjugatesInto_chosen_conjugator hJ))]

def τz (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s₁ : T.sm J') (s₂ : T.sm J) (h : ∀ a ∈ J', g⁻¹ * a * g ∈ J) :
    LevelNormalisation M sK J' ⟶ LevelNormalisation M sK J :=
  if hJ : Ok T K J then
    eqToHom (Zg_eq_Nm_of_ok M sK (admissibleLevel_of_conj s₁ h hJ)) ≫
      phi M sK J' (gR K J') (g * gR K J) s₁ (conjugatesInto_chosen_conjugator (admissibleLevel_of_conj s₁ h hJ).2) (conjugatesInto_mul h (conjugatesInto_chosen_conjugator hJ.2))
        (tb M sK g J' J s₁ s₂ h hJ.2) (tb_eq_rho_mul M sK g J' J s₁ s₂ h hJ.2) ≫
      (tb M sK g J' J s₁ s₂ h hJ.2).normalizationDesc
        (T.t g J' J s₁ s₂ h ≫ (rho M sK J _ s₂ (conjugatesInto_chosen_conjugator hJ.2)).toNormalization)
        (rho M sK J _ s₂ (conjugatesInto_chosen_conjugator hJ.2)).fromNormalization
        (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]; rfl) ≫
      eqToHom (Zg_eq_Nm_of_ok M sK hJ).symm
  else specZIsTerminal.from _ ≫ eqToHom (Zg_eq_Sp_of_not_ok M sK hJ).symm

theorem okK (s : T.sm K) : Ok T K K := ⟨s, 1, fun a ha => by simpa using ha⟩

theorem rho_self_eq_generic_inclusion : rho M sK K (gR K K) sK (conjugatesInto_chosen_conjugator (okK sK).2) = M.j := by
  unfold rho; rw [T.t_mem _ _ _ _ (by rw [chosen_conjugator_self]; exact K.one_mem)]; simp

theorem isIso_from_of_eq {S X : SmallScheme₃} (a b : S ⟶ X) [QuasiCompact a] [QuasiSeparated a] [QuasiCompact b]
    [QuasiSeparated b] (h : a = b) (hb : IsIso b.fromNormalization) : IsIso a.fromNormalization := by
  subst h; exact hb

variable [hself : Fact NormalisationInGenericFibreSelf]

theorem fromIsoK : IsIso (rho M sK K (gR K K) sK (conjugatesInto_chosen_conjugator (okK sK).2)).fromNormalization := by
  haveI : QuasiCompact M.j := by rw [← rho_self_eq_generic_inclusion M sK]; infer_instance
  haveI : QuasiSeparated M.j := by rw [← rho_self_eq_generic_inclusion M sK]; infer_instance
  exact isIso_from_of_eq _ _ (rho_self_eq_generic_inclusion M sK)
    (hself.out k w M.X (T.S K) M.f (T.f K) M.j (smF M) M.sp.2 M.pb)

def eZ : LevelNormalisation M sK K ≅ M.X :=
  eqToIso (Zg_eq_Nm_of_ok M sK (okK sK)) ≪≫ @asIso _ _ _ _ _ (fromIsoK M sK)

end SmallLevelTransitions
end UnitaryCusps.NormalisationTower
end
end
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

theorem sepOf {Y : SmallScheme₃} {R : Type} [CommRing R] (f : Y ⟶ Sp R) [IsSeparated f] : Y.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

theorem fin_from_of_eq {S X : SmallScheme₃} (a b : S ⟶ X) [QuasiCompact a] [QuasiSeparated a] [QuasiCompact b]
    [QuasiSeparated b] (h : a = b) (hb : IsFinite b.fromNormalization) : IsFinite a.fromNormalization := by
  subst h; exact hb

theorem descFin {S X Y : SmallScheme₃} (f : S ⟶ X) [QuasiCompact f] [QuasiSeparated f] (f₁ : S ⟶ Y) (f₂ : Y ⟶ X)
    [IsIntegralHom f₂] (H : f = f₁ ≫ f₂) (hf : IsFinite f.fromNormalization) :
    IsFinite (f.normalizationDesc f₁ f₂ H) := by
  haveI : IsFinite (f.normalizationDesc f₁ f₂ H ≫ f₂) := by rw [Scheme.Hom.normalizationDesc_comp]; exact hf
  exact IsFinite.of_comp _ f₂

theorem normW_eqToHom_comp {Z Z' : SmallScheme₃} (h : Z' = Z) (F : Z ⟶ Sp (LocalizedIntegers w)) (hF : IsIntegrallyClosedInGenericFibre F) : IsIntegrallyClosedInGenericFibre (eqToHom h ≫ F) := by
  subst h; simpa using hF

theorem flat_eq {Z Z' : SmallScheme₃} {Y : SmallScheme₃} (h : Z' = Z) (F : Z ⟶ Y) (hF : Flat F) : Flat (eqToHom h ≫ F) := by
  subst h; simpa using hF

theorem isPullback_eqToHom {S Z Z' P : SmallScheme₃} (h : Z' = Z) (a : S ⟶ Z) (b : S ⟶ P) (F : Z ⟶ Sp (LocalizedIntegers w)) (g : P ⟶ Sp (LocalizedIntegers w))
    (H : IsPullback a b F g) : IsPullback (a ≫ eqToHom h.symm) b (eqToHom h ≫ F) g := by
  subst h; simpa using H

variable (M : Model T E₀ K ψ) (sK : T.sm K) [hq : Fact QcR]

theorem sepX : M.X.IsSeparated := by haveI := isSeparated_model_structure_map M; exact sepOf M.f

theorem sepN (J g s e) : (NormalisationAlong M sK J g s e).IsSeparated := by
  haveI := isSeparated_model_structure_map M
  haveI : IsAffineHom (rho M sK J g s e).fromNormalization := inferInstance
  haveI : IsSeparated (rho M sK J g s e).fromNormalization := inferInstance
  exact sepOf ((rho M sK J g s e).fromNormalization ≫ M.f)

theorem isSeparated_levelNormalisation {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : Ok T K J) : (LevelNormalisation M sK J).IsSeparated := by
  rw [Zg_eq_Nm_of_ok M sK hJ]; exact sepN ..

theorem levelNormalisation_hom_ext_of_not_ok {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : ¬ Ok T K J) {Y : SmallScheme₃} (u u' : Y ⟶ LevelNormalisation M sK J) : u = u' := by
  have : u ≫ eqToHom (Zg_eq_Sp_of_not_ok M sK hJ) = u' ≫ eqToHom (Zg_eq_Sp_of_not_ok M sK hJ) := specZIsTerminal.hom_ext _ _
  simpa using congrArg (· ≫ eqToHom (Zg_eq_Sp_of_not_ok M sK hJ).symm) this

variable [hfl : Fact NormalisationFlatNormal]

theorem isReduced_normalisation (J g s e) : IsReduced (NormalisationAlong M sK J g s e) := by
  haveI : QuasiCompact (T.t g J K s sK e ≫ M.j) := rhoQc M sK J g s e
  haveI : QuasiSeparated (T.t g J K s sK e ≫ M.j) := quasiSeparated_rho M sK J g s e
  exact (hfl.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t g J K s sK e) (smF M) M.sp.2 M.pb
    (T.transition_finiteEtale₂ _ _ _ _ _ _)).2.1

theorem isReduced_levelNormalisation {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : Ok T K J) : IsReduced (LevelNormalisation M sK J) := by
  rw [Zg_eq_Nm_of_ok M sK hJ]; exact isReduced_normalisation ..

theorem levelNormalisation_hom_ext {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : Ok T K J) {Y : SmallScheme₃} [Y.IsSeparated] (u u' : LevelNormalisation M sK J ⟶ Y)
    (h : genericFibreInclusion M sK J ≫ u = genericFibreInclusion M sK J ≫ u') : u = u' := by
  rw [jz_eq_toNormalization_of_ok M sK hJ, Category.assoc, Category.assoc] at h
  haveI : IsReduced (rho M sK J _ hJ.1 (conjugatesInto_chosen_conjugator hJ.2)).normalization := isReduced_normalisation M sK J _ hJ.1 (conjugatesInto_chosen_conjugator hJ.2)
  have := ext_of_isDominant (rho M sK J _ hJ.1 (conjugatesInto_chosen_conjugator hJ.2)).toNormalization h
  simpa using congrArg (eqToHom (Zg_eq_Nm_of_ok M sK hJ) ≫ ·) this

variable [hs : Fact NormalisationSwap] [hr : Fact ConjugatorCorrespondence]

theorem jz_comp_pz (J g s e) : genericFibreInclusion M sK J ≫ pz M sK J g s e = rho M sK J g s e := by
  rw [jz_eq_toNormalization_of_ok M sK ⟨s, g, e⟩]; unfold pz; simp [phi_spec_assoc]

theorem τz_j (g J' J s₁ s₂ h) : genericFibreInclusion M sK J' ≫ τz M sK g J' J s₁ s₂ h = T.t g J' J s₁ s₂ h ≫ genericFibreInclusion M sK J := by
  by_cases hJ : Ok T K J
  · rw [jz_eq_toNormalization_of_ok M sK (admissibleLevel_of_conj s₁ h hJ), jz_eq_toNormalization_of_ok M sK hJ]; unfold τz; rw [dif_pos hJ]; simp [phi_spec_assoc]
  · exact levelNormalisation_hom_ext_of_not_ok M sK hJ _ _


theorem pz_mul_of_mem (J g c s e e') (hc : c ∈ K) : pz M sK J (g * c) s e' = pz M sK J g s e := by
  haveI := sepX M
  apply levelNormalisation_hom_ext M sK ⟨s, g, e⟩
  rw [jz_comp_pz, jz_comp_pz]; unfold rho
  have h4 : ∀ a ∈ K, c⁻¹ * a * c ∈ K := fun a ha => K.mul_mem (K.mul_mem (K.inv_mem hc) ha) hc
  rw [← T.t_comp g c J K K s sK sK e h4 e', T.t_mem c K sK h4 hc, Category.comp_id]

theorem τz_p (g J' J s₁ s₂ h g₀ e e') :
    τz M sK g J' J s₁ s₂ h ≫ pz M sK J g₀ s₂ e = pz M sK J' (g * g₀) s₁ e' := by
  haveI := sepX M
  apply levelNormalisation_hom_ext M sK ⟨s₁, _, e'⟩
  rw [← Category.assoc, τz_j, Category.assoc, jz_comp_pz, jz_comp_pz]; unfold rho
  rw [← Category.assoc, T.t_comp g g₀ J' J K s₁ s₂ sK h e e']

theorem τz_comp (g g' J'' J' J s₀ s₁ s₂ h₃ h₄ h₅) :
    τz M sK g J'' J' s₀ s₁ h₃ ≫ τz M sK g' J' J s₁ s₂ h₄ = τz M sK (g * g') J'' J s₀ s₂ h₅ := by
  by_cases hJ : Ok T K J
  · haveI := isSeparated_levelNormalisation M sK hJ
    apply levelNormalisation_hom_ext M sK (admissibleLevel_of_conj s₀ h₅ hJ)
    rw [← Category.assoc, τz_j, Category.assoc, τz_j, τz_j, ← Category.assoc, T.t_comp]
  · exact levelNormalisation_hom_ext_of_not_ok M sK hJ _ _

theorem τz_mem (g J s h) (hg : g ∈ J) : τz M sK g J J s s h = 𝟙 _ := by
  by_cases hJ : Ok T K J
  · haveI := isSeparated_levelNormalisation M sK hJ
    apply levelNormalisation_hom_ext M sK hJ
    rw [τz_j, T.t_mem g J s h hg, Category.id_comp, Category.comp_id]
  · exact levelNormalisation_hom_ext_of_not_ok M sK hJ _ _

theorem pz_comp_f (J g s e) : pz M sK J g s e ≫ M.f = eqToHom (Zg_eq_Nm_of_ok M sK (J := J) ⟨s, g, e⟩) ≫
    (rho M sK J (gR K J) s (conjugatesInto_chosen_conjugator ⟨g, e⟩)).fromNormalization ≫ M.f := by
  unfold pz; simp only [Category.assoc]; congr 1
  haveI : IsReduced (rho M sK J (gR K J) s (conjugatesInto_chosen_conjugator ⟨g, e⟩)).normalization := isReduced_normalisation M sK J (gR K J) s (conjugatesInto_chosen_conjugator ⟨g, e⟩)
  apply ext_of_isDominant (rho M sK J (gR K J) s (conjugatesInto_chosen_conjugator ⟨g, e⟩)).toNormalization
  rw [phi_spec_assoc]; simp only [Scheme.Hom.toNormalization_fromNormalization_assoc]; unfold rho
  simp only [Category.assoc, M.pb.w]
  simp only [← Category.assoc, T.t_over]

theorem flat_normalisation_structure_map (J g s e) : Flat (pz M sK J g s e ≫ M.f) := by
  rw [pz_comp_f]
  haveI : QuasiCompact (T.t (gR K J) J K s sK (conjugatesInto_chosen_conjugator ⟨g, e⟩) ≫ M.j) := rhoQc M sK J _ s _
  haveI : QuasiSeparated (T.t (gR K J) J K s sK (conjugatesInto_chosen_conjugator ⟨g, e⟩) ≫ M.j) := quasiSeparated_rho M sK J _ s _
  exact flat_eq _ _ (hfl.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t (gR K J) J K s sK (conjugatesInto_chosen_conjugator ⟨g, e⟩))
    (smF M) M.sp.2 M.pb (T.transition_finiteEtale₂ _ _ _ _ _ _)).1

theorem normW_normalisation_structure_map (J g s e) : IsIntegrallyClosedInGenericFibre (pz M sK J g s e ≫ M.f) := by
  rw [pz_comp_f]
  haveI : QuasiCompact (T.t (gR K J) J K s sK (conjugatesInto_chosen_conjugator ⟨g, e⟩) ≫ M.j) := rhoQc M sK J _ s _
  haveI : QuasiSeparated (T.t (gR K J) J K s sK (conjugatesInto_chosen_conjugator ⟨g, e⟩) ≫ M.j) := quasiSeparated_rho M sK J _ s _
  exact normW_eqToHom_comp _ _ (hfl.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t (gR K J) J K s sK (conjugatesInto_chosen_conjugator ⟨g, e⟩))
    (smF M) M.sp.2 M.pb (T.transition_finiteEtale₂ _ _ _ _ _ _)).2.2

variable [hfin : Fact NormalisationInCoverFinite] [hgen : Fact NormalisationGenericFibre]

theorem fromFin (J g s e) : IsFinite (rho M sK J g s e).fromNormalization := by
  haveI : QuasiCompact (T.t g J K s sK e ≫ M.j) := rhoQc M sK J g s e
  haveI : QuasiSeparated (T.t g J K s sK e ≫ M.j) := quasiSeparated_rho M sK J g s e
  exact hfin.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t g J K s sK e) (smF M) M.sp.2 M.pb
    (T.transition_finiteEtale₂ _ _ _ _ _ _)

theorem pbN (J g s e) : IsPullback (rho M sK J g s e).toNormalization (T.f J)
    ((rho M sK J g s e).fromNormalization ≫ M.f) (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  haveI : QuasiCompact (T.t g J K s sK e ≫ M.j) := rhoQc M sK J g s e
  haveI : QuasiSeparated (T.t g J K s sK e ≫ M.j) := quasiSeparated_rho M sK J g s e
  have := hgen.out k w M.X (T.S K) (T.S J) M.f (T.f K) M.j (T.t g J K s sK e) (smF M) M.sp.2 M.pb
    (T.transition_finiteEtale₂ _ _ _ _ _ _)
  rwa [T.t_over] at this

theorem isFinite_normalisation_proj (J g s e) : IsFinite (pz M sK J g s e) := by
  haveI := fromFin M sK J g s e
  unfold pz; infer_instance

theorem pbZ (J g s e) : IsPullback (genericFibreInclusion M sK J) (T.f J) (pz M sK J g s e ≫ M.f) (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  rw [pz_comp_f, jz_eq_toNormalization_of_ok M sK ⟨s, g, e⟩]
  exact isPullback_eqToHom _ _ _ _ _ (pbN M sK J (gR K J) s (conjugatesInto_chosen_conjugator ⟨g, e⟩))

theorem τz_fin (g J' J s₁ s₂ h) (hex : ∃ g₀ : UnitarySimilitudeGroupType B C, ∀ a ∈ J, g₀⁻¹ * a * g₀ ∈ K) :
    IsFinite (τz M sK g J' J s₁ s₂ h) := by
  have hJ : Ok T K J := ⟨s₂, hex⟩
  unfold τz; rw [dif_pos hJ]
  haveI := descFin (tb M sK g J' J s₁ s₂ h hJ.2)
    (T.t g J' J s₁ s₂ h ≫ (rho M sK J _ s₂ (conjugatesInto_chosen_conjugator hJ.2)).toNormalization)
    (rho M sK J _ s₂ (conjugatesInto_chosen_conjugator hJ.2)).fromNormalization
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]; rfl)
    (fin_from_of_eq _ _ (tb_eq_rho_mul M sK g J' J s₁ s₂ h hJ.2) (fromFin ..))
  infer_instance

variable [hself : Fact NormalisationInGenericFibreSelf]

theorem jz_comp_eZ_hom : genericFibreInclusion M sK K ≫ (eZ M sK).hom = M.j := by
  rw [jz_eq_toNormalization_of_ok M sK (okK sK)]; simp [eZ, rho_self_eq_generic_inclusion]

theorem pz_one_eq_eZ_hom (s r) : pz M sK K 1 s r = (eZ M sK).hom := by
  haveI := sepX M
  apply levelNormalisation_hom_ext M sK (okK sK)
  rw [jz_comp_pz, jz_comp_eZ_hom]; unfold rho
  rw [T.t_mem 1 K s r K.one_mem, Category.id_comp]

end SmallLevelTransitions
end UnitaryCusps.NormalisationTower
end
end
