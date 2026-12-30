import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.DegreeZero
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ShriekUnit
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ZModPrimePowerCoefficients

def zmodPrimePowReduction (p k : ℕ) (hk : 0 < k) : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

theorem smul_val {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A] [Module (ZMod n) A] (r : ZMod n) (x : A) :
    r • x = r.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r]
  exact Nat.cast_smul_eq_nsmul (ZMod n) r.val x

theorem exists_gen {p : ℕ} (hp : p.Prime) {A : Type*} [AddCommGroup A] (hA : Nat.card A = p) :
    ∃ a : A, AddSubgroup.zmultiples a = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact hp.ne_zero)
  have h1 : 1 < Nat.card A := by rw [hA]; exact hp.one_lt
  have := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨a, ?_⟩
  have : Fact (Nat.card A).Prime := ⟨hA ▸ hp⟩
  rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card (AddSubgroup.zmultiples a) with h | h
  · exact absurd ((AddSubgroup.mem_bot).mp (h ▸ AddSubgroup.mem_zmultiples a)) ha
  · exact h

theorem exists_restrictScalars_zmod_of_card_eq_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (N : ModuleCat.{0} (ZMod (p ^ k))) (hN : Nat.card N = p) :
    Nonempty (RestrictScalarsIdentification (zmodPrimePowReduction p k hk) N (ModuleCat.of (ZMod p) (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, ha⟩ := exists_gen hp hN
  have hpa : (zmultiplesHom N a) (p : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]
    have h := card_nsmul_eq_zero' (G := N) (x := a)
    rwa [hN] at h
  let f : ZMod p →+ N := ZMod.lift p ⟨zmultiplesHom N a, hpa⟩
  have hs : Function.Surjective f := by
    intro y
    have hy : y ∈ AddSubgroup.zmultiples a := ha ▸ AddSubgroup.mem_top y
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨(m : ZMod p), by simp [f, ZMod.lift_coe]⟩
  have hb : Function.Bijective f :=
    hs.bijective_of_nat_card_le (by rw [Nat.card_zmod, hN])
  refine ⟨⟨AddEquiv.ofBijective f hb, fun r m => ?_⟩⟩
  change f (zmodPrimePowReduction p k hk r * m) = r • f m
  have h1 : zmodPrimePowReduction p k hk r = (r.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    exact map_natCast _ _
  rw [h1, ← nsmul_eq_mul, map_nsmul, smul_val]

def subEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (hA : Subsingleton A) (hB : Subsingleton B) : A ≃+ B where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := by simp

def cohomologyCoeffChangeEquiv {p k : ℕ} (hk : 0 < k) {N : ModuleCat.{0} (ZMod (p ^ k))}
    (r : RestrictScalarsIdentification (zmodPrimePowReduction p k hk) N (ModuleCat.of (ZMod p) (ZMod p))) (X : SmallScheme₂) :
    ∀ b : ℤ, EtaleHypercohomology (done (ZMod p) X) b ≃+ EtaleHypercohomology ((singleTerm₂ _ X).obj ((cst (ZMod (p ^ k)) X).obj N)) b
  | Int.ofNat i => (extCohomologyEquiv X (ModuleCat.of (ZMod p) (ZMod p)) i).symm.toAddEquiv.trans
      ((r.chg X i).trans (extCohomologyEquiv X N i).toAddEquiv)
  | Int.negSucc i => subEquiv (subsingleton_hypercohomology_neg _ (Int.negSucc_lt_zero i))
      (subsingleton_hypercohomology_neg _ (Int.negSucc_lt_zero i))

theorem cohomologyCoeffChangeEquiv_naturality {p k : ℕ} (hk : 0 < k) {N : ModuleCat.{0} (ZMod (p ^ k))}
    (r : RestrictScalarsIdentification (zmodPrimePowReduction p k hk) N (ModuleCat.of (ZMod p) (ZMod p))) {X Y : SmallScheme₂} (f : X ⟶ Y) (b : ℤ)
    (x : EtaleHypercohomology (done (ZMod p) Y) b) : cohomologyCoeffChangeEquiv hk r X b (puL (ZMod p) f b x) = (DerivedArrowOver.cst f N).act (cohomologyCoeffChangeEquiv hk r Y b x) b := by
  cases b with
  | ofNat i =>
    show extCohomologyEquiv X N i (r.chg X i ((extCohomologyEquiv X _ i).symm (puL _ f i x))) =
      (DerivedArrowOver.cst f N).act (extCohomologyEquiv Y N i (r.chg Y i ((extCohomologyEquiv Y _ i).symm x))) i
    have h1 : (extCohomologyEquiv X _ i).symm (puL _ f i x) = ConstantSheafCohomology.pull f _ i ((extCohomologyEquiv Y _ i).symm x) := by
      apply (extCohomologyEquiv X _ i).injective
      rw [LinearEquiv.apply_symm_apply, extCohomologyEquiv_pull, LinearEquiv.apply_symm_apply]; rfl
    rw [h1, RestrictScalarsIdentification.chg_pull, extCohomologyEquiv_pull]
  | negSucc i =>
    have := subsingleton_hypercohomology_neg ((singleTerm₂ _ X).obj ((cst (ZMod (p ^ k)) X).obj N)) (Int.negSucc_lt_zero i)
    exact Subsingleton.elim _ _

end ZModPrimePowerCoefficients

theorem cohomologyCoefficientChange_holds : CohomologyCoefficientChange := by
  intro p k N hp hk hN
  obtain ⟨r⟩ := ZModPrimePowerCoefficients.exists_restrictScalars_zmod_of_card_eq_prime hp hk N hN
  exact ⟨ZModPrimePowerCoefficients.cohomologyCoeffChangeEquiv hk r, fun X Y f b x => ZModPrimePowerCoefficients.cohomologyCoeffChangeEquiv_naturality hk r f b x⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DerivedRestrictScalars
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (σ : Λ →+* Λ') {X Y : SmallScheme₂}

abbrev derivedRestrictScalars₂ (X : SmallScheme₂) : D Λ' X ⥤ D Λ X := (restrictScalarsSheaf σ X).mapDerivedCategory

def restrictScalarsPullbackIso (f : X ⟶ Y) : derivedRestrictScalars₂ σ Y ⋙ derivedEtalePullback Λ f ≅ derivedEtalePullback Λ' f ⋙ derivedRestrictScalars₂ σ X :=
  dComp _ _ ≪≫ dNatIso (pullbackRestrictScalarsIso σ f) ≪≫ (dComp _ _).symm

variable {σ}

def homRestrictScalars {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} (ψ : DerivedArrowOver f n K L) :
    DerivedArrowOver f n ((derivedRestrictScalars₂ σ X).obj K) ((derivedRestrictScalars₂ σ Y).obj L) :=
  DerivedArrowOver.mk ((ShiftedHom.mk₀ 0 rfl ((restrictScalarsPullbackIso σ f).hom.app L)).comp (ψ.hom.map (derivedRestrictScalars₂ σ X)) (add_zero n))

theorem rsHm_isCartesian {f : X ⟶ Y} {n : ℤ} {K : D Λ' X} {L : D Λ' Y} {ψ : DerivedArrowOver f n K L} (h : ψ.IsCartesianOfDegree) :
    (homRestrictScalars (σ := σ) ψ).IsCartesianOfDegree := by
  have h1 : IsIso (ψ.hom : (derivedEtalePullback Λ' f).obj L ⟶ K⟦n⟧) := h
  have h2 : IsIso ((derivedRestrictScalars₂ σ X).map ψ.hom) := Functor.map_isIso _ _
  unfold DerivedArrowOver.IsCartesianOfDegree homRestrictScalars DerivedArrowOver.hom DerivedArrowOver.mk
  rw [ShiftedHom.mk₀_comp]
  unfold ShiftedHom.map
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h2 inferInstance)

theorem vanOn_derivedRestrictScalars {K : D Λ' X} {T : Set X} (h : VanOn K T) : VanOn ((derivedRestrictScalars₂ σ X).obj K) T := by
  intro x hx
  exact IsZero.of_iso ((derivedRestrictScalars₂ σ _).map_isZero (h x hx)) ((restrictScalarsPullbackIso σ x.x).app K)

theorem isExt0_rsHm {j : X ⟶ Y} {K : D Λ' X} {L : D Λ' Y} {ψ : DerivedArrowOver j 0 K L} (h : ψ.IsExt0) :
    (homRestrictScalars (σ := σ) ψ).IsExt0 :=
  ⟨rsHm_isCartesian h.1, vanOn_derivedRestrictScalars h.2⟩

end DerivedRestrictScalars
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PushforwardRestrictScalars
open ZModPrimePowerCoefficients DerivedRestrictScalars
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']

def RestrictScalarsCommutesWithPush (σ : Λ →+* Λ') : Prop := ∀ ⦃X Y : SmallScheme₂⦄ (f : X ⟶ Y) (K : D Λ' X) (L : D Λ' Y) (φ : DerivedArrowOver f 0 K L),
  Bdd K → φ.IsPush → (homRestrictScalars (σ := σ) φ).IsPush

def RestrictScalarsPreservesVanishing (σ : Λ →+* Λ') : Prop := ∀ ⦃X : SmallScheme₂⦄ (K : D Λ' X), Bdd K → ∀ b : ℤ, Subsingleton (EtaleHypercohomology K b) →
  Subsingleton (EtaleHypercohomology ((derivedRestrictScalars₂ σ X).obj K) b)

theorem exists_cartesian_of_isExt0 {Z U : SmallScheme₂} {u : U ⟶ Z} [IsOpenImmersion u] {A : D Λ U} {J₁ J₂ : D Λ Z}
    {e₁ : DerivedArrowOver u 0 A J₁} {e₂ : DerivedArrowOver u 0 A J₂} (h₁ : e₁.IsExt0) (h₂ : e₂.IsExt0) :
    ∃ a : DerivedArrowOver (𝟙 Z) 0 J₁ J₂, a.IsCartesianOfDegree := by
  obtain ⟨a, ha, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 h₂ e₁ h₁.1 0 (DerivedArrowOver.id A)
  obtain ⟨a', ha', -⟩ := existsUnique_cartesian_comp_eq_of_ext0 h₁ e₂ h₂.1 0 (DerivedArrowOver.id A)
  rw [DerivedArrowOver.id_comp] at ha ha'
  have k1 : e₁.comp (a.comp a' (𝟙 Z) 0) u 0 = (DerivedArrowOver.id A).comp e₁ u 0 := by
    rw [DerivedArrowOver.id_comp, ← DerivedArrowOver.comp_assoc e₁ a a' (Category.comp_id u) (Category.id_comp (𝟙 Z)) (Category.comp_id u)
      (add_zero 0) (add_zero 0) (add_zero 0), ha, ha']
  have k2 : e₂.comp (a'.comp a (𝟙 Z) 0) u 0 = (DerivedArrowOver.id A).comp e₂ u 0 := by
    rw [DerivedArrowOver.id_comp, ← DerivedArrowOver.comp_assoc e₂ a' a (Category.comp_id u) (Category.id_comp (𝟙 Z)) (Category.comp_id u)
      (add_zero 0) (add_zero 0) (add_zero 0), ha', ha]
  have l1 : e₁.comp (DerivedArrowOver.id J₁) u 0 = (DerivedArrowOver.id A).comp e₁ u 0 := by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have l2 : e₂.comp (DerivedArrowOver.id J₂) u 0 = (DerivedArrowOver.id A).comp e₂ u 0 := by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have m1 := (existsUnique_cartesian_comp_eq_of_ext0 h₁ e₁ h₁.1 0 (DerivedArrowOver.id A)).unique k1 l1
  have m2 := (existsUnique_cartesian_comp_eq_of_ext0 h₂ e₂ h₂.1 0 (DerivedArrowOver.id A)).unique k2 l2
  obtain ⟨t, rfl⟩ := ofD₀_surj4j a
  obtain ⟨t', rfl⟩ := ofD₀_surj4j a'
  rw [DerivedArrowOver.ofD₀_comp] at m1 m2
  have n1 := (DerivedArrowOver.ofD₀_bij _ _).1 m1
  have n2 := (DerivedArrowOver.ofD₀_bij _ _).1 m2
  exact ⟨_, (DerivedArrowOver.ofD₀_isCartesianOfDegree t).2 ⟨⟨t', n2, n1⟩⟩⟩

end PushforwardRestrictScalars

open ZModPrimePowerCoefficients DerivedRestrictScalars PushforwardRestrictScalars in
theorem derivedCoefficientChange_of (hP : ∀ (p k : ℕ) (hk : 0 < k), RestrictScalarsCommutesWithPush (zmodPrimePowReduction p k hk))
    (hH : ∀ (p k : ℕ) (hk : 0 < k), RestrictScalarsPreservesVanishing (zmodPrimePowReduction p k hk)) : DerivedCoefficientChange := by
  intro p k N hp hk hN Z U Y u _ π _ b H P φ hφ J e he
  obtain ⟨r⟩ := exists_restrictScalars_zmod_of_card_eq_prime hp hk N hN
  obtain ⟨P', φ', -, hφ'⟩ := DerivedArrowOver.exists_push (Λ := ZMod p) π (done (ZMod p) Y) 0
  obtain ⟨J', e', he', -, -⟩ := exists_isExt0 u P'
  have h0 := H P' φ' hφ' J' e' he'
  have hbY : Bdd (done (ZMod p) Y) := ⟨0, inferInstance⟩
  have hbJ : Bdd J' := he'.bdd_c3 (hφ'.bdd hbY)
  have h1 : Subsingleton (EtaleHypercohomology ((derivedRestrictScalars₂ (zmodPrimePowReduction p k hk) Z).obj J') b) := hH p k hk J' hbJ b h0
  let ι : (derivedRestrictScalars₂ (zmodPrimePowReduction p k hk) Y).obj (done (ZMod p) Y) ≅ (singleTerm₂ _ Y).obj ((cst (ZMod (p ^ k)) Y).obj N) :=
    ((restrictScalarsSheaf (zmodPrimePowReduction p k hk) Y).mapDerivedCategorySingleFunctor 0).app _ ≪≫ (singleTerm₂ _ Y).mapIso (r.sh Y)
  let c : DerivedArrowOver (𝟙 Y) 0 ((singleTerm₂ _ Y).obj ((cst (ZMod (p ^ k)) Y).obj N)) ((derivedRestrictScalars₂ (zmodPrimePowReduction p k hk) Y).obj (done (ZMod p) Y)) :=
    DerivedArrowOver.ofD₀ ι.hom
  have hc : c.IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance
  have hφ2 : (c.comp (homRestrictScalars (σ := zmodPrimePowReduction p k hk) φ') π 0).IsPush :=
    hc.isPush.comp (hP p k hk π _ _ φ' hbY hφ') _ _
  obtain ⟨ε, hε, -⟩ := push_unique hφ2 hφ
  have hE1 : (ε.comp e u 0).IsExt0 := ⟨hε.comp he.1 _ _, he.2⟩
  obtain ⟨a, ha⟩ := exists_cartesian_of_isExt0 hE1 (isExt0_rsHm (σ := zmodPrimePowReduction p k hk) he')
  exact (acyc_of_isCartesianOfDegree ha b b (zero_add b)).2.subsingleton
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SheafCohomologyRestrictScalars
open ZModPrimePowerCoefficients DerivedRestrictScalars PushforwardRestrictScalars

theorem subsingleton_cohomology_of_iso {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {K L : D Λ X} (i : K ≅ L) (b : ℤ)
    (h : Subsingleton (EtaleHypercohomology K b)) : Subsingleton (EtaleHypercohomology L b) :=
  have := h
  (acyc_of_isCartesianOfDegree ((DerivedArrowOver.ofD₀_isCartesianOfDegree i.hom).2 inferInstance) b b (zero_add b)).2.subsingleton

theorem subsingleton_cohomology_restrictScalars {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (σ : Λ →+* Λ') {X : SmallScheme₂} (G : Sh Λ' X) (b : ℤ)
    (h : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ' X).obj G) b)) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((restrictScalarsSheaf σ X).obj G)) b) := by
  rcases lt_or_ge b 0 with hb | hb
  · exact subsingleton_hypercohomology_neg _ hb
  · lift b to ℕ using hb
    have : Subsingleton (Abelian.Ext (one Λ' X) G b) := (extEquiv (one Λ' X) G b).toEquiv.subsingleton
    have : Subsingleton (Abelian.Ext (one Λ X) ((restrictScalarsSheaf σ X).obj G) b) := (bijective_ext_restrictScalars σ G b).2.subsingleton
    exact (extEquiv (one Λ X) ((restrictScalarsSheaf σ X).obj G) b).symm.toEquiv.subsingleton

end SheafCohomologyRestrictScalars

open ZModPrimePowerCoefficients DerivedRestrictScalars PushforwardRestrictScalars SheafCohomologyRestrictScalars in
theorem derivedCoefficientChange_holds : DerivedCoefficientChange := by
  intro p k N hp hk hN Z U Y u _ π _ b H P φ hφ J e he
  obtain ⟨r⟩ := exists_restrictScalars_zmod_of_card_eq_prime hp hk N hN
  have hφ' := DerivedArrowOver.counit_isPush (Λ := ZMod p) (f := π) (one (ZMod p) Y)
  obtain ⟨J', e', he', hJ1, hJ2⟩ := exists_isExt0 u ((singleTerm₂ (ZMod p) U).obj ((push (ZMod p) π).obj (one (ZMod p) Y)))
  have h0 := H _ _ hφ' J' e' he'
  have : J'.IsGE 0 := hJ1 0 inferInstance
  have : J'.IsLE 0 := hJ2 0 inferInstance
  obtain ⟨G, ⟨ι⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE J' 0
  have h1 : Subsingleton (EtaleHypercohomology ((derivedRestrictScalars₂ (zmodPrimePowReduction p k hk) Z).obj J') b) := by
    have h2 : Subsingleton (EtaleHypercohomology ((singleTerm₂ (ZMod p) Z).obj G) b) := subsingleton_cohomology_of_iso ι b h0
    have h3 := subsingleton_cohomology_restrictScalars (zmodPrimePowReduction p k hk) G b h2
    exact subsingleton_cohomology_of_iso ((((restrictScalarsSheaf (zmodPrimePowReduction p k hk) Z).mapDerivedCategorySingleFunctor 0).app G).symm ≪≫
      (derivedRestrictScalars₂ (zmodPrimePowReduction p k hk) Z).mapIso ι.symm) b h3
  have hφ₂ := DerivedArrowOver.counit_isPush (Λ := ZMod (p ^ k)) (f := π) ((cst (ZMod (p ^ k)) Y).obj N)
  obtain ⟨ε, hε, -⟩ := push_unique hφ hφ₂
  let θ : (derivedRestrictScalars₂ (zmodPrimePowReduction p k hk) U).obj ((singleTerm₂ (ZMod p) U).obj ((push (ZMod p) π).obj (one (ZMod p) Y))) ≅
      (singleTerm₂ (ZMod (p ^ k)) U).obj ((push (ZMod (p ^ k)) π).obj ((cst (ZMod (p ^ k)) Y).obj N)) :=
    ((restrictScalarsSheaf (zmodPrimePowReduction p k hk) U).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (singleTerm₂ (ZMod (p ^ k)) U).mapIso ((pushRestrictScalarsIso (zmodPrimePowReduction p k hk) π).app (one (ZMod p) Y) ≪≫
        (push (ZMod (p ^ k)) π).mapIso (r.sh Y))
  have hc : (DerivedArrowOver.ofD₀ θ.hom).IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance
  have hE : ((ε.comp (DerivedArrowOver.ofD₀ θ.hom) (𝟙 U) 0).comp (homRestrictScalars (σ := zmodPrimePowReduction p k hk) e') u 0).IsExt0 :=
    ⟨(hε.comp hc _ _).comp (isExt0_rsHm he').1 _ _, (isExt0_rsHm he').2⟩
  obtain ⟨a, ha⟩ := exists_cartesian_of_isExt0 he hE
  have := h1
  exact (acyc_of_isCartesianOfDegree ha b b (zero_add b)).2.subsingleton
end NearbyCycles
end
end
