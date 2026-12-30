import Gln.Results.AllFields.ExtGroups.Cone

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Abelian Opposite Function HomologicalComplex

namespace MainClauses.ArithmeticGeometry.Mixed

namespace BoundedComplexCone

attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum Act.lin

variable {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C]
  [Linear ℤ_[ℓ] C] {G : Type} (α : Act ℓ C₀ C G) [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C]

def prod {ι : Type} (B : ι → Tower G ℓ) : Tower G ℓ where
  M n := .of ℤ_[ℓ] (∀ a, (B a).M n)
  red h := LinearMap.piMap fun a => (B a).red h
  act g n := LinearMap.piMap fun a => (B a).act g n

theorem prod_lawful {ι : Type} {B : ι → Tower G ℓ} (h : ∀ a, (B a).Lawful) : (prod B).Lawful :=
  ⟨fun n x => funext fun a => (h a).refl n (x a), fun e e' x => funext fun a => (h a).trans e e' (x a),
    fun g _ _ e x => funext fun a => (h a).act g e (x a)⟩

instance instLinearPadicIntHomologicalComplexIntUpEval (q : ℤ) : (eval C (.up ℤ) q).Linear ℤ_[ℓ] := ⟨fun _ _ => rfl⟩

theorem ev_hom (E : St_Ext) (A : CochainComplex C₀ ℤ) (B : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ) (m : ℕ) (q : ℤ) :
    (α.actionOnComplexes.ext A B m).IsHom (α.ext (A.X q) (B ⋙ eval _ _ q) m) fun _ => (eval C (.up ℤ) q).mapExtLinearMap ℤ_[ℓ] _ _ m where
  left := (E α.actionOnComplexes).lawful _ _ _
  right := (E α).lawful _ _ _
  red h x := by
    refine Eq.symm ((Ext.mapExactFunctor_comp (eval C (.up ℤ) q) _ _ (add_zero m)).trans ?_)
    exact congrArg₂ (fun a b => Ext.comp a b (add_zero m)) rfl (Ext.mapExactFunctor_mk₀ _ _)
  act g n x := by
    have e : ∀ x : Ext.{0} (α.actionOnComplexes.p.F.obj A) (α.actionOnComplexes.p.F.obj (B.obj (op n))) m,
        ((x.mapExactFunctor (α.actionOnComplexes.σ g).F : Ext.{0} _ _ m).mapExactFunctor (eval C (.up ℤ) q) : Ext.{0} _ _ m) =
          (x.mapExactFunctor (eval C (.up ℤ) q) : Ext.{0} _ _ m).mapExactFunctor (α.σ g).F := fun x =>
      (Ext.comp_mapExactFunctor x (α.actionOnComplexes.σ g).F (eval C (.up ℤ) q)).symm.trans (Ext.comp_mapExactFunctor x (eval C (.up ℤ) q) (α.σ g).F)
    refine (Ext.mapExactFunctor_comp (eval C (.up ℤ) q) _ _ (add_zero m)).trans ?_
    refine congrArg₂ (fun a b => Ext.comp a b (add_zero m)) ?_ (Ext.mapExactFunctor_mk₀ _ _)
    refine (Ext.mapExactFunctor_comp (eval C (.up ℤ) q) _ _ (zero_add m)).trans ?_
    exact congrArg₂ (fun a b => Ext.comp a b (zero_add m)) (Ext.mapExactFunctor_mk₀ _ _) (e x)

theorem mixed (T : St_Tow G ℓ) (E : St_Ext) {P} (hP : IsClass P) (B : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ) (m : ℕ) :
    ∀ (A : CochainComplex C₀ ℤ) (a b : ℤ), (∀ i, i ∉ Finset.Icc a b → IsZero (A.X i)) →
      (∀ (q p : ℤ) (m : ℕ), (α.ext (A.X q) (B ⋙ eval _ _ p) m).IsPure P m) → (α.actionOnComplexes.ext A B m).IsMixed P m := by
  induction m with
  | zero =>
    intro A a b hA h
    refine T.mixed_pure hP (T.pure_pi hP (fun q : Finset.Icc a b => ev_hom α E A B 0 q) (fun n x hx => ?_) fun q => h _ _ _)
    have := ((coneShortComplex_shortExact A).map_of_exact α.actionOnComplexes.p.F).epi_g
    exact Ext.precomp_mk₀_injective_of_epi _ ((coneShortComplex A).map α.actionOnComplexes.p.F).g
      (((eps_iff α.p.F _ hA x).1 hx).trans (map_zero _).symm)
  | succ m ih =>
    intro A a b hA h
    have hL := prod_lawful fun q : Finset.Icc a b => (E α).lawful (A.X q) (B ⋙ eval _ _ q) (m + 1)
    have hv : (α.actionOnComplexes.ext A B (m + 1)).IsHom (prod fun q : Finset.Icc a b => α.ext (A.X q) (B ⋙ eval _ _ q) (m + 1))
        fun _ => LinearMap.pi fun q => (eval C (.up ℤ) q).mapExtLinearMap ℤ_[ℓ] _ _ (m + 1) :=
      ⟨(E α.actionOnComplexes).lawful _ _ _, hL, fun e x => funext fun q => (ev_hom α E A B _ q).red e x,
        fun g n x => funext fun q => (ev_hom α E A B _ q).act g n x⟩
    refine T.mixed_ext hP ((E α.actionOnComplexes).pre B (coneShortComplex_shortExact A).extClass (add_comm 1 m)) hv (fun n x => ?_) ?_ ?_
    · rw [Ext.mapExactFunctor_extClass]
      refine funext_iff.trans ((eps_iff α.p.F _ hA x).trans ⟨fun hx => ?_, ?_⟩)
      · exact Ext.contravariant_sequence_exact₃ ((coneShortComplex_shortExact A).map_of_exact α.actionOnComplexes.p.F) _ x hx (add_comm 1 m)
      · rintro ⟨y, rfl⟩
        exact ((coneShortComplex_shortExact A).map_of_exact α.actionOnComplexes.p.F).comp_extClass_assoc y (add_comm 1 m)
    · rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega]
      refine ih (down A) (a + 1) (b + 1) (fun i hi => hA (i - 1) ?_) fun q => h (q - 1)
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · exact T.pure_pi hP (u := fun q _ => LinearMap.proj q) (fun q => ⟨hL, (E α).lawful _ _ _, fun _ _ => rfl, fun _ _ _ => rfl⟩)
        (fun _ _ hx => funext hx) fun q => h _ _ _

end BoundedComplexCone

theorem stair₁ : TowerLimitLaws → St_Ext → ExtFilteredByTermsStatement := by
  intro T E ℓ _ C₀ C _ _ _ _ _ G α _ _ P hP A B N hA h m s
  refine BoundedComplexCone.mixed α (T G ℓ) E hP _ m A 0 N (fun i hi => hA i ?_) fun q p m => ?_
  · simp only [Finset.mem_Icc] at hi
    omega
  · obtain ⟨u, hu, hb⟩ := (E α).iso m (Iso.refl (A.X q))
      (Functor.associator B _ _ ≪≫ Functor.isoWhiskerLeft B (CochainComplex.shiftEval C₀ s p (s + p) rfl))
    exact (T G ℓ).pure_inj hP hu (fun n => (hb n).1) (h _ _ _)

end MainClauses.ArithmeticGeometry.Mixed
