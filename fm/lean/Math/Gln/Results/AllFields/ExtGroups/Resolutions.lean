import Gln.Results.AllFields.WeightFiltration.Defs
import Gln.Results.AllFields.ExtGroups.Comparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Abelian HomologicalComplex Function Opposite

namespace MainClauses.ArithmeticGeometry.Mixed

namespace BoundedAcyclicComplexes

attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum Act.lin

variable {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C] [Linear ℤ_[ℓ] C] {G : Type}
  {α : Act ℓ C₀ C G} [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C] (L : α.ExtLaws) (L' : α.actionOnComplexes.ExtLaws)

instance evalLinear (i : ℤ) : (eval C (.up ℤ) i).Linear ℤ_[ℓ] where
  map_smul _ _ := rfl

include L L' in
lemma eval_hom (A : CochainComplex C₀ ℤ) (B : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ) (q : ℤ) (i : ℕ) :
    (α.actionOnComplexes.ext A B i).IsHom (α.ext (A.X q) (B ⋙ eval _ _ q) i) fun _ => (eval C (.up ℤ) q).mapExtLinearMap ℤ_[ℓ] _ _ i where
  left := L'.lawful _ _ _
  right := L.lawful _ _ _
  red h x := by
    have e := Ext.mapExactFunctor_comp (eval C (.up ℤ) q) x (Ext.mk₀ (α.actionOnComplexes.p.F.map (B.map (homOfLE h).op))) (add_zero i)
    rw [Ext.mapExactFunctor_mk₀] at e
    exact e.symm
  act g n x := by
    change Ext.mapExactFunctor (eval C (.up ℤ) q)
      (Ext.comp ((Ext.mk₀ _).comp (Ext.mapExactFunctor (α.σ g).exactFunctorOnComplexes.F x) (zero_add i)) (Ext.mk₀ _) (add_zero i)) =
      Ext.comp ((Ext.mk₀ _).comp (Ext.mapExactFunctor (α.σ g).F (Ext.mapExactFunctor (eval C (.up ℤ) q) x)) (zero_add i)) (Ext.mk₀ _) (add_zero i)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_mapExactFunctor, ← Ext.comp_mapExactFunctor]
    rfl

include L'

lemma iso_pre {K A : CochainComplex C₀ ℤ} (f : K ⟶ A) [Mono f] [QuasiIso f] {a : ℤ} {n : ℕ} (hA : Supp a (a + n) A)
    (B : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ) (hB : ∀ j i, i < a + n → IsZero ((B.obj j).X i)) (m : ℕ) : (α.actionOnComplexes.ext A B m).Iso (α.actionOnComplexes.ext K B m) := by
  refine ⟨_, L'.pre B (Ext.mk₀ f) (zero_add m), fun j => ?_⟩
  rw [Ext.mapExactFunctor_mk₀]
  have : QuasiIso (α.actionOnComplexes.p.F.map f) := inferInstanceAs (QuasiIso ((α.p.F.mapHomologicalComplex _).map f))
  exact quasiIso_pre (α.actionOnComplexes.p.F.map f) (a := a) (n := n) (fun i hi => α.p.F.map_isZero (hA i hi)) (fun i hi => α.p.F.map_isZero (hB _ i hi)) m

lemma iso_post (A : CochainComplex C₀ ℤ) {B B' : ℕᵒᵖ ⥤ CochainComplex C₀ ℤ} (f : B ⟶ B') (hf : ∀ j, Mono (f.app j) ∧ QuasiIso (f.app j))
    {a : ℤ} {n : ℕ} (hB : ∀ j, Supp a (a + n) (B'.obj j)) (hA : ∀ i, a < i → IsZero (A.X i)) (m : ℕ) :
    (α.actionOnComplexes.ext A B m).Iso (α.actionOnComplexes.ext A B' m) := by
  refine ⟨_, L'.post A (fun j => Ext.mk₀ (f.app j)) (add_zero m) fun _ _ g => by simp, fun j => ?_⟩
  rw [Ext.mapExactFunctor_mk₀]
  obtain ⟨_, _⟩ := hf (op j)
  have : QuasiIso (α.actionOnComplexes.p.F.map (f.app (op j))) := inferInstanceAs (QuasiIso ((α.p.F.mapHomologicalComplex _).map _))
  exact quasiIso_post (α.actionOnComplexes.p.F.map (f.app (op j))) (a := a) (n := n) (fun i hi => α.p.F.map_isZero (hB _ i hi))
    (fun i hi => α.p.F.map_isZero (hA i hi)) m

lemma iso_δ (A : CochainComplex C₀ ℤ) (B : ℕᵒᵖ ⥤ C₀) (k : ℤ) (hA : IsZero (A.X (k + 1))) (m : ℕ) :
    (α.actionOnComplexes.ext A (B ⋙ single C₀ (.up ℤ) k) m).Iso (α.actionOnComplexes.ext A (B ⋙ single C₀ (.up ℤ) (k + 1)) (m + 1)) := by
  refine ⟨_, L'.post A (B := B ⋙ single C₀ (.up ℤ) k) (B' := B ⋙ single C₀ (.up ℤ) (k + 1)) (fun j => (sc_exact k (B.obj j)).extClass) rfl
    fun _ _ g => (sc_exact k _).extClass_naturality (sc_exact k _) (scMap k (B.map g)), fun j => ?_⟩
  have hD := isDisc k (B.obj (op j))
  have := hD.2
  have hD' : IsDisc k (α.actionOnComplexes.p.F.obj ((disc C₀ k).obj (B.obj (op j)))) :=
    ⟨fun i h h' => α.p.F.map_isZero (hD.1 i h h'), inferInstanceAs (IsIso (α.p.F.map (((disc C₀ k).obj (B.obj (op j))).d k (k + 1))))⟩
  have := bij_δ ((sc_exact k (B.obj (op j))).map_of_exact α.actionOnComplexes.p.F) (X := α.actionOnComplexes.p.F.obj A) (hD'.orth_right (α.p.F.map_isZero hA)) m
  rw [← Ext.mapExactFunctor_extClass _ (sc_exact k (B.obj (op j)))] at this
  exact this

lemma iso_shift (T : St_Tow G ℓ) (A : C₀) (B : ℕᵒᵖ ⥤ C₀) (m N : ℕ) :
    (α.actionOnComplexes.ext ((single C₀ (.up ℤ) 0).obj A) (B ⋙ single C₀ (.up ℤ) 0) m).Iso (α.actionOnComplexes.ext ((single C₀ (.up ℤ) 0).obj A) (B ⋙ single C₀ (.up ℤ) (N : ℤ)) (m + N)) := by
  induction N with
  | zero => exact L'.iso m (Iso.refl _) (Iso.refl _)
  | succ N ih => exact T.trans ih (iso_δ L' _ B N (isZero_single_obj_X (.up ℤ) _ _ _ (by omega)) (m + N))

end BoundedAcyclicComplexes

open BoundedAcyclicComplexes in
attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum Act.lin in
theorem stair₂ : TowerLimitLaws → St_Ext → ExtQuotientOfResolutionsStatement := by
  intro hT hE ℓ _ C₀ C _ _ _ _ _ G α _ _ A₀ B₀ A B ε η N N' hA hB i
  have T := hT G ℓ
  have L : α.ExtLaws := hE α
  have L' : α.actionOnComplexes.ExtLaws := hE α.actionOnComplexes
  obtain ⟨hA₁, _, ⟨hA₂, hA₃⟩, hA₄⟩ := hA
  let a : (single C₀ (.up ℤ) 0).obj A₀ ⟶ A := mkHomFromSingle ε fun k hk => by
    obtain rfl : 0 + 1 = k := hk
    exact hA₂
  obtain ⟨_, _⟩ := res ε (fun i hi => hA₁ i (.inl hi)) hA₂ hA₃ hA₄ a (mkHomFromSingle_f _ _)
  let b : B₀ ⋙ single C₀ (.up ℤ) 0 ⟶ B :=
    { app := fun j => mkHomFromSingle (η.app j) fun k hk => by
        obtain rfl : 0 + 1 = k := hk
        exact (hB j).2.2.1.1
      naturality := fun _ _ g => from_single_hom_ext (by simp [single_map_f_self]) }
  have hb : ∀ j, Mono (b.app j) ∧ QuasiIso (b.app j) := fun j => by
    obtain ⟨h₁, _, ⟨h₂, h₃⟩, h₄⟩ := hB j
    exact res (A := B.obj j) (η.app j) (fun i hi => h₁ i (.inl hi)) h₂ h₃ h₄ _ (mkHomFromSingle_f _ fun k hk => by
      obtain rfl : 0 + 1 = k := hk
      exact h₂)
  have e₁ := iso_pre L' a (a := 0) (n := N) (fun i hi => hA₁ i (by omega)) (B ⋙ shiftFunctor _ (-N : ℤ))
    (fun j i hi => (hB j).1 (i + -N) (by omega)) (i + N)
  have e₂ := iso_post L' ((single C₀ (.up ℤ) 0).obj A₀) (Functor.whiskerRight b (shiftFunctor _ (-N : ℤ)))
    (fun j => by
      obtain ⟨_, _⟩ := hb j
      exact ⟨inferInstanceAs (Mono ((b.app j)⟦(-N : ℤ)⟧')), inferInstanceAs (QuasiIso ((b.app j)⟦(-N : ℤ)⟧'))⟩)
    (a := N) (n := N') (fun j i hi => (hB j).1 (i + -N) (by omega)) (fun i hi => isZero_single_obj_X (.up ℤ) _ _ _ (by omega)) (i + N)
  have e₃ := L'.iso (i + N) (Iso.refl ((single C₀ (.up ℤ) 0).obj A₀))
    (Functor.isoWhiskerLeft B₀ ((CochainComplex.singleFunctors C₀).shiftIso (-N) N 0 (by omega)))
  obtain ⟨u, hu, hu'⟩ := T.trans e₁ (T.trans (T.symm e₂) (T.trans e₃ (T.symm (iso_shift L' T A₀ B₀ i N))))
  obtain ⟨v, hv, hv'⟩ := L.iso (B := (B₀ ⋙ single C₀ (.up ℤ) 0) ⋙ eval _ _ 0) (B' := B₀) i (singleObjXSelf (.up ℤ) 0 A₀)
    (Functor.isoWhiskerLeft B₀ (singleCompEvalIsoSelf C₀ (.up ℤ) 0))
  refine ⟨_, (T.comp (T.comp hu (eval_hom L L' _ _ 0 i)).1 hv).1, fun n => ?_⟩
  have hs := surj_eval.{0} ((singleMapHomologicalComplex α.p.F (.up ℤ) 0).app A₀)
    ((singleMapHomologicalComplex α.p.F (.up ℤ) 0).app (B₀.obj (op n))) i
  exact (hv' n).2.comp (hs.comp (hu' n).2)

end MainClauses.ArithmeticGeometry.Mixed
