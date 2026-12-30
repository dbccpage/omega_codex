import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.WeilRestriction
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Product

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian Limits MonoidalCategory CartesianMonoidalCategory

variable {K L : Type} [Field K] [Field L]

def pullRep (f : K →+* L) (A : AbelianVariety K) :
    (((Over.map (spec f)).op ⋙ yonedaGrpObj A.X) ⋙ forget GrpCat).RepresentableBy
      (Over.mk (pullback.snd A.X.hom (spec f))) where
  homEquiv {T} :=
    { toFun := fun x => (Over.homMk (x.left ≫ pullback.fst _ _) (by
        change (x.left ≫ pullback.fst _ _) ≫ A.X.hom = T.hom ≫ _
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) (Over.w x)) : (Over.map (spec f)).obj T ⟶ A.X)
      invFun := fun (x : (Over.map (spec f)).obj T ⟶ A.X) =>
        Over.homMk (pullback.lift x.left T.hom (Over.w x)) (pullback.lift_snd _ _ _)
      left_inv := fun x => Over.OverMorphism.ext
        (pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Over.w x).symm))
      right_inv := fun x => Over.OverMorphism.ext (pullback.lift_fst _ _ _) }
  homEquiv_comp a b := Over.OverMorphism.ext (Category.assoc _ _ _)

theorem exists_baseChange (f : K →+* L) (A : AbelianVariety K) :
    ∃ (B : AbelianVariety L) (q : B.X.left ⟶ A.X.left),
      IsPullback q B.X.hom A.X.hom (spec f) ∧ IsAdditive B A q := by
  let g := GrpObj.ofRepresentableBy _ _ (pullRep f A)
  have h1 : IsProper (Over.mk (pullback.snd A.X.hom (spec f))).hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have h2 : GeometricallyIntegral (Over.mk (pullback.snd A.X.hom (spec f))).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  refine ⟨@AbelianVariety.mk L _ _ g h1 h2, pullback.fst _ _, .of_hasPullback _ _, fun T t s x y x' y' hx hy => ?_⟩
  obtain rfl : s = t ≫ spec f :=
    (Over.w x').symm.trans ((congrArg (· ≫ A.X.hom) hx).trans (Over.w ((pullRep f A).homEquiv x :
      (Over.map (spec f)).obj (Over.mk t) ⟶ A.X)))
  have := ((yonedaGrpObjIsoOfRepresentableBy _ _ (pullRep f A)).hom.app (Opposite.op (Over.mk t))).hom.map_mul x y
  have e1 : x' = (pullRep f A).homEquiv x := Over.OverMorphism.ext hx
  have e2 : y' = (pullRep f A).homEquiv y := Over.OverMorphism.ext hy
  subst e1 e2
  exact (congrArg (fun z : (Over.map (spec f)).obj (Over.mk t) ⟶ A.X => z.left) this).symm

theorem IsAdditive.hom_comp {Y Z : AbelianVariety L} {A : AbelianVariety K} {q : Z.X.left ⟶ A.X.left}
    (h : IsAdditive Z A q) (φ : Y.X ⟶ Z.X) [IsMonHom φ] : IsAdditive Y A (φ.left ≫ q) := by
  intro T t s x y x' y' hx hy
  have := h T t s (x ≫ φ) (y ≫ φ) x' y' (hx.trans (Category.assoc _ _ _).symm) (hy.trans (Category.assoc _ _ _).symm)
  rw [← MonObj.mul_comp] at this
  exact this.trans (Category.assoc _ _ _)

theorem IsProduct.option {I : Type} {u : Option I → K →+* L} {A : AbelianVariety K} {B Y : AbelianVariety L}
    {q : B.X.left ⟶ A.X.left} {p : I → (Y.X.left ⟶ A.X.left)} (hq : IsPullback q B.X.hom A.X.hom (spec (u none)))
    (aq : IsAdditive B A q) (h : IsProduct (fun i => u (some i)) A Y p) :
    ∃ (Z : AbelianVariety L) (r : Option I → (Z.X.left ⟶ A.X.left)), IsProduct u A Z r := by
  let π₁ : (B.prod Y).X ⟶ B.X := fst B.X Y.X
  let π₂ : (B.prod Y).X ⟶ Y.X := snd B.X Y.X
  have : IsMonHom π₁ := inferInstanceAs (IsMonHom (fst B.X Y.X))
  have : IsMonHom π₂ := inferInstanceAs (IsMonHom (snd B.X Y.X))
  have hp : IsPullback π₁.left π₂.left B.X.hom Y.X.hom := IsPullback.of_hasPullback B.X.hom Y.X.hom
  refine ⟨B.prod Y, fun i => i.elim (π₁.left ≫ q) fun j => π₂.left ≫ p j, ?_, ?_, fun T t a ha => ?_⟩
  · rintro (_ | j)
    · change (π₁.left ≫ q) ≫ _ = _
      rw [Category.assoc, hq.w, ← Category.assoc, Over.w]
    · change (π₂.left ≫ p j) ≫ _ = _
      rw [Category.assoc, h.comm, ← Category.assoc, Over.w]
  · rintro (_ | j)
    · exact aq.hom_comp π₁
    · exact (h.additive j).hom_comp π₂
  · obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := h.lift T t (fun j => a (some j)) fun j => ha (some j)
    have w : hq.lift (a none) t (ha none) ≫ B.X.hom = y ≫ Y.X.hom := (hq.lift_snd _ _ _).trans hy.symm
    refine ⟨hp.lift _ _ w, ⟨?_, ?_⟩, fun z ⟨hz, hz'⟩ => hp.hom_ext ?_ ?_⟩
    · rw [← Over.w π₂, ← Category.assoc, hp.lift_snd, hy]
    · rintro (_ | j)
      · change _ ≫ π₁.left ≫ q = _
        rw [← Category.assoc, hp.lift_fst, hq.lift_fst]
      · change _ ≫ π₂.left ≫ p j = _
        rw [← Category.assoc, hp.lift_snd, hy']
    · rw [hp.lift_fst]
      refine hq.hom_ext ?_ ?_
      · rw [hq.lift_fst, Category.assoc]
        exact hz' none
      · rw [hq.lift_snd, Category.assoc, Over.w, hz]
    · rw [hp.lift_snd]
      refine uy _ ⟨?_, fun j => ?_⟩
      · rw [Category.assoc, Over.w, hz]
      · rw [Category.assoc]
        exact hz' (some j)

theorem product : StProduct := by
  intro K L I _ _ _ u A
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨Y, p, h⟩ := ih fun i => u (e i)
    refine ⟨Y, fun j => p (e.symm j), fun j => ?_, fun j => h.additive _, fun T t a ha => ?_⟩
    · rw [h.comm, e.apply_symm_apply]
    · obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := h.lift T t (fun i => a (e i)) fun i => ha (e i)
      refine ⟨y, ⟨hy, fun j => by rw [hy', e.apply_symm_apply]⟩, fun z ⟨hz, hz'⟩ => uy z ⟨hz, fun i => ?_⟩⟩
      have := hz' (e i)
      rwa [e.symm_apply_apply] at this
  | h_empty =>
    exact ⟨.zero L, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun T t _ _ =>
      ⟨t, ⟨Category.comp_id t, fun i => i.elim⟩, fun z hz => (Category.comp_id z).symm.trans hz.1⟩⟩
  | h_option ih =>
    obtain ⟨Y, p, h⟩ := ih fun i => u (some i)
    obtain ⟨B, q, hq, aq⟩ := exists_baseChange (u none) A
    exact h.option hq aq

end AbelianMotives.ClassicalResults₂.WeilRes
