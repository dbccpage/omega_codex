import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.WeilRestriction.GaloisAction

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian _root_.AbelianMotives.ClassicalResults₂.WeilRes.Action

theorem stPoints : StPoints := by
  intro K K' L Ω _ _ _ _ _ _ _ _ _ _ _ _ _ A Y B p r q j₀ hj hp hr rp rq hq add
  have tower : spec (algebraMap L Ω) ≫ spec (algebraMap K L) = spec (algebraMap K Ω) :=
    spec_comp_eq fun x => (IsScalarTower.algebraMap_apply K L Ω x).symm
  have ex (b : specOver K Ω ⟶ B.X) : ∃ y : Spec (.of Ω) ⟶ Y.X.left,
      y ≫ q = b.left ∧ y ≫ Y.X.hom = spec (algebraMap L Ω) :=
    hq.exists_lift b.left _ ((Over.w b).trans tower.symm)
  choose up uq uh using ex
  have w (b : specOver K Ω ⟶ B.X) : (up b ≫ p j₀) ≫ A.X.hom = spec (algebraMap K' Ω) := by
    rw [Category.assoc, hp.comm, ← Category.assoc, uh]
    exact spec_comp_eq hj
  let up' (b : specOver K Ω ⟶ B.X) : specOver L Ω ⟶ Y.X := Over.homMk (up b) (uh b)
  let π₀ (b : specOver K Ω ⟶ B.X) : specOver K' Ω ⟶ A.X := Over.homMk (up b ≫ p j₀) (w b)
  have up_mul (a b : specOver K Ω ⟶ B.X) : up (a * b) = (up' a * up' b).left :=
    hq.hom_ext ((uq _).trans (add _ _ _ (up' a) (up' b) a b (uq a).symm (uq b).symm))
      ((uh _).trans (Over.w (up' a * up' b)).symm)
  have π_mul (a b : specOver K Ω ⟶ B.X) : π₀ (a * b) = π₀ a * π₀ b :=
    Over.OverMorphism.ext <| (congrArg (· ≫ p j₀) (up_mul a b)).trans
      (hp.additive j₀ _ _ _ (up' a) (up' b) (π₀ a) (π₀ b) rfl rfl).symm
  have up_aut (σ : Gal(Ω/K)) (b : specOver K Ω ⟶ B.X) :
      up (specAut σ ≫ b) ≫ r (σ.restrictNormal L) = spec (σ : Ω →+* Ω) ≫ up b := by
    refine hq.hom_ext ?_ ?_
    · rw [Category.assoc, rq, uq, Category.assoc, uq]
      rfl
    · rw [Category.assoc, hr.comm, ← Category.assoc, uh, Category.assoc, uh, spec_comp (algebraMap L Ω)]
      exact spec_comp_eq fun x => σ.restrictNormal_commutes L x
  have key (σ : Gal(Ω/K)) (j : K' →ₐ[K] L) (e : ∀ x, σ (algebraMap L Ω (j x)) = algebraMap K' Ω x)
      (b : specOver K Ω ⟶ B.X) : up (specAut σ ≫ b) ≫ p j₀ = spec (σ : Ω →+* Ω) ≫ up b ≫ p j := by
    have e' : ((σ.restrictNormal L : Gal(L/K)) : L →ₐ[K] L).comp j = j₀ :=
      AlgHom.ext fun x => (algebraMap L Ω).injective
        ((σ.restrictNormal_commutes L (j x)).trans ((e x).trans (hj x).symm))
    rw [← e', ← rp, ← Category.assoc, up_aut, Category.assoc]
  have tr (j : K' →ₐ[K] L) : ∃ σ : Gal(Ω/K), ∀ x, σ (algebraMap L Ω (j x)) = algebraMap K' Ω x :=
    ⟨(AlgEquiv.ofBijective (j.liftNormal Ω) (AlgHom.normal_bijective K Ω Ω _)).symm, fun x =>
      (AlgEquiv.symm_apply_eq _).2 (j.liftNormal_commutes Ω x).symm⟩
  choose s hs using tr
  have hs' (j : K' →ₐ[K] L) (x : K') : (s j).symm (algebraMap K' Ω x) = algebraMap L Ω (j x) :=
    (AlgEquiv.symm_apply_eq _).2 (hs j x).symm
  have emb (σ : Gal(Ω/K)) : ∃ j : K' →ₐ[K] L, ∀ x, σ (algebraMap L Ω (j x)) = algebraMap K' Ω x :=
    ⟨((σ.symm.restrictNormal L : Gal(L/K)) : L →ₐ[K] L).comp j₀, fun x =>
      (congrArg σ (σ.symm.restrictNormal_commutes L (j₀ x))).trans ((σ.apply_symm_apply _).trans (hj x))⟩
  have cancel (σ : Gal(Ω/K)) : spec (σ.symm : Ω →+* Ω) ≫ spec (σ : Ω →+* Ω) = 𝟙 _ :=
    (spec_comp _ _).trans (spec_eq_id fun x => σ.symm_apply_apply x)
  refine ⟨MonoidHom.mk' π₀ π_mul, fun h b => ?_, fun F hF => ?_⟩
  · exact Over.OverMorphism.ext (key (h.restrictScalars K) j₀
      (fun x => (congrArg h (hj x)).trans (h.commutes x)) b)
  · have wF (σ : Gal(Ω/K)) : (F σ).left ≫ A.X.hom = spec (algebraMap K' Ω) := Over.w (F σ)
    obtain ⟨y, yh, yp⟩ := (hp.lift _ (spec (algebraMap L Ω))
      (fun j => spec ((s j).symm : Ω →+* Ω) ≫ (F (s j)).left) fun j =>
        (Category.assoc _ _ _).trans <| (congrArg (spec ((s j).symm : Ω →+* Ω) ≫ ·) (wF (s j))).trans <|
          (spec_comp_eq (hs' j)).trans (spec_comp _ _).symm).exists
    have wb : (y ≫ q) ≫ B.X.hom = spec (algebraMap K Ω) := by
      rw [Category.assoc, hq.w, ← Category.assoc, yh, tower]
    let b : specOver K Ω ⟶ B.X := Over.homMk (y ≫ q) wb
    have hb : up b = y := hq.hom_ext (uq b) ((uh b).trans yh.symm)
    refine existsUnique_of_exists_of_unique ⟨b, fun σ => ?_⟩ fun a a' ha ha' => ?_
    · obtain ⟨j, e⟩ := emb σ
      let h : Gal(Ω/K') := { ((s j).symm.trans σ).toRingEquiv with
        commutes' := fun x => (congrArg σ (hs' j x)).trans (e x) }
      have hσ : h.restrictScalars K * s j = σ :=
        AlgEquiv.ext fun x => congrArg σ ((s j).symm_apply_apply x)
      have h₁ : F σ = specAut h ≫ F (s j) := (congrArg F hσ).symm.trans (hF h (s j))
      rw [h₁]
      refine Over.OverMorphism.ext ((key σ j e b).trans ?_)
      rw [hb, yp]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (F (s j)).left) (spec_comp_eq (h := (h : Ω →+* Ω)) fun _ => rfl))
    · have h₁ : up a = up a' := by
        refine product_ext hp ((uh a).trans (uh a').symm) fun j => ?_
        have h₂ : up (specAut (s j) ≫ a) ≫ p j₀ = up (specAut (s j) ≫ a') ≫ p j₀ :=
          congrArg (fun z => z.left) ((ha (s j)).trans (ha' (s j)).symm)
        rw [key _ j (hs j), key _ j (hs j)] at h₂
        have h₃ := congrArg (spec ((s j).symm : Ω →+* Ω) ≫ ·) h₂
        simp only [← Category.assoc] at h₃
        rw [cancel, Category.id_comp, Category.id_comp] at h₃
        exact h₃
      exact Over.OverMorphism.ext ((uq a).symm.trans ((congrArg (· ≫ q) h₁).trans (uq a')))

end AbelianMotives.ClassicalResults₂.WeilRes
