import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.Lattices.Flags.FlagAdaptedLatticeBasis
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace SpecialFibreEtaleStep
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem noeth : IsNoetherianRing (TrivSqZeroExt κ M) := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  exact isNoetherian_of_tower κ inferInstance
theorem mul_comp_baseChange {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {X : AbelianSchemeWithAction O R g} {X' : AbelianSchemeWithAction O R' g}
    {e : X'.X.A ⟶ X.X.A} (h : IsActionBaseChange φ X X' e) (n : ℕ) : Hom.m (L.mul X' n) ≫ e = e ≫ Hom.m (L.mul X n) := by
  have h1 := IwahoriModel.OrderActionQuasiInverse.act_nat X'.i (L.l ^ n)
  have h2 := IwahoriModel.OrderActionQuasiInverse.act_nat X.i (L.l ^ n)
  show Hom.m (L.l ^ n • Hom.id _) ≫ e = e ≫ Hom.m (L.l ^ n • Hom.id _)
  rw [← h1, ← h2]; exact h.lin _
theorem mult_id {R : Type} [CommRing R] {Z : AbelianSchemeWithAction O R g} (c' : Cl.Pic Z.X.A) : Mult c' c' (Hom.id Z.X) 1 := by
  intro T s x y; rw [Hom.app_id, Hom.app_id, one_smul]
variable (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
  {ι : Type} (Φ : Fam L t X c ι) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y)
include hD hl DY
theorem ex_f0 (a : ℕ) : ∃ f₀ : Hom DX.X₀.X (DY a).X₀.X, Hom.m f₀ ≫ (DY a).e₀ = DX.e₀ ≫ Hom.m ((Φ.C v).y a).f := by
  obtain ⟨f₀, -, -, h, -⟩ := (hD O W L g κ M hl).2 X _ DX (DY a) ((Φ.C v).y a).f
  exact ⟨f₀, h⟩
def specialFibreTargets (K : IwahoriModel.LocalIsogenyCalculus) (a : ℕ) : Tgt DX.X₀ t where
  Y := (DY a).X₀
  c := Cl.pbc (DY a).e₀ ((Φ.C v).y a).c
  pol := by
    have := noeth (κ := κ) (M := M)
    exact ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ (DY a).bc₀ (DY a).bc₀ (DY a).bc₀).1 _ _ ((Φ.C v).y a).pol
  f := (ex_f0 hD hl Φ v DX DY a).choose
theorem specialFibreTargets_f (K : IwahoriModel.LocalIsogenyCalculus) (a : ℕ) : Hom.m (specialFibreTargets hD hl Φ v DX DY K a).f ≫ (DY a).e₀ = DX.e₀ ≫ Hom.m ((Φ.C v).y a).f :=
  (ex_f0 hD hl Φ v DX DY a).choose_spec
def chain0 (K : IwahoriModel.LocalIsogenyCalculus) : IsogenyChainAtPlace L (Φ.w v) t DX.X₀ (Cl.pbc DX.e₀ c) (Φ.J v) where
  y := specialFibreTargets hD hl Φ v DX DY K
  pol := by
    have := noeth (κ := κ) (M := M)
    exact ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ DX.bc₀ DX.bc₀ DX.bc₀).1 _ _ (Φ.C v).pol
  hgt := (Φ.rk _ _ DX.bc₀ (Φ.w v)).1
  bot := (Φ.C v).bot
  top := (Φ.C v).top
  typ a ha := by
    have := noeth (κ := κ) (M := M)
    obtain ⟨h1, hT⟩ := (Φ.C v).typ a ha
    have hc := ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ DX.bc₀ (DY a).bc₀ DX.bc₀).2.2 _ _
      (specialFibreTargets_f hD hl Φ v DX DY K a)
    exact ⟨h1, ⟨hc.2.2.2.2.1 _ _ _ _ hT.toAtW, (hc.2.2.2.2.2 _ _ _ (mul_comp_baseChange DX.bc₀ 1)).1 hT.dv,
      hc.2.2.2.1 _ _ inferInstance hT.dg, hc.2.2.2.1 _ _ inferInstance hT.dgc⟩⟩
  dv a ha b hb hab := by
    have := noeth (κ := κ) (M := M)
    have hc := ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ DX.bc₀ (DY a).bc₀ (DY b).bc₀).2.2 _ _
      (specialFibreTargets_f hD hl Φ v DX DY K a)
    exact (hc.2.2.2.2.2 _ _ _ (specialFibreTargets_f hD hl Φ v DX DY K b)).1 ((Φ.C v).dv a ha b hb hab)
theorem specialFibreChain_isBaseChange (K : IwahoriModel.LocalIsogenyCalculus) : (Φ.C v).IsChainBaseChange (fsT κ M) (chain0 hD hl Φ v DX DY K) DX.e₀ (fun a => (DY a).e₀) :=
  ⟨DX.bc₀, mult_id _, fun a _ => ⟨(DY a).bc₀, mult_id _, specialFibreTargets_f hD hl Φ v DX DY K a⟩⟩
theorem etale_step_specialFibre (K : IwahoriModel.LocalIsogenyCalculus) (hB : StepTypeBaseChange) (a b : ℕ) (ha : a ∈ Φ.J v) (hb : b ∈ Φ.J v)
    (h : letI := (fsT κ M).toAlgebra; (Φ.C v).StE κ a b) : (chain0 hD hl Φ v DX DY K).StE κ a b := by
  let := (fsT κ M).toAlgebra
  exact ((hB O W L g (TrivSqZeroExt κ M) κ κ (fsT κ M) (Φ.w v) t (Φ.J v) X c (Φ.C v) DX.X₀ _
    (chain0 hD hl Φ v DX DY K) DX.e₀ _ (RingHom.ext fun _ => rfl) (specialFibreChain_isBaseChange hD hl Φ v DX DY K)).2 a ha b hb).1.1 h
theorem et_X (K : IwahoriModel.LocalIsogenyCalculus) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (ht : ¬ L.l ∣ t) :
    L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) DX.X₀ κ := by
  classical
  have hTC := hT O W L g κ hl (Φ.E.map (fsT κ M)) (Φ.w v) t DX.X₀ _ (Φ.J v) (chain0 hD hl Φ v DX DY K) ht
    (Φ.rk _ _ DX.bc₀)
  have key : ∀ A : Finset ℕ, (∀ a ∈ A, a ∈ Φ.J v ∧ a + 1 ∈ Φ.J v ∧
      (letI := (fsT κ M).toAlgebra; (Φ.C v).StE κ a (a + 1))) → Rank.r - 1 ≤ A.card →
      L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) DX.X₀ κ := fun A hA hc =>
    (Nat.pow_le_pow_right L.prime.pos hc).trans ((hTC.2.1 A fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩).1
      fun a ha => etale_step_specialFibre hD hl Φ v DX DY K hB a (a + 1) (hA a ha).1 (hA a ha).2.1 (hA a ha).2.2)
  have hg := Φ.good v
  let := (fsT κ M).toAlgebra
  rcases hg with ⟨I, hJ, hI, hcard, hst⟩ | ⟨i, I, hJ, hi2, hI, hiI, hi1I, hcard, hst⟩
  · refine key (Finset.range (2 * Rank.r) \ I) (fun a ha => ?_) ?_
    · simp only [Finset.mem_sdiff, Finset.mem_range] at ha
      refine ⟨by rw [hJ]; simp; omega, by rw [hJ]; simp; omega, (hst a ha.1).2 ha.2⟩
    · have := Finset.card_sdiff_add_card_eq_card hI
      simp only [Finset.card_range] at this
      omega
  · refine key (((Finset.range (2 * Rank.r) \ I).erase i).erase (i + 1)) (fun a ha => ?_) ?_
    · simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_range] at ha
      refine ⟨by rw [hJ]; simp; omega, by rw [hJ]; simp; omega, (hst a ha.2.2.1 ha.2.1 ha.1).2 ha.2.2.2⟩
    · have h1 := Finset.card_sdiff_add_card_eq_card hI
      have h2 := Finset.pred_card_le_card_erase (s := Finset.range (2 * Rank.r) \ I) (a := i)
      have h3 := Finset.pred_card_le_card_erase (s := (Finset.range (2 * Rank.r) \ I).erase i) (a := i + 1)
      simp only [Finset.card_range] at h1
      omega
end
end SpecialFibreEtaleStep
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace SpecialFibreChain
section
variable {O : Type} [CommRing O] [StarRing O] {g : ℕ}
theorem exists_hom_baseChange {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {X Y : AbelianSchemeWithAction O R g} {X' Y' : AbelianSchemeWithAction O R' g}
    {e : X'.X.A ⟶ X.X.A} {e' : Y'.X.A ⟶ Y.X.A} (hX : IsActionBaseChange φ X X' e) (hY : IsActionBaseChange φ Y Y' e') (u : Hom X.X Y.X) :
    ∃ u' : Hom X'.X Y'.X, Hom.m u' ≫ e' = e ≫ Hom.m u := by
  obtain ⟨b, hb⟩ := bcHom_holds R R' φ g g X.X X'.X e Y.X Y'.X e' hX.bc hY.bc
  exact ⟨b u, (hb u).1⟩
theorem hom_baseChange_unique₂ {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {X Y : AbelianSchemeWithAction O R g} {X' Y' : AbelianSchemeWithAction O R' g}
    {e : X'.X.A ⟶ X.X.A} {e' : Y'.X.A ⟶ Y.X.A} (hX : IsActionBaseChange φ X X' e) (hY : IsActionBaseChange φ Y Y' e') (u : Hom X.X Y.X)
    (u₁ u₂ : Hom X'.X Y'.X) (h₁ : Hom.m u₁ ≫ e' = e ≫ Hom.m u) (h₂ : Hom.m u₂ ≫ e' = e ≫ Hom.m u) : u₁ = u₂ := by
  obtain ⟨b, hb⟩ := bcHom_holds R R' φ g g X.X X'.X e Y.X Y'.X e' hX.bc hY.bc
  rw [(hb u).2 u₁ h₁, (hb u).2 u₂ h₂]
theorem hom_baseChange_comp {R R' : Type} [CommRing R] [CommRing R'] {X Y Z : AbelianSchemeWithAction O R g} {X' Y' Z' : AbelianSchemeWithAction O R' g}
    {e : X'.X.A ⟶ X.X.A} {e' : Y'.X.A ⟶ Y.X.A} {e'' : Z'.X.A ⟶ Z.X.A} {u₁ : Hom X.X Y.X} {u₂ : Hom Y.X Z.X}
    {u₁' : Hom X'.X Y'.X} {u₂' : Hom Y'.X Z'.X} (h₁ : Hom.m u₁' ≫ e' = e ≫ Hom.m u₁) (h₂ : Hom.m u₂' ≫ e'' = e' ≫ Hom.m u₂) :
    Hom.m (Hom.comp u₂' u₁') ≫ e'' = e ≫ Hom.m (Hom.comp u₂ u₁) := by
  simp only [Hom.comp_m, Category.assoc]; rw [h₂, ← Category.assoc, h₁, Category.assoc]
structure ObjectBaseChange {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (Y : AbelianSchemeWithAction O R g) : Type 1 where
  Y₀ : AbelianSchemeWithAction O R' g
  e : Y₀.X.A ⟶ Y.X.A
  bc : IsActionBaseChange φ Y Y₀ e
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
variable (K : IwahoriModel.LocalIsogenyCalculus) {w : W} {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
  (C : IsogenyChainAtPlace L w t X c J) {X₀ : AbelianSchemeWithAction O κ g} {e₀ : X₀.X.A ⟶ X.X.A} (bc₀ : IsActionBaseChange (fsT κ M) X X₀ e₀)
  (V : ∀ a, ObjectBaseChange (fsT κ M) (C.y a).Y)
def isogenySpecialFibre (a : ℕ) : Hom X₀.X (V a).Y₀.X := (exists_hom_baseChange bc₀ (V a).bc (C.y a).f).choose
theorem isogenySpecialFibre_spec (a : ℕ) : Hom.m (isogenySpecialFibre C bc₀ V a) ≫ (V a).e = e₀ ≫ Hom.m (C.y a).f :=
  (exists_hom_baseChange bc₀ (V a).bc (C.y a).f).choose_spec
def targetSpecialFibre (a : ℕ) : Tgt X₀ t where
  Y := (V a).Y₀
  c := Cl.pbc (V a).e (C.y a).c
  pol := by
    have := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
    exact ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ (V a).bc (V a).bc (V a).bc).1 _ _ (C.y a).pol
  f := isogenySpecialFibre C bc₀ V a
def chainSpecialFibre : IsogenyChainAtPlace L w t X₀ (Cl.pbc e₀ c) J where
  y := targetSpecialFibre K C bc₀ V
  pol := by
    have := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
    exact ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ bc₀ bc₀ bc₀).1 _ _ C.pol
  hgt := by
    have := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
    have hc := ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ bc₀ bc₀ bc₀).2.2 _ _ (SpecialFibreEtaleStep.mul_comp_baseChange (L := L) bc₀ 1)
    exact hc.2.2.2.1 _ _ inferInstance C.hgt
  bot := C.bot
  top := C.top
  typ a ha := by
    have := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
    obtain ⟨h1, hT⟩ := C.typ a ha
    have hc := ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ bc₀ (V a).bc bc₀).2.2 _ _ (isogenySpecialFibre_spec C bc₀ V a)
    exact ⟨h1, ⟨hc.2.2.2.2.1 _ _ _ _ hT.toAtW, (hc.2.2.2.2.2 _ _ _ (SpecialFibreEtaleStep.mul_comp_baseChange bc₀ 1)).1 hT.dv,
      hc.2.2.2.1 _ _ inferInstance hT.dg, hc.2.2.2.1 _ _ inferInstance hT.dgc⟩⟩
  dv a ha b hb hab := by
    have := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
    have hc := ((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ _ _ _ _ _ _ bc₀ (V a).bc (V b).bc).2.2 _ _ (isogenySpecialFibre_spec C bc₀ V a)
    exact (hc.2.2.2.2.2 _ _ _ (isogenySpecialFibre_spec C bc₀ V b)).1 (C.dv a ha b hb hab)
theorem chainSpecialFibre_y (a : ℕ) : (chainSpecialFibre K C bc₀ V).y a = targetSpecialFibre K C bc₀ V a := rfl
theorem bc_chainSpecialFibre : C.IsChainBaseChange (fsT κ M) (chainSpecialFibre K C bc₀ V) e₀ (fun a => (V a).e) :=
  ⟨bc₀, SpecialFibreEtaleStep.mult_id _, fun a _ => ⟨(V a).bc, SpecialFibreEtaleStep.mult_id _, isogenySpecialFibre_spec C bc₀ V a⟩⟩
theorem chainSpecialFibre_st (hB : StepTypeBaseChange) (a b : ℕ) (ha : a ∈ J) (hb : b ∈ J) :
    ((letI := (fsT κ M).toAlgebra; C.StE κ a b) ↔ (chainSpecialFibre K C bc₀ V).StE κ a b) ∧
    ((letI := (fsT κ M).toAlgebra; C.StM κ a b) ↔ (chainSpecialFibre K C bc₀ V).StM κ a b) := by
  let := (fsT κ M).toAlgebra
  exact (hB O W L g (TrivSqZeroExt κ M) κ κ (fsT κ M) w t J X c C X₀ _ (chainSpecialFibre K C bc₀ V) e₀ _
    (RingHom.ext fun _ => rfl) (bc_chainSpecialFibre K C bc₀ V)).2 a ha b hb
theorem step_relation_specialFibre {a a' : ℕ} (β : O) (ρ : Hom (C.y a).Y.X (C.y a').Y.X) (ρ₀ : Hom (V a).Y₀.X (V a').Y₀.X)
    (h : Hom.comp (C.y a').f (End.h (X.i β)) = Hom.comp ρ (C.y a).f) (hρ : Hom.m ρ₀ ≫ (V a').e = (V a).e ≫ Hom.m ρ) :
    Hom.comp ((chainSpecialFibre K C bc₀ V).y a').f (End.h (X₀.i β)) = Hom.comp ρ₀ ((chainSpecialFibre K C bc₀ V).y a).f := by
  refine hom_baseChange_unique₂ bc₀ (V a').bc (Hom.comp (C.y a').f (End.h (X.i β))) _ _ (hom_baseChange_comp (bc₀.lin β) (isogenySpecialFibre_spec C bc₀ V a')) ?_
  rw [h]; exact hom_baseChange_comp (isogenySpecialFibre_spec C bc₀ V a) hρ
end
end SpecialFibreChain
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace IsogenyCycleVertices
section
variable {i : ℕ}
def mTop (i : ℕ) : ℕ := if i = 2 * Rank.r then 2 * Rank.r else 2 * Rank.r - 1
def vertexEnum (i k : ℕ) : ℕ := if k ≤ i then k else k + 1
def stepIndexAtVertex (i a : ℕ) : ℕ := (if a ≤ i then a else a - 1) + 1
theorem vertexEnum_zero : vertexEnum i 0 = 0 := by simp [vertexEnum]
theorem vertexEnum_top (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) : vertexEnum i (mTop i) = 2 * Rank.r := by
  unfold vertexEnum mTop; split_ifs <;> omega
theorem vertexEnum_mem₂ (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (k : ℕ) (hk : k ≤ mTop i) : vertexEnum i k ∈ jP (i + 1) := by
  simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; unfold vertexEnum mTop at *; split_ifs at * <;> omega
theorem vertexEnum_surj (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (a : ℕ) (ha : a ∈ jP (i + 1)) :
    ∃ k ≤ mTop i, vertexEnum i k = a := by
  simp only [jP, jA, Finset.mem_erase, Finset.mem_range] at ha
  refine ⟨if a ≤ i then a else a - 1, ?_, ?_⟩
  · unfold mTop; split_ifs <;> omega
  · unfold vertexEnum; split_ifs <;> omega
theorem vertexEnum_mono (k k' : ℕ) (h : k ≤ k') : vertexEnum i k ≤ vertexEnum i k' := by unfold vertexEnum; split_ifs <;> omega
theorem vertexEnum_step (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (k : ℕ) (hk : k < mTop i) :
    (k = i ∧ i + 2 ≤ 2 * Rank.r ∧ vertexEnum i k = i ∧ vertexEnum i (k + 1) = i + 2) ∨
    (k ≠ i ∧ vertexEnum i (k + 1) = vertexEnum i k + 1 ∧ vertexEnum i k < 2 * Rank.r ∧ vertexEnum i k ≠ i ∧ vertexEnum i k ≠ i + 1) := by
  unfold vertexEnum mTop at *; split_ifs at * <;> omega
theorem stepIndexAtVertex_vertexEnum (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (k : ℕ) (hk : k < mTop i) (hki : k ≠ i) :
    stepIndexAtVertex i (vertexEnum i k) = k + 1 := by
  unfold stepIndexAtVertex vertexEnum mTop at *; split_ifs at * <;> omega
theorem mod_succ' (a n : ℕ) : (a + 1) % n = (a % n + 1) % n := by simp [Nat.add_mod]
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
abbrev HomTarget (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) : Type 1 := Σ Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g, Hom X.X Y.X
theorem nat_ne {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  intro h
  have h1 : (n : ℤ) • (1 : O) = 0 := by rw [zsmul_eq_mul, mul_one]; exact_mod_cast h
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact hn (by exact_mod_cast h2)
  · exact one_ne_zero h2
theorem linear_hom_id {R : Type} [CommRing R] {X : AbelianSchemeWithAction O R g} : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun b => by
  rw [Hom.id_comp, Hom.comp_id]
theorem isQ_id₂ {R : Type} [CommRing R] (X : AbelianSchemeWithAction O R g) : IsLinearQuasiInvertible (Hom.id X.X) :=
  ⟨linear_hom_id, Hom.id X.X, 1, one_pos, by rw [Hom.comp_id, one_smul]⟩
theorem linear_hom_comp₃ {R : Type} [CommRing R] {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hf : IsOrderLinearHom X.i Y.i f) (hf' : IsOrderLinearHom Y.i Z.i f') : IsOrderLinearHom X.i Z.i (Hom.comp f' f) := fun b => by
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, hf' b, Hom.comp_assoc]
def CycleStepRelation (L : SplitPlaceIdempotents O W) (w : W) {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (P Q : HomTarget X) (n : ℕ) (ρ : Hom P.1.X Q.1.X) : Prop :=
  ∃ β : O, L.IsUnitAtPlace w β ∧ Hom.comp Q.2 (End.h (X.i ((n : O) * β))) = Hom.comp ρ P.2
def stepScalarFactor (L : SplitPlaceIdempotents O W) (i b : ℕ) : ℕ := if b = mTop i + 1 then L.l else 1
theorem nStp_ne_zero (i b : ℕ) : stepScalarFactor L i b ≠ 0 := by
  unfold stepScalarFactor; split_ifs
  · exact L.prime.ne_zero
  · exact one_ne_zero
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {J : Finset ℕ} (C : IsogenyChainAtPlace L w t X c J) (i : ℕ)
def CycleObject (b : ℕ) : HomTarget X := if b = 0 then ⟨X, Hom.id X.X⟩ else if b ≤ mTop i + 1 then
  ⟨(C.y (vertexEnum i (b - 1))).Y, (C.y (vertexEnum i (b - 1))).f⟩ else ⟨X, Hom.id X.X⟩
theorem cycleObject_zero : CycleObject C i 0 = ⟨X, Hom.id X.X⟩ := if_pos rfl
theorem cycleObject_mid (b : ℕ) (h1 : 1 ≤ b) (h2 : b ≤ mTop i + 1) :
    CycleObject C i b = ⟨(C.y (vertexEnum i (b - 1))).Y, (C.y (vertexEnum i (b - 1))).f⟩ := by
  unfold CycleObject; rw [if_neg (by omega), if_pos h2]
theorem ex_rho (K : IwahoriModel.LocalIsogenyCalculus) (hJ : J = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (b : ℕ) :
    ∃ ρ : Hom (CycleObject C i b).1.X (CycleObject C i ((b + 1) % (mTop i + 2))).1.X, b < mTop i + 2 →
      CycleStepRelation L w (CycleObject C i b) (CycleObject C i ((b + 1) % (mTop i + 2))) (stepScalarFactor L i b) ρ := by
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  have hmem : ∀ k ≤ mTop i, vertexEnum i k ∈ J := fun k hk => hJ ▸ vertexEnum_mem₂ hi k hk
  rcases Nat.lt_or_ge b (mTop i + 2) with hb | hb
  swap
  · exact ⟨0, fun h => absurd h (by omega)⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [show (0 + 1) % (mTop i + 2) = 1 from Nat.mod_eq_of_lt (by omega), cycleObject_mid C i 1 le_rfl (by omega), cycleObject_zero]
    refine ⟨(C.y (vertexEnum i (1 - 1))).f, fun _ => ⟨1, ((K.dv O W L g (TrivSqZeroExt κ M)).1 w).1, ?_⟩⟩
    dsimp only
    rw [stepScalarFactor, if_neg (by omega), Nat.cast_one, one_mul, OrderActionQuasiInverse.act_one, Hom.comp_id]
  rcases Nat.lt_or_ge b (mTop i + 1) with hb1 | hb1
  · rw [Nat.mod_eq_of_lt (show b + 1 < mTop i + 2 by omega), cycleObject_mid C i b hb0 (by omega),
      cycleObject_mid C i (b + 1) (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨β, ρ, hβ, h⟩ := C.dv _ (hmem (b - 1) (by omega)) _ (hmem b (by omega)) (vertexEnum_mono _ _ (by omega))
    refine ⟨ρ, fun _ => ⟨β, hβ, ?_⟩⟩
    dsimp only
    rw [stepScalarFactor, if_neg (by omega), Nat.cast_one, one_mul]; exact h
  · obtain rfl : b = mTop i + 1 := by omega
    rw [show (mTop i + 1 + 1) % (mTop i + 2) = 0 from Nat.mod_self _, cycleObject_mid C i _ (by omega) le_rfl, cycleObject_zero,
      Nat.add_sub_cancel, vertexEnum_top hi]
    obtain ⟨β, ρ, hβ, h⟩ := (C.typ _ C.top).2.dv
    refine ⟨ρ, fun _ => ⟨β, hβ, ?_⟩⟩
    dsimp only
    rw [stepScalarFactor, if_pos rfl, Hom.id_comp, OrderActionQuasiInverse.act_mul, OrderActionQuasiInverse.act_nat, ← h]
    simp only [SplitPlaceIdempotents.mul, pow_one]
theorem cycleObject_q (K : IwahoriModel.LocalIsogenyCalculus) (hJ : J = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (b : ℕ) :
    IsLinearQuasiInvertible (CycleObject C i b).2 := by
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [cycleObject_zero]; exact isQ_id₂ X
  by_cases h2 : b ≤ mTop i + 1
  · rw [cycleObject_mid C i b hb0 h2]
    exact ((K.atPlace₃ O W L g _ w X _ X c (C.y (vertexEnum i (b - 1))).c c).2 1 _
      (C.typ _ (hJ ▸ vertexEnum_mem₂ hi (b - 1) (by omega))).2.toAtW).1
  · unfold CycleObject; rw [if_neg (by omega), if_neg h2]; exact isQ_id₂ X
theorem rho_q (K : IwahoriModel.LocalIsogenyCalculus) {P Q : HomTarget X} (hP : IsLinearQuasiInvertible P.2) (hQ : IsLinearQuasiInvertible Q.2) (n : ℕ) (hn : n ≠ 0) (ρ : Hom P.1.X Q.1.X)
    (h : CycleStepRelation L w P Q n ρ) : IsLinearQuasiInvertible ρ := by
  obtain ⟨β, hβ, he⟩ := h
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  have hD := K.dv O W L g (TrivSqZeroExt κ M)
  have hnb : ((n : O) * β) ≠ 0 := mul_ne_zero (nat_ne hn) ((hD.1 w).2.2.2.2.1 β hβ)
  have h1 := hD.2.2.1 _ _ _ _ _ (hD.2.1 X _ hnb) hQ
  rw [he] at h1
  exact (hD.2.2.2.2.1 _ _ _ P.2 ρ ρ hP).2.2.1 h1
end
end IsogenyCycleVertices
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IsogenyCycleVertices
namespace IsogenyCycleVanishing
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
variable (K : IwahoriModel.LocalIsogenyCalculus) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι)
  (i : ℕ) (hJ : Φ.J v = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r)
include K hJ hi
def cycleStep (b : ℕ) : Hom (CycleObject (Φ.C v) i b).1.X (CycleObject (Φ.C v) i ((b + 1) % (mTop i + 2))).1.X :=
  (ex_rho (Φ.C v) i K hJ hi b).choose
theorem cycleStep_spec (b : ℕ) (hb : b < mTop i + 2) : CycleStepRelation L (Φ.w v) (CycleObject (Φ.C v) i b)
    (CycleObject (Φ.C v) i ((b + 1) % (mTop i + 2))) (stepScalarFactor L i b) (cycleStep K Φ v i hJ hi b) :=
  (ex_rho (Φ.C v) i K hJ hi b).choose_spec hb
theorem isQ_cycleStep (b : ℕ) (hb : b < mTop i + 2) : IsLinearQuasiInvertible (cycleStep K Φ v i hJ hi b) :=
  rho_q K (cycleObject_q _ i K hJ hi b) (cycleObject_q _ i K hJ hi _) _ (nStp_ne_zero i b) _ (cycleStep_spec K Φ v i hJ hi b hb)
theorem fr_ne (b : ℕ) : Nonempty (Frm Φ.E (CycleObject (Φ.C v) i b).1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [cycleObject_zero]; exact Φ.fr.1
  by_cases h2 : b ≤ mTop i + 1
  · rw [cycleObject_mid _ i b hb0 h2]; exact Φ.fr.2 v _ (hJ ▸ vertexEnum_mem₂ hi (b - 1) (by omega))
  · unfold CycleObject; rw [if_neg (by omega), if_neg h2]; exact Φ.fr.1
def cycleFrame (b : ℕ) : Frm Φ.E (CycleObject (Φ.C v) i b).1 := (fr_ne K Φ v i hJ hi b).some
def dStep (b : ℕ) : Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M) :=
  (cycleFrame K Φ v i hJ hi b).mat (cycleFrame K Φ v i hJ hi ((b + 1) % (mTop i + 2))) (Φ.w v) (cycleStep K Φ v i hJ hi b)
theorem exists_cycle_composite_relation (hF : FrCalc) (hl : (L.l : κ) = 0) (b : ℕ) (hb : b < mTop i + 2) : ∀ k ≤ mTop i + 2, ∀ c',
    c' = (b + k) % (mTop i + 2) → ∃ φ : Hom (CycleObject (Φ.C v) i b).1.X (CycleObject (Φ.C v) i c').1.X,
      IsOrderLinearHom (CycleObject (Φ.C v) i b).1.i (CycleObject (Φ.C v) i c').1.i φ ∧
      ((cycleFrame K Φ v i hJ hi b).mat (cycleFrame K Φ v i hJ hi c') (Φ.w v) φ).map (fsT κ M) =
        CyclicProductLinearAlgebra.cyclicMatrixProduct (fun b => (dStep K Φ v i hJ hi b).map (fsT κ M)) (mTop i + 2) b k ∧
      ∃ γ : O, Hom.comp (CycleObject (Φ.C v) i c').2 (End.h (X.i γ)) = Hom.comp φ (CycleObject (Φ.C v) i b).2 ∧
        (mTop i + 2 ≤ b + k → fsT κ M (Φ.E.χ (Φ.w v) γ) = 0) := by
  have hFr := hF O W L g (TrivSqZeroExt κ M) Φ.E (Φ.w v)
  intro k
  induction k with
  | zero =>
    intro _ c' hc
    obtain rfl : c' = b := by rw [hc, Nat.add_zero, Nat.mod_eq_of_lt hb]
    refine ⟨Hom.id _, linear_hom_id, ?_, 1, ?_, fun h => absurd h (by omega)⟩
    · rw [(hFr.2.1 _ _).1, Matrix.map_one _ (map_zero _) (map_one _)]; rfl
    · rw [OrderActionQuasiInverse.act_one, Hom.comp_id, Hom.id_comp]
  | succ k ih =>
    intro hk c' hc
    obtain ⟨φ, hφ, hm, γ, hγ, hz⟩ := ih (by omega) _ rfl
    have hcl : (b + k) % (mTop i + 2) < mTop i + 2 := Nat.mod_lt _ (by omega)
    obtain rfl : c' = ((b + k) % (mTop i + 2) + 1) % (mTop i + 2) := by
      rw [hc, ← Nat.add_assoc, mod_succ']
    obtain ⟨β, hβ, hρ⟩ := cycleStep_spec K Φ v i hJ hi _ hcl
    refine ⟨Hom.comp (cycleStep K Φ v i hJ hi _) φ, linear_hom_comp₃ hφ (isQ_cycleStep K Φ v i hJ hi _ hcl).1, ?_,
      (stepScalarFactor L i ((b + k) % (mTop i + 2)) : O) * β * γ, ?_, ?_⟩
    · rw [((hFr.1 _ _ _ _ φ).2.2 hφ).2.1, Matrix.map_mul, hm]; rfl
    · rw [OrderActionQuasiInverse.act_mul, ← Hom.comp_assoc, hρ, Hom.comp_assoc, hγ, ← Hom.comp_assoc]
    · intro h'
      by_cases h'' : mTop i + 2 ≤ b + k
      · simp only [map_mul, hz h'', mul_zero]
      · have hc1 : (b + k) % (mTop i + 2) = mTop i + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [stepScalarFactor, if_pos hc1]
        simp only [map_mul, map_natCast, hl, zero_mul]
theorem cyclicProd_differential_eq_zero (hF : FrCalc) (hl : (L.l : κ) = 0) (b : ℕ) (hb : b < mTop i + 2) :
    CyclicProductLinearAlgebra.cyclicMatrixProduct (fun b => (dStep K Φ v i hJ hi b).map (fsT κ M)) (mTop i + 2) b (mTop i + 2) = 0 := by
  obtain ⟨φ, hφ, hm, γ, hγ, hz⟩ := exists_cycle_composite_relation K Φ v i hJ hi hF hl b hb _ le_rfl b
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb])
  rw [← hm]
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  have hq := cycleObject_q (Φ.C v) i K hJ hi b
  have hD := K.dv O W L g (TrivSqZeroExt κ M)
  have h1 : φ = End.h ((CycleObject (Φ.C v) i b).1.i γ) :=
    (hD.2.2.2.2.1 _ _ _ _ φ _ hq).1 (by rw [← hγ]; exact hq.1 γ)
  rw [h1, ((hF O W L g (TrivSqZeroExt κ M) Φ.E (Φ.w v)).2.1 _ _).2 γ]
  ext p q
  have h0 := hz (by omega)
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, h0, zero_mul]; rfl
end
end IsogenyCycleVanishing
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IsogenyCycleVertices
namespace IsogenyCycleEndSteps
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem isLocalRing_trivSqZeroExt₃ : IsLocalRing (TrivSqZeroExt κ M) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
  by_cases h : a.fst = 0
  · right; rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; simp [h]
  · left; rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; exact isUnit_iff_ne_zero.mpr h
theorem invStep (hF : FrCalc) {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {w : W} {P Q : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    (ρ : Hom P.X Q.X) (hρ : IsOrderLinearHom P.i Q.i ρ) (F : Frm E P) (F' : Frm E Q) (σ : Hom Q.X P.X) (γ : O) (hγ : L.IsUnitAtPlace w γ)
    (h : Hom.comp σ ρ = End.h (P.i γ)) : ∀ z, (F.mat F' w ρ).map (fsT κ M) *ᵥ z = 0 → z = 0 := by
  intro z hz
  have hFr := hF O W L g (TrivSqZeroExt κ M) E w
  have h1 : F'.mat F w σ * F.mat F' w ρ = E.χ w γ • 1 := by
    rw [← ((hFr.1 _ _ _ _ ρ).2.2 hρ).2.1, h, (hFr.2.1 _ _).2]
  have hu : IsUnit (fsT κ M (E.χ w γ)) := (E.un w γ hγ).map _
  have h2 : ((E.χ w γ • (1 : Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M))).map (fsT κ M)) *ᵥ z = 0 := by
    rw [← h1, Matrix.map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  have h3 : ((E.χ w γ • (1 : Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M))).map (fsT κ M)) =
      fsT κ M (E.χ w γ) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) κ) := by
    ext p q
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.one_apply_ne hpq]
  rw [h3, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  exact (smul_eq_zero.1 h2).resolve_left hu.ne_zero
theorem ker_le {A : Matrix (Fin Rank.r) (Fin Rank.r) κ} (h : ∀ z, A *ᵥ z = 0 → z = 0) :
    Module.finrank κ (LinearMap.ker A.mulVecLin) ≤ 1 := by
  have : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz => h z (by rwa [Matrix.mulVecLin_apply] at hz)
  rw [this, finrank_bot]; omega
variable (K : IwahoriModel.LocalIsogenyCalculus) {w : W} {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
  (C : IsogenyChainAtPlace L w t X c J)
include K
theorem firstStep (hF : FrCalc) {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} (P Q : HomTarget X) (hP : P = ⟨X, Hom.id X.X⟩)
    (hQ : Q = ⟨(C.y 0).Y, (C.y 0).f⟩) (ρ : Hom P.1.X Q.1.X) (hs : CycleStepRelation L w P Q 1 ρ) (hρ : IsLinearQuasiInvertible ρ) (F : Frm E P.1)
    (F' : Frm E Q.1) : ∀ z, (F.mat F' w ρ).map (fsT κ M) *ᵥ z = 0 → z = 0 := by
  subst hP hQ
  haveI := isLocalRing_trivSqZeroExt₃ (κ := κ) (M := M)
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  obtain ⟨β, hβ, hr⟩ := hs
  dsimp only at hr ρ hρ F F' ⊢
  rw [Nat.cast_one, one_mul, Hom.comp_id] at hr
  have hT := ((C.typ 0 C.bot).2).dg
  rw [Nat.sub_zero, Nat.sub_self] at hT
  have hq : IsLinearQuasiInvertible (C.y 0).f := ((K.atPlace₃ O W L g _ w X _ X c (C.y 0).c c).2 1 _ (C.typ 0 C.bot).2.toAtW).1
  obtain ⟨b', σ, hb', hσ⟩ := (K.dg O W L g _ w X _ X _ hq).2.2.2.2.1.1 hT
  have hD := K.dv O W L g (TrivSqZeroExt κ M)
  refine invStep hF ρ hρ.1 F F' σ (b' * β) ((hD.1 w).2.2.1 _ _ hb' hβ) ?_
  rw [← hr, ← Hom.comp_assoc, ← hσ, Hom.id_comp, OrderActionQuasiInverse.act_mul]
theorem lastStep (hF : FrCalc) {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} (P Q : HomTarget X)
    (hP : P = ⟨(C.y (2 * Rank.r)).Y, (C.y (2 * Rank.r)).f⟩) (hQ : Q = ⟨X, Hom.id X.X⟩) (ρ : Hom P.1.X Q.1.X)
    (hs : CycleStepRelation L w P Q L.l ρ) (hρ : IsLinearQuasiInvertible ρ) (F : Frm E P.1) (F' : Frm E Q.1) :
    ∀ z, (F.mat F' w ρ).map (fsT κ M) *ᵥ z = 0 → z = 0 := by
  subst hP hQ
  haveI := isLocalRing_trivSqZeroExt₃ (κ := κ) (M := M)
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  obtain ⟨β, hβ, hr⟩ := hs
  dsimp only at hr ρ hρ F F' ⊢
  rw [Hom.id_comp] at hr
  have hD := K.dv O W L g (TrivSqZeroExt κ M)
  have hT := ((C.typ _ C.top).2).dg
  rw [Nat.sub_self, Nat.sub_zero] at hT
  have hq : IsLinearQuasiInvertible (C.y (2 * Rank.r)).f := ((K.atPlace₃ O W L g _ w X _ X c (C.y _).c c).2 1 _ (C.typ _ C.top).2.toAtW).1
  have hβ0 : β ≠ 0 := (hD.1 w).2.2.2.2.1 β hβ
  have hqβ : IsLinearQuasiInvertible (End.h (X.i β)) := hD.2.1 X β hβ0
  have hql : IsLinearQuasiInvertible (L.mul X 1) := by
    have := hD.2.1 X (L.l : O) (nat_ne L.prime.ne_zero)
    rwa [OrderActionQuasiInverse.act_nat, ← pow_one L.l] at this
  have e1 : Hom.comp ρ (C.y (2 * Rank.r)).f = Hom.comp (L.mul X 1) (End.h (X.i β)) := by
    rw [← hr, OrderActionQuasiInverse.act_mul, OrderActionQuasiInverse.act_nat, SplitPlaceIdempotents.mul, pow_one]
  obtain ⟨d, hd⟩ := (K.dg O W L g _ w _ X X ρ hρ).1
  have h1 := (K.dg O W L g _ w X _ X _ hq).2.2.1 ρ _ _ hρ hT hd
  have h2 := (K.dg O W L g _ w X X X _ hqβ).2.2.1 (L.mul X 1) _ _ hql
    ((K.dg O W L g _ w X X X _ hqβ).2.2.2.2.2 β hβ) C.hgt
  rw [e1] at h1
  have h3 := (K.dg O W L g _ w X X X _ (hD.2.2.1 _ _ _ _ _ hqβ hql)).2.1 _ _ h1 h2
  obtain rfl : d = 0 := by omega
  obtain ⟨b', σ, hb', hσ⟩ := (K.dg O W L g _ w _ X X ρ hρ).2.2.2.2.1.1 hd
  exact invStep hF ρ hρ.1 F F' σ b' hb' (by rw [← hσ, Hom.id_comp])
end
end IsogenyCycleEndSteps
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IsogenyCycleVertices
namespace IsogenyCycleMiddleSteps
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
variable (K : IwahoriModel.LocalIsogenyCalculus) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι)
include K
theorem exists_specialFibre_baseChanges : ∃ (X₀ : AbelianSchemeWithAction O κ g) (e₀ : X₀.X.A ⟶ X.X.A), IsActionBaseChange (fsT κ M) X X₀ e₀ ∧
    Nonempty (∀ a, SpecialFibreChain.ObjectBaseChange (fsT κ M) ((Φ.C v).y a).Y) := by
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  have h := (K.bc O W L g (TrivSqZeroExt κ M) κ (fsT κ M)).1
  obtain ⟨X₀, e₀, bc₀⟩ := h X
  exact ⟨X₀, e₀, bc₀, ⟨fun a => ⟨(h _).choose, (h _).choose_spec.choose, (h _).choose_spec.choose_spec⟩⟩⟩
theorem midStep (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) (ht : ¬ L.l ∣ t)
    (P Q : HomTarget X) (a a' : ℕ) (ha : a ∈ Φ.J v) (ha' : a' ∈ Φ.J v)
    (hP : P = ⟨((Φ.C v).y a).Y, ((Φ.C v).y a).f⟩) (hQ : Q = ⟨((Φ.C v).y a').Y, ((Φ.C v).y a').f⟩)
    (ρ : Hom P.1.X Q.1.X) (hs : CycleStepRelation L (Φ.w v) P Q 1 ρ) (F : Frm Φ.E P.1) (F' : Frm Φ.E Q.1) :
    ((a' = a + 1 ∨ ∃ I, (letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ a I) ∧ a' = a + 2) →
      Module.finrank κ (LinearMap.ker ((F.mat F' (Φ.w v) ρ).map (fsT κ M)).mulVecLin) ≤ 1) ∧
    (a' = a + 1 → (letI := (fsT κ M).toAlgebra; (Φ.C v).StE κ a (a + 1)) →
      ∀ z, (F.mat F' (Φ.w v) ρ).map (fsT κ M) *ᵥ z = 0 → z = 0) := by
  subst hP hQ
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  obtain ⟨β, hβ, hr⟩ := hs
  dsimp only at hr ρ F F' ⊢
  rw [Nat.cast_one, one_mul] at hr
  obtain ⟨X₀, e₀, bc₀, ⟨V⟩⟩ := exists_specialFibre_baseChanges K Φ v
  obtain ⟨ρ₀, hρ₀⟩ := SpecialFibreChain.exists_hom_baseChange (V a).bc (V a').bc ρ
  obtain ⟨F₀, G₀, hFG⟩ := (hF O W L g (TrivSqZeroExt κ M) Φ.E (Φ.w v)).2.2 κ (fsT κ M) _ _ _ _ _ _ (V a).bc (V a').bc F F'
  rw [← hFG ρ ρ₀ hρ₀ (Φ.w v)]
  have hrel := SpecialFibreChain.step_relation_specialFibre K (Φ.C v) bc₀ V β ρ ρ₀ hr hρ₀
  have hrk : L.HasHeightAndDimension X₀ := Φ.rk X₀ e₀ bc₀
  have hst := SpecialFibreChain.chainSpecialFibre_st K (Φ.C v) bc₀ V hB
  refine ⟨fun hc => ?_, fun h1 hE => ?_⟩
  · refine (hO O W L g κ hl (Φ.E.map (fsT κ M)) (Φ.w v) t X₀ _ (Φ.J v) (SpecialFibreChain.chainSpecialFibre K (Φ.C v) bc₀ V) a a' β ρ₀ F₀ G₀
      ht hrk ha ha' hβ hrel ?_).1
    rcases hc with h | ⟨I, hI, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨I, ?_, h⟩
      obtain ⟨hJ, hi2, hI1, hiI, hi1I, hcard, hs'⟩ := hI
      refine ⟨hJ, hi2, hI1, hiI, hi1I, hcard, fun b hb hb1 hb2 => ?_⟩
      have hbJ : b ∈ Φ.J v := by rw [hJ]; simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega
      have hbJ' : b + 1 ∈ Φ.J v := by rw [hJ]; simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega
      exact ⟨fun h => (hst b (b + 1) hbJ hbJ').2.1 ((hs' b hb hb1 hb2).1 h),
        fun h => (hst b (b + 1) hbJ hbJ').1.1 ((hs' b hb hb1 hb2).2 h)⟩
  · subst h1
    intro z hz
    have hdet := ((hT O W L g κ hl (Φ.E.map (fsT κ M)) (Φ.w v) t X₀ _ (Φ.J v) (SpecialFibreChain.chainSpecialFibre K (Φ.C v) bc₀ V) ht
      hrk).1 a ha ha').2.1 β ρ₀ _ hβ hrel ⟨F₀, G₀, rfl⟩
    exact Matrix.eq_zero_of_mulVec_eq_zero (hdet.2 ((hst a (a + 1) ha ha').1.1 hE)) hz
theorem mulStep (hF : FrCalc) (hB : StepTypeBaseChange) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) (ht : ¬ L.l ∣ t)
    (P Q : HomTarget X) (a : ℕ) (ha : a ∈ Φ.J v) (ha' : a + 1 ∈ Φ.J v)
    (hP : P = ⟨((Φ.C v).y a).Y, ((Φ.C v).y a).f⟩) (hQ : Q = ⟨((Φ.C v).y (a + 1)).Y, ((Φ.C v).y (a + 1)).f⟩)
    (ρ : Hom P.1.X Q.1.X) (hs : CycleStepRelation L (Φ.w v) P Q 1 ρ) (hM : letI := (fsT κ M).toAlgebra; (Φ.C v).StM κ a (a + 1)) :
    ∀ (D : SquareZeroDeformation L P.1) (D' : SquareZeroDeformation L Q.1) (ρ₀ : Hom D.X₀.X D'.X₀.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X)
      (F₀ : Frm (Φ.E.map (fsT κ M)) D.X₀) (G : Frm (Φ.E.map (fsT κ M)) D.X₀') (G' : Frm (Φ.E.map (fsT κ M)) D'.X₀')
      (x : Fin Rank.r → κ), Hom.m ρ₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m ρ → D.τ₀.Map D'.τ₀ ρ₀ ρ₀' →
      G.mat G' (Φ.w v) ρ₀' *ᵥ x = 0 → G.mat F₀ (Φ.w v) D.τ₀.V *ᵥ x = 0 → x = 0 := by
  subst hP hQ
  have hN := SpecialFibreEtaleStep.noeth (κ := κ) (M := M)
  obtain ⟨β, hβ, hr⟩ := hs
  dsimp only at hr ρ ⊢
  rw [Nat.cast_one, one_mul] at hr
  intro D D' ρ₀ ρ₀' F₀ G G' x hm hτ h1 h2
  obtain ⟨X₀, e₀, bc₀, ⟨V₀⟩⟩ := exists_specialFibre_baseChanges K Φ v
  let va : SpecialFibreChain.ObjectBaseChange (fsT κ M) ((Φ.C v).y a).Y := ⟨D.X₀, D.e₀, D.bc₀⟩
  let va' : SpecialFibreChain.ObjectBaseChange (fsT κ M) ((Φ.C v).y (a + 1)).Y := ⟨D'.X₀, D'.e₀, D'.bc₀⟩
  let V := Function.update (Function.update V₀ a va) (a + 1) va'
  have hVa : V a = va := by
    simp only [V]; rw [Function.update_of_ne (by omega), Function.update_self]
  have hVa' : V (a + 1) = va' := by simp only [V]; rw [Function.update_self]
  have key : ∀ (p : SpecialFibreChain.ObjectBaseChange (fsT κ M) ((Φ.C v).y a).Y) (q : SpecialFibreChain.ObjectBaseChange (fsT κ M) ((Φ.C v).y (a + 1)).Y),
      V a = p → V (a + 1) = q → ∀ (σ₀ : Hom p.Y₀.X q.Y₀.X), Hom.m σ₀ ≫ q.e = p.e ≫ Hom.m ρ →
      ∀ (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 p.Y₀ Y') (Z' : AbelianSchemeWithAction O κ g) (τ' : L.FrobeniusTwistData₃ 1 q.Y₀ Z') (ρ' : Hom Y'.X Z'.X)
        (G : Frm (Φ.E.map (fsT κ M)) Y') (G' : Frm (Φ.E.map (fsT κ M)) Z') (F : Frm (Φ.E.map (fsT κ M)) p.Y₀)
        (x : Fin Rank.r → κ), τ.Map τ' σ₀ ρ' → G.mat G' (Φ.w v) ρ' *ᵥ x = 0 → G.mat F (Φ.w v) τ.V *ᵥ x = 0 → x = 0 := by
    intro p q hp hq
    subst hp hq
    intro σ₀ hσ₀ Y' τ Z' τ' ρ' G G' F x hm' h1' h2'
    have hrel := SpecialFibreChain.step_relation_specialFibre K (Φ.C v) bc₀ V β ρ σ₀ hr hσ₀
    obtain ⟨Fa⟩ := Φ.fr.2 v a ha
    obtain ⟨Fa'⟩ := Φ.fr.2 v (a + 1) ha'
    obtain ⟨F₁, G₁, -⟩ := (hF O W L g (TrivSqZeroExt κ M) Φ.E (Φ.w v)).2.2 κ (fsT κ M) _ _ _ _ _ _ (V a).bc
      (V (a + 1)).bc Fa Fa'
    have hst := SpecialFibreChain.chainSpecialFibre_st K (Φ.C v) bc₀ V hB a (a + 1) ha ha'
    exact (hO O W L g κ hl (Φ.E.map (fsT κ M)) (Φ.w v) t X₀ _ (Φ.J v) (SpecialFibreChain.chainSpecialFibre K (Φ.C v) bc₀ V) a (a + 1) β σ₀
      F G₁ ht (Φ.rk X₀ e₀ bc₀) ha ha' hβ hrel (Or.inl rfl)).2 rfl (hst.2.1 hM) Y' τ Z' τ' ρ' G G' x hm' h1' h2'
  exact key va va' hVa hVa' ρ₀ hm D.X₀' D.τ₀ D'.X₀' D'.τ₀ ρ₀' G G' F₀ x hτ h1 h2
end
end IsogenyCycleMiddleSteps
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IsogenyCycleVertices IsogenyCycleVanishing IsogenyCycleEndSteps IsogenyCycleMiddleSteps
namespace IsogenyCycleNonEtaleSteps
def NonEtaleSteps (i : ℕ) (I : Finset ℕ) : Finset ℕ :=
  if i + 2 ≤ 2 * Rank.r then insert (i + 1) (I.image (stepIndexAtVertex i)) else I.image (stepIndexAtVertex i)
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
variable (K : IwahoriModel.LocalIsogenyCalculus) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι)
  (i : ℕ) (hJ : Φ.J v = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (I : Finset ℕ)
  (hG : ∀ a < 2 * Rank.r, a ≠ i → a ≠ i + 1 → (letI := (fsT κ M).toAlgebra;
    (a ∈ I → (Φ.C v).StM κ a (a + 1)) ∧ (a ∉ I → (Φ.C v).StE κ a (a + 1))))
  (hW : i + 2 ≤ 2 * Rank.r → (letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I))
  (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) (ht : ¬ L.l ∣ t)
include K hJ hi hG hW hF hT hB hO hl ht
theorem cycleObject_zero_succ_mod : CycleObject (Φ.C v) i ((0 + 1) % (mTop i + 2)) = ⟨((Φ.C v).y 0).Y, ((Φ.C v).y 0).f⟩ := by
  rw [Nat.mod_eq_of_lt (by omega), cycleObject_mid _ i 1 le_rfl (by omega), Nat.sub_self, vertexEnum_zero]
theorem cycleObject_last : CycleObject (Φ.C v) i (mTop i + 1) = ⟨((Φ.C v).y (2 * Rank.r)).Y, ((Φ.C v).y (2 * Rank.r)).f⟩ := by
  rw [cycleObject_mid _ i _ (by omega) le_rfl, Nat.add_sub_cancel, vertexEnum_top hi]
theorem cycleObject_last_succ_mod : CycleObject (Φ.C v) i ((mTop i + 1 + 1) % (mTop i + 2)) = ⟨X, Hom.id X.X⟩ := by
  rw [show (mTop i + 1 + 1) % (mTop i + 2) = 0 from Nat.mod_self _, cycleObject_zero]
theorem cycleObject_succ (k : ℕ) (hk : k < mTop i) : CycleObject (Φ.C v) i (k + 1) = ⟨((Φ.C v).y (vertexEnum i k)).Y, ((Φ.C v).y (vertexEnum i k)).f⟩ := by
  rw [cycleObject_mid _ i (k + 1) (by omega) (by omega), Nat.add_sub_cancel]
theorem cycleObject_succ_succ_mod (k : ℕ) (hk : k < mTop i) : CycleObject (Φ.C v) i ((k + 1 + 1) % (mTop i + 2)) =
    ⟨((Φ.C v).y (vertexEnum i (k + 1))).Y, ((Φ.C v).y (vertexEnum i (k + 1))).f⟩ := by
  rw [Nat.mod_eq_of_lt (by omega), cycleObject_mid _ i (k + 1 + 1) (by omega) (by omega), Nat.add_sub_cancel]
theorem cycleStepRelation_one (b : ℕ) (hb : b < mTop i + 1) : CycleStepRelation L (Φ.w v) (CycleObject (Φ.C v) i b) (CycleObject (Φ.C v) i ((b + 1) % (mTop i + 2))) 1
    (cycleStep K Φ v i hJ hi b) := by
  have := cycleStep_spec K Φ v i hJ hi b (by omega)
  rwa [show stepScalarFactor L i b = 1 from if_neg (by omega)] at this
theorem vertexEnum_mem (k : ℕ) (hk : k ≤ mTop i) : vertexEnum i k ∈ Φ.J v := hJ ▸ vertexEnum_mem₂ hi k hk
theorem inj_all (b : ℕ) (hb : b < mTop i + 2) (hK : b ∉ NonEtaleSteps i I) : ∀ z,
    ((cycleFrame K Φ v i hJ hi b).mat (cycleFrame K Φ v i hJ hi ((b + 1) % (mTop i + 2))) (Φ.w v) (cycleStep K Φ v i hJ hi b)).map
      (fsT κ M) *ᵥ z = 0 → z = 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · exact firstStep K (Φ.C v) hF _ _ (cycleObject_zero _ i) (cycleObject_zero_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht) _
      (cycleStepRelation_one K Φ v i hJ hi I hG hW hF hT hB hO hl ht 0 (by omega)) (isQ_cycleStep K Φ v i hJ hi 0 hb) _ _
  rcases Nat.lt_or_ge b (mTop i + 1) with hb1 | hb1
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have hs := cycleStepRelation_one K Φ v i hJ hi I hG hW hF hT hB hO hl ht (k + 1) hb1
    rcases vertexEnum_step hi k (by omega) with ⟨rfl, h2, -, -⟩ | ⟨hki, h1, h2, h3, h4⟩
    · exact absurd (by unfold NonEtaleSteps; rw [if_pos h2]; exact Finset.mem_insert_self _ _) hK
    · have hnI : vertexEnum i k ∉ I := fun h => hK (by
        have hm : k + 1 ∈ I.image (stepIndexAtVertex i) := Finset.mem_image.2 ⟨_, h, stepIndexAtVertex_vertexEnum hi k (by omega) hki⟩
        unfold NonEtaleSteps; split_ifs
        · exact Finset.mem_insert_of_mem hm
        · exact hm)
      have hE := (hG _ h2 h3 h4).2 hnI
      exact (midStep K Φ v hF hT hB hO hl ht _ _ _ _ (vertexEnum_mem K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega))
        (vertexEnum_mem K Φ v i hJ hi I hG hW hF hT hB hO hl ht (k + 1) (by omega))
        (cycleObject_succ K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega)) (cycleObject_succ_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega))
        _ hs _ _).2 h1 hE
  · obtain rfl : b = mTop i + 1 := by omega
    have hs := cycleStep_spec K Φ v i hJ hi (mTop i + 1) hb
    rw [show stepScalarFactor L i (mTop i + 1) = L.l from if_pos rfl] at hs
    exact lastStep K (Φ.C v) hF _ _ (cycleObject_last K Φ v i hJ hi I hG hW hF hT hB hO hl ht)
      (cycleObject_last_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht) _ hs (isQ_cycleStep K Φ v i hJ hi _ hb) _ _
theorem ker_all (b : ℕ) (hb : b < mTop i + 2) : Module.finrank κ (LinearMap.ker
    (((cycleFrame K Φ v i hJ hi b).mat (cycleFrame K Φ v i hJ hi ((b + 1) % (mTop i + 2))) (Φ.w v) (cycleStep K Φ v i hJ hi b)).map
      (fsT κ M)).mulVecLin) ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · exact ker_le (firstStep K (Φ.C v) hF _ _ (cycleObject_zero _ i) (cycleObject_zero_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht) _
      (cycleStepRelation_one K Φ v i hJ hi I hG hW hF hT hB hO hl ht 0 (by omega)) (isQ_cycleStep K Φ v i hJ hi 0 hb) _ _)
  rcases Nat.lt_or_ge b (mTop i + 1) with hb1 | hb1
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have hs := cycleStepRelation_one K Φ v i hJ hi I hG hW hF hT hB hO hl ht (k + 1) hb1
    refine (midStep K Φ v hF hT hB hO hl ht _ _ _ _ (vertexEnum_mem K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega))
        (vertexEnum_mem K Φ v i hJ hi I hG hW hF hT hB hO hl ht (k + 1) (by omega))
        (cycleObject_succ K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega)) (cycleObject_succ_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega))
        _ hs _ _).1 ?_
    rcases vertexEnum_step hi k (by omega) with ⟨rfl, h2, h3, h4⟩ | ⟨hki, h1, -⟩
    · rw [h3, h4]; exact Or.inr ⟨I, hW h2, rfl⟩
    · exact Or.inl h1
  · obtain rfl : b = mTop i + 1 := by omega
    have hs := cycleStep_spec K Φ v i hJ hi (mTop i + 1) hb
    rw [show stepScalarFactor L i (mTop i + 1) = L.l from if_pos rfl] at hs
    exact ker_le (lastStep K (Φ.C v) hF _ _ (cycleObject_last K Φ v i hJ hi I hG hW hF hT hB hO hl ht)
      (cycleObject_last_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht) _ hs (isQ_cycleStep K Φ v i hJ hi _ hb) _ _)
end
end IsogenyCycleNonEtaleSteps
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IsogenyCycleVertices IsogenyCycleVanishing IsogenyCycleEndSteps IsogenyCycleMiddleSteps IsogenyCycleNonEtaleSteps
namespace IsogenyCycleMultiplicativeSteps
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
variable (K : IwahoriModel.LocalIsogenyCalculus) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι)
  (i : ℕ) (hJ : Φ.J v = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r ∨ i = 2 * Rank.r) (I : Finset ℕ)
  (hG : ∀ a < 2 * Rank.r, a ≠ i → a ≠ i + 1 → (letI := (fsT κ M).toAlgebra;
    (a ∈ I → (Φ.C v).StM κ a (a + 1)) ∧ (a ∉ I → (Φ.C v).StE κ a (a + 1))))
  (hW : i + 2 ≤ 2 * Rank.r → (letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I))
  (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) (ht : ¬ L.l ∣ t)
  (hcard : I.card + (if i + 2 ≤ 2 * Rank.r then 1 else 0) ≤ Rank.r)
include K hJ hi hG hW hF hT hB hO hl ht hcard
def chainIsogenyCycle : Cyc Φ v where
  h := mTop i + 2
  Y b := (CycleObject (Φ.C v) i b).1
  ρ := cycleStep K Φ v i hJ hi
  F := cycleFrame K Φ v i hJ hi
  quasiIsogenyStep b hb := isQ_cycleStep K Φ v i hJ hi b hb
  hz b hb := IsogenyCycleVanishing.cyclicProd_differential_eq_zero K Φ v i hJ hi hF hl b hb
  hk b hb := ker_all K Φ v i hJ hi I hG hW hF hT hB hO hl ht b hb
  K := NonEtaleSteps i I
  hK b hb hbK := inj_all K Φ v i hJ hi I hG hW hF hT hB hO hl ht b hb hbK
  card := by
    have h1 := Finset.card_image_le (s := I) (f := stepIndexAtVertex i)
    unfold NonEtaleSteps; split_ifs with h
    · rw [if_pos h] at hcard
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [if_neg h] at hcard; omega
  covX := ⟨0, by omega, by rw [cycleObject_zero]⟩
  covY a ha := by
    obtain ⟨k, hk, rfl⟩ := vertexEnum_surj hi a (hJ ▸ ha)
    exact ⟨k + 1, by omega, by rw [cycleObject_mid _ i (k + 1) (by omega) (by omega), Nat.add_sub_cancel]⟩
  back b hb := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · left; rw [cycleObject_zero]
    · right; exact ⟨vertexEnum i (b - 1), hJ ▸ vertexEnum_mem₂ hi _ (by omega), by rw [cycleObject_mid _ i b hb0 (by omega)]⟩
theorem mul_cyc (hI : I ⊆ Finset.range (2 * Rank.r)) (hiI : i ∉ I) (hi1I : i + 1 ∉ I) (b : ℕ)
    (hbK : b ∈ NonEtaleSteps i I) (hb0 : b ≠ i + 1) : (chainIsogenyCycle K Φ v i hJ hi I hG hW hF hT hB hO hl ht hcard).Mul b := by
  have hbI : b ∈ I.image (stepIndexAtVertex i) := by
    unfold NonEtaleSteps at hbK; split_ifs at hbK
    · rcases Finset.mem_insert.1 hbK with h | h
      · exact absurd h hb0
      · exact h
    · exact hbK
  obtain ⟨a, haI, rfl⟩ := Finset.mem_image.1 hbI
  have ha2 : a < 2 * Rank.r := Finset.mem_range.1 (hI haI)
  have hai : a ≠ i := fun h => hiI (h ▸ haI)
  have hai1 : a ≠ i + 1 := fun h => hi1I (h ▸ haI)
  obtain ⟨k, hk, hka⟩ := vertexEnum_surj hi a (by simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega)
  subst hka
  have hkm : k < mTop i := by
    rcases Nat.lt_or_ge k (mTop i) with h | h
    · exact h
    · have h' : k = mTop i := by omega
      rw [h', vertexEnum_top hi] at ha2; omega
  have hki : k ≠ i := fun h => hai (by rw [h]; exact if_pos le_rfl)
  rcases vertexEnum_step hi k hkm with ⟨h, -⟩ | ⟨-, h1, -⟩
  · exact absurd h hki
  rw [stepIndexAtVertex_vertexEnum hi k hkm hki]
  have hQ := cycleObject_succ_succ_mod K Φ v i hJ hi I hG hW hF hT hB hO hl ht k hkm
  rw [h1] at hQ
  have ha' : vertexEnum i k + 1 ∈ Φ.J v := by rw [← h1]; exact vertexEnum_mem K Φ v i hJ hi I hG hW hF hT hB hO hl ht (k + 1) (by omega)
  unfold Cyc.Mul
  exact mulStep K Φ v hF hB hO hl ht _ _ (vertexEnum i k) (vertexEnum_mem K Φ v i hJ hi I hG hW hF hT hB hO hl ht k (by omega)) ha'
    (cycleObject_succ K Φ v i hJ hi I hG hW hF hT hB hO hl ht k hkm) hQ _ (cycleStepRelation_one K Φ v i hJ hi I hG hW hF hT hB hO hl ht (k + 1) (by omega))
    ((hG _ ha2 hai hai1).1 haI)
end
end IsogenyCycleMultiplicativeSteps
theorem cycEx_of (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hO : StepCorankLeOne) : CycEx := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl t X c ι Φ v ht
  refine ⟨?_, fun i I hW => ?_⟩
  · rcases Φ.good v with ⟨I, hJ, hI, hcard, hst⟩ | ⟨i, I, hW⟩
    · have hJ' : Φ.J v = jP (2 * Rank.r + 1) := by
        rw [hJ]; ext x; simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega
      exact ⟨IsogenyCycleMultiplicativeSteps.chainIsogenyCycle K Φ v (2 * Rank.r) hJ' (Or.inr rfl) I (fun a ha _ _ => hst a ha)
        (fun h => absurd h (by omega)) hF hT hB hO hl ht (by rw [if_neg (by omega)]; omega)⟩
    · obtain ⟨hJ, hi2, hI, hiI, hi1I, hcard, hst⟩ := id hW
      exact ⟨IsogenyCycleMultiplicativeSteps.chainIsogenyCycle K Φ v i hJ (Or.inl hi2) I (fun a ha h1 h2 => hst a ha h1 h2) (fun _ => hW) hF hT hB hO hl ht
        (by rw [if_pos hi2]; omega)⟩
  · obtain ⟨hJ, hi2, hI, hiI, hi1I, hcard, hst⟩ := id hW
    have hc' : I.card + (if i + 2 ≤ 2 * Rank.r then 1 else 0) ≤ Rank.r := by rw [if_pos hi2]; omega
    refine ⟨IsogenyCycleMultiplicativeSteps.chainIsogenyCycle K Φ v i hJ (Or.inl hi2) I (fun a ha h1 h2 => hst a ha h1 h2) (fun _ => hW) hF hT hB hO hl ht hc',
      i + 1, ?_, ?_, ?_, ?_⟩
    · show i + 1 < IsogenyCycleVertices.mTop i + 2
      unfold IsogenyCycleVertices.mTop; split_ifs <;> omega
    · show i + 1 ∈ IsogenyCycleNonEtaleSteps.NonEtaleSteps i I
      unfold IsogenyCycleNonEtaleSteps.NonEtaleSteps; rw [if_pos hi2]; exact Finset.mem_insert_self _ _
    · show (IsogenyCycleVertices.CycleObject (Φ.C v) i (i + 1)).1 = _
      rw [IsogenyCycleVertices.cycleObject_mid _ i (i + 1) (by omega) (by unfold IsogenyCycleVertices.mTop; split_ifs <;> omega), Nat.add_sub_cancel,
        show IsogenyCycleVertices.vertexEnum i i = i from if_pos le_rfl]
    · intro b hbK hb hb0
      exact IsogenyCycleMultiplicativeSteps.mul_cyc K Φ v i hJ (Or.inl hi2) I (fun a ha h1 h2 => hst a ha h1 h2) (fun _ => hW) hF hT hB hO hl ht hc'
        hI hiI hi1I b hbK hb0
end UnitaryVanishing
end
end
