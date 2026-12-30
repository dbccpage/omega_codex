import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel.CellPreimageFibre

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {κ : Type} [Field κ] [IsAlgClosed κ]

theorem subset_of_rational_points {Z : SmallScheme₂} (g : Z ⟶ Sp κ) [LocallyOfFiniteType g] {P Q : Set Z} (hP : IsOpen P) (hQ : IsOpen Q)
    (h : ∀ x : MiddleDegreeVanishing.HeckeCorrespondence.RationalPointOver g, x.pt ∈ P → x.pt ∈ Q) : P ⊆ Q := by
  intro z hz
  by_contra hq
  obtain ⟨x, hx⟩ := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed g (Z := P ∩ Qᶜ) ⟨z, hz, hq⟩
    (hP.isLocallyClosed.inter hQ.isClosed_compl.isLocallyClosed)
  exact hx.2 (h x hx.1)

theorem preim_eq (sκ : R →+* κ) (hk : RingHom.ker sκ = maximalIdeal R) {C C' : SmallScheme₂} (f : C ⟶ Sp R)
    (f' : C' ⟶ Sp R) [LocallyOfFiniteType f'] (m : C' ⟶ C) (hm : m ≫ f = f') (V : C.Opens) (V' : C'.Opens)
    (hg : ∀ t, (f t).asIdeal = ⊥ → t ∈ V) (hg' : ∀ t, (f' t).asIdeal = ⊥ → t ∈ V')
    (hx : ∀ x : Sp κ ⟶ C', x ≫ f' = specMapOfRingHom₂ sκ → (x (closedPoint κ) ∈ V' ↔ (x ≫ m) (closedPoint κ) ∈ V)) :
    m ⁻¹ᵁ V = V' := by
  have hmt : ∀ t, f (m t) = f' t := fun t => by rw [← hm]; rfl
  ext t
  change m t ∈ V ↔ t ∈ V'
  by_cases h0 : (f' t).asIdeal = ⊥
  · exact ⟨fun _ => hg' t h0, fun _ => hg _ (by rw [hmt]; exact h0)⟩
  have hmax : (f' t).asIdeal = maximalIdeal R := by
    have := (f' t).isPrime
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal this h0)
  have he : f' t = specMapOfRingHom₂ sκ (closedPoint κ) := by
    apply PrimeSpectrum.ext
    rw [hmax]
    change _ = Ideal.comap sκ (closedPoint κ).asIdeal
    rw [show (closedPoint κ).asIdeal = ⊥ from (Ideal.eq_bot_or_top _).resolve_right (maximalIdeal.isMaximal κ).ne_top, ← RingHom.ker_eq_comap_bot, hk]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f') (g := specMapOfRingHom₂ sκ) t (closedPoint κ) he
  let g := pullback.snd f' (specMapOfRingHom₂ sκ)
  let q := pullback.fst f' (specMapOfRingHom₂ sκ)
  have key : ∀ x : MiddleDegreeVanishing.HeckeCorrespondence.RationalPointOver g, q x.pt ∈ V' ↔ m (q x.pt) ∈ V := by
    intro x
    have hy : (x.1 : Sp κ ⟶ pullback f' (specMapOfRingHom₂ sκ)) ≫ g = 𝟙 _ := x.2
    have := hx (x.1 ≫ q) (by rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.id_comp])
    exact this
  have hA : IsOpen ((fun y => q y) ⁻¹' ((fun y => m y) ⁻¹' (V : Set C))) :=
    (V.isOpen.preimage m.continuous).preimage q.continuous
  have hB : IsOpen ((fun y => q y) ⁻¹' (V' : Set C')) := V'.isOpen.preimage q.continuous
  have e1 := subset_of_rational_points g hA hB fun x hx1 => (key x).2 hx1
  have e2 := subset_of_rational_points g hB hA fun x hx1 => (key x).1 hx1
  rw [← hz]
  exact ⟨fun h => e1 h, fun h => e2 h⟩

end IwahoriModel.CellPreimageFibre
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA HasStepTypesAtClosedPoint IsCell)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}
namespace CellPreimageFibre

theorem ker_sκ (c : IsogenyCorrespondence.Cy) : RingHom.ker c.sκ = maximalIdeal c.O₀ := by
  rw [← RingHom.comap_ker, IsLocalRing.ker_residue, IsLocalRing.maximalIdeal_comap]

theorem extremeCellPattern_admissible : UnitaryVanishing.OkJ (ι := ι) fun _ => jA := fun _ =>
  ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega), le_rfl⟩

theorem extA_mem (v : ι) : ∀ b ∈ (extA ι v).1 ∪ (extA ι v).2, b ∈ jA ∧ b + 1 ∈ jA := by
  intro b hb
  have : b < 2 * Rank.r := by
    simp only [extA, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hb
    omega
  exact ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩

theorem cellPre (hT : StepTypesPreserved) (W : Tower p ι Φ) {i i' : SG.Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'}
    (Y : FlagLevelScheme (W.cz X J) (sJ fun _ => jA)) (Y' : FlagLevelScheme (W.cz X' J') (sJ fun _ => jA)) {δ : W.b.D.G}
    {a : X'.S.X ⟶ X.S.X} (m : Y'.C ⟶ Y.C) (hk : W.IsHeckeMapPrimeToL X X' δ a) (hm : m ≫ Y.π = Y'.π ≫ a)
    (hxm : W.IsHeckeTranslateMap Y Y' δ m) (V : Y.C.Opens) (V' : Y'.C.Opens)
    (hV : IsCell (c := W.cz X J) (Jf := fun _ => jA) Y (extA ι) V)
    (hV' : IsCell (c := W.cz X' J') (Jf := fun _ => jA) Y' (extA ι) V') : m ⁻¹ᵁ V = V' := by
  have := Y'.isProperProj
  have : IsAlgClosed X.cy.κ := X.cy.tr.cl'
  have : LocallyOfFiniteType X'.S.f := by
    have := SmoothOfRelativeDimension.smooth (Rank.r ^ 2 * Fintype.card ι) X'.S.f
    infer_instance
  have : LocallyOfFiniteType Y'.toXL₀.f := by change LocallyOfFiniteType (Y'.π ≫ X'.S.f); infer_instance
  have hf : m ≫ Y.toXL₀.f = Y'.toXL₀.f := by
    change m ≫ Y.π ≫ X.S.f = Y'.π ≫ X'.S.f
    rw [← Category.assoc, hm, Category.assoc, hk.hk.1]
  refine preim_eq (R := W.b.O₀) X.cy.sκ (ker_sκ X.cy) Y.toXL₀.f Y'.toXL₀.f m hf V V' hV.1 hV'.1 ?_
  intro x hx
  rw [hV'.2 x hx, hV.2 (x ≫ m) (by rw [Category.assoc, hf, hx])]
  exact hT p ι Φ W i i' X X' J J' (fun _ => jA) Y Y' δ a m (extA ι) extremeCellPattern_admissible extA_mem hk hm hxm x hx

end CellPreimageFibre
end IwahoriModel
end
end
