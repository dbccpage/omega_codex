import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.LocalIwahoriSubgroup
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.MatrixGroupComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IntegralMatrixEmbedding
open ChangeOfWeight ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC)

theorem det_ne (g : LB.UniformiserPowerDetMonoid) (w : LC.V) : ((g : LB.IntegralMatrix₂).map (placeComponentMap D w)).det ≠ 0 := by
  obtain ⟨k, c, hc⟩ := g.2
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h0
  have := congrArg (placeComponentMap D w) hc
  rw [map_pow, psi_ϖ, map_mul, h0, zero_mul] at this
  exact pow_ne_zero _ (ϖ_ne LC w) this

def psiL : LB.UniformiserPowerDetMonoid →* LC.G LB.m where
  toFun g w := Matrix.nonsingInvUnit ((g : LB.IntegralMatrix₂).map (placeComponentMap D w)) (isUnit_iff_ne_zero.2 (det_ne D g w))
  map_one' := by
    funext w; apply Units.ext
    show ((1 : LB.IntegralMatrix₂).map (placeComponentMap D w)) = 1
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' g h := by
    funext w; apply Units.ext
    show ((g : LB.IntegralMatrix₂) * (h : LB.IntegralMatrix₂)).map (placeComponentMap D w) = (g : LB.IntegralMatrix₂).map (placeComponentMap D w) * (h : LB.IntegralMatrix₂).map (placeComponentMap D w)
    exact Matrix.map_mul

theorem psiL_val (g : LB.UniformiserPowerDetMonoid) (w : LC.V) : (psiL D g w).val = (g : LB.IntegralMatrix₂).map (placeComponentMap D w) := rfl

theorem psiL_injective : Function.Injective (psiL D) := fun g h e =>
  Subtype.ext (mat_inj D fun w => by rw [← psiL_val, ← psiL_val, e])

variable {Gp : Type} [Group Gp] (G : LC.G LB.m ≃* Gp)

def integralMatrixHom₂ : LB.UniformiserPowerDetMonoid →* Gp := G.toMonoidHom.comp (psiL D)

def IntegralMatrixMonoid : Submonoid Gp := MonoidHom.mrange (integralMatrixHom₂ D G)

theorem integralMatrixHom_injective : Function.Injective (integralMatrixHom₂ D G) := G.injective.comp (psiL_injective D)

def integralMatrixPreimage (g : IntegralMatrixMonoid D G) : LB.UniformiserPowerDetMonoid := g.2.choose

theorem integralMatrixHom_integralMatrixPreimage (g : IntegralMatrixMonoid D G) : integralMatrixHom₂ D G (integralMatrixPreimage D G g) = g := g.2.choose_spec

theorem pre_eq (g : IntegralMatrixMonoid D G) (x : LB.UniformiserPowerDetMonoid) (h : integralMatrixHom₂ D G x = g) : integralMatrixPreimage D G g = x :=
  integralMatrixHom_injective D G (by rw [integralMatrixHom_integralMatrixPreimage, h])

theorem integralMatrixHom_eq_phi (δ : LB.IwahoriTorusMonoid) (h : (δ : LB.IntegralMatrix₂) ∈ LB.UniformiserPowerDetMonoid) : integralMatrixHom₂ D G ⟨δ, h⟩ = G (D.φ δ) := by
  show G (psiL D ⟨δ, h⟩) = G (D.φ δ)
  congr 1; funext w; apply Units.ext
  rw [psiL_val, phi_val]

theorem det_mem (w : LC.V) (A : Matrix (Fin LB.m) (Fin LB.m) (LC.K w)) (h : ∀ i j, A i j ∈ LC.Ov w) :
    A.det ∈ LC.Ov w := by
  have e : A = (Matrix.of fun i j => (⟨A i j, h i j⟩ : (LC.Ov w).toSubring)).map (LC.Ov w).toSubring.subtype := by
    ext i j; rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact SetLike.coe_mem _
end

end IntegralMatrixEmbedding
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IntegralMonoidMembership
open ChangeOfWeight ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.IntegralMatrixEmbedding
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC)
  {Gp : Type} [Group Gp] (G : LC.G LB.m ≃* Gp) (v0 : LC.V) [Fintype (ResRing LC v0)]

theorem dvd_glue (a b : LB.Op) (h : ∀ w, D.op a w ∣ D.op b w) : a ∣ b := by
  choose c hc using h
  refine ⟨D.op.symm fun w => c w, D.op.injective ?_⟩
  funext w
  rw [map_mul, RingEquiv.apply_symm_apply, Pi.mul_apply]
  exact hc w

theorem op_pow_ϖ (k : ℕ) (w : LC.V) : ((D.op (LB.ϖp ^ k) w : LC.Ov w) : LC.K w) = ((LC.ϖ w : (LC.K w)ˣ) : LC.K w) ^ k := by
  rw [map_pow, Pi.pow_apply, SubmonoidClass.coe_pow, D.op_ϖ]

theorem mem_integralMatrixMonoid_of_split (g : Gp)
    (h1 : EichlerShimuraIwahori.IwahoriHeckeStatements.hasIntegralEntries₂ (localFieldDatum LC v0) LB.m ((((G.symm.trans (split LC LB.m v0)) g).1 : GL _ _) : Matrix (Fin LB.m) (Fin LB.m) (LC.K v0)))
    (h2 : ((G.symm.trans (split LC LB.m v0)) g).2 ∈ iwahoriAtOtherPlaces LC LB.m v0) : g ∈ IntegralMatrixMonoid D G := by
  rw [MulEquiv.trans_apply] at h1 h2
  have hint : ∀ w i j, (G.symm g w).val i j ∈ LC.Ov w := fun w i j => by
    by_cases hw : w = v0
    · subst hw; exact h1 i j
    · exact ((mem_iwahoriAtOtherPlaces LC LB.m v0 _).1 h2 ⟨w, hw⟩ i j).1
  let M := matrixOfPlaceComponents D (fun w => (G.symm g w).val) hint
  have hdet : ∀ w, ((D.op M.det w : LC.Ov w) : LC.K w) = (G.symm g w).val.det := fun w => by
    rw [← psi_apply, RingHom.map_det, RingHom.mapMatrix_apply, matrixOfPlaceComponents_map]
  have hne : (G.symm g v0).val.det ≠ 0 := by
    exact (Matrix.isUnits_det_units (G.symm g v0)).ne_zero
  obtain ⟨k, hk, u, hu1, hu2, hku⟩ := val_fac LC v0 (det_mem (LB := LB) v0 _ (hint v0)) hne
  have hM : M ∈ LB.UniformiserPowerDetMonoid := by
    refine ⟨k.toNat, dvd_glue D _ _ fun w => ?_⟩
    by_cases hw : w = v0
    · subst hw
      refine ⟨⟨_, hu2⟩, Subtype.ext ?_⟩
      show ((D.op (LB.ϖp ^ k.toNat) w : LC.Ov w) : LC.K w) = ((D.op M.det w : LC.Ov w) : LC.K w) * _
      rw [op_pow_ϖ, hdet, hku, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
        ← zpow_natCast, Int.toNat_of_nonneg hk]
      exact (Units.val_zpow_eq_zpow_val _ _).symm
    · apply IsUnit.dvd
      have hI := (mem_iwahoriAtOtherPlaces LC LB.m v0 _).1 h2 ⟨w, hw⟩
      have hab : D.op M.det w * ⟨((G.symm g w)⁻¹).val.det, det_mem (LB := LB) w _ fun i j => (hI i j).2.1⟩ = 1 := by
        apply Subtype.ext
        show ((D.op M.det w : LC.Ov w) : LC.K w) * ((G.symm g w)⁻¹).val.det = 1
        rw [hdet, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      exact ⟨⟨_, _, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  refine ⟨⟨M, hM⟩, ?_⟩
  show G (psiL D ⟨M, hM⟩) = g
  rw [show psiL D ⟨M, hM⟩ = G.symm g from funext fun w => Units.ext (by rw [psiL_val]; exact matrixOfPlaceComponents_map D _ _ w)]
  exact G.apply_symm_apply g
end

end IntegralMonoidMembership
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace CentralScalarSplitting
open ChangeOfWeight ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.IntegralMatrixEmbedding
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (v0 : LC.V)

def zScal : LB.Op := D.op.symm fun w => if w = v0 then ⟨(LC.ϖ w : LC.K w), (LC.mem w).1⟩ else 1

theorem psiV_zScal (w : LC.V) : placeComponentMap D w (zScal D v0) = if w = v0 then ((LC.ϖ w : (LC.K w)ˣ) : LC.K w) else 1 := by
  rw [psi_apply, zScal, RingEquiv.apply_symm_apply]
  split_ifs <;> rfl

theorem zScal_dvd_uniformizer : zScal D v0 ∣ LB.ϖp := by
  refine ⟨D.op.symm fun w => if w = v0 then 1 else ⟨(LC.ϖ w : LC.K w), (LC.mem w).1⟩, psi_inj D fun w => ?_⟩
  rw [map_mul, psiV_zScal, psi_ϖ, psi_apply, RingEquiv.apply_symm_apply]
  by_cases hw : w = v0
  · simp only [hw, if_true]; rw [OneMemClass.coe_one, mul_one]
  · simp only [hw, if_false]; rw [one_mul]

theorem diagonal_zScal_mem : Matrix.diagonal (fun _ : Fin LB.m => zScal D v0) ∈ LB.UniformiserPowerDetMonoid :=
  ⟨LB.m, by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_dvd_pow_of_dvd (zScal_dvd_uniformizer D v0) _⟩

theorem split_psiL_centralScalar [Fintype (ResRing LC v0)] : split LC LB.m v0 (psiL D ⟨_, diagonal_zScal_mem D v0⟩) =
    (EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun _ => (localFieldDatum LC v0).ϖ), 1) := by
  refine Prod.ext ?_ ?_
  · rw [split_fst]; apply Units.ext
    rw [psiL_val]
    show (Matrix.diagonal fun _ => zScal D v0).map (placeComponentMap D v0) = _
    rw [Matrix.diagonal_map (map_zero _), psiV_zScal, if_pos rfl]
    simp [EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL, localFieldDatum]
  · funext w; apply Units.ext
    rw [split_snd, psiL_val]
    show (Matrix.diagonal fun _ => zScal D v0).map (placeComponentMap D w) = 1
    rw [Matrix.diagonal_map (map_zero _), psiV_zScal, if_neg w.2, Matrix.diagonal_one]
end

end CentralScalarSplitting
end EichlerShimuraIwahori
end
end
