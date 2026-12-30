import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.ModuleMatrixAction
open FramedDeformation.DerivationSelmerStatements

section
variable {m : ℕ} {Λ Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]

def lmul (P : BlockMatrix₃ m Λ) (Y : BlockMatrix₃ m Dm) : BlockMatrix₃ m Dm := Matrix.of fun a b => ∑ s, P a s • Y s b
def rmul (Y : BlockMatrix₃ m Dm) (P : BlockMatrix₃ m Λ) : BlockMatrix₃ m Dm := Matrix.of fun a b => ∑ s, P s b • Y a s

theorem lmul_lmul (P P' : BlockMatrix₃ m Λ) (Y : BlockMatrix₃ m Dm) : lmul P (lmul P' Y) = lmul (P * P') Y := by
  ext a b
  simp only [lmul, Matrix.of_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm
theorem rmul_rmul (Y : BlockMatrix₃ m Dm) (P P' : BlockMatrix₃ m Λ) : rmul (rmul Y P) P' = rmul Y (P * P') := by
  ext a b
  simp only [rmul, Matrix.of_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
theorem lmul_rmul (P P' : BlockMatrix₃ m Λ) (Y : BlockMatrix₃ m Dm) : lmul P (rmul Y P') = rmul (lmul P Y) P' := by
  ext a b
  simp only [lmul, rmul, Matrix.of_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
theorem lmul_one (Y : BlockMatrix₃ m Dm) : lmul (1 : BlockMatrix₃ m Λ) Y = Y := by
  ext a b
  simp [lmul, Matrix.one_apply, ite_smul]
theorem rmul_one (Y : BlockMatrix₃ m Dm) : rmul Y (1 : BlockMatrix₃ m Λ) = Y := by
  ext a b
  simp [rmul, Matrix.one_apply, ite_smul]
theorem lmul_zero (P : BlockMatrix₃ m Λ) : lmul P (0 : BlockMatrix₃ m Dm) = 0 := by
  ext a b
  simp [lmul]
theorem rmul_zero (P : BlockMatrix₃ m Λ) : rmul (0 : BlockMatrix₃ m Dm) P = 0 := by
  ext a b
  simp [rmul]
theorem lmul_add (P : BlockMatrix₃ m Λ) (Y Y' : BlockMatrix₃ m Dm) : lmul P (Y + Y') = lmul P Y + lmul P Y' := by
  ext a b
  simp [lmul, smul_add, Finset.sum_add_distrib]
theorem rmul_add (Y Y' : BlockMatrix₃ m Dm) (P : BlockMatrix₃ m Λ) : rmul (Y + Y') P = rmul Y P + rmul Y' P := by
  ext a b
  simp [rmul, smul_add, Finset.sum_add_distrib]
theorem rmul_sub (Y Y' : BlockMatrix₃ m Dm) (P : BlockMatrix₃ m Λ) : rmul (Y - Y') P = rmul Y P - rmul Y' P := by
  ext a b
  simp [rmul, smul_sub, Finset.sum_sub_distrib]
theorem lmul_smul (c : Λ) (P : BlockMatrix₃ m Λ) (Y : BlockMatrix₃ m Dm) : lmul (c • P) Y = c • lmul P Y := by
  ext a b
  simp [lmul, Finset.smul_sum, smul_smul]
theorem rmul_smul (c : Λ) (P : BlockMatrix₃ m Λ) (Y : BlockMatrix₃ m Dm) : rmul Y (c • P) = c • rmul Y P := by
  ext a b
  simp [rmul, Finset.smul_sum, smul_smul]
theorem rmul_tr (Y : BlockMatrix₃ m Dm) (P : BlockMatrix₃ m Λ) : (rmul Y P)ᵀ = lmul Pᵀ Yᵀ := by
  ext a b
  rfl

theorem lieCoord_add_module {pol : Prop} (Y Y' : BlockMatrix₃ m Dm) : blockCoordinate₂ pol (Y + Y') = blockCoordinate₂ pol Y + blockCoordinate₂ pol Y' := by
  funext x
  simp only [blockCoordinate₂, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> rfl
theorem lieCoord_sub {pol : Prop} (Y Y' : BlockMatrix₃ m Dm) : blockCoordinate₂ pol (Y - Y') = blockCoordinate₂ pol Y - blockCoordinate₂ pol Y' := by
  funext x
  simp only [blockCoordinate₂, Pi.sub_apply, Matrix.sub_apply]
  split_ifs <;> rfl
theorem lieCoord_zero {pol : Prop} : blockCoordinate₂ pol (0 : BlockMatrix₃ m Dm) = 0 := by
  funext x
  simp only [blockCoordinate₂, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

theorem conj_mat {pol : Prop} (P P' : BlockMatrix₃ m Λ) (v : Omg m pol → Dm) :
    rmul (lmul P (lieMatrixOfCoords pol Λ v)) P' = Matrix.of fun a b => ∑ y, (P * bas pol Λ y * P') a b • v y := by
  ext a b
  simp only [rmul, lmul, lieMatrixOfCoords, Matrix.of_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul,
    Finset.sum_mul]
  calc _ = ∑ t, ∑ y, ∑ s, (P' t b * (P a s * bas pol Λ y s t)) • v y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by rw [mul_comm])
theorem crd_of_sum_smul {pol : Prop} (M : Omg m pol → BlockMatrix₃ m Λ) (v : Omg m pol → Dm) (x : Omg m pol) :
    blockCoordinate₂ pol (Matrix.of fun a b => ∑ y, M y a b • v y) x = ∑ y, blockCoordinate₂ pol (M y) x • v y := by
  unfold blockCoordinate₂
  split_ifs <;> rfl
theorem act_conj {pol : Prop} (r : G → BlockMatrix₃ m Λ) (g : G) (Y : BlockMatrix₃ m Dm) (hY : InAdjointTensorModule pol Y) :
    act (adW pol r g) (blockCoordinate₂ pol Y) = blockCoordinate₂ pol (rmul (lmul (r g) Y) (r g⁻¹)) := by
  conv_rhs => rw [← FramedDeformation.SelmerCoordinateBasis.lieMatrixOfCoords_lieCoord (Λ := Λ) Y hY]
  rw [conj_mat]
  funext x
  rw [crd_of_sum_smul]
  rfl

theorem pol_of (Y : BlockMatrix₃ m Dm) (h : rmul Y (SplitSymmetricForm m Λ) + lmul (SplitSymmetricForm m Λ) Yᵀ = 0) (i j : Fin m) :
    Y (Sum.inr i) (Sum.inr j) = - Y (Sum.inl j) (Sum.inl i) := by
  have e := congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
  simp [rmul, lmul, SplitSymmetricForm, Fintype.sum_sum_type, Matrix.one_apply] at e
  exact eq_neg_of_add_eq_zero_left e
end

end FramedDeformation.ModuleMatrixAction
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.MatrixDerivationEvaluation
open FramedDeformation.DerivationSelmerStatements FramedDeformation.ModuleMatrixAction

section
variable {m : ℕ} {R Λ Dm : Type} [CommRing R] [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]
  {x : R →+* Λ} {σ : R → Dm}

structure IsDer (x : R →+* Λ) (σ : R → Dm) : Prop where
  add : ∀ a b, σ (a + b) = σ a + σ b
  mul : ∀ a b, σ (a * b) = x a • σ b + x b • σ a

theorem isDer_of {R₀ : Type} [CommRing R₀] {f : R₀ →+* R} (h : σ ∈ FramedDeformation.DerivationsAlong f x Dm) : IsDer x σ :=
  ⟨h.1, h.2.1⟩

theorem der_zero (h : IsDer x σ) : σ 0 = 0 := by simpa using h.add 0 0
theorem der_one (h : IsDer x σ) : σ 1 = 0 := by simpa using h.mul 1 1
theorem der_sum (h : IsDer x σ) {ι : Type} (s : Finset ι) (g : ι → R) :
    σ (∑ i ∈ s, g i) = ∑ i ∈ s, σ (g i) :=
  map_sum (AddMonoidHom.mk' σ h.add) g s
theorem der_sub (h : IsDer x σ) (a b : R) : σ (a - b) = σ a - σ b :=
  (AddMonoidHom.mk' σ h.add).map_sub a b

theorem der_mat_mul (h : IsDer x σ) (A B : BlockMatrix₃ m R) :
    (A * B).map σ = lmul (A.map x) (B.map σ) + rmul (A.map σ) (B.map x) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, lmul, rmul, Matrix.of_apply, Matrix.add_apply]
  rw [der_sum h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => h.mul _ _
theorem der_mat_one (h : IsDer x σ) : (1 : BlockMatrix₃ m R).map σ = 0 := by
  ext a b
  by_cases e : a = b <;> simp [e, der_one h, der_zero h]
theorem der_J (h : IsDer x σ) : (SplitSymmetricForm m R).map σ = 0 := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [SplitSymmetricForm, e, der_one h, der_zero h]
theorem map_J (x : R →+* Λ) : (SplitSymmetricForm m R).map x = SplitSymmetricForm m Λ := by
  ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite x]
theorem smul_splitSymmetricForm_map_derivation (h : IsDer x σ) {c : R} (hc : σ c = 0) : (c • SplitSymmetricForm m R).map σ = 0 := by
  ext a b
  have e := congrFun (congrFun (der_J h) a) b
  simp only [Matrix.map_apply, Matrix.zero_apply] at e
  simp [Matrix.smul_apply, smul_eq_mul, h.mul, e, hc]

theorem der_orth (h : IsDer x σ) {M : BlockMatrix₃ m R} {c : R} (hc : σ c = 0) (hM : M * SplitSymmetricForm m R * Mᵀ = c • SplitSymmetricForm m R) :
    lmul (M.map x * SplitSymmetricForm m Λ) (M.map σ)ᵀ + rmul (rmul (M.map σ) (SplitSymmetricForm m Λ)) (M.map x)ᵀ = 0 := by
  have e := congrArg (fun N => N.map σ) hM
  simp only [der_mat_mul h, der_J h, lmul_zero, zero_add, Matrix.map_mul, map_J, Matrix.transpose_map,
    smul_splitSymmetricForm_map_derivation h hc] at e
  exact e
end

section
variable {m : ℕ} {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
theorem orth_e (h : IsBlockInducedHom pol L H a r) (hp : pol) {g : G} (hg : g ∈ H) :
    r g⁻¹ * SplitSymmetricForm m A = a g⁻¹ • (SplitSymmetricForm m A * (r g)ᵀ) ∧ SplitSymmetricForm m A * (r g⁻¹)ᵀ = a g⁻¹ • (r g * SplitSymmetricForm m A) := by
  have o := h.orth hp _ (inv_mem hg)
  have u := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.mul_inv' h hg
  have ut : (r g⁻¹)ᵀ * (r g)ᵀ = 1 := by rw [← Matrix.transpose_mul, u, Matrix.transpose_one]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.smul_mul, ← o, Matrix.mul_assoc _ _ (r g)ᵀ, ut, Matrix.mul_one]
  · rw [← Matrix.mul_smul, ← o, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
theorem apply_inl_inr_eq_zero {M : BlockMatrix₃ m A} (h : M.toBlocks₁₂ = 0) (i j : Fin m) : M (Sum.inl i) (Sum.inr j) = 0 :=
  congrFun (congrFun h i) j
theorem apply_inr_inl_eq_zero {M : BlockMatrix₃ m A} (h : M.toBlocks₂₁ = 0) (i j : Fin m) : M (Sum.inr i) (Sum.inl j) = 0 :=
  congrFun (congrFun h i) j
theorem apply_inl_inl_eq_zero {M : BlockMatrix₃ m A} (h : M.toBlocks₁₁ = 0) (i j : Fin m) : M (Sum.inl i) (Sum.inl j) = 0 :=
  congrFun (congrFun h i) j
theorem apply_inr_inr_eq_zero {M : BlockMatrix₃ m A} (h : M.toBlocks₂₂ = 0) (i j : Fin m) : M (Sum.inr i) (Sum.inr j) = 0 :=
  congrFun (congrFun h i) j
end

section
variable {Λ I Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]
theorem evalFinsupp_single_eq_smul (a : I) (c : Λ) (σ : I → Dm) : FramedDeformation.GreenbergWiles₄.evalFinsupp (Finsupp.single a c) σ = c • σ a :=
  Finsupp.sum_single_index (zero_smul _ _)
theorem evalFinsupp_finset_sum {ι : Type} (s : Finset ι) (ω : ι → I →₀ Λ) (σ : I → Dm) :
    FramedDeformation.GreenbergWiles₄.evalFinsupp (∑ i ∈ s, ω i) σ = ∑ i ∈ s, FramedDeformation.GreenbergWiles₄.evalFinsupp (ω i) σ :=
  (Finsupp.sum_finsetSum_index (h := fun b c => c • σ b) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)).symm
end

end FramedDeformation.MatrixDerivationEvaluation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.DerivationCocycle
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.ModuleMatrixAction FramedDeformation.MatrixDerivationEvaluation

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

def DerivationCocycle₂ (r : G → BlockMatrix₃ m R.R) (x : R.R →ₐ[OE E] Λ.R) (σ : R.R → Dm) (g : G) : BlockMatrix₃ m Dm :=
  rmul ((r g).map σ) ((r g⁻¹).map x)

theorem ghR (H : Hyp n D ex Q R Λ r α η f x rt) :
    IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => algebraMap _ R.R (D.a g)) r :=
  H.glb.1.lift.gh
theorem ghX (H : Hyp n D ex Q R Λ r α η f x rt) :
    IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => algebraMap _ Λ.R (D.a g)) fun g => (r g).map x :=
  (FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map H.glb.1.lift x).gh

theorem der (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) : IsDer (x : R.R →+* Λ.R) σ :=
  isDer_of hσ
theorem der_alg (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) (c : OE E) :
    σ (algebraMap (OE E) R.R c) = 0 := by
  rw [← f.commutes c]
  exact hσ.2.2 _

theorem coords_inl (H : Hyp n D ex Q R Λ r α η f x rt) (g : Gal D.F) (i : Omg m D.pol) :
    selmerCoordinates D r α η rt σ (Sum.inl (g, i)) = blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ (g : G)) i := by
  have e : rt (g : G)⁻¹ = (r (g : G)⁻¹).map x := (H.hr _ (inv_mem g.2)).symm
  simp only [selmerCoordinates, cf, blockCoordinate₂, e]
  split_ifs <;> simp only [Matrix.of_apply, evalFinsupp_finset_sum, evalFinsupp_single_eq_smul] <;> rfl
theorem selmerCoordinates_framing (v : FramedPlace D.F D.T) (i : Omg m D.pol) :
    selmerCoordinates D r α η rt σ (Sum.inr (Sum.inl (v, i))) = blockCoordinate₂ D.pol ((α v).map σ) i := by
  simp only [selmerCoordinates, cf, blockCoordinate₂]
  split_ifs <;> simp [evalFinsupp_single_eq_smul]
theorem selmerCoordinates_inr_inr (i : Fin q) (b : Fin k) : selmerCoordinates D r α η rt σ (Sum.inr (Sum.inr (i, b))) = σ (η i b) := by
  simp [selmerCoordinates, cf, evalFinsupp_single_eq_smul]

theorem adjointMatrix_eq_adjointMatrix_map (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) :
    adW D.pol rt g = adW D.pol (fun g => (r g).map x) g := by
  simp only [adW, ← H.hr g hg, ← H.hr _ (inv_mem hg)]

theorem derivationCocycle_mem_lieAlgebra (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    {g : G} (hg : g ∈ Gal D.F) : InAdjointTensorModule D.pol (DerivationCocycle₂ r x σ g) := by
  have hG := ghR H
  have hX := ghX H
  have hd := der hσ
  have hg' := inv_mem hg
  refine ⟨?_, ?_, fun hp i j => ?_⟩
  · ext i j
    simp only [DerivationCocycle₂, Matrix.toBlocks₁₂, rmul, Matrix.of_apply, Matrix.zero_apply, Matrix.map_apply,
      Fintype.sum_sum_type]
    by_cases hL : g ∈ Gal D.L
    · have z : ∀ a b, x (r g⁻¹ (Sum.inl a) (Sum.inr b)) = 0 := fun a b => apply_inl_inr_eq_zero (hX.ev _ hg' (inv_mem hL)).1 a b
      simp [apply_inl_inr_eq_zero (hG.ev g hg hL).1, z, der_zero hd]
    · have hL' : g⁻¹ ∉ Gal D.L := fun e => hL (by simpa using inv_mem e)
      have z : ∀ a b, x (r g⁻¹ (Sum.inr a) (Sum.inr b)) = 0 := fun a b => apply_inr_inr_eq_zero (hX.od _ hg' hL').2 a b
      simp [apply_inl_inl_eq_zero (hG.od g hg hL).1, z, der_zero hd]
  · ext i j
    simp only [DerivationCocycle₂, Matrix.toBlocks₂₁, rmul, Matrix.of_apply, Matrix.zero_apply, Matrix.map_apply,
      Fintype.sum_sum_type]
    by_cases hL : g ∈ Gal D.L
    · have z : ∀ a b, x (r g⁻¹ (Sum.inr a) (Sum.inl b)) = 0 := fun a b => apply_inr_inl_eq_zero (hX.ev _ hg' (inv_mem hL)).2 a b
      simp [apply_inr_inl_eq_zero (hG.ev g hg hL).2, z, der_zero hd]
    · have hL' : g⁻¹ ∉ Gal D.L := fun e => hL (by simpa using inv_mem e)
      have z : ∀ a b, x (r g⁻¹ (Sum.inl a) (Sum.inl b)) = 0 := fun a b => apply_inl_inl_eq_zero (hX.od _ hg' hL').1 a b
      simp [apply_inr_inr_eq_zero (hG.od g hg hL).2, z, der_zero hd]
  · have o : lmul ((r g).map x * SplitSymmetricForm m Λ.R) ((r g).map σ)ᵀ +
        rmul (rmul ((r g).map σ) (SplitSymmetricForm m Λ.R)) ((r g).map x)ᵀ = 0 :=
      der_orth hd (der_alg hσ _) (hG.orth hp g hg)
    obtain ⟨e1, e2⟩ := orth_e hX hp hg
    have key : rmul (DerivationCocycle₂ r x σ g) (SplitSymmetricForm m Λ.R) + lmul (SplitSymmetricForm m Λ.R) (DerivationCocycle₂ r x σ g)ᵀ = 0 := by
      simp only [DerivationCocycle₂]
      rw [rmul_rmul, e1, rmul_smul, ← rmul_rmul, rmul_tr, lmul_lmul, e2, lmul_smul, ← smul_add, add_comm, o,
        smul_zero]
    exact pol_of _ key i j

theorem derivationCocycle_mul (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    {g h : G} (hg : g ∈ Gal D.F) (hh : h ∈ Gal D.F) :
    DerivationCocycle₂ r x σ (g * h) = DerivationCocycle₂ r x σ g + rmul (lmul ((r g).map x) (DerivationCocycle₂ r x σ h)) ((r g⁻¹).map x) := by
  have hG := ghR H
  have hX := ghX H
  have hd := der hσ
  have u : (r h).map x * (r h⁻¹).map x = 1 := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.mul_inv' hX hh
  have hm : (r (h⁻¹ * g⁻¹)).map x = (r h⁻¹).map x * (r g⁻¹).map x := hX.hom _ (inv_mem hh) _ (inv_mem hg)
  have a1 : rmul (rmul ((r g).map σ) ((r h).map x)) ((r h⁻¹).map x * (r g⁻¹).map x) =
      rmul ((r g).map σ) ((r g⁻¹).map x) := by
    rw [rmul_rmul, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have a2 : rmul (lmul ((r g).map x) (rmul ((r h).map σ) ((r h⁻¹).map x))) ((r g⁻¹).map x) =
      rmul (lmul ((r g).map x) ((r h).map σ)) ((r h⁻¹).map x * (r g⁻¹).map x) := by
    rw [lmul_rmul, rmul_rmul]
  simp only [DerivationCocycle₂]
  rw [hG.hom g hg h hh, der_mat_mul hd, mul_inv_rev, hm, rmul_add]
  simp only [AlgHom.coe_toRingHom]
  rw [a1, a2, add_comm]

end FramedDeformation.DerivationCocycle
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.DerivationFraming
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.ModuleMatrixAction FramedDeformation.MatrixDerivationEvaluation FramedDeformation.DerivationCocycle

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

theorem derivation_framing_mem_lieAlgebra (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    (v : FramedPlace D.F D.T) : InAdjointTensorModule D.pol ((α v).map σ) := by
  have hd := der hσ
  obtain ⟨⟨h12, h21, ho⟩, -⟩ := H.glb.1.gz v
  refine ⟨?_, ?_, fun hp i j => ?_⟩
  · ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply, apply_inl_inr_eq_zero h12, der_zero hd]
  · ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply, apply_inr_inl_eq_zero h21, der_zero hd]
  · have ha : (α v).map x = 1 := H.hα v
    have o := der_orth hd (M := α v) (c := 1) (der_one hd) (by rw [one_smul]; exact ho hp)
    simp only [AlgHom.coe_toRingHom] at o
    rw [ha, Matrix.one_mul, Matrix.transpose_one, rmul_one, add_comm] at o
    exact pol_of _ o i j

theorem frm_X (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    (v : FramedPlace D.F D.T) {g : G} (hg : g ∈ Gal D.F) (hgv : g ∈ dgp D.F D.T D.c v) :
    DerivationCocycle₂ r x σ g = rmul (lmul ((r g).map x) ((α v).map σ)) ((r g⁻¹).map x) - (α v).map σ := by
  have hd := der hσ
  have hX := ghX H
  have c := H.cls v g hgv
  have ha : (α v).map x = 1 := H.hα v
  have e2 := congrArg (fun N => N.map (x : R.R →+* Λ.R)) c
  simp only [Matrix.map_mul] at e2
  simp only [AlgHom.coe_toRingHom, ha, Matrix.mul_one, Matrix.one_mul] at e2
  have e1 := congrArg (fun N => N.map σ) c
  have z : ((D.ρ v g).map f).map σ = 0 := by
    ext a b
    exact hσ.2.2 _
  simp only [der_mat_mul hd] at e1
  simp only [AlgHom.coe_toRingHom, z, rmul_zero, add_zero, ha, lmul_one, e2] at e1
  have hT : (r g).map σ = lmul ((r g).map x) ((α v).map σ) - rmul ((α v).map σ) ((r g).map x) :=
    eq_sub_of_add_eq e1.symm
  have u : (r g).map x * (r g⁻¹).map x = 1 := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.mul_inv' hX hg
  simp only [DerivationCocycle₂]
  rw [hT, rmul_sub, rmul_rmul, u, rmul_one]

end FramedDeformation.DerivationFraming
end
end
