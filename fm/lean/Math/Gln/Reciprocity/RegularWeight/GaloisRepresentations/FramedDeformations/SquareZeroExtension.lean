import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis
import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.SquareZeroExtension₂
open FramedDeformation.DerivationSelmerStatements
variable {m : ℕ} {Λ Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]

abbrev opM (Λ Dm : Type) [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm] : Module Λᵐᵒᵖ Dm :=
  Module.compHom Dm (RingEquiv.toOpposite Λ).symm.toRingHom
abbrev SquareZeroModuleExt (Λ Dm : Type) : Type := TrivSqZeroExt Λ Dm
instance instCommRing₂ : CommRing (SquareZeroModuleExt Λ Dm) :=
  letI := opM Λ Dm
  haveI : IsCentralScalar Λ Dm := ⟨fun _ _ => rfl⟩
  TrivSqZeroExt.commRing
def fs (z : SquareZeroModuleExt Λ Dm) : Λ := TrivSqZeroExt.fst z
def sn (z : SquareZeroModuleExt Λ Dm) : Dm := TrivSqZeroExt.snd z
def tz (a : Λ) (v : Dm) : SquareZeroModuleExt Λ Dm := (Prod.mk a v : Λ × Dm)

theorem ext' {a b : SquareZeroModuleExt Λ Dm} (h1 : fs a = fs b) (h2 : sn a = sn b) : a = b := Prod.ext h1 h2
@[simp] theorem squareZero_fst_mk (a : Λ) (v : Dm) : fs (tz a v) = a := rfl
@[simp] theorem sn_tz_eq_right (a : Λ) (v : Dm) : sn (tz a v) = v := rfl
@[simp] theorem fs_add (a b : SquareZeroModuleExt Λ Dm) : fs (a + b) = fs a + fs b := rfl
@[simp] theorem squareZero_snd_add (a b : SquareZeroModuleExt Λ Dm) : sn (a + b) = sn a + sn b := rfl
@[simp] theorem fs_zero : fs (0 : SquareZeroModuleExt Λ Dm) = 0 := rfl
@[simp] theorem squareZero_snd_zero : sn (0 : SquareZeroModuleExt Λ Dm) = 0 := rfl
@[simp] theorem fs_one : fs (1 : SquareZeroModuleExt Λ Dm) = 1 := rfl
@[simp] theorem squareZero_snd_one : sn (1 : SquareZeroModuleExt Λ Dm) = 0 := rfl
@[simp] theorem fs_neg (a : SquareZeroModuleExt Λ Dm) : fs (-a) = -fs a := rfl
@[simp] theorem squareZero_snd_neg (a : SquareZeroModuleExt Λ Dm) : sn (-a) = -sn a := rfl
@[simp] theorem fs_mul (a b : SquareZeroModuleExt Λ Dm) : fs (a * b) = fs a * fs b := rfl
@[simp] theorem squareZero_snd_mul (a b : SquareZeroModuleExt Λ Dm) : sn (a * b) = fs a • sn b + fs b • sn a := rfl
def fsA : SquareZeroModuleExt Λ Dm →+ Λ where
  toFun := fs
  map_zero' := rfl
  map_add' _ _ := rfl
def squareZeroSndAddHom : SquareZeroModuleExt Λ Dm →+ Dm where
  toFun := sn
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp] theorem fs_sum {ι : Type} (s : Finset ι) (z : ι → SquareZeroModuleExt Λ Dm) : fs (∑ i ∈ s, z i) = ∑ i ∈ s, fs (z i) :=
  map_sum (fsA (Λ := Λ) (Dm := Dm)) z s
@[simp] theorem sn_finset_sum {ι : Type} (s : Finset ι) (z : ι → SquareZeroModuleExt Λ Dm) : sn (∑ i ∈ s, z i) = ∑ i ∈ s, sn (z i) :=
  map_sum (squareZeroSndAddHom (Λ := Λ) (Dm := Dm)) z s

theorem der_one {R : Type} [CommRing R] {x : R →+* Λ} {σ : R → Dm}
    (hm : ∀ a b, σ (a * b) = x a • σ b + x b • σ a) : σ 1 = 0 := by
  have h := hm 1 1
  simpa using h

def dh {R : Type} [CommRing R] (x : R →+* Λ) (σ : R → Dm) (ha : ∀ a b, σ (a + b) = σ a + σ b)
    (hm : ∀ a b, σ (a * b) = x a • σ b + x b • σ a) : R →+* SquareZeroModuleExt Λ Dm where
  toFun a := tz (x a) (σ a)
  map_one' := ext' (by simp) (by simp [der_one hm])
  map_mul' a b := ext' (by simp) (by simp [hm])
  map_zero' := ext' (by simp) (by
    have h := ha 0 0
    simp only [add_zero] at h
    simpa using h)
  map_add' a b := ext' (by simp) (by simp [ha])
@[simp] theorem squareZero_fst_derivationHom {R : Type} [CommRing R] (x : R →+* Λ) (σ : R → Dm) ha hm (a : R) :
    fs (dh x σ ha hm a) = x a := rfl
@[simp] theorem squareZero_snd_derivationHom {R : Type} [CommRing R] (x : R →+* Λ) (σ : R → Dm) ha hm (a : R) :
    sn (dh x σ ha hm a) = σ a := rfl

theorem sn_one_matrix_apply (i j : Fin m ⊕ Fin m) : sn ((1 : BlockMatrix₃ m (SquareZeroModuleExt Λ Dm)) i j) = 0 := by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem squareZero_fst_one_apply (i j : Fin m ⊕ Fin m) : fs ((1 : BlockMatrix₃ m (SquareZeroModuleExt Λ Dm)) i j) = (1 : BlockMatrix₃ m Λ) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem snd_mem_lieAlgebra_of_identityComponent (pol : Prop) (Z : BlockMatrix₃ m (SquareZeroModuleExt Λ Dm)) (h1 : ∀ i j, fs (Z i j) = (1 : BlockMatrix₃ m Λ) i j)
    (h : IsIdentityComponentMultiplierOne pol Z) : InAdjointTensorModule pol (Matrix.of fun i j => sn (Z i j)) := by
  obtain ⟨h12, h21, h3⟩ := h
  refine ⟨?_, ?_, fun hp i j => ?_⟩
  · ext i j
    have := congrFun (congrFun h12 i) j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    rw [this]; rfl
  · ext i j
    have := congrFun (congrFun h21 i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    rw [this]; rfl
  · have z12 : ∀ a b, Z (Sum.inl a) (Sum.inr b) = 0 := fun a b => congrFun (congrFun h12 a) b
    have z21 : ∀ a b, Z (Sum.inr a) (Sum.inl b) = 0 := fun a b => congrFun (congrFun h21 a) b
    have e := congrArg sn (congrFun (congrFun (h3 hp) (Sum.inr i)) (Sum.inl j))
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, SplitSymmetricForm, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      z12, z21, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at e
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e
    have hr : sn (if i = j then (1 : SquareZeroModuleExt Λ Dm) else 0) = 0 := by split_ifs <;> simp
    rw [hr, sn_finset_sum] at e
    simp only [squareZero_snd_mul, h1, Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, ite_smul, one_smul, zero_smul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
    simp only [Matrix.of_apply]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e

end FramedDeformation.SquareZeroExtension₂
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationVanishingOnPowers
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.SquareZeroExtension₂ FramedDeformation.SelmerCoordinateBasis

section evf
variable {Λ J Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]
theorem evf_zero_left (s : J → Dm) : evalFinsupp (0 : J →₀ Λ) s = 0 := by simp [evalFinsupp]
theorem evalFinsupp_add_left (w w' : J →₀ Λ) (s : J → Dm) : evalFinsupp (w + w') s = evalFinsupp w s + evalFinsupp w' s := by
  unfold evalFinsupp; exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
theorem evalFinsupp_smul_left (c : Λ) (w : J →₀ Λ) (s : J → Dm) : evalFinsupp (c • w) s = c • evalFinsupp w s := by
  unfold evalFinsupp
  rw [Finsupp.sum_smul_index' (h := fun b c => c • s b) (fun _ => zero_smul _ _), Finsupp.smul_sum]
  simp [mul_smul]
theorem evalFinsupp_single_left (b : J) (c : Λ) (s : J → Dm) : evalFinsupp (Finsupp.single b c) s = c • s b := by
  unfold evalFinsupp; exact Finsupp.sum_single_index (zero_smul _ _)
theorem evalFinsupp_sum_left {ι : Type} (t : Finset ι) (w : ι → J →₀ Λ) (s : J → Dm) :
    evalFinsupp (∑ i ∈ t, w i) s = ∑ i ∈ t, evalFinsupp (w i) s := by
  induction t using Finset.induction_on with
  | empty => simp [evf_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalFinsupp_add_left, ih]
theorem evalFinsupp_lieCoord {m : ℕ} (pol : Prop) (M : BlockMatrix₃ m (J →₀ Λ)) (y : Omg m pol) (s : J → Dm) :
    evalFinsupp (blockCoordinate₂ pol M y) s = blockCoordinate₂ pol (M.map fun w => evalFinsupp w s) y := by
  unfold blockCoordinate₂; split_ifs <;> rfl
end evf

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem map_pow_mem {R Λ : CompleteNoetherianLocalAlgebra E} (x : R.R →ₐ[OE E] Λ.R) (k : ℕ) {a : R.R}
    (ha : a ∈ maximalIdeal R.R ^ k) : x a ∈ maximalIdeal Λ.R ^ k := by
  have h1 : Ideal.map x (maximalIdeal R.R) ≤ maximalIdeal Λ.R :=
    Ideal.map_le_iff_le_comap.2 fun r hr => map_max x hr
  have h2 := Ideal.mem_map_of_mem x ha
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 k h2

theorem kill_pow {R Λ : CompleteNoetherianLocalAlgebra E} (x : R.R →ₐ[OE E] Λ.R) {R₀ : Type} [CommRing R₀] (f : R₀ →+* R.R)
    {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm} (hσ : σ ∈ DerivationsAlong f (x : R.R →+* Λ.R) Dm) :
    ∀ n, ∀ a ∈ maximalIdeal R.R ^ (n + 1), σ a ∈ (maximalIdeal Λ.R ^ n) • (⊤ : Submodule Λ.R Dm) := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun p hp q hq => ?_) (fun p q hp hq => ?_)
    · rw [hσ.2.1]
      refine add_mem (Submodule.smul_mem_smul (map_pow_mem x _ hp) Submodule.mem_top) ?_
      have := Submodule.smul_mem_smul (map_pow_mem x 1 (by simpa using hq)) (ih p hp)
      rwa [← Submodule.mul_smul, pow_one, ← pow_succ'] at this
    · rw [hσ.1]; exact add_mem hp hq

theorem kill {R Λ : CompleteNoetherianLocalAlgebra E} (x : R.R →ₐ[OE E] Λ.R) [Finite Λ.R] : ∃ K : ℕ, ∀ {R₀ : Type} [CommRing R₀]
    (f : R₀ →+* R.R) {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm},
    σ ∈ DerivationsAlong f (x : R.R →+* Λ.R) Dm → ∀ a ∈ maximalIdeal R.R ^ K, σ a = 0 := by
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Λ.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hN
  refine ⟨N + 1, fun f _ _ _ σ hσ a ha => ?_⟩
  have := kill_pow x f hσ N a ha
  simpa only [hN, Submodule.zero_eq_bot, Submodule.bot_smul, Submodule.mem_bot] using this

end FramedDeformation.DerivationVanishingOnPowers
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.FramingDerivationCoordinates
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.SquareZeroExtension₂ FramedDeformation.SelmerCoordinateBasis FramedDeformation.DerivationVanishingOnPowers

theorem splitSymmetricForm_map₃ {m : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (SplitSymmetricForm m A).map φ = SplitSymmetricForm m B := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [SplitSymmetricForm, Matrix.one_apply] <;> split_ifs <;> simp

theorem identityComponent_map {m : ℕ} {pol : Prop} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {M : BlockMatrix₃ m A}
    (h : IsIdentityComponentMultiplierOne pol M) : IsIdentityComponentMultiplierOne pol (M.map φ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun hp => ?_⟩
  · ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
    rw [this, map_zero]
  · ext i j
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
    rw [this, map_zero]
  · rw [← splitSymmetricForm_map₃ φ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h3 hp]

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

theorem sig_alg (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) (c : OE E) :
    σ (algebraMap (OE E) R.R c) = 0 := by
  rw [← f.commutes c]; exact hσ.2.2 _

def ph (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) : R.R →+* SquareZeroModuleExt Λ.R Dm :=
  dh (x : R.R →+* Λ.R) σ hσ.1 hσ.2.1

theorem framing_map_derivation_mem_lieAlgebra (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    (v : FramedPlace D.F D.T) : InAdjointTensorModule D.pol ((α v).map σ) := by
  have h := snd_mem_lieAlgebra_of_identityComponent D.pol ((α v).map (ph hσ)) (fun i j => ?_) (identityComponent_map _ (H.glb.1.gz v).1)
  · exact h
  · have := congrFun (congrFun (H.hα v) i) j
    simp only [Matrix.map_apply] at this ⊢
    exact this

theorem sig_alpha (H : Hyp n D ex Q R Λ r α η f x rt)
    (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) (v : FramedPlace D.F D.T) (a b : Fin m ⊕ Fin m) :
    σ (α v a b) = evalFinsupp (∑ y, Finsupp.single (Sum.inr (Sum.inl (v, y)) : SelmerCoordinateIndex D q k) (bas D.pol Λ.R y a b))
      (selmerCoordinates D r α η rt σ) := by
  rw [evalFinsupp_sum_left]
  simp only [evalFinsupp_single_left]
  have e1 : ∀ y, selmerCoordinates D r α η rt σ (Sum.inr (Sum.inl (v, y))) = blockCoordinate₂ D.pol ((α v).map σ) y := by
    intro y
    simp only [selmerCoordinates, cf, evalFinsupp_lieCoord]
    congr 1
    ext i j
    simp [evalFinsupp_single_left]
  simp only [e1]
  have key := congrFun (congrFun (lieMatrixOfCoords_lieCoord (Λ := Λ.R) _ (framing_map_derivation_mem_lieAlgebra H hσ v)) a) b
  exact key.symm

end FramedDeformation.FramingDerivationCoordinates
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationBlockMatrices
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.SquareZeroExtension₂ FramedDeformation.SelmerCoordinateBasis FramedDeformation.DerivationVanishingOnPowers FramedDeformation.FramingDerivationCoordinates

section mat
variable {m : ℕ} {A B : Type} [CommRing A] [CommRing B]
def IsBlockDiagonal (M : BlockMatrix₃ m A) : Prop := M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0
def IsBlockAntidiagonal (M : BlockMatrix₃ m A) : Prop := M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0
theorem bd_map (φ : A →+* B) {M : BlockMatrix₃ m A} (h : IsBlockDiagonal M) : IsBlockDiagonal (M.map φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> ext i j
  · have := congrFun (congrFun h1 i) j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
    rw [this, map_zero]
  · have := congrFun (congrFun h2 i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
    rw [this, map_zero]
theorem ad_map (φ : A →+* B) {M : BlockMatrix₃ m A} (h : IsBlockAntidiagonal M) : IsBlockAntidiagonal (M.map φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> ext i j
  · have := congrFun (congrFun h1 i) j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
    rw [this, map_zero]
  · have := congrFun (congrFun h2 i) j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
    rw [this, map_zero]
theorem mul_bd {M N : BlockMatrix₃ m A} (h : (IsBlockDiagonal M ∧ IsBlockDiagonal N) ∨ (IsBlockAntidiagonal M ∧ IsBlockAntidiagonal N)) : IsBlockDiagonal (M * N) := by
  rcases h with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ | ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  all_goals
    have e11 := fun i j => congrFun (congrFun a1 i) j
    have e12 := fun i j => congrFun (congrFun a2 i) j
    have e21 := fun i j => congrFun (congrFun b1 i) j
    have e22 := fun i j => congrFun (congrFun b2 i) j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply,
      Matrix.zero_apply] at e11 e12 e21 e22
    refine ⟨?_, ?_⟩ <;> ext i j <;>
      simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type, e11, e12, e21, e22]
theorem blockMatrix_map_mul (φ : A →+* B) (M N : BlockMatrix₃ m A) : (M * N).map φ = M.map φ * N.map φ := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
theorem mtr (φ : A →+* B) (M : BlockMatrix₃ m A) : (Mᵀ).map φ = (M.map φ)ᵀ := rfl
theorem identityComponent_of_isBlockDiagonal {pol : Prop} {M : BlockMatrix₃ m A} (h : IsBlockDiagonal M) (h3 : pol → M * SplitSymmetricForm m A * Mᵀ = SplitSymmetricForm m A) :
    IsIdentityComponentMultiplierOne pol M := ⟨h.1, h.2, h3⟩
end mat

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

theorem hom_inv (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) :
    r g * r g⁻¹ = 1 ∧ r g⁻¹ * r g = 1 := by
  have gh := H.glb.1.lift.gh
  refine ⟨?_, ?_⟩
  · rw [← gh.hom g hg g⁻¹ (inv_mem hg), mul_inv_cancel, gh.one]
  · rw [← gh.hom g⁻¹ (inv_mem hg) g hg, inv_mul_cancel, gh.one]

theorem lift_mul_inv_and_inv_mul (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) :
    rt g * rt g⁻¹ = 1 ∧ rt g⁻¹ * rt g = 1 := by
  rw [← H.hr g hg, ← H.hr _ (inv_mem hg)]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.map_mul, (hom_inv H hg).1]; simp
  · rw [← Matrix.map_mul, (hom_inv H hg).2]; simp

def squareZeroInlHom (Λ Dm : Type) [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm] : Λ →+* SquareZeroModuleExt Λ Dm :=
  dh (RingHom.id Λ) (fun _ => (0 : Dm)) (by simp) (by simp)

def DerivationCocycleValue (r : G → BlockMatrix₃ m R.R) (rt : G → BlockMatrix₃ m Λ.R) (σ : R.R → Dm) (g : G) : BlockMatrix₃ m Dm :=
  Matrix.of fun i j => ∑ s, rt g⁻¹ s j • σ (r g i s)

theorem bd_r (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) :
    (IsBlockDiagonal (r g) ∧ IsBlockDiagonal (r g⁻¹)) ∨ (IsBlockAntidiagonal (r g) ∧ IsBlockAntidiagonal (r g⁻¹)) := by
  have gh := H.glb.1.lift.gh
  by_cases hL : g ∈ Gal D.L
  · exact Or.inl ⟨gh.ev g hg hL, gh.ev _ (inv_mem hg) (inv_mem hL)⟩
  · exact Or.inr ⟨gh.od g hg hL, gh.od _ (inv_mem hg) (fun h => hL (by simpa using inv_mem h))⟩

theorem smul_splitSymmetricForm_map_congr (c : OE E) {B : Type} [CommRing B] (φ₁ φ₂ : R.R →+* B)
    (h : ∀ t : OE E, φ₁ (algebraMap _ R.R t) = φ₂ (algebraMap _ R.R t)) :
    (algebraMap (OE E) R.R c • SplitSymmetricForm m R.R).map φ₁ = (algebraMap (OE E) R.R c • SplitSymmetricForm m R.R).map φ₂ := by
  have hJ : ∀ i j, SplitSymmetricForm m R.R i j = algebraMap (OE E) R.R (SplitSymmetricForm m (OE E) i j) := fun i j => by
    rw [← splitSymmetricForm_map₃ (algebraMap (OE E) R.R)]; rfl
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hJ, h]

theorem squareZero_deformation_mem_identityComponent (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    {g : G} (hg : g ∈ Gal D.F) : IsIdentityComponentMultiplierOne D.pol ((r g).map (ph hσ) * (rt g⁻¹).map (squareZeroInlHom Λ.R Dm)) := by
  have eB : (rt g⁻¹).map (squareZeroInlHom Λ.R Dm) = (r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)) := by
    rw [← H.hr _ (inv_mem hg), Matrix.map_map]; rfl
  rw [eB]
  refine identityComponent_of_isBlockDiagonal (mul_bd ?_) fun hp => ?_
  · rcases bd_r H hg with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨bd_map _ a, bd_map _ b⟩
    · exact Or.inr ⟨ad_map _ a, ad_map _ b⟩
  · have gh := H.glb.1.lift.gh
    have ho := gh.orth hp g⁻¹ (inv_mem hg)
    have hk : ∀ t : OE E, ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)) (algebraMap _ R.R t) =
        ph hσ (algebraMap _ R.R t) := fun t => ext' rfl (by
      change (0 : Dm) = σ _; rw [sig_alg hσ])
    have e1 : (r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)) * SplitSymmetricForm m _ *
        ((r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)))ᵀ = (r g⁻¹ * SplitSymmetricForm m R.R * (r g⁻¹)ᵀ).map (ph hσ) := by
      rw [ho, ← smul_splitSymmetricForm_map_congr _ _ _ hk, ← ho]
      rw [blockMatrix_map_mul, blockMatrix_map_mul, splitSymmetricForm_map₃, mtr]
    calc (r g).map (ph hσ) * (r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)) * SplitSymmetricForm m _ *
          ((r g).map (ph hσ) * (r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)))ᵀ
        = (r g).map (ph hσ) * ((r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)) * SplitSymmetricForm m _ *
          ((r g⁻¹).map ((squareZeroInlHom Λ.R Dm).comp (x : R.R →+* Λ.R)))ᵀ) * ((r g).map (ph hσ))ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((r g * r g⁻¹) * SplitSymmetricForm m R.R * (r g * r g⁻¹)ᵀ).map (ph hσ) := by
          rw [e1]
          simp only [Matrix.transpose_mul, blockMatrix_map_mul, mtr, Matrix.mul_assoc]
      _ = SplitSymmetricForm m _ := by rw [(hom_inv H hg).1]; simp [splitSymmetricForm_map₃]

end FramedDeformation.DerivationBlockMatrices
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.SelmerCoordinateLinearForm
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.SquareZeroExtension₂ FramedDeformation.SelmerCoordinateBasis FramedDeformation.DerivationVanishingOnPowers FramedDeformation.FramingDerivationCoordinates FramedDeformation.DerivationBlockMatrices

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

theorem fs_Z (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    {g : G} (hg : g ∈ Gal D.F) (i j : Fin m ⊕ Fin m) :
    fs (((r g).map (ph hσ) * (rt g⁻¹).map (squareZeroInlHom Λ.R Dm)) i j) = (1 : BlockMatrix₃ m Λ.R) i j := by
  have h := congrFun (congrFun (lift_mul_inv_and_inv_mul H hg).1 i) j
  rw [← H.hr g hg] at h
  rw [← h, Matrix.mul_apply, fs_sum, Matrix.mul_apply]
  rfl

theorem snd_squareZero_deformation_apply (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) (g : G) (i j : Fin m ⊕ Fin m) :
    sn (((r g).map (ph hσ) * (rt g⁻¹).map (squareZeroInlHom Λ.R Dm)) i j) = DerivationCocycleValue r rt σ g i j := by
  rw [Matrix.mul_apply, sn_finset_sum]
  simp only [DerivationCocycleValue, Matrix.of_apply, Matrix.map_apply, squareZero_snd_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change fs (ph hσ (r g i s)) • (0 : Dm) + rt g⁻¹ s j • σ (r g i s) = _
  rw [smul_zero, zero_add]

theorem firstOrderPart_mem_lieAlgebra (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    {g : G} (hg : g ∈ Gal D.F) : InAdjointTensorModule D.pol (DerivationCocycleValue r rt σ g) := by
  have h := snd_mem_lieAlgebra_of_identityComponent D.pol _ (fs_Z H hσ hg) (squareZero_deformation_mem_identityComponent H hσ hg)
  have e : (Matrix.of fun i j => sn (((r g).map (ph hσ) * (rt g⁻¹).map (squareZeroInlHom Λ.R Dm)) i j)) = DerivationCocycleValue r rt σ g := by
    ext i j; exact snd_squareZero_deformation_apply hσ g i j
  rwa [e] at h

theorem sig_r (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) (a b : Fin m ⊕ Fin m) :
    σ (r g a b) = ∑ t, rt g t b • DerivationCocycleValue r rt σ g a t := by
  simp only [DerivationCocycleValue, Matrix.of_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h := fun s => congrFun (congrFun (lift_mul_inv_and_inv_mul H hg).2 s) b
  simp only [Matrix.mul_apply] at h
  simp only [mul_comm (rt g _ b), h, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem coords_inl (g : Gal D.F) (y : Omg m D.pol) :
    selmerCoordinates D r α η rt σ (Sum.inl (g, y)) = blockCoordinate₂ D.pol (DerivationCocycleValue r rt σ (g : G)) y := by
  simp only [selmerCoordinates, cf, evalFinsupp_lieCoord]
  congr 1
  ext i j
  simp only [DerivationCocycleValue, Matrix.of_apply, Matrix.map_apply, evalFinsupp_sum_left, evalFinsupp_single_left]

theorem sig_r_form (H : Hyp n D ex Q R Λ r α η f x rt)
    (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) {g : G} (hg : g ∈ Gal D.F)
    (a b : Fin m ⊕ Fin m) : σ (r g a b) = evalFinsupp (∑ t, ∑ y, Finsupp.single (Sum.inl (⟨g, hg⟩, y) : SelmerCoordinateIndex D q k)
      (rt g t b * bas D.pol Λ.R y a t)) (selmerCoordinates D r α η rt σ) := by
  rw [sig_r (σ := σ) H hg a b, evalFinsupp_sum_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [evalFinsupp_sum_left]
  simp only [evalFinsupp_single_left, coords_inl, mul_smul, ← Finset.smul_sum]
  congr 1
  have key := congrFun (congrFun (lieMatrixOfCoords_lieCoord (Λ := Λ.R) _ (firstOrderPart_mem_lieAlgebra H hσ hg)) a) t
  exact key.symm

end FramedDeformation.SelmerCoordinateLinearForm
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.GramCasimirIntertwiner
variable {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

def gram (u : n × n → Matrix n n R) : Matrix (n × n) (n × n) R := Matrix.of fun k k' => (u k * u k').trace

def cas (u u' : n × n → Matrix n n R) (X : Matrix n n R) : Matrix n n R :=
  ∑ i, ∑ j, (gram u).adjugate i j • (u' i * X * u j)

theorem gram_symm (u : n × n → Matrix n n R) : (gram u)ᵀ = gram u := by
  ext k k'; simp only [Matrix.transpose_apply, gram, Matrix.of_apply]; exact Matrix.trace_mul_comm _ _

theorem adj_symm (u : n × n → Matrix n n R) (i j : n × n) :
    (gram u).adjugate i j = (gram u).adjugate j i := by
  rw [← Matrix.transpose_apply (gram u).adjugate j i, Matrix.adjugate_transpose, gram_symm]

def coP (u : n × n → Matrix n n R) : Matrix (n × n) (n × n) R := Matrix.of fun k p => u k p.1 p.2
def coQ (u : n × n → Matrix n n R) : Matrix (n × n) (n × n) R := Matrix.of fun k p => u k p.2 p.1

theorem gram_eq (u : n × n → Matrix n n R) : gram u = coP u * (coQ u)ᵀ := by
  ext k k'
  simp [gram, coP, coQ, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type]

theorem det_ne_zero_of_det_gram_ne_zero [IsDomain R] {u : n × n → Matrix n n R} (h : (gram u).det ≠ 0) : (coP u).det ≠ 0 := by
  intro h0; apply h; rw [gram_eq, Matrix.det_mul, h0, zero_mul]

theorem tr_inj [IsDomain R] {u : n × n → Matrix n n R} (h : (gram u).det ≠ 0) (Y : Matrix n n R)
    (hY : ∀ k, (Y * u k).trace = 0) : Y = 0 := by
  have hv : coP u *ᵥ (fun p => Y p.2 p.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← hY k]
    simp [coP, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; simp only [mul_comm]
  by_contra hne
  apply det_ne_zero_of_det_gram_ne_zero h
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, ?_, hv⟩
  intro h0; apply hne; ext a b
  simpa using congrFun h0 (b, a)

theorem expand [IsDomain R] {u : n × n → Matrix n n R} (h : (gram u).det ≠ 0) (Y : Matrix n n R) :
    (gram u).det • Y = ∑ i, ∑ j, ((Y * u j).trace * (gram u).adjugate j i) • u i := by
  rw [← sub_eq_zero]
  refine tr_inj h _ fun k => ?_
  have h1 : ∀ j, ∑ i, (gram u).adjugate j i * (u i * u k).trace = (gram u).det * (1 : Matrix _ _ R) j k := by
    intro j
    have := congrFun (congrFun (Matrix.adjugate_mul (gram u)) j) k
    simpa [Matrix.mul_apply, gram] using this
  simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, h1, Matrix.one_apply]
  simp [mul_comm]

theorem sum_comm_four₂ {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_comm

theorem key [IsDomain R] {u : n × n → Matrix n n R} (h : (gram u).det ≠ 0) (p q c d : n) :
    ∑ i, ∑ j, u j q p * (gram u).adjugate j i * u i c d =
      (gram u).det * (Matrix.single p q (1 : R)) c d := by
  have := congrFun (congrFun (expand h (Matrix.single p q 1)) c) d
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.trace_single_mul]

theorem casimir_eq_det_mul_trace_smul [IsDomain R] {u : n × n → Matrix n n R} (h : (gram u).det ≠ 0) (X : Matrix n n R) :
    cas u u X = ((gram u).det * X.trace) • (1 : Matrix n n R) := by
  ext c e
  have h1 : cas u u X c e = ∑ d, ∑ a, X d a * ∑ i, ∑ j, u j a e * (gram u).adjugate j i * u i c d := by
    simp only [cas, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [sum_comm_four₂]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [adj_symm u i j]; ring
  rw [h1]
  simp only [key h, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag]
  by_cases hce : c = e
  · subst hce; simp [Finset.mul_sum, mul_comm]
  · simp [hce, Ne.symm hce]

theorem exists_scalar_of_commute_of_gram_det_ne_zero [IsDomain R] {u : n × n → Matrix n n R} (h : (gram u).det ≠ 0) (Y : Matrix n n R)
    (hY : ∀ k, Y * u k = u k * Y) : ∃ z : R, Y = z • (1 : Matrix n n R) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨c⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  have h1 : cas u u (Y * Matrix.single c c 1) = Y * cas u u (Matrix.single c c 1) := by
    simp only [cas, Matrix.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u i) Y, ← hY i, Matrix.mul_assoc]
  rw [casimir_eq_det_mul_trace_smul h, casimir_eq_det_mul_trace_smul h] at h1
  refine ⟨Y c c, ?_⟩
  ext a b
  have := congrFun (congrFun h1 a) b
  simp [Matrix.trace_mul_single, Matrix.one_apply] at this
  by_cases hab : a = b
  · subst hab; simpa [h] using this.symm
  · simp [hab] at this ⊢; rcases this with h2 | h2
    · exact absurd h2 h
    · exact h2

theorem inter [IsDomain R] {Δ : Type} [Group Δ] (t t' : Δ → Matrix n n R)
    (ht : ∀ a b, t (a * b) = t a * t b) (ht' : ∀ a b, t' (a * b) = t' a * t' b)
    (htr : ∀ γ, (t γ).trace = (t' γ).trace) (gi : n × n → Δ) (h : (gram (t ∘ gi)).det ≠ 0)
    (X : Matrix n n R) (x : Δ) :
    t' x * cas (t ∘ gi) (t' ∘ gi) X = cas (t ∘ gi) (t' ∘ gi) X * t x := by
  have hg : gram (t' ∘ gi) = gram (t ∘ gi) := by
    ext k k'; simp only [gram, Matrix.of_apply, Function.comp, ← ht, ← ht', htr]
  have h' : (gram (t' ∘ gi)).det ≠ 0 := hg ▸ h
  set A := (gram (t ∘ gi)).adjugate with hA
  set d := (gram (t ∘ gi)).det with hd
  have e1 : ∀ i, d • (t' x * t' (gi i)) =
      ∑ k, ∑ l, ((t x * t (gi i) * t (gi l)).trace * A l k) • t' (gi k) := by
    intro i
    have := expand h' (t' x * t' (gi i))
    rw [hg] at this; rw [this]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Function.comp, ← ht, ← ht', htr, ← hA]
  have e2 : ∀ j, d • (t (gi j) * t x) =
      ∑ k, ∑ l, ((t x * t (gi l) * t (gi j)).trace * A l k) • t (gi k) := by
    intro j
    rw [expand h (t (gi j) * t x)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Function.comp, ← hA]
    rw [Matrix.trace_mul_cycle (t x)]
  have L : d • (t' x * cas (t ∘ gi) (t' ∘ gi) X) =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j * ((t x * t (gi i) * t (gi l)).trace * A l k)) •
        (t' (gi k) * X * t (gi j)) := by
    have : d • (t' x * cas (t ∘ gi) (t' ∘ gi) X) =
        ∑ i, ∑ j, A i j • ((d • (t' x * t' (gi i))) * X * t (gi j)) := by
      simp only [cas, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.mul_assoc, Function.comp, ← hA]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [this]
    simp only [e1, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  have Rt : d • (cas (t ∘ gi) (t' ∘ gi) X * t x) =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j * ((t x * t (gi l) * t (gi j)).trace * A l k)) •
        (t' (gi i) * X * t (gi k)) := by
    have : d • (cas (t ∘ gi) (t' ∘ gi) X * t x) =
        ∑ i, ∑ j, A i j • (t' (gi i) * X * (d • (t (gi j) * t x))) := by
      simp only [cas, Finset.smul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.mul_assoc, Function.comp, ← hA]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [this]
    simp only [e2, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  have H : d • (t' x * cas (t ∘ gi) (t' ∘ gi) X) = d • (cas (t ∘ gi) (t' ∘ gi) X * t x) := by
    rw [L, Rt, sum_comm_four₂ (fun i j k l => (A i j * ((t x * t (gi l) * t (gi j)).trace * A l k)) •
        (t' (gi i) * X * t (gi k)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hA, adj_symm (t ∘ gi) l k]
    congr 1; ring
  ext c e
  have := congrFun (congrFun H c) e
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ h this

end FramedDeformation.GramCasimirIntertwiner
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.GramBasisSelection₂
open FramedDeformation.GramCasimirIntertwiner

theorem gram_map {n R S : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S)
    (u : n × n → Matrix n n R) : (gram u).map f = gram (fun k => (u k).map f) := by
  ext k k'; simp [gram, Matrix.trace, Matrix.mul_apply, map_sum, map_mul]

theorem casimir_map {n R S : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S)
    (u u' : n × n → Matrix n n R) (X : Matrix n n R) :
    (cas u u' X).map f = cas (fun k => (u k).map f) (fun k => (u' k).map f) (X.map f) := by
  have ha : ∀ i j, f ((gram u).adjugate i j) = (gram (fun k => (u k).map f)).adjugate i j := by
    intro i j
    have := congrFun (congrFun (RingHom.map_adjugate f (gram u)) i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, gram_map] at this
    exact this
  ext a b
  simp [cas, Matrix.sum_apply, Matrix.mul_apply, map_sum, map_mul, ha]

theorem gram_basis {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (v : Module.Basis (n × n) K (Matrix n n K)) : (gram fun k => v k).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set Z := ∑ l, w l • v l with hZd
  have hZ : ∀ k, (v k * Z).trace = 0 := fun k => by
    have := congrFun hw k
    simpa [gram, Matrix.mulVec, dotProduct, Z, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul,
      mul_comm] using this
  have hY : ∀ Y : Matrix n n K, (Y * Z).trace = 0 := by
    intro Y; rw [← v.sum_repr Y]
    simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, hZ, smul_zero,
      Finset.sum_const_zero]
  have hZ0 : Z = 0 := by
    ext a b; have := hY (Matrix.single b a 1); simpa [Matrix.trace_single_mul] using this
  apply hw0
  funext l; exact (Fintype.linearIndependent_iff.1 v.linearIndependent) w hZ0 l

theorem basis_of_spans {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {Δ : Type}
    (s : Δ → Matrix (Fin m) (Fin m) (OE E)) (hs : GlobalPatchedRing.Spans s) :
    ∃ gi : Fin m × Fin m → Δ, (gram fun k => s (gi k)).det ≠ 0 := by
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' (Ql l)
    (fun γ => (s γ).map ((↑) : OE E → Ql l))
  have hs' : ⊤ ≤ Submodule.span (Ql l) (Set.range ((fun γ => (s γ).map ((↑) : OE E → Ql l)) ∘ a)) := by
    rw [hsp]; exact hs.ge
  let b := Module.Basis.mk hli hs'
  let e := b.indexEquiv (Matrix.stdBasis (Ql l) (Fin m) (Fin m))
  let b' := b.reindex e
  refine ⟨fun k => a (e.symm k), ?_⟩
  have h1 := gram_basis b'
  have h2 : (gram fun k => b' k) = (gram fun k => s (a (e.symm k))).map (OE E).subtype := by
    rw [gram_map]; congr 1; funext k
    simp [b', b, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  intro h0; apply h1; rw [h2, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

theorem dvd_pow {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ d : OE E} (hϖ : Unif ϖ) (hd : d ≠ 0) :
    ∃ e : ℕ, d ∣ ϖ ^ e := by
  have hd' : (d : Ql l) ≠ 0 := by intro h; apply hd; exact_mod_cast h
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hd') hϖ.1
  exact ⟨e, LocalLiftingRing.dvd_of_norm hd' (by simpa [norm_pow] using he.le)⟩

end FramedDeformation.GramBasisSelection₂
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearRigidityStatement

def GeneralLinearRigidity : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (Δ : Type) [Group Δ]
  (s : Δ → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ_[l] E → Unif ϖ → 0 < m → GlobalPatchedRing.IsMatrixMonoidHom s →
  GlobalPatchedRing.Spans s → ∃ c : ℕ, ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (o : OE E →+* A), o ϖ ≠ 0 →
    o ϖ ∈ maximalIdeal A → ∀ M : ℕ, c ≤ M →
    ∀ t t' : Δ → Matrix (Fin m) (Fin m) A, GlobalPatchedRing.IsMatrixMonoidHom t → GlobalPatchedRing.IsMatrixMonoidHom t' → (∀ γ, GlobalPatchedRing.Cng (o ϖ ^ M) (t γ) ((s γ).map o)) →
    (∀ γ, GlobalPatchedRing.Cng (o ϖ ^ M) (t' γ) ((s γ).map o)) →
    (∀ Y : Matrix (Fin m) (Fin m) A, (∀ γ, Y * t γ = t γ * Y) → ∃ z : A, Y = z • 1) ∧
    ((∀ γ, (t γ).trace = (t' γ).trace) → ∃ g, GlobalPatchedRing.Cng (o ϖ ^ (M - c)) g 1 ∧ ∀ γ, t' γ * g = g * t γ)

end FramedDeformation.LinearRigidityStatement
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearRigidityProof
open FramedDeformation.GramCasimirIntertwiner FramedDeformation.GramBasisSelection₂

theorem core {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ϖ : OE E} {Δ : Type} [Group Δ]
    {s : Δ → Matrix (Fin m) (Fin m) (OE E)} (hm : 0 < m) (gi : Fin m × Fin m → Δ)
    (e : ℕ) (q : OE E) (hq : ϖ ^ e = (gram fun k => s (gi k)).det * q)
    (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (o : OE E →+* A) (hx0 : o ϖ ≠ 0)
    (hxm : o ϖ ∈ maximalIdeal A) (M : ℕ) (hM : e + 1 ≤ M)
    (t t' : Δ → Matrix (Fin m) (Fin m) A) (ht : GlobalPatchedRing.IsMatrixMonoidHom t) (ht' : GlobalPatchedRing.IsMatrixMonoidHom t')
    (hc : ∀ γ, GlobalPatchedRing.Cng (o ϖ ^ M) (t γ) ((s γ).map o))
    (hc' : ∀ γ, GlobalPatchedRing.Cng (o ϖ ^ M) (t' γ) ((s γ).map o)) :
    (∀ Y : Matrix (Fin m) (Fin m) A, (∀ γ, Y * t γ = t γ * Y) → ∃ z : A, Y = z • 1) ∧
    ((∀ γ, (t γ).trace = (t' γ).trace) →
      ∃ g, GlobalPatchedRing.Cng (o ϖ ^ (M - (e + 1))) g 1 ∧ ∀ γ, t' γ * g = g * t γ) := by
  set x := o ϖ with hx
  let φ := Ideal.Quotient.mk (Ideal.span {x ^ M})
  have cngI : ∀ X Y : Matrix (Fin m) (Fin m) A, GlobalPatchedRing.Cng (x ^ M) X Y → X.map φ = Y.map φ := by
    intro X Y h; ext i j
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i j))
  have eqI : ∀ a b : A, φ a = φ b → ∃ w, a = b + x ^ M * w := by
    intro a b h
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
    exact ⟨w, by rw [← hw]; ring⟩
  let us := fun k => (s (gi k)).map o
  have hmap : ∀ k, (t (gi k)).map φ = (us k).map φ := fun k => cngI _ _ (hc _)
  have hmap' : ∀ k, (t' (gi k)).map φ = (us k).map φ := fun k => cngI _ _ (hc' _)
  have g1 : (gram fun k => t (gi k)).map φ = (gram us).map φ := by
    rw [gram_map, gram_map]; congr 1; funext k; exact hmap k
  have g2 : gram us = (gram fun k => s (gi k)).map o := (gram_map o _).symm
  have a3 := RingHom.map_det o (gram fun k => s (gi k))
  simp only [RingHom.mapMatrix_apply] at a3
  have hdet : φ (gram fun k => t (gi k)).det = φ (o (gram fun k => s (gi k)).det) := by
    have a1 := RingHom.map_det φ (gram fun k => t (gi k))
    have a2 := RingHom.map_det φ (gram us)
    simp only [RingHom.mapMatrix_apply] at a1 a2
    rw [a1, g1, ← a2, g2, ← a3]
  obtain ⟨w, hw⟩ := eqI _ _ hdet
  obtain ⟨y, hy⟩ : ∃ y, y = x ^ (M - (e + 1)) := ⟨_, rfl⟩
  have hxM : x ^ M = x ^ e * (y * x) := by
    rw [hy, ← pow_succ, ← pow_add]; congr 1; omega
  have hoq : o q * o (gram fun k => s (gi k)).det = x ^ e := by
    rw [← map_mul, mul_comm, ← hq, map_pow]
  have hU : IsUnit (1 + y * x * (o q * w)) := by
    have h1 : y * x * (o q * w) ∈ maximalIdeal A :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hxm)
    simpa [sub_neg_eq_add] using
      isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).1 (neg_mem h1))
  have hdetU : o q * (gram fun k => t (gi k)).det = x ^ e * (1 + y * x * (o q * w)) := by
    rw [hw, hxM]; linear_combination hoq
  have hxe : x ^ e ≠ 0 := pow_ne_zero _ hx0
  have hne : x ^ e * (1 + y * x * (o q * w)) ≠ 0 := mul_ne_zero hxe hU.ne_zero
  have hdet0 : (gram fun k => t (gi k)).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdetU; exact hne hdetU.symm
  refine ⟨fun Y hY => exists_scalar_of_commute_of_gram_det_ne_zero hdet0 Y (fun k => hY (gi k)), fun htr => ?_⟩
  let i0 : Fin m := ⟨0, hm⟩
  let E0 : Matrix (Fin m) (Fin m) A := Matrix.single i0 i0 1
  let gA := cas (t ∘ gi) (t' ∘ gi) E0
  have hint : ∀ γ, t' γ * gA = gA * t γ := inter t t' ht.1 ht'.1 htr gi hdet0 E0
  have hus0 : (gram us).det ≠ 0 := by
    rw [g2, ← a3]; intro h0; rw [h0, mul_zero] at hoq; exact hxe hoq.symm
  have c1 : gA.map φ = (cas us us E0).map φ := by
    have f1 : (fun k => ((t ∘ gi) k).map φ) = fun k => (us k).map φ := funext fun k => hmap k
    have f2 : (fun k => ((t' ∘ gi) k).map φ) = fun k => (us k).map φ := funext fun k => hmap' k
    rw [casimir_map, f1, f2, ← casimir_map]
  have c2 : cas us us E0 = (o (gram fun k => s (gi k)).det) • (1 : Matrix (Fin m) (Fin m) A) := by
    rw [casimir_eq_det_mul_trace_smul hus0, g2, ← a3]; congr 1; simp [E0]
  rw [c2] at c1
  have hZ : ∀ i j, ∃ z, gA i j = (o (gram fun k => s (gi k)).det • (1 : Matrix (Fin m) (Fin m) A)) i j + x ^ M * z :=
    fun i j => eqI _ _ (by have := congrFun (congrFun c1 i) j; simpa using this)
  choose Z hZ using hZ
  set U := 1 + y * x * (o q * w) with hUd
  set d0 := o (gram fun k => s (gi k)).det with hd0
  let Ui : A := ↑hU.unit⁻¹
  have hUi : Ui * U = 1 := hU.val_inv_mul
  let g : Matrix (Fin m) (Fin m) A :=
    Matrix.of fun i j => Ui * ((1 : Matrix (Fin m) (Fin m) A) i j + y * x * (o q * Z i j))
  have hg : (x ^ e * U) • g = o q • gA := by
    ext i j
    simp only [g, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hZ i j, hxM]
    linear_combination (x ^ e * ((1 : Matrix (Fin m) (Fin m) A) i j + y * x * (o q * Z i j))) * hUi -
      (1 : Matrix (Fin m) (Fin m) A) i j * hoq
  have hint2 : ∀ γ, t' γ * g = g * t γ := by
    intro γ
    have h1 : (x ^ e * U) • (t' γ * g) = (x ^ e * U) • (g * t γ) := by
      rw [← Matrix.mul_smul, hg, ← Matrix.smul_mul, hg, Matrix.mul_smul, Matrix.smul_mul, hint]
    ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hne this
  refine ⟨g, fun i j => ⟨x * Ui * o q * (Z i j - w * (1 : Matrix (Fin m) (Fin m) A) i j), ?_⟩, hint2⟩
  simp only [g, Matrix.sub_apply, Matrix.of_apply, ← hy]
  linear_combination (1 : Matrix (Fin m) (Fin m) A) i j * hUi - (Ui * (1 : Matrix (Fin m) (Fin m) A) i j) * hUd

theorem generalLinear_rigidity : LinearRigidityStatement.GeneralLinearRigidity := by
  intro l _ E m ϖ Δ _ s _ hϖ hm _ hsp
  obtain ⟨gi, hgi⟩ := basis_of_spans s hsp
  obtain ⟨e, q, hq⟩ := dvd_pow hϖ hgi
  exact ⟨e + 1, fun A _ _ _ o hx0 hxm M hM t t' ht ht' hc hc' =>
    core hm gi e q hq A o hx0 hxm M hM t t' ht ht' hc hc'⟩

end FramedDeformation.LinearRigidityProof
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DiagonalAntidiagonalCentralizer
open FramedDeformation.GramCasimirIntertwiner FramedDeformation.GramBasisSelection₂

theorem diag_eq {A : Type} [Zero A] {m : ℕ} (M : BlockMatrix₃ m A) (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) :
    M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [h1, h2]

theorem anti_eq {A : Type} [Zero A] {m : ℕ} (M : BlockMatrix₃ m A) (h1 : M.toBlocks₁₁ = 0) (h2 : M.toBlocks₂₂ = 0) :
    M = Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [h1, h2]

theorem centraliserOverDomain_holds₂ : GlobalPatchedRing.CentraliserOverDomain := by
  intro l _ E m pol Δ _ θ a s sc A _ _ _ π g i₀ _ hR hsp hG hπ hcs hcc hnp
  have finj : ∀ x : OE E, algebraMap (OE E) A x = 0 → x = 0 := fun x hx => by
    have := π.commutes x
    rw [hx, map_zero] at this
    simpa using this.symm
  obtain ⟨g11, g22, hgD⟩ : ∃ g11 g22, g = Matrix.fromBlocks g11 0 0 g22 := ⟨_, _, diag_eq g hG.1 hG.2.1⟩
  subst hgD
  have hsD : ∀ γ, (s γ).map (algebraMap (OE E) A) = Matrix.fromBlocks ((s γ).toBlocks₁₁.map (algebraMap (OE E) A))
      0 0 ((s γ).toBlocks₂₂.map (algebraMap (OE E) A)) := by
    intro γ
    conv_lhs => rw [diag_eq (s γ) (hR.ev γ).1 (hR.ev γ).2]
    rw [Matrix.fromBlocks_map]; simp
  have hscD := anti_eq sc hR.od.1 hR.od.2
  set C := sc.toBlocks₁₂.map (algebraMap (OE E) A) with hCd
  set D := sc.toBlocks₂₁.map (algebraMap (OE E) A) with hDd
  have hscA : sc.map (algebraMap (OE E) A) = Matrix.fromBlocks 0 C D 0 := by
    conv_lhs => rw [hscD]
    rw [Matrix.fromBlocks_map]; simp [hCd, hDd]
  have hDC : D * C = 1 := by
    have h := congrArg (fun M : BlockMatrix₃ m (OE E) => M.map (algebraMap (OE E) A)) hR.sq
    simp only [Matrix.map_mul] at h
    rw [hscA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.fromBlocks_multiply] at h
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h
    exact h.2.2.2
  have h11 : ∀ γ, (s γ).toBlocks₁₁.map (algebraMap (OE E) A) * g11 =
      g11 * (s γ).toBlocks₁₁.map (algebraMap (OE E) A) := by
    intro γ; have h := hcs γ
    rw [hsD γ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simp at h; exact h.1
  have hC : C * g22 = g11 * C := by
    have h := hcc
    rw [hscA, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simp at h; exact h.1
  obtain ⟨gi, hgi⟩ := basis_of_spans (fun γ => (s γ).toBlocks₁₁) hsp
  have hdet : (gram fun k => (s (gi k)).toBlocks₁₁.map (algebraMap (OE E) A)).det ≠ 0 := by
    have a1 := RingHom.map_det (algebraMap (OE E) A) (gram fun k => (s (gi k)).toBlocks₁₁)
    simp only [RingHom.mapMatrix_apply, gram_map] at a1
    rw [← a1]; exact fun h0 => hgi (finj _ h0)
  obtain ⟨z, hz⟩ := GramCasimirIntertwiner.exists_scalar_of_commute_of_gram_det_ne_zero hdet g11 (fun k => (h11 (gi k)).symm)
  have h22 : g22 = z • 1 := by
    calc g22 = D * C * g22 := by rw [hDC, Matrix.one_mul]
      _ = D * (C * g22) := Matrix.mul_assoc _ _ _
      _ = z • 1 := by rw [hC, hz, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hDC]
  have hgz : Matrix.fromBlocks g11 0 0 g22 = z • (1 : BlockMatrix₃ m A) := by
    rw [hz, h22, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp
  have hπz : π z = 1 := by
    have := congrFun (congrFun hπ (Sum.inl i₀)) (Sum.inl i₀)
    rw [hgz] at this; simpa using this
  have hz1 : z = 1 := by
    by_cases hp : pol
    · have h := congrFun (congrFun (hG.2.2 hp) (Sum.inl i₀)) (Sum.inr i₀)
      rw [hgz] at h
      simp [SplitSymmetricForm, Matrix.transpose_smul] at h
      have h2 : (z - 1) * (z + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exfalso
        have h4 : π z = -1 := by rw [eq_neg_of_add_eq_zero_left h3, map_neg, map_one]
        rw [hπz] at h4
        have h5 : ((1 : OE E) : Ql l) = ((-1 : OE E) : Ql l) := congrArg _ h4
        push_cast at h5
        norm_num at h5
    · have := hnp hp
      rw [hgz] at this; simpa using this
  rw [hgz, hz1, one_smul]

end FramedDeformation.DiagonalAntidiagonalCentralizer
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.GradedBlockStructure
open FramedDeformation.DiagonalAntidiagonalCentralizer

variable {A Δ : Type} [CommRing A] [Group Δ] {m : ℕ} {pol : Prop} {θ : Δ →* Δ} {a : Δ → A}
  {t : Δ → BlockMatrix₃ m A} {tc : BlockMatrix₃ m A}

theorem eq_fromBlocks_diagonal (hR : GlobalPatchedRing.GRep pol θ a t tc) (γ : Δ) :
    t γ = Matrix.fromBlocks (t γ).toBlocks₁₁ 0 0 (t γ).toBlocks₂₂ := diag_eq _ (hR.ev γ).1 (hR.ev γ).2

theorem eq_fromBlocks_antidiagonal (hR : GlobalPatchedRing.GRep pol θ a t tc) :
    tc = Matrix.fromBlocks 0 tc.toBlocks₁₂ tc.toBlocks₂₁ 0 := anti_eq _ hR.od.1 hR.od.2

theorem cd (hR : GlobalPatchedRing.GRep pol θ a t tc) : tc.toBlocks₁₂ * tc.toBlocks₂₁ = 1 ∧
    tc.toBlocks₂₁ * tc.toBlocks₁₂ = 1 := by
  have e1 := hR.sq
  rw [eq_fromBlocks_antidiagonal hR, Matrix.fromBlocks_multiply] at e1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at e1
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at e1
  exact ⟨e1.1, e1.2.2.2⟩

theorem toBlocks12_mul_toBlocks22 (hR : GlobalPatchedRing.GRep pol θ a t tc) (γ : Δ) :
    tc.toBlocks₁₂ * (t γ).toBlocks₂₂ = (t (θ γ)).toBlocks₁₁ * tc.toBlocks₁₂ := by
  have e1 := hR.cj γ
  rw [eq_fromBlocks_antidiagonal hR, eq_fromBlocks_diagonal hR γ, eq_fromBlocks_diagonal hR (θ γ), Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at e1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_inj,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₁₁] at e1
  exact e1.2.1

theorem blockRep_toBlocks11_mul (hR : GlobalPatchedRing.GRep pol θ a t tc) (γ γ' : Δ) :
    (t (γ * γ')).toBlocks₁₁ = (t γ).toBlocks₁₁ * (t γ').toBlocks₁₁ := by
  rw [hR.hom, eq_fromBlocks_diagonal hR γ, eq_fromBlocks_diagonal hR γ', Matrix.fromBlocks_multiply]
  simp

theorem blockRep_toBlocks11_one (hR : GlobalPatchedRing.GRep pol θ a t tc) : (t 1).toBlocks₁₁ = 1 := by
  rw [hR.one]; ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem rep_involution_involution (hR : GlobalPatchedRing.GRep pol θ a t tc) (γ : Δ) : t (θ (θ γ)) = t γ := by
  have e1 := hR.cj (θ γ)
  have e2 := hR.cj γ
  calc t (θ (θ γ)) = t (θ (θ γ)) * (tc * tc) := by rw [hR.sq, Matrix.mul_one]
    _ = tc * t (θ γ) * tc := by rw [← Matrix.mul_assoc, ← e1]
    _ = tc * (tc * t γ) := by rw [Matrix.mul_assoc, ← e2]
    _ = t γ := by rw [← Matrix.mul_assoc, hR.sq, Matrix.one_mul]

def gOf (tc tc' : BlockMatrix₃ m A) (g1 : Matrix (Fin m) (Fin m) A) : BlockMatrix₃ m A :=
  Matrix.fromBlocks g1 0 0 (tc'.toBlocks₂₁ * g1 * tc.toBlocks₁₂)

theorem gOf_int {a' : Δ → A} {t' : Δ → BlockMatrix₃ m A} {tc' : BlockMatrix₃ m A} (hR : GlobalPatchedRing.GRep pol θ a t tc)
    (hR' : GlobalPatchedRing.GRep pol θ a' t' tc') (g1 : Matrix (Fin m) (Fin m) A)
    (h1 : ∀ γ, (t' γ).toBlocks₁₁ * g1 = g1 * (t γ).toBlocks₁₁) :
    (∀ γ, t' γ * gOf tc tc' g1 = gOf tc tc' g1 * t γ) ∧ tc' * gOf tc tc' g1 = gOf tc tc' g1 * tc := by
  obtain ⟨hCD, hDC⟩ := cd hR
  obtain ⟨hCD', hDC'⟩ := cd hR'
  refine ⟨fun γ => ?_, ?_⟩
  · have k1 := toBlocks12_mul_toBlocks22 hR γ
    have k2 := toBlocks12_mul_toBlocks22 hR' γ
    have k3 : (t γ).toBlocks₂₂ = tc.toBlocks₂₁ * (t (θ γ)).toBlocks₁₁ * tc.toBlocks₁₂ := by
      rw [Matrix.mul_assoc, ← k1, ← Matrix.mul_assoc, hDC, Matrix.one_mul]
    have k4 : (t' γ).toBlocks₂₂ * tc'.toBlocks₂₁ = tc'.toBlocks₂₁ * (t' (θ γ)).toBlocks₁₁ := by
      calc _ = tc'.toBlocks₂₁ * (tc'.toBlocks₁₂ * (t' γ).toBlocks₂₂) * tc'.toBlocks₂₁ := by
            rw [← Matrix.mul_assoc tc'.toBlocks₂₁, hDC', Matrix.one_mul]
        _ = _ := by rw [k2, Matrix.mul_assoc, Matrix.mul_assoc, hCD', Matrix.mul_one]
    rw [eq_fromBlocks_diagonal hR' γ, eq_fromBlocks_diagonal hR γ, gOf, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1]
    congr 1
    rw [k3]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (t' γ).toBlocks₂₂ tc'.toBlocks₂₁, k4]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (t' (θ γ)).toBlocks₁₁ g1, h1, ← Matrix.mul_assoc tc.toBlocks₁₂ tc.toBlocks₂₁, hCD,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  · rw [eq_fromBlocks_antidiagonal hR', eq_fromBlocks_antidiagonal hR, gOf, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCD', Matrix.one_mul]
    · rw [Matrix.mul_assoc, hCD, Matrix.mul_one]

end FramedDeformation.GradedBlockStructure
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PolarizedBlockScalar
open FramedDeformation.DiagonalAntidiagonalCentralizer FramedDeformation.GradedBlockStructure

variable {A Δ : Type} [CommRing A] [Group Δ] {m : ℕ} {pol : Prop} {θ : Δ →* Δ} {a : Δ → A}
  {t : Δ → BlockMatrix₃ m A} {tc : BlockMatrix₃ m A}

theorem splitSymmetricForm_eq_fromBlocks : SplitSymmetricForm m A = Matrix.fromBlocks 0 1 1 0 := rfl

theorem orth22 (hR : GlobalPatchedRing.GRep pol θ a t tc) (hp : pol) (γ : Δ) :
    (t γ).toBlocks₂₂ * ((t γ).toBlocks₁₁)ᵀ = a γ • 1 := by
  have e1 := (hR.orth hp).1 γ
  rw [eq_fromBlocks_diagonal hR γ, splitSymmetricForm_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul] at e1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero, Matrix.mul_one,
    Matrix.one_mul, smul_zero, Matrix.fromBlocks_inj] at e1
  exact e1.2.2.1

theorem offDiagonal_blocks_symm (hR : GlobalPatchedRing.GRep pol θ a t tc) (hp : pol) :
    (tc.toBlocks₁₂)ᵀ = tc.toBlocks₁₂ ∧ (tc.toBlocks₂₁)ᵀ = tc.toBlocks₂₁ := by
  have e1 := (hR.orth hp).2
  rw [eq_fromBlocks_antidiagonal hR, splitSymmetricForm_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at e1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero, Matrix.mul_one,
    Matrix.one_mul, Matrix.fromBlocks_inj] at e1
  obtain ⟨hCD, hDC⟩ := cd hR
  constructor
  · calc _ = tc.toBlocks₁₂ * tc.toBlocks₂₁ * (tc.toBlocks₁₂)ᵀ := by rw [hCD, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, e1.2.2.1, Matrix.mul_one]
  · calc _ = tc.toBlocks₂₁ * tc.toBlocks₁₂ * (tc.toBlocks₂₁)ᵀ := by rw [hDC, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, e1.2.1, Matrix.mul_one]

theorem rel (hR : GlobalPatchedRing.GRep pol θ a t tc) (hp : pol) (γ : Δ) :
    (t (θ γ)).toBlocks₁₁ * tc.toBlocks₁₂ * ((t γ).toBlocks₁₁)ᵀ = a γ • tc.toBlocks₁₂ := by
  rw [← toBlocks12_mul_toBlocks22 hR γ, Matrix.mul_assoc, orth22 hR hp γ, Matrix.mul_smul, Matrix.mul_one]

theorem lam {t' : Δ → BlockMatrix₃ m A} {tc' : BlockMatrix₃ m A} (hR : GlobalPatchedRing.GRep pol θ a t tc) (hR' : GlobalPatchedRing.GRep pol θ a t' tc')
    (hp : pol) (g1 : Matrix (Fin m) (Fin m) A) (h1 : ∀ γ, (t' γ).toBlocks₁₁ * g1 = g1 * (t γ).toBlocks₁₁)
    (hc : ∀ Y : Matrix (Fin m) (Fin m) A, (∀ γ, Y * (t' γ).toBlocks₁₁ = (t' γ).toBlocks₁₁ * Y) →
      ∃ z : A, Y = z • 1) :
    ∃ z : A, g1 * tc.toBlocks₁₂ * g1ᵀ * tc'.toBlocks₂₁ = z • 1 ∧
      g1 * tc.toBlocks₁₂ * g1ᵀ = z • tc'.toBlocks₁₂ := by
  obtain ⟨hCD', hDC'⟩ := cd hR'
  set X := g1 * tc.toBlocks₁₂ * g1ᵀ with hX
  have hU : ∀ γ, X * tc'.toBlocks₂₁ * (t' (θ γ)).toBlocks₁₁ = (t' (θ γ)).toBlocks₁₁ * (X * tc'.toBlocks₂₁) := by
    intro γ
    set P := (t' (θ γ)).toBlocks₁₁
    set Q := ((t' γ).toBlocks₁₁)ᵀ
    set Qi := ((t' γ⁻¹).toBlocks₁₁)ᵀ
    have hQ : Q * Qi = 1 := by
      rw [← Matrix.transpose_mul, ← blockRep_toBlocks11_mul hR', inv_mul_cancel, blockRep_toBlocks11_one hR', Matrix.transpose_one]
    have ha : P * X * Q = a γ • X := by
      have : g1ᵀ * Q = ((t γ).toBlocks₁₁)ᵀ * g1ᵀ := by
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h1]
      rw [hX, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P, h1, Matrix.mul_assoc, this]
      rw [show g1 * (t (θ γ)).toBlocks₁₁ * tc.toBlocks₁₂ * (((t γ).toBlocks₁₁)ᵀ * g1ᵀ) =
        g1 * ((t (θ γ)).toBlocks₁₁ * tc.toBlocks₁₂ * ((t γ).toBlocks₁₁)ᵀ) * g1ᵀ by
          simp only [Matrix.mul_assoc]]
      rw [rel hR hp γ, Matrix.mul_smul, Matrix.smul_mul]
    have hb : P * tc'.toBlocks₁₂ * Q = a γ • tc'.toBlocks₁₂ := rel hR' hp γ
    have hPX : P * X = a γ • (X * Qi) := by
      rw [← Matrix.mul_one (P * X), ← hQ, ← Matrix.mul_assoc, ha, Matrix.smul_mul]
    have hDP : tc'.toBlocks₂₁ * P = a γ • (Qi * tc'.toBlocks₂₁) := by
      calc tc'.toBlocks₂₁ * P = tc'.toBlocks₂₁ * (P * tc'.toBlocks₁₂ * Q) * Qi * tc'.toBlocks₂₁ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Qi, hQ, Matrix.one_mul, hCD', Matrix.mul_one]
        _ = _ := by rw [hb, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hDC', Matrix.one_mul]
    rw [Matrix.mul_assoc, hDP, Matrix.mul_smul, ← Matrix.mul_assoc P, hPX, Matrix.smul_mul]
    simp only [hX, Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := hc (X * tc'.toBlocks₂₁) fun γ => by
    have := hU (θ γ); rw [rep_involution_involution hR'] at this; exact this
  refine ⟨z, hz, ?_⟩
  calc X = X * tc'.toBlocks₂₁ * tc'.toBlocks₁₂ := by rw [Matrix.mul_assoc, hDC', Matrix.mul_one]
    _ = _ := by rw [hz, Matrix.smul_mul, Matrix.one_mul]

theorem mem_identityComponent_of_conj_block {t' : Δ → BlockMatrix₃ m A} {tc' : BlockMatrix₃ m A} (hR : GlobalPatchedRing.GRep pol θ a t tc) (hR' : GlobalPatchedRing.GRep pol θ a t' tc')
    (g1 : Matrix (Fin m) (Fin m) A) (hJ : pol → g1 * tc.toBlocks₁₂ * g1ᵀ = tc'.toBlocks₁₂) :
    IsIdentityComponentMultiplierOne pol (gOf tc tc' g1) := by
  refine ⟨rfl, rfl, fun hp => ?_⟩
  obtain ⟨hCD', hDC'⟩ := cd hR'
  obtain ⟨hC, -⟩ := offDiagonal_blocks_symm hR hp
  obtain ⟨-, hD'⟩ := offDiagonal_blocks_symm hR' hp
  have h := hJ hp
  rw [gOf, splitSymmetricForm_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero, Matrix.mul_one,
    Matrix.one_mul, Matrix.transpose_mul, hC, hD']
  congr 1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hCD']
  · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g1, h, hDC']

end FramedDeformation.PolarizedBlockScalar
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.GradedRepDescent

theorem oDvd {l : ℕ} [Fact l.Prime] {a b : Ol l} (ha : (a : Ql l) ≠ 0)
    (h : ‖(b : Ql l)‖ ≤ ‖(a : Ql l)‖) : a ∣ b :=
  ⟨⟨(b : Ql l) / a, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))⟩,
    Subtype.ext (by simp [mul_div_cancel₀ _ ha])⟩

theorem norm_le_one_of_norm_sub_le₃ {l : ℕ} [Fact l.Prime] {x y : Ql l} {ε : ℝ} (hε : ε ≤ 1) (h : ‖x - y‖ ≤ ε) (hy : ‖y‖ ≤ 1) :
    ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h.trans hε) hy)

def lift {l : ℕ} [Fact l.Prime] {ι κ : Type} (X : Matrix ι κ (Ql l)) : Matrix ι κ (Ol l) :=
  Matrix.of fun i j => if h : ‖X i j‖ ≤ 1 then ⟨X i j, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩ else 0

theorem lift_map {l : ℕ} [Fact l.Prime] {ι κ : Type} {X : Matrix ι κ (Ql l)} (h : ∀ i j, ‖X i j‖ ≤ 1) :
    (lift X).map (Ol l).subtype = X := by
  ext i j; simp [lift, h i j]

theorem map_splitSymmetricForm {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) :
    (SplitSymmetricForm m A).map f = SplitSymmetricForm m B := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_map]

theorem map_inj {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f)
    {X Y : Matrix ι ι A} (h : X.map f = Y.map f) : X = Y :=
  Matrix.map_injective hf h

theorem blk_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f)
    {ι κ : Type} {X : Matrix ι κ A} (h : X.map f = 0) : X = 0 := by
  ext i j; have := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.zero_apply] at this
  exact hf (this.trans (map_zero f).symm)

theorem blockRep_of_map_injective {A B Δ : Type} [CommRing A] [CommRing B] [Group Δ] (f : A →+* B)
    (hf : Function.Injective f) {m : ℕ} {pol : Prop} {θ : Δ →* Δ} {a : Δ → A} {t : Δ → BlockMatrix₃ m A}
    {tc : BlockMatrix₃ m A}
    (h : GlobalPatchedRing.GRep pol θ (fun γ => f (a γ)) (fun γ => (t γ).map f) (tc.map f)) : GlobalPatchedRing.GRep pol θ a t tc where
  hom γ γ' := map_inj f hf (by rw [Matrix.map_mul]; exact h.hom γ γ')
  one := map_inj f hf (by rw [Matrix.map_one _ (map_zero f) (map_one f)]; exact h.one)
  ev γ := ⟨blk_zero f hf (h.ev γ).1, blk_zero f hf (h.ev γ).2⟩
  od := ⟨blk_zero f hf h.od.1, blk_zero f hf h.od.2⟩
  sq := map_inj f hf (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)]; exact h.sq)
  cj γ := map_inj f hf (by rw [Matrix.map_mul, Matrix.map_mul]; exact h.cj γ)
  orth hp := ⟨fun γ => map_inj f hf (by
      rw [Matrix.map_mul, Matrix.map_mul, map_splitSymmetricForm, Matrix.transpose_map]
      have h1 : ((a γ) • SplitSymmetricForm m A).map f = f (a γ) • SplitSymmetricForm m B := by
        rw [← map_splitSymmetricForm f m]; ext i j; simp
      rw [h1]; exact (h.orth hp).1 γ),
    map_inj f hf (by
      rw [Matrix.map_mul, Matrix.map_mul, map_splitSymmetricForm, Matrix.transpose_map]; exact (h.orth hp).2)⟩

end FramedDeformation.GradedRepDescent
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.GradedRigidityIntegral
open FramedDeformation.DiagonalAntidiagonalCentralizer FramedDeformation.GradedBlockStructure FramedDeformation.PolarizedBlockScalar

theorem exists_mul_self_eq_of_residue_eq_one {l : ℕ} [Fact l.Prime] (z : Ol l) (hz : residue (Ol l) z = 1) :
    ∃ μ : Ol l, μ * μ = z ∧ residue (Ol l) μ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : Ql l) (by norm_num : 0 < 2)
  have hzn : ‖(z : Ql l)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 z.2
  have hwn : ‖w‖ ≤ 1 := by
    have h2 : ‖w‖ ^ 2 ≤ 1 := by rw [← norm_pow, hw]; exact hzn
    nlinarith [norm_nonneg w]
  let W : Ol l := ⟨w, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 hwn⟩
  have hW : W * W = z := Subtype.ext (by simp [W, ← hw, sq])
  have h0 : residue (Ol l) (W - 1) * residue (Ol l) (W + 1) = 0 := by
    rw [← map_mul, show (W - 1) * (W + 1) = W * W - 1 by ring, hW, map_sub, hz, map_one, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact ⟨W, hW, by rw [map_sub, map_one, sub_eq_zero] at h; exact h⟩
  · refine ⟨-W, by rw [neg_mul_neg, hW], ?_⟩
    rw [map_add, map_one, add_eq_zero_iff_eq_neg] at h
    rw [map_neg, h, neg_neg]

variable {A Δ : Type} [CommRing A] [IsLocalRing A] [Group Δ] {m : ℕ} {pol : Prop} {θ : Δ →* Δ}
  {a : Δ → A} {t t' : Δ → BlockMatrix₃ m A} {tc tc' : BlockMatrix₃ m A}

theorem gOf_res (hR' : GlobalPatchedRing.GRep pol θ a t' tc') (g1 : Matrix (Fin m) (Fin m) A)
    (hg : g1.map (residue A) = 1) (hC : tc.map (residue A) = tc'.map (residue A)) :
    (gOf tc tc' g1).map (residue A) = 1 := by
  have hC12 : (tc.toBlocks₁₂).map (residue A) = (tc'.toBlocks₁₂).map (residue A) :=
    congrArg Matrix.toBlocks₁₂ hC
  have hDC' := (cd hR').2
  rw [gOf, Matrix.fromBlocks_map, Matrix.map_mul, Matrix.map_mul, hg, Matrix.mul_one, hC12, ← Matrix.map_mul,
    hDC']
  simp

theorem exists_intertwiner_map_residue_eq_one (hm : 0 < m) (hR : GlobalPatchedRing.GRep pol θ a t tc) (hR' : GlobalPatchedRing.GRep pol θ a t' tc')
    (g1 : Matrix (Fin m) (Fin m) A) (h1 : ∀ γ, (t' γ).toBlocks₁₁ * g1 = g1 * (t γ).toBlocks₁₁)
    (hc : ∀ Y : Matrix (Fin m) (Fin m) A, (∀ γ, Y * (t' γ).toBlocks₁₁ = (t' γ).toBlocks₁₁ * Y) →
      ∃ z : A, Y = z • 1)
    (hg : g1.map (residue A) = 1) (hC : tc.map (residue A) = tc'.map (residue A))
    (hsq : ∀ z : A, residue A z = 1 → ∃ μ, μ * μ = z ∧ residue A μ = 1) :
    ∃ G : BlockMatrix₃ m A, IsIdentityComponentMultiplierOne pol G ∧ G.map (residue A) = 1 ∧ (∀ γ, t' γ * G = G * t γ) ∧ tc' * G = G * tc := by
  by_cases hp : pol
  · obtain ⟨z, hz1, hz2⟩ := lam hR hR' hp g1 h1 hc
    have hC12 : (tc.toBlocks₁₂).map (residue A) = (tc'.toBlocks₁₂).map (residue A) :=
      congrArg Matrix.toBlocks₁₂ hC
    have hrz : residue A z = 1 := by
      have e : (g1 * tc.toBlocks₁₂ * g1ᵀ * tc'.toBlocks₂₁).map (residue A) =
          (z • (1 : Matrix (Fin m) (Fin m) A)).map (residue A) := by rw [hz1]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hg, hC12, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one, ← Matrix.map_mul, (cd hR').1] at e
      have := congrFun (congrFun e ⟨0, hm⟩) ⟨0, hm⟩
      simpa using this.symm
    obtain ⟨μ, hμ2, hμr⟩ := hsq z hrz
    have hμu : IsUnit μ := by
      by_contra h
      have := (residue_eq_zero_iff μ).2 ((mem_maximalIdeal μ).2 (mem_nonunits_iff.2 h))
      rw [hμr] at this; exact one_ne_zero this
    obtain ⟨μi, hμi⟩ : ∃ μi : A, μi * μ = 1 := ⟨_, hμu.val_inv_mul⟩
    have hμir : residue A μi = 1 := by
      have := congrArg (residue A) hμi; rwa [map_mul, hμr, mul_one, map_one] at this
    have h1' : ∀ γ, (t' γ).toBlocks₁₁ * (μi • g1) = (μi • g1) * (t γ).toBlocks₁₁ := fun γ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, h1]
    have hg' : (μi • g1).map (residue A) = 1 := by
      have : (μi • g1).map (residue A) = residue A μi • g1.map (residue A) := by ext; simp
      rw [this, hg, hμir, one_smul]
    have hk : μi * μi * z = 1 := by rw [← hμ2]; linear_combination (μi * μ + 1) * hμi
    have hJ : (μi • g1) * tc.toBlocks₁₂ * (μi • g1)ᵀ = tc'.toBlocks₁₂ := by
      calc (μi • g1) * tc.toBlocks₁₂ * (μi • g1)ᵀ = (μi * μi) • (g1 * tc.toBlocks₁₂ * g1ᵀ) := by
            rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = _ := by rw [hz2, smul_smul, hk, one_smul]
    exact ⟨gOf tc tc' (μi • g1), mem_identityComponent_of_conj_block hR hR' _ (fun _ => hJ), gOf_res hR' _ hg' hC,
      (gOf_int hR hR' _ h1').1, (gOf_int hR hR' _ h1').2⟩
  · exact ⟨gOf tc tc' g1, mem_identityComponent_of_conj_block hR hR' g1 (fun h => absurd h hp), gOf_res hR' g1 hg hC,
      (gOf_int hR hR' g1 h1).1, (gOf_int hR hR' g1 h1).2⟩

end FramedDeformation.GradedRigidityIntegral
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.GradedRigidityProof
open FramedDeformation.GramCasimirIntertwiner FramedDeformation.GramBasisSelection₂ FramedDeformation.GradedBlockStructure FramedDeformation.GradedRigidityIntegral

theorem blockGroup_rigidity : GlobalPatchedRing.BlockGroupRigidity := by
  intro l _ E m pol Δ _ θ a s sc fd hm hR hsp
  obtain ⟨ϖ, hϖ0, hϖ1, hϖd⟩ := LocalLiftingRing.unif fd
  have hU : Unif ϖ := ⟨hϖ1, hϖd⟩
  obtain ⟨gi, hgi⟩ := basis_of_spans (fun γ => (s γ).toBlocks₁₁) hsp
  obtain ⟨e, q, hq⟩ := dvd_pow hU hgi
  refine ⟨‖(ϖ : Ql l)‖ ^ (e + 2), pow_pos (norm_pos_iff.2 hϖ0) _, ?_⟩
  intro t t' tc tc' hT hT' hN hNc hNc' htr
  have hε1 : ‖(ϖ : Ql l)‖ ^ (e + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hϖ1.le
  obtain ⟨o, ho⟩ : ∃ o : OE E →+* Ol l, ∀ x, ((o x : Ol l) : Ql l) = (x : Ql l) :=
    ⟨Subring.inclusion (T := (Ol l).toSubring) inf_le_right, fun x => rfl⟩
  let f := (Ol l).subtype
  have finj : Function.Injective f := Subtype.coe_injective
  have bnd : ∀ (X : BlockMatrix₃ m (Ql l)) (Y : BlockMatrix₃ m (OE E)), GlobalPatchedRing.Nr (‖(ϖ : Ql l)‖ ^ (e + 2)) X Y →
      ∀ i j, ‖X i j‖ ≤ 1 := fun X Y h i j => GradedRepDescent.norm_le_one_of_norm_sub_le₃ hε1 (h i j) (LocalLiftingRing.nle _)
  let T := fun γ => GradedRepDescent.lift (t γ)
  let T' := fun γ => GradedRepDescent.lift (t' γ)
  let Tc := GradedRepDescent.lift tc
  let Tc' := GradedRepDescent.lift tc'
  have hTm : ∀ γ, (T γ).map f = t γ := fun γ => GradedRepDescent.lift_map (bnd _ _ (hN γ).1)
  have hTm' : ∀ γ, (T' γ).map f = t' γ := fun γ => GradedRepDescent.lift_map (bnd _ _ (hN γ).2)
  have hTcm : Tc.map f = tc := GradedRepDescent.lift_map (bnd _ _ hNc)
  have hTcm' : Tc'.map f = tc' := GradedRepDescent.lift_map (bnd _ _ hNc')
  have ha : (fun γ => f (o (a γ))) = fun γ => (a γ : Ql l) := funext fun γ => ho (a γ)
  have hTO : GlobalPatchedRing.GRep pol θ (fun γ => o (a γ)) T Tc := by
    refine GradedRepDescent.blockRep_of_map_injective f finj ?_
    have ht : (fun γ => (T γ).map f) = t := funext hTm
    rw [ht, hTcm, ha]; exact hT
  have hTO' : GlobalPatchedRing.GRep pol θ (fun γ => o (a γ)) T' Tc' := by
    refine GradedRepDescent.blockRep_of_map_injective f finj ?_
    have ht : (fun γ => (T' γ).map f) = t' := funext hTm'
    rw [ht, hTcm', ha]; exact hT'
  have hx0 : o ϖ ≠ 0 := fun h => hϖ0 (by rw [← ho ϖ, h]; simp)
  have hxm : o ϖ ∈ maximalIdeal (Ol l) := (residue_eq_zero_iff _).1 (LocalLiftingRing.res_iff.2 (by rw [ho]; exact hϖ1))
  have cng : ∀ (X : BlockMatrix₃ m (Ol l)) (Y : BlockMatrix₃ m (OE E)), GlobalPatchedRing.Nr (‖(ϖ : Ql l)‖ ^ (e + 2)) (X.map f) Y →
      ∀ i j, o ϖ ^ (e + 2) ∣ X i j - o (Y i j) := by
    intro X Y h i j
    refine GradedRepDescent.oDvd (by simpa [ho] using pow_ne_zero (e + 2) hϖ0) ?_
    have := h i j
    simpa [f, ho, norm_pow] using this
  have hc1 : ∀ γ, GlobalPatchedRing.Cng (o ϖ ^ (e + 2)) (T γ).toBlocks₁₁ (((s γ).toBlocks₁₁).map o) :=
    fun γ i j => cng (T γ) (s γ) (by rw [hTm]; exact (hN γ).1) (Sum.inl i) (Sum.inl j)
  have hc1' : ∀ γ, GlobalPatchedRing.Cng (o ϖ ^ (e + 2)) (T' γ).toBlocks₁₁ (((s γ).toBlocks₁₁).map o) :=
    fun γ i j => cng (T' γ) (s γ) (by rw [hTm']; exact (hN γ).2) (Sum.inl i) (Sum.inl j)
  have hM1 : GlobalPatchedRing.IsMatrixMonoidHom fun γ => (T γ).toBlocks₁₁ := ⟨blockRep_toBlocks11_mul hTO, blockRep_toBlocks11_one hTO⟩
  have hM1' : GlobalPatchedRing.IsMatrixMonoidHom fun γ => (T' γ).toBlocks₁₁ := ⟨blockRep_toBlocks11_mul hTO', blockRep_toBlocks11_one hTO'⟩
  obtain ⟨-, hint⟩ := LinearRigidityProof.core (s := fun γ => (s γ).toBlocks₁₁) hm gi e q hq (Ol l) o hx0 hxm (e + 2)
    (by omega) (fun γ => (T γ).toBlocks₁₁) (fun γ => (T' γ).toBlocks₁₁) hM1 hM1' hc1 hc1'
  obtain ⟨hcent, -⟩ := LinearRigidityProof.core (s := fun γ => (s γ).toBlocks₁₁) hm gi e q hq (Ol l) o hx0 hxm (e + 2)
    (by omega) (fun γ => (T' γ).toBlocks₁₁) (fun γ => (T γ).toBlocks₁₁) hM1' hM1 hc1' hc1
  have htrO : ∀ γ, ((T γ).toBlocks₁₁).trace = ((T' γ).toBlocks₁₁).trace := fun γ => by
    apply finj
    have h1 : ∀ X : Matrix (Fin m) (Fin m) (Ol l), f X.trace = (X.map f).trace := fun X => by
      simp [Matrix.trace, f]
    have e1 : ((T γ).toBlocks₁₁).map f = (t γ).toBlocks₁₁ := by rw [← hTm γ]; rfl
    have e2 : ((T' γ).toBlocks₁₁).map f = (t' γ).toBlocks₁₁ := by rw [← hTm' γ]; rfl
    rw [h1, h1, e1, e2]; exact htr γ
  obtain ⟨g1, hg1c, hg1⟩ := hint htrO
  have hres : ∀ x : Ol l, o ϖ ∣ x → residue (Ol l) x = 0 := fun x hx => by
    obtain ⟨c, rfl⟩ := hx; exact (residue_eq_zero_iff _).2 (Ideal.mul_mem_right _ _ hxm)
  have hg : g1.map (residue (Ol l)) = 1 := by
    ext i j
    have h2 := hg1c i j
    rw [show e + 2 - (e + 1) = 1 by omega, pow_one] at h2
    have h3 := hres _ h2
    rw [map_sub, sub_eq_zero] at h3
    simp only [Matrix.map_apply]; rw [h3]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hC : Tc.map (residue (Ol l)) = Tc'.map (residue (Ol l)) := by
    ext i j
    have a1 := hres _ (dvd_trans (dvd_pow_self _ (by omega : e + 2 ≠ 0))
      (cng Tc sc (by rw [hTcm]; exact hNc) i j))
    have a2 := hres _ (dvd_trans (dvd_pow_self _ (by omega : e + 2 ≠ 0))
      (cng Tc' sc (by rw [hTcm']; exact hNc') i j))
    rw [map_sub, sub_eq_zero] at a1 a2
    simp only [Matrix.map_apply]; rw [a1, a2]
  obtain ⟨G, hG0, hGr, hGi, hGc⟩ := exists_intertwiner_map_residue_eq_one hm hTO hTO' g1 hg1 hcent hg hC (fun z hz => exists_mul_self_eq_of_residue_eq_one z hz)
  refine ⟨G.map f, ⟨?_, ?_, fun hp => ?_⟩, fun i j => ?_, fun γ => ?_, ?_⟩
  · show (G.toBlocks₁₂).map f = 0; rw [hG0.1]; simp
  · show (G.toBlocks₂₁).map f = 0; rw [hG0.2.1]; simp
  · rw [← Matrix.transpose_map, ← GradedRepDescent.map_splitSymmetricForm f, ← Matrix.map_mul, ← Matrix.map_mul, hG0.2.2 hp]
  · have h1 := congrFun (congrFun hGr i) j
    have h2 : residue (Ol l) (G i j - (1 : BlockMatrix₃ m (Ol l)) i j) = 0 := by
      rw [map_sub, sub_eq_zero]; simp only [Matrix.map_apply] at h1; rw [h1]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have h3 := LocalLiftingRing.res_iff.1 h2
    have h4 : ((G i j - (1 : BlockMatrix₃ m (Ol l)) i j : Ol l) : Ql l) = (G.map f - 1) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h, f]
    rw [← h4]; exact h3
  · rw [← hTm γ, ← hTm' γ, ← Matrix.map_mul, ← Matrix.map_mul, hGi γ]
  · rw [← hTcm, ← hTcm', ← Matrix.map_mul, ← Matrix.map_mul, hGc]

end FramedDeformation.GradedRigidityProof
end
end
section

namespace FramedDeformation.GlobalPatchedRing

theorem generalLinearRigidity_holds : FramedDeformation.LinearRigidityStatement.GeneralLinearRigidity := FramedDeformation.LinearRigidityProof.generalLinear_rigidity

theorem centraliserOverDomain_holds : FramedDeformation.GlobalPatchedRing.CentraliserOverDomain := FramedDeformation.DiagonalAntidiagonalCentralizer.centraliserOverDomain_holds₂

theorem blockGroupRigidity_holds : FramedDeformation.GlobalPatchedRing.BlockGroupRigidity := FramedDeformation.GradedRigidityProof.blockGroup_rigidity

end FramedDeformation.GlobalPatchedRing

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationReconstruction
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.SquareZeroExtension₂ FramedDeformation.SelmerCoordinateBasis FramedDeformation.DerivationVanishingOnPowers FramedDeformation.FramingDerivationCoordinates FramedDeformation.DerivationBlockMatrices FramedDeformation.SelmerCoordinateLinearForm

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}

def HasSelmerLinearForm (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m R.R) (α : FramedPlace D.F D.T → BlockMatrix₃ m R.R) (η : Fin q → Fin k → R.R)
    (f : D.R₀.R →ₐ[OE E] R.R) (x : R.R →ₐ[OE E] Λ.R) (rt : G → BlockMatrix₃ m Λ.R) (y : R.R) : Prop :=
  ∃ w : SelmerCoordinateIndex D q k →₀ Λ.R, ∀ (Dm : Type) [AddCommGroup Dm] [Module Λ.R Dm] (σ : R.R → Dm),
    σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm → σ y = evalFinsupp w (selmerCoordinates D r α η rt σ)

theorem adj (H : Hyp n D ex Q R Λ r α η f x rt) :
    ∀ y ∈ Algebra.adjoin (OE E) (FramedLiftCoords D r α η), HasSelmerLinearForm D r α η f x rt y := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨g, hg, i, j, rfl⟩ | ⟨v, i, j, rfl⟩ | ⟨i, b, rfl⟩
    · exact ⟨_, fun Dm _ _ σ hσ => sig_r_form H hσ hg i j⟩
    · exact ⟨_, fun Dm _ _ σ hσ => sig_alpha H hσ v i j⟩
    · refine ⟨Finsupp.single (Sum.inr (Sum.inr (i, b))) 1, fun Dm _ _ σ hσ => ?_⟩
      rw [evalFinsupp_single_left, one_smul]
      simp only [selmerCoordinates, cf, evalFinsupp_single_left, one_smul]
  | algebraMap c => exact ⟨0, fun Dm _ _ σ hσ => by rw [sig_alg hσ, evf_zero_left]⟩
  | add a b _ _ ha hb =>
    obtain ⟨w1, h1⟩ := ha
    obtain ⟨w2, h2⟩ := hb
    exact ⟨w1 + w2, fun Dm _ _ σ hσ => by rw [hσ.1, h1 Dm σ hσ, h2 Dm σ hσ, evalFinsupp_add_left]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨w1, h1⟩ := ha
    obtain ⟨w2, h2⟩ := hb
    refine ⟨x a • w2 + x b • w1, fun Dm _ _ σ hσ => ?_⟩
    rw [hσ.2.1, h1 Dm σ hσ, h2 Dm σ hσ, evalFinsupp_add_left, evalFinsupp_smul_left, evalFinsupp_smul_left]
    rfl

theorem rec_holds : Rec := by
  intro l _ E m q k n D ex Q R Λ r α η f x rt H
  have := H.fin
  obtain ⟨K, hK⟩ := kill (R := R) x
  have hex : ∀ a, HasSelmerLinearForm D r α η f x rt a := fun a => by
    obtain ⟨z, hz, hd⟩ := H.gen a K
    obtain ⟨w, hw⟩ := adj H z hz
    refine ⟨w, fun Dm _ _ σ hσ => ?_⟩
    have h0 : σ (a - z) = 0 := hK (f : D.R₀.R →+* R.R) hσ _ hd
    have hs : σ a = σ (a - z) + σ z := by rw [← hσ.1, sub_add_cancel]
    rw [hs, h0, zero_add, hw Dm σ hσ]
  choose u hu using hex
  exact ⟨u, fun Dm _ _ σ hσ a => hu a Dm σ hσ⟩

end FramedDeformation.DerivationReconstruction
end
end
