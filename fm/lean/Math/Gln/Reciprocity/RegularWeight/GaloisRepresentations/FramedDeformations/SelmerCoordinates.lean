import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.MatrixDerivatives
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.SquareZeroExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.DualNumbers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Representability
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.SelmerCoordContinuity
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.ModuleMatrixAction FramedDeformation.MatrixDerivationEvaluation FramedDeformation.DerivationCocycle

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

theorem kill_pow (hd : IsDer (x : R.R →+* Λ.R) σ) (N : ℕ) :
    ∀ y ∈ maximalIdeal R.R ^ (N + 1), σ y ∈ (maximalIdeal Λ.R ^ N) • (⊤ : Submodule Λ.R Dm) := by
  induction N with
  | zero =>
    intro y _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ N ih =>
    intro y hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun u v hu hv => ?_)
    · rw [hd.mul]
      refine add_mem ?_ ?_
      · rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul (LocalLiftingRing.A.map_max x ha) (ih b hb)
      · have hm : Ideal.map (x : R.R →+* Λ.R) (maximalIdeal R.R) ≤ maximalIdeal Λ.R :=
          Ideal.map_le_iff_le_comap.mpr fun c hc => Ideal.mem_comap.mpr (LocalLiftingRing.A.map_max x hc)
        have hb' : (x : R.R →+* Λ.R) b ∈ maximalIdeal Λ.R ^ (N + 1) :=
          Ideal.pow_right_mono hm (N + 1)
            (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hb)
        exact Submodule.smul_mem_smul hb' Submodule.mem_top
    · rw [hd.add]
      exact add_mem hu hv

theorem kill (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) :
    ∃ K, ∀ y ∈ maximalIdeal R.R ^ K, σ y = 0 := by
  have := H.fin
  obtain ⟨e, he⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Λ.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at he
  refine ⟨e + 1, fun y hy => ?_⟩
  have h := kill_pow (Dm := Dm) (der hσ) e y hy
  rw [he, Submodule.zero_eq_bot, Submodule.bot_smul] at h
  exact (Submodule.mem_bot _).mp h

theorem cont_X (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.F, g ∈ Gal N → DerivationCocycle₂ r x σ g = 0 := by
  obtain ⟨K, hK⟩ := kill H hσ
  obtain ⟨N, hN, hc⟩ := H.glb.1.lift.cont K
  refine ⟨N, hN, fun g hg hgN => ?_⟩
  have hd := der hσ
  have h0 : (r g).map σ = 0 := by
    ext i j
    have e : r g i j = (r g - 1) i j + (1 : BlockMatrix₃ m R.R) i j := by simp
    rw [Matrix.map_apply, e, hd.add, hK _ (hc g hg hgN i j), zero_add]
    exact congrFun (congrFun (der_mat_one hd) i) j
  simp [DerivationCocycle₂, h0, rmul_zero]

theorem unr_X (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    (P : Ideal Zb) (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out D.F D.T P) (hQ : ∀ i, ¬ Same D.F (Q.P i) P) {g : G}
    (hg : g ∈ Gal D.F) (hI : g ∈ Ine P) : DerivationCocycle₂ r x σ g = 0 := by
  have h1 : r g = 1 := H.glb.1.unr P hP hO hQ g (Subgroup.mem_inf.mpr ⟨hI, hg⟩)
  simp [DerivationCocycle₂, h1, der_mat_one (der hσ), rmul_zero]

end FramedDeformation.SelmerCoordContinuity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.SelmerCoordTaylorWiles
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.DerivationSelmerStatements FramedDeformation.ModuleMatrixAction FramedDeformation.MatrixDerivationEvaluation FramedDeformation.DerivationCocycle

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R}
  {Dm : Type} [AddCommGroup Dm] [Module Λ.R Dm] {σ : R.R → Dm}

theorem tw_X (H : Hyp n D ex Q R Λ r α η f x rt) (hσ : σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm)
    (i : Fin q) (j : Omg m D.pol) :
    blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ (Q.τ i)) j = ∑ b, eW D.pol ex rt (Q.φ i) b j • σ (η i b) := by
  have hd := der hσ
  have hG := ghR H
  have hX := ghX H
  obtain ⟨hI, hF⟩ := Subgroup.mem_inf.mp (H.primesAdmissible.tame i).1
  have hL : Q.τ i ∈ Gal D.L :=
    (Subgroup.mem_inf.mp (H.primesAdmissible.split i (Subgroup.mem_inf.mpr ⟨CharactersWithLocalConditions.Ine_le_Dec _ hI, hF⟩))).1
  have hφ : Q.φ i ∈ Gal D.F := (H.primesAdmissible.frob i).1
  have tw := H.glb.1.tw i
  have z12 : ∀ a s, r (Q.τ i) (Sum.inl a) (Sum.inr s) = 0 := apply_inl_inr_eq_zero (hG.ev _ hF hL).1
  have z21 : ∀ a s, r (Q.τ i) (Sum.inr a) (Sum.inl s) = 0 := apply_inr_inl_eq_zero (hG.ev _ hF hL).2
  have htx : ∀ a s, x (r (Q.τ i) (Sum.inl a) (Sum.inl s)) = if a = s then 1 else 0 := by
    intro a s
    rw [show r (Q.τ i) (Sum.inl a) (Sum.inl s) = (r (Q.τ i)).toBlocks₁₁ a s from rfl, tw.1]
    simp [Matrix.one_apply, Matrix.sum_apply, H.hη, apply_ite x]
  have u : (r (Q.τ i)).map x * (r (Q.τ i)⁻¹).map x = 1 := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.mul_inv' hX hF
  have hinv : ∀ a c, x (r (Q.τ i)⁻¹ (Sum.inl a) (Sum.inl c)) = if a = c then 1 else 0 := by
    intro a c
    have e := congrFun (congrFun u (Sum.inl a)) (Sum.inl c)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, htx, z12, Matrix.one_apply] using e
  have hσt : ∀ a c, σ (r (Q.τ i) (Sum.inl a) (Sum.inl c)) =
      ∑ b, x (((r (Q.φ i)).toBlocks₁₁ ^ ex b) a c) • σ (η i b) := by
    intro a c
    rw [show r (Q.τ i) (Sum.inl a) (Sum.inl c) = (r (Q.τ i)).toBlocks₁₁ a c from rfl, tw.1]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hd.add, der_sum hd]
    have h1 : σ ((1 : Matrix (Fin m) (Fin m) R.R) a c) = 0 := by
      by_cases e : a = c <;> simp [Matrix.one_apply, e, der_one hd, der_zero hd]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hd.mul]
    simp [H.hη]
  have hpow : ∀ b a c, x (((r (Q.φ i)).toBlocks₁₁ ^ ex b) a c) = (((rt (Q.φ i)).toBlocks₁₁ ^ ex b) a c) := by
    intro b a c
    rw [← H.hr _ hφ, show ((r (Q.φ i)).map x).toBlocks₁₁ = (r (Q.φ i)).toBlocks₁₁.map x from rfl]
    have := congrFun (congrFun (map_pow (x : R.R →+* Λ.R).mapMatrix ((r (Q.φ i)).toBlocks₁₁) (ex b)) a) c
    simpa [RingHom.mapMatrix_apply] using this
  obtain ⟨⟨bj, a, c⟩, hj⟩ := j
  cases bj
  · have hp : ¬ D.pol := fun h => by simpa using hj h
    have z22 : ∀ a s, r (Q.τ i) (Sum.inr a) (Sum.inr s) = (1 : Matrix (Fin m) (Fin m) R.R) a s :=
      fun a s => congrFun (congrFun (tw.2 hp) a) s
    simp [blockCoordinate₂, eW, lie, hp, DerivationCocycle₂, rmul, Fintype.sum_sum_type, z21, z22, Matrix.one_apply, apply_ite σ,
      der_one hd, der_zero hd]
  · simp [blockCoordinate₂, eW, lie, DerivationCocycle₂, rmul, Fintype.sum_sum_type, z12, der_zero hd, hinv, hσt, hpow]

end FramedDeformation.SelmerCoordTaylorWiles
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.DerivationSelmerStatements
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄ FramedDeformation.ModuleMatrixAction FramedDeformation.MatrixDerivationEvaluation FramedDeformation.DerivationCocycle FramedDeformation.DerivationFraming FramedDeformation.SelmerCoordContinuity FramedDeformation.SelmerCoordTaylorWiles

theorem selOf_holds : SelOf := by
  intro l _ E m q k n D ex Q R Λ r α η f x rt H Dm _ _ σ hσ
  have e : (fun (g : Gal D.F) i => selmerCoordinates D r α η rt σ (Sum.inl (g, i))) =
      fun g : Gal D.F => blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ (g : G)) :=
    funext fun g => funext fun i => coords_inl H g i
  have e' : ∀ g : Gal D.F, (fun i => selmerCoordinates D r α η rt σ (Sum.inl (g, i))) = blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ (g : G)) :=
    fun g => funext fun i => coords_inl H g i
  have ef : ∀ v, (fun i => selmerCoordinates D r α η rt σ (Sum.inr (Sum.inl (v, i)))) = blockCoordinate₂ D.pol ((α v).map σ) :=
    fun v => funext fun i => selmerCoordinates_framing v i
  refine ⟨?_, fun v g hgv => ?_, fun i g hg j => ?_⟩
  · rw [e]
    refine ⟨fun g h => ?_, ?_, ?_⟩
    · show blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ ((g * h : Gal D.F) : G)) =
        blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ g) + act (adW D.pol rt g) (blockCoordinate₂ D.pol (DerivationCocycle₂ r x σ h))
      rw [Subgroup.coe_mul, derivationCocycle_mul H hσ g.2 h.2, lieCoord_add_module, adjointMatrix_eq_adjointMatrix_map H g.2,
        act_conj (fun g => (r g).map x) _ _ (derivationCocycle_mem_lieAlgebra H hσ h.2)]
    · obtain ⟨N, hN, hc⟩ := cont_X H hσ
      exact ⟨N, hN, fun g hg => by simp only [hc g g.2 hg, lieCoord_zero]⟩
    · intro P hP hO hQ g hI
      simp only [unr_X H hσ P hP hO hQ g.2 hI, lieCoord_zero]
  · rw [e' g, ef v, adjointMatrix_eq_adjointMatrix_map H g.2, act_conj (fun g => (r g).map x) _ _ (derivation_framing_mem_lieAlgebra H hσ v), frm_X H hσ v g.2 hgv,
      lieCoord_sub]
  · rw [coords_inl H g j]
    simp only [selmerCoordinates_inr_inr]
    rw [hg, tw_X H hσ i j]

end FramedDeformation.DerivationSelmerStatements

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DualNumberMatrixArith
open FramedDeformation.GlobalPatchedRing

theorem dual_mul {M : Type} [Ring M] (e a b c r s : M) (he : ∀ y, e * y = y * e) (h2 : e * e = 0)
    (hc : r * b = c * r) : (1 + e * a) * r * ((1 + e * b) * s) = (1 + e * (a + c)) * (r * s) := by
  have k1 : r * (1 + e * b) = (1 + e * c) * r := by
    rw [mul_add, mul_one, add_mul, one_mul, ← mul_assoc, ← he r, mul_assoc, hc, mul_assoc]
  have k0 : e * a * (e * c) = 0 := by
    rw [mul_assoc, ← mul_assoc a, ← he a, mul_assoc, ← mul_assoc e e, h2, zero_mul]
  have k2 : (1 + e * a) * (1 + e * c) = 1 + e * (a + c) := by
    rw [mul_add, mul_one, add_mul, one_mul, k0, add_zero, mul_add]; abel
  calc (1 + e * a) * r * ((1 + e * b) * s) = (1 + e * a) * (r * (1 + e * b)) * s := by
        simp only [mul_assoc]
    _ = (1 + e * (a + c)) * (r * s) := by rw [k1, ← mul_assoc, k2, mul_assoc]

section
variable {m : ℕ} {A : Type} [CommRing A] {pol : Prop}

theorem smul_one_mul' (ε : A) (Y : BlockMatrix₃ m A) : ε • Y = (ε • (1 : BlockMatrix₃ m A)) * Y := by
  rw [smul_mul_assoc, one_mul]
theorem central (ε : A) (Y : BlockMatrix₃ m A) : (ε • (1 : BlockMatrix₃ m A)) * Y = Y * (ε • (1 : BlockMatrix₃ m A)) := by
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem sq_zero {ε : A} (h : ε * ε = 0) : (ε • (1 : BlockMatrix₃ m A)) * (ε • (1 : BlockMatrix₃ m A)) = 0 := by
  rw [smul_mul_assoc, one_mul, smul_smul, h, zero_smul]

theorem dual_mul' {ε : A} (h : ε * ε = 0) (a b c r s : BlockMatrix₃ m A) (hc : r * b = c * r) :
    (1 + ε • a) * r * ((1 + ε • b) * s) = (1 + ε • (a + c)) * (r * s) := by
  rw [smul_one_mul' ε a, smul_one_mul' ε b, smul_one_mul' ε (a + c)]
  exact dual_mul _ a b c r s (central ε) (sq_zero h) hc

theorem orth_one {ε : A} (h : ε * ε = 0) (X : BlockMatrix₃ m A) (hX : X * SplitSymmetricForm m A + SplitSymmetricForm m A * Xᵀ = 0) :
    (1 + ε • X) * SplitSymmetricForm m A * (1 + ε • X)ᵀ = SplitSymmetricForm m A := by
  have : (1 + ε • X) * SplitSymmetricForm m A * (1 + ε • X)ᵀ =
      SplitSymmetricForm m A + ε • (X * SplitSymmetricForm m A + SplitSymmetricForm m A * Xᵀ) + (ε * ε) • (X * SplitSymmetricForm m A * Xᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    abel
  rw [this, hX, h]; simp

theorem lieCoord_add (X Y : BlockMatrix₃ m A) : blockCoordinate₂ pol (X + Y) = blockCoordinate₂ pol X + blockCoordinate₂ pol Y := by
  funext x; simp only [blockCoordinate₂, Pi.add_apply]; split_ifs <;> rfl

theorem bridge {Y : BlockMatrix₃ m A} (h : FramedDeformation.DerivationSelmerStatements.InAdjointTensorModule pol Y) : AdjointLieAlgebra.InAdjointLieAlgebra pol Y := by
  have e : Y = Matrix.fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y]
    rw [h.1, h.2.1]
  rw [e]
  exact AdjointLieAlgebra.inAdjointLieAlgebra_fromBlocks _ _ fun hp => by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.toBlocks₁₁, h.2.2 hp i j]

theorem add_mem_lieAlgebra {X Y : BlockMatrix₃ m A} (hX : AdjointLieAlgebra.InAdjointLieAlgebra pol X) (hY : AdjointLieAlgebra.InAdjointLieAlgebra pol Y) : AdjointLieAlgebra.InAdjointLieAlgebra pol (X + Y) := by
  refine ⟨?_, ?_, fun hp => ?_⟩
  · ext i j
    have a1 := congrFun (congrFun hX.1 i) j; have a2 := congrFun (congrFun hY.1 i) j
    simp_all [Matrix.toBlocks₁₂]
  · ext i j
    have a1 := congrFun (congrFun hX.2.1 i) j; have a2 := congrFun (congrFun hY.2.1 i) j
    simp_all [Matrix.toBlocks₂₁]
  · rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      show X * SplitSymmetricForm m A + Y * SplitSymmetricForm m A + (SplitSymmetricForm m A * Xᵀ + SplitSymmetricForm m A * Yᵀ) =
        (X * SplitSymmetricForm m A + SplitSymmetricForm m A * Xᵀ) + (Y * SplitSymmetricForm m A + SplitSymmetricForm m A * Yᵀ) by abel, hX.2.2 hp, hY.2.2 hp, add_zero]

end
end FramedDeformation.DualNumberMatrixArith
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DualNumberContinuousLift
open FramedDeformation.GlobalPatchedRing FramedDeformation.DualNumberMatrixArith

section
variable {m : ℕ} {A : Type} [CommRing A]

theorem mul_diag (Y Z : BlockMatrix₃ m A) (hY : Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0)
    (hZ : Z.toBlocks₁₂ = 0 ∧ Z.toBlocks₂₁ = 0) : (Y * Z).toBlocks₁₂ = 0 ∧ (Y * Z).toBlocks₂₁ = 0 := by
  rw [← Matrix.fromBlocks_toBlocks Y, ← Matrix.fromBlocks_toBlocks Z, hY.1, hY.2, hZ.1, hZ.2]
  simp [Matrix.fromBlocks_multiply]
theorem mul_anti (Y Z : BlockMatrix₃ m A) (hY : Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0)
    (hZ : Z.toBlocks₁₁ = 0 ∧ Z.toBlocks₂₂ = 0) : (Y * Z).toBlocks₁₁ = 0 ∧ (Y * Z).toBlocks₂₂ = 0 := by
  rw [← Matrix.fromBlocks_toBlocks Y, ← Matrix.fromBlocks_toBlocks Z, hY.1, hY.2, hZ.1, hZ.2]
  simp [Matrix.fromBlocks_multiply]
theorem one_add_diag (ε : A) (Y : BlockMatrix₃ m A) (hY : Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0) :
    (1 + ε • Y).toBlocks₁₂ = 0 ∧ (1 + ε • Y).toBlocks₂₁ = 0 := by
  constructor <;> ext i j
  · have := congrFun (congrFun hY.1 i) j
    simp [Matrix.toBlocks₁₂, Matrix.one_apply] at this ⊢; simp [this]
  · have := congrFun (congrFun hY.2 i) j
    simp [Matrix.toBlocks₂₁, Matrix.one_apply] at this ⊢; simp [this]

theorem pow_eps {M : Type} [Ring M] [Module A M] [IsScalarTower A M M] [SMulCommClass A M M] {ε : A}
    (h : ε * ε = 0) (P N : M) (e : ℕ) : ε • (P + ε • N) ^ e = ε • P ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, ← smul_mul_assoc, ih, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      smul_smul, h, zero_smul, add_zero]
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem isContinuousLift_congr {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {A : CompleteNoetherianLocalAlgebra E}
    {r r' : G → BlockMatrix₃ m A.R} (h : IsContinuousLift pol L a r₀ H A r) (e : ∀ g ∈ H, r g = r' g) : IsContinuousLift pol L a r₀ H A r' := by
  refine ⟨⟨fun x hx y hy => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩, fun K => ?_,
    fun g hg i j => ?_⟩
  · rw [← e _ (mul_mem hx hy), ← e x hx, ← e y hy]; exact h.gh.hom x hx y hy
  · rw [← e 1 (one_mem _)]; exact h.gh.one
  · rw [← e g hg]; exact h.gh.ev g hg hL
  · rw [← e g hg]; exact h.gh.od g hg hL
  · rw [← e g hg]; exact h.gh.orth hp g hg
  · obtain ⟨N, hN, H1⟩ := h.cont K
    exact ⟨N, hN, fun g hg hgN => by rw [← e g hg]; exact H1 g hg hgN⟩
  · rw [← e g hg]; exact h.red g hg i j

theorem gal_sup' (N1 N2 : Fld) : Gal (N1 ⊔ N2) = Gal N1 ⊓ Gal N2 := IntermediateField.fixingSubgroup_sup

theorem isContinuousLift_one_add_smul_mul {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {A : CompleteNoetherianLocalAlgebra E}
    {Rm : G → BlockMatrix₃ m A.R} (hR : IsContinuousLift pol L a r₀ H A Rm) {ε : A.R} (h2 : ε * ε = 0)
    (hm : ε ∈ maximalIdeal A.R) (X : G → BlockMatrix₃ m A.R) (hX : ∀ g ∈ H, AdjointLieAlgebra.InAdjointLieAlgebra pol (X g))
    (hc : ∀ g ∈ H, ∀ h ∈ H, X (g * h) = X g + Rm g * X h * Rm g⁻¹)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → X g = 0) :
    IsContinuousLift pol L a r₀ H A (fun g => (1 + ε • X g) * Rm g) := by
  refine ⟨⟨fun g hg h hh => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩, fun K => ?_,
    fun g hg i j => ?_⟩
  · have u : Rm g⁻¹ * Rm g = 1 := by simpa using AdjointLieAlgebra.mul_inv' hR.gh (inv_mem hg)
    have hcm : Rm g * X h = Rm g * X h * Rm g⁻¹ * Rm g := by rw [Matrix.mul_assoc _ (Rm g⁻¹), u, Matrix.mul_one]
    show (1 + ε • X (g * h)) * Rm (g * h) = (1 + ε • X g) * Rm g * ((1 + ε • X h) * Rm h)
    rw [dual_mul' h2 _ _ _ _ _ hcm, hc g hg h hh, hR.gh.hom g hg h hh]
  · have h1 := hc 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one, inv_one, hR.gh.one, Matrix.one_mul] at h1
    have h0 : X 1 = 0 := by simpa using h1
    show (1 + ε • X 1) * Rm 1 = 1
    rw [h0, hR.gh.one]; simp
  · exact mul_diag _ _ (one_add_diag ε _ ⟨(hX g hg).1, (hX g hg).2.1⟩) (hR.gh.ev g hg hL)
  · exact mul_anti _ _ (one_add_diag ε _ ⟨(hX g hg).1, (hX g hg).2.1⟩) (hR.gh.od g hg hL)
  · show (1 + ε • X g) * Rm g * SplitSymmetricForm m A.R * ((1 + ε • X g) * Rm g)ᵀ = _
    rw [Matrix.transpose_mul, show (1 + ε • X g) * Rm g * SplitSymmetricForm m A.R * ((Rm g)ᵀ * (1 + ε • X g)ᵀ) =
      (1 + ε • X g) * (Rm g * SplitSymmetricForm m A.R * (Rm g)ᵀ) * (1 + ε • X g)ᵀ by simp only [Matrix.mul_assoc],
      hR.gh.orth hp g hg, Matrix.mul_smul, Matrix.smul_mul, orth_one h2 _ ((hX g hg).2.2 hp)]
  · obtain ⟨N1, f1, h1⟩ := hR.cont K
    obtain ⟨N2, f2, h2'⟩ := hN
    refine ⟨N1 ⊔ N2, IntermediateField.finiteDimensional_sup N1 N2, fun g hg hgN i j => ?_⟩
    rw [gal_sup'] at hgN
    show ((1 + ε • X g) * Rm g - 1) i j ∈ _
    rw [h2' g hg hgN.2, smul_zero, add_zero, Matrix.one_mul]
    exact h1 g hg hgN.1 i j
  · show ((1 + ε • X g) * Rm g) i j - _ ∈ _
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_sub_right_comm]
    exact Ideal.add_mem _ (hR.red g hg i j) (Ideal.mul_mem_right _ _ hm)

end FramedDeformation.DualNumberContinuousLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DualNumberCocycle
open FramedDeformation.GlobalPatchedRing FramedDeformation.DerivationSelmerStatements FramedDeformation.DualNumberMatrixArith

section
variable {m : ℕ} {A B : Type} [CommRing A] [CommRing B] {pol : Prop}

theorem map_mem_lieAlgebra {Y : BlockMatrix₃ m A} (h : FramedDeformation.DerivationSelmerStatements.InAdjointTensorModule pol Y) (f : A →+* B) : FramedDeformation.DerivationSelmerStatements.InAdjointTensorModule pol (Y.map f) := by
  refine ⟨?_, ?_, fun hp i k => by simp [h.2.2 hp i k]⟩
  · ext i k; simpa [Matrix.toBlocks₁₂] using congrArg f (congrFun (congrFun h.1 i) k)
  · ext i k; simpa [Matrix.toBlocks₂₁] using congrArg f (congrFun (congrFun h.2.1 i) k)

theorem lieMatrixOfCoords_zero : lieMatrixOfCoords pol A (0 : Omg m pol → A) = 0 := by
  ext a b; simp [lieMatrixOfCoords]

theorem toBlocks11_map_ringHom (Z : BlockMatrix₃ m A) (f : A →+* B) : (Z.map f).toBlocks₁₁ = Z.toBlocks₁₁.map f := rfl
theorem toBlocks22_map_ringHom (Z : BlockMatrix₃ m A) (f : A →+* B) : (Z.map f).toBlocks₂₂ = Z.toBlocks₂₂.map f := rfl

theorem toBlocks11_one_add_smul_mul (ε : A) (Y Z : BlockMatrix₃ m A) (hY : Y.toBlocks₁₂ = 0) :
    ((1 + ε • Y) * Z).toBlocks₁₁ = Z.toBlocks₁₁ + ε • (Y.toBlocks₁₁ * Z.toBlocks₁₁) := by
  ext a b
  simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  have h0 : ∀ c, Y (Sum.inl a) (Sum.inr c) = 0 := fun c => by
    simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hY a) c
  simp [h0, Matrix.one_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem toBlocks22_one_add_smul_mul (ε : A) (Y Z : BlockMatrix₃ m A) (hY : Y.toBlocks₂₁ = 0) :
    ((1 + ε • Y) * Z).toBlocks₂₂ = Z.toBlocks₂₂ + ε • (Y.toBlocks₂₂ * Z.toBlocks₂₂) := by
  ext a b
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  have h0 : ∀ c, Y (Sum.inr a) (Sum.inl c) = 0 := fun c => by
    simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hY a) c
  simp [h0, Matrix.one_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem toBlocks11_map_sum_lie {k : ℕ} (c : Fin k → A) (M : Fin k → Matrix (Fin m) (Fin m) A) (f : A →+* B) :
    ((∑ b, c b • lie pol (M b)).map f).toBlocks₁₁ = ∑ b, f (c b) • (M b).map f := by
  ext u v; simp [Matrix.toBlocks₁₁, lie, Matrix.sum_apply]

theorem toBlocks22_map_sum_lie_eq_zero (hp : ¬ pol) {k : ℕ} (c : Fin k → A) (M : Fin k → Matrix (Fin m) (Fin m) A) (f : A →+* B) :
    ((∑ b, c b • lie pol (M b)).map f).toBlocks₂₂ = 0 := by
  ext u v; simp [Matrix.toBlocks₂₂, lie, Matrix.sum_apply, hp]

theorem map_tw {k : ℕ} (f : A →+* B) (M0 : BlockMatrix₃ m A) (Φ : Fin k → Matrix (Fin m) (Fin m) A) (η : Fin k → A)
    (hη : ∀ b, f (η b) = 0) (h : M0.toBlocks₁₁ = 1 + ∑ b, η b • Φ b) : (M0.map f).toBlocks₁₁ = 1 := by
  rw [toBlocks11_map_ringHom, h]; ext u v; simp [Matrix.sum_apply, hη, Matrix.one_apply, apply_ite f]

theorem toBlocks22_map_eq_one (f : A →+* B) (M0 : BlockMatrix₃ m A) (h : M0.toBlocks₂₂ = 1) : (M0.map f).toBlocks₂₂ = 1 := by
  rw [toBlocks22_map_ringHom, h]; exact Matrix.map_one _ (map_zero f) (map_one f)
end

section
variable {m : ℕ} {Λ : Type} [CommRing Λ] {pol : Prop}

def xM (pol : Prop) (Λ : Type) [CommRing Λ] {H : Subgroup G} (s : H → Omg m pol → Λ) (g : G) : BlockMatrix₃ m Λ :=
  if h : g ∈ H then lieMatrixOfCoords pol Λ (s ⟨g, h⟩) else 0

theorem inW_xM_and_crd_xM (hW : LieAlgebraBasisCoordinates) {H : Subgroup G} (s : H → Omg m pol → Λ) {g : G} (hg : g ∈ H) :
    InAdjointTensorModule pol (xM pol Λ s g) ∧ blockCoordinate₂ pol (xM pol Λ s g) = s ⟨g, hg⟩ := by
  rw [xM, dif_pos hg]; exact (hW m pol Λ Λ).2 _

theorem xM_cocycle (hW : LieAlgebraBasisCoordinates) {L : Fld} {H : Subgroup G} {a : G → Λ} {rt : G → BlockMatrix₃ m Λ}
    (hG : IsBlockInducedHom pol L H a rt) (s : H → Omg m pol → Λ)
    (hs : ∀ g h : H, s (g * h) = s g + act (adW pol rt g) (s h)) :
    ∀ g ∈ H, ∀ h ∈ H, xM pol Λ s (g * h) = xM pol Λ s g + rt g * xM pol Λ s h * rt g⁻¹ := by
  intro g hg h hh
  have c1 := inW_xM_and_crd_xM hW s (mul_mem hg hh)
  have c2 := inW_xM_and_crd_xM hW s hg
  have c3 := inW_xM_and_crd_xM hW s hh
  apply AdjointLieAlgebra.lieCoord_inj (bridge c1.1) (add_mem_lieAlgebra (bridge c2.1) (AdjointLieAlgebra.inAdjointLieAlgebra_conj hG hg (bridge c3.1)))
  rw [lieCoord_add, ← AdjointLieAlgebra.adjointMatrix_mulVec_lieCoord g (bridge c3.1), c1.2, c2.2, c3.2]
  rw [show (⟨g * h, mul_mem hg hh⟩ : H) = ⟨g, hg⟩ * ⟨h, hh⟩ from rfl, hs]
  funext y; simp [act, Matrix.mulVec, dotProduct]

theorem xM_eq_sum_smul_lie (hW : LieAlgebraBasisCoordinates) {H : Subgroup G} (s : H → Omg m pol → Λ) {τ : G} (hτ : τ ∈ H) {k : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin m) Λ) (c : Fin k → Λ)
    (h : ∀ j, s ⟨τ, hτ⟩ j = ∑ b, blockCoordinate₂ pol (lie pol (M b)) j • c b) :
    xM pol Λ s τ = ∑ b, c b • lie pol (M b) := by
  have c1 := inW_xM_and_crd_xM hW s hτ
  apply AdjointLieAlgebra.lieCoord_inj (bridge c1.1) (AdjointLieAlgebra.inAdjointLieAlgebra_sum_smul _ _ _ fun b => AdjointLieAlgebra.inAdjointLieAlgebra_lie _)
  funext j; rw [c1.2, h, AdjointLieAlgebra.lieCoord_sum_smul]; simp [mul_comm]
end

end FramedDeformation.DualNumberCocycle
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DualNumberFramedLift
open FramedDeformation.GlobalPatchedRing FramedDeformation.DerivationSelmerStatements FramedDeformation.DualNumberMatrixArith FramedDeformation.DualNumberContinuousLift FramedDeformation.DualNumberCocycle

theorem eps_max {E' : Type} [CommRing E'] [IsLocalRing E'] {ε : E'} (h : ε * ε = 0) : ε ∈ maximalIdeal E' := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.mul hu
  rw [h] at this
  exact not_isUnit_zero this

theorem selmerClassGivesDualLift_of (hW : LieAlgebraBasisCoordinates) : SelmerClassGivesDualLift := by
  intro l _ E m q k n D ex Q R Λ r α η f x rt H A j p ε hd σ' hσ
  have h2 : ε * ε = 0 := hd.sq
  have hm : ε ∈ maximalIdeal A.R := eps_max h2
  have hLΛ : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ rt :=
    isContinuousLift_congr (PowerSeriesUniversalProperty₃.isContinuousLift_map H.glb.1.lift x) fun g hg => H.hr g hg
  have hLA := PowerSeriesUniversalProperty₃.isContinuousLift_map hLΛ j
  let jr : Λ.R →+* A.R := j
  let s : Gal D.F → Omg m D.pol → Λ.R := fun g y => σ' (Sum.inl (g, y))
  let X : G → BlockMatrix₃ m A.R := fun g => (xM D.pol Λ.R s g).map jr
  have hrD : dualNumberPoint₂ D jr ε rt σ' = fun g => (1 + ε • X g) * (rt g).map jr := by
    funext g
    unfold dualNumberPoint₂
    split_ifs with hg
    · simp [X, xM, hg, s]
    · simp [X, xM, hg]
  have hXA : ∀ g ∈ Gal D.F, AdjointLieAlgebra.InAdjointLieAlgebra D.pol (X g) := fun g hg =>
    bridge (map_mem_lieAlgebra (inW_xM_and_crd_xM hW s hg).1 jr)
  have hXd : ∀ g, (X g).toBlocks₁₂ = 0 ∧ (X g).toBlocks₂₁ = 0 := by
    intro g
    by_cases hg : g ∈ Gal D.F
    · exact ⟨(hXA g hg).1, (hXA g hg).2.1⟩
    · simp only [X, xM, dif_neg hg]
      constructor <;> ext <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
  have hcA : ∀ g ∈ Gal D.F, ∀ h ∈ Gal D.F, X (g * h) = X g + (rt g).map jr * X h * (rt g⁻¹).map jr := by
    intro g hg h hh
    show (xM D.pol Λ.R s (g * h)).map jr = _
    rw [xM_cocycle hW hLΛ.gh s hσ.1.1 g hg h hh, Matrix.map_add, Matrix.map_mul, Matrix.map_mul]
    exact fun a b => map_add jr a b
  have hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.F, g ∈ Gal N → X g = 0 := by
    obtain ⟨N, fN, hN⟩ := hσ.1.2.1
    refine ⟨N, fN, fun g hg hgN => ?_⟩
    have e : s ⟨g, hg⟩ = 0 := hN ⟨g, hg⟩ hgN
    simp only [X, xM, dif_pos hg, e, lieMatrixOfCoords_zero]
    exact Matrix.map_zero _ (map_zero _)
  change IsFramedLift D ex Q A (dualNumberPoint₂ D jr ε rt σ') (aD D jr ε σ') (eD D jr ε σ')
  rw [hrD]
  refine ⟨isContinuousLift_one_add_smul_mul hLA h2 hm X hXA hcA hN, ?_, ?_, fun i b => Ideal.mul_mem_right _ _ hm, ?_⟩
  · intro P hP hO hQ g hg
    have hg' := Subgroup.mem_inf.1 hg
    have e1 : rt g = 1 := H.unr P hP hO (fun i => i.elim0) g hg
    have e2 : s ⟨g, hg'.2⟩ = 0 := hσ.1.2.2 P hP hO hQ ⟨g, hg'.2⟩ hg'.1
    show (1 + ε • X g) * (rt g).map jr = 1
    simp only [X, xM, dif_pos hg'.2, e2, lieMatrixOfCoords_zero, e1]
    simp
  · intro v
    have hY := (hW m D.pol Λ.R Λ.R).2 (fun y => σ' (Sum.inr (Sum.inl (v, y))))
    have hYA := bridge (map_mem_lieAlgebra hY.1 jr)
    refine ⟨⟨(one_add_diag ε _ ⟨hYA.1, hYA.2.1⟩).1, (one_add_diag ε _ ⟨hYA.1, hYA.2.1⟩).2,
      fun hp => orth_one h2 _ (hYA.2.2 hp)⟩, fun i j' => ?_⟩
    show ((1 : BlockMatrix₃ m A.R) + ε • _ - 1) i j' ∈ _
    rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hm
  · intro i
    have hτ : Q.τ i ∈ Gal D.F := (Subgroup.mem_inf.1 (H.primesAdmissible.tame i).1).2
    have htw := H.glb.1.tw i
    have a1 : (rt (Q.τ i)).toBlocks₁₁ = 1 := by
      rw [← H.hr _ hτ]; exact map_tw (x : R.R →+* Λ.R) _ _ _ (fun b => H.hη i b) htw.1
    have hr11 : ((rt (Q.τ i)).map jr).toBlocks₁₁ = 1 := by
      rw [toBlocks11_map_ringHom, a1]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hXτ : xM D.pol Λ.R s (Q.τ i) =
        ∑ b, σ' (Sum.inr (Sum.inr (i, b))) • lie D.pol ((rt (Q.φ i)).toBlocks₁₁ ^ ex b) :=
      xM_eq_sum_smul_lie hW s hτ _ _ (fun j' => hσ.2.2 i ⟨Q.τ i, hτ⟩ rfl j')
    refine ⟨?_, fun hp => ?_⟩
    · show ((1 + ε • X (Q.τ i)) * (rt (Q.τ i)).map jr).toBlocks₁₁ = 1 + ∑ b, (ε * jr (σ' (Sum.inr (Sum.inr (i, b))))) •
        (((1 + ε • X (Q.φ i)) * (rt (Q.φ i)).map jr).toBlocks₁₁) ^ ex b
      rw [toBlocks11_one_add_smul_mul _ _ _ (hXd _).1, toBlocks11_one_add_smul_mul _ _ _ (hXd _).1, hr11, Matrix.mul_one]
      have e3 : (X (Q.τ i)).toBlocks₁₁ =
          ∑ b, jr (σ' (Sum.inr (Sum.inr (i, b)))) • ((rt (Q.φ i)).map jr).toBlocks₁₁ ^ ex b := by
        simp only [X, hXτ]
        rw [toBlocks11_map_sum_lie]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.map_pow, toBlocks11_map_ringHom]
      rw [e3, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_comm ε, mul_comm ε, mul_smul, pow_eps h2]
    · show ((1 + ε • X (Q.τ i)) * (rt (Q.τ i)).map jr).toBlocks₂₂ = 1
      have a2 : (rt (Q.τ i)).toBlocks₂₂ = 1 := by
        rw [← H.hr _ hτ]; exact toBlocks22_map_eq_one (x : R.R →+* Λ.R) _ (htw.2 hp)
      have e4 : (X (Q.τ i)).toBlocks₂₂ = 0 := by
        simp only [X, hXτ]; exact toBlocks22_map_sum_lie_eq_zero hp _ _ _
      rw [toBlocks22_one_add_smul_mul _ _ _ (hXd _).2, e4, Matrix.zero_mul, smul_zero, add_zero, toBlocks22_map_ringHom, a2]
      exact Matrix.map_one _ (map_zero _) (map_one _)

end FramedDeformation.DualNumberFramedLift
end
end
section

namespace FramedDeformation.DerivationSelmerStatements

theorem selmerClassGivesDualLift_holds : SelmerClassGivesDualLift := FramedDeformation.DualNumberFramedLift.selmerClassGivesDualLift_of FramedDeformation.SelmerCoordinateBasis.wBas

end FramedDeformation.DerivationSelmerStatements

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationFromDualLift
open FramedDeformation.DerivationSelmerStatements
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section
variable {Λ A : CompleteNoetherianLocalAlgebra E} {j : Λ.R →ₐ[OE E] A.R} {p : A.R →ₐ[OE E] Λ.R} {ε : A.R}

theorem p_dual (hd : Dual Λ A j p ε) (c c' : Λ.R) : p (j c + j c' * ε) = c := by
  rw [map_add, map_mul, hd.pj, hd.pj, hd.pe, mul_zero, add_zero]

theorem dual_eq (hd : Dual Λ A j p ε) (a : A.R) : ∃ c', a = j (p a) + j c' * ε := by
  obtain ⟨c, c', h⟩ := hd.span a
  refine ⟨c', ?_⟩
  rw [h, p_dual hd]

def epsilonCoefficient₂ (hd : Dual Λ A j p ε) (a : A.R) : Λ.R := Classical.choose (dual_eq hd a)

theorem eq_add_epsCoeff_mul (hd : Dual Λ A j p ε) (a : A.R) : a = j (p a) + j (epsilonCoefficient₂ hd a) * ε :=
  Classical.choose_spec (dual_eq hd a)

theorem epsCoeff_eq (hd : Dual Λ A j p ε) {a : A.R} {c c' : Λ.R} (h : a = j c + j c' * ε) : epsilonCoefficient₂ hd a = c' := by
  have h1 := eq_add_epsCoeff_mul hd a
  have hp : p a = c := by rw [h, p_dual hd]
  rw [hp] at h1
  have e : j (epsilonCoefficient₂ hd a - c') * ε = 0 := by
    rw [map_sub, sub_mul]
    linear_combination h.symm.trans h1 |>.symm
  exact sub_eq_zero.mp (hd.inj _ e)

theorem epsCoeff_add (hd : Dual Λ A j p ε) (a b : A.R) : epsilonCoefficient₂ hd (a + b) = epsilonCoefficient₂ hd a + epsilonCoefficient₂ hd b := by
  have ha := eq_add_epsCoeff_mul hd a
  have hb := eq_add_epsCoeff_mul hd b
  apply epsCoeff_eq hd (c := p a + p b)
  rw [map_add, map_add]
  linear_combination ha + hb

theorem epsCoeff_mul (hd : Dual Λ A j p ε) (a b : A.R) :
    epsilonCoefficient₂ hd (a * b) = p a * epsilonCoefficient₂ hd b + p b * epsilonCoefficient₂ hd a := by
  have ha := eq_add_epsCoeff_mul hd a
  have hb := eq_add_epsCoeff_mul hd b
  apply epsCoeff_eq hd (c := p a * p b)
  rw [map_add, map_mul, map_mul, map_mul]
  linear_combination b * ha + (j (p a) + j (epsilonCoefficient₂ hd a) * ε) * hb + j (epsilonCoefficient₂ hd a) * j (epsilonCoefficient₂ hd b) * hd.sq

theorem epsilonCoeff_algebraMap (hd : Dual Λ A j p ε) (c : Λ.R) : epsilonCoefficient₂ hd (j c) = 0 :=
  epsCoeff_eq hd (c := c) (by simp)

theorem ecf_add_mul_eps (hd : Dual Λ A j p ε) (c c' : Λ.R) : epsilonCoefficient₂ hd (j c + j c' * ε) = c' :=
  epsCoeff_eq hd rfl

end

section
variable {m : ℕ} {Λ A : Type} [CommRing Λ] [CommRing A]

theorem ent_mul (J : Λ →+* A) (ε : A) (W P : BlockMatrix₃ m Λ) (a b : Fin m ⊕ Fin m) :
    ((1 + ε • W.map J) * P.map J) a b = J (P a b) + J ((W * P) a b) * ε := by
  have e : W.map J * P.map J = (W * P).map J := Matrix.map_mul.symm
  rw [add_mul, one_mul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [e, Matrix.map_apply, mul_comm]

theorem ent_one (J : Λ →+* A) (ε : A) (W : BlockMatrix₃ m Λ) (a b : Fin m ⊕ Fin m) :
    (1 + ε • W.map J) a b = J ((1 : BlockMatrix₃ m Λ) a b) + J (W a b) * ε := by
  simp [Matrix.one_apply, apply_ite J, mul_comm]

end

end FramedDeformation.DerivationFromDualLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationFromDualLift
open FramedDeformation.DerivationSelmerStatements

section
variable {m : ℕ} {pol : Prop} {Λ A : Type} [CommRing Λ] [CommRing A]

theorem lieMatrixOfCoords_eq_sum (v : Omg m pol → Λ) : lieMatrixOfCoords pol Λ v = ∑ y, v y • bas pol Λ y := by
  ext a b
  simp [lieMatrixOfCoords, Matrix.sum_apply, mul_comm]

theorem lieCoord_lieMatrixOfCoords_self (v : Omg m pol → Λ) : blockCoordinate₂ pol (lieMatrixOfCoords pol Λ v) = v := by
  funext x
  rw [lieMatrixOfCoords_eq_sum, FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.lieCoord_sum_smul]
  simp [FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.lieCoord_lieBasis]

theorem lieMatrixOfCoords_self_mem_lieAlgebra (v : Omg m pol → Λ) : FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.InAdjointLieAlgebra pol (lieMatrixOfCoords pol Λ v) := by
  rw [lieMatrixOfCoords_eq_sum]
  exact FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.inAdjointLieAlgebra_sum_smul _ _ _ FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.inAdjointLieAlgebra_lieBasis

theorem lieMatrixOfCoords_lieCoord_self {Z : BlockMatrix₃ m Λ} (hZ : FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.InAdjointLieAlgebra pol Z) : lieMatrixOfCoords pol Λ (blockCoordinate₂ pol Z) = Z := by
  rw [lieMatrixOfCoords_eq_sum]
  exact FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.expand hZ

theorem lieMatrixOfCoords_sub (u w : Omg m pol → Λ) : lieMatrixOfCoords pol Λ (u - w) = lieMatrixOfCoords pol Λ u - lieMatrixOfCoords pol Λ w := by
  rw [lieMatrixOfCoords_eq_sum, lieMatrixOfCoords_eq_sum, lieMatrixOfCoords_eq_sum]
  simp [sub_smul, Finset.sum_sub_distrib]

theorem key_rel {rt : G → BlockMatrix₃ m Λ} {g : G} {σg β : Omg m pol → Λ}
    (hs : σg = act (adW pol rt g) β - β) (hZ : FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.InAdjointLieAlgebra pol (rt g * lieMatrixOfCoords pol Λ β * rt g⁻¹))
    (hinv : rt g⁻¹ * rt g = 1) :
    lieMatrixOfCoords pol Λ σg * rt g = rt g * lieMatrixOfCoords pol Λ β - lieMatrixOfCoords pol Λ β * rt g := by
  have h1 : act (adW pol rt g) β = blockCoordinate₂ pol (rt g * lieMatrixOfCoords pol Λ β * rt g⁻¹) := by
    rw [← FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.adjointMatrix_mulVec_lieCoord (r := rt) g (lieMatrixOfCoords_self_mem_lieAlgebra β), lieCoord_lieMatrixOfCoords_self]
    funext i
    simp [act, Matrix.mulVec, dotProduct]
  rw [hs, h1, lieMatrixOfCoords_sub, lieMatrixOfCoords_lieCoord_self hZ, Matrix.sub_mul, Matrix.mul_assoc (rt g * _), hinv,
    Matrix.mul_one]

theorem loc_mat (J : Λ →+* A) (ε : A) (hsq : ε * ε = 0) (P B W : BlockMatrix₃ m Λ) (h : W * P = P * B - B * P) :
    P.map J * (1 + ε • B.map J) = (1 + ε • B.map J) * ((1 + ε • W.map J) * P.map J) := by
  have e1 : P.map J * B.map J = W.map J * P.map J + B.map J * P.map J := by
    rw [show W.map J * P.map J = (W * P).map J from Matrix.map_mul.symm,
      show B.map J * P.map J = (B * P).map J from Matrix.map_mul.symm,
      show P.map J * B.map J = (P * B).map J from Matrix.map_mul.symm, h]
    ext a b
    simp [Matrix.mul_apply, map_sum]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hsq, zero_smul, add_zero, e1, smul_add]
  abel

end

end FramedDeformation.DerivationFromDualLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationFromDualLift
open FramedDeformation.DerivationSelmerStatements FramedDeformation.GlobalPatchedRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R} {A : CompleteNoetherianLocalAlgebra E}
  {j : Λ.R →ₐ[OE E] A.R} {p : A.R →ₐ[OE E] Λ.R} {ε : A.R} {σ' : SelmerCoordinateIndex D q k → Λ.R} {F : R.R →ₐ[OE E] A.R}

theorem dgp_le_gal (v : FramedPlace D.F D.T) : dgp D.F D.T D.c v ≤ Gal D.F := by
  rcases v with P | v
  · exact inf_le_right
  · exact (Subgroup.zpowers_le).2 (D.c v).2

theorem rD_eq_one_add_smul_matW_mul {g : G} (hg : g ∈ Gal D.F) :
    dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ' g =
      (1 + ε • (lieMatrixOfCoords D.pol Λ.R fun y => σ' (Sum.inl (⟨g, hg⟩, y))).map (j : Λ.R →+* A.R)) *
        (rt g).map (j : Λ.R →+* A.R) := by
  simp only [dualNumberPoint₂, dif_pos hg]

theorem F_ent (hF1 : ∀ g ∈ Gal D.F, (r g).map F = dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ' g) {g : G}
    (hg : g ∈ Gal D.F) (a b : Fin m ⊕ Fin m) :
    F (r g a b) = j (rt g a b) + j ((lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inl (⟨g, hg⟩, y))) * rt g) a b) * ε := by
  have := congrFun (congrFun (hF1 g hg) a) b
  rw [Matrix.map_apply, rD_eq_one_add_smul_matW_mul hg, ent_mul] at this
  exact this

theorem map_alpha_eq_one_add_matW_mul_eps (hF2 : ∀ v, (α v).map F = aD D (j : Λ.R →+* A.R) ε σ' v) (v : FramedPlace D.F D.T) (a b : Fin m ⊕ Fin m) :
    F (α v a b) = j ((1 : BlockMatrix₃ m Λ.R) a b) + j (lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inr (Sum.inl (v, y)))) a b) * ε := by
  have := congrFun (congrFun (hF2 v) a) b
  rw [Matrix.map_apply, aD, ent_one] at this
  exact this

theorem F_eta (hF3 : ∀ i b, F (η i b) = eD D (j : Λ.R →+* A.R) ε σ' i b) (i : Fin q) (b : Fin k) :
    F (η i b) = j 0 + j (σ' (Sum.inr (Sum.inr (i, b)))) * ε := by
  rw [hF3, eD, map_zero, zero_add, mul_comm]
  rfl

theorem pF (H : Hyp n D ex Q R Λ r α η f x rt) (hd : Dual Λ A j p ε)
    (hF1 : ∀ g ∈ Gal D.F, (r g).map F = dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ' g)
    (hF2 : ∀ v, (α v).map F = aD D (j : Λ.R →+* A.R) ε σ' v)
    (hF3 : ∀ i b, F (η i b) = eD D (j : Λ.R →+* A.R) ε σ' i b) : p.comp F = x := by
  refine FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.dense_ext _ _ H.gen fun s hs => ?_
  rw [AlgHom.comp_apply]
  rcases hs with ⟨g, hg, a, b, rfl⟩ | ⟨v, a, b, rfl⟩ | ⟨i, b, rfl⟩
  · rw [F_ent hF1 hg, p_dual hd, ← H.hr g hg, Matrix.map_apply]
  · rw [map_alpha_eq_one_add_matW_mul_eps hF2, p_dual hd]
    have := congrFun (congrFun (H.hα v) a) b
    rw [Matrix.map_apply] at this
    rw [this]
  · rw [F_eta hF3, p_dual hd, H.hη]

end FramedDeformation.DerivationFromDualLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationFromDualLift
open FramedDeformation.DerivationSelmerStatements FramedDeformation.GlobalPatchedRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R} {A : CompleteNoetherianLocalAlgebra E}
  {j : Λ.R →ₐ[OE E] A.R} {p : A.R →ₐ[OE E] Λ.R} {ε : A.R} {σ' : SelmerCoordinateIndex D q k → Λ.R} {F : R.R →ₐ[OE E] A.R}

theorem inv_dual {B : Type} [CommRing B] (e : B) (hsq : e * e = 0) (X : BlockMatrix₃ m B) :
    (1 + e • X) * (1 - e • X) = 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hsq, zero_smul]
  abel

theorem lift_inv_mul_self (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) : rt g⁻¹ * rt g = 1 := by
  have := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.mul_inv' (FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map H.glb.1.lift x).gh (inv_mem hg)
  rwa [inv_inv, H.hr _ (inv_mem hg), H.hr _ hg] at this

theorem rt_mul_rt_inv (H : Hyp n D ex Q R Λ r α η f x rt) {g : G} (hg : g ∈ Gal D.F) : rt g * rt g⁻¹ = 1 := by
  have := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.mul_inv' (FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map H.glb.1.lift x).gh hg
  rwa [H.hr _ (inv_mem hg), H.hr _ hg] at this

theorem comp_eq_of_dual_deformation (H : Hyp n D ex Q R Λ r α η f x rt) (hd : Dual Λ A j p ε)
    (hσ : σ' ∈ SelmerFunctor D.F (adW D.pol rt) D.T D.c Q (fun i => eW D.pol ex rt (Q.φ i)) Λ.R)
    (hF1 : ∀ g ∈ Gal D.F, (r g).map F = dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ' g)
    (hF2 : ∀ v, (α v).map F = aD D (j : Λ.R →+* A.R) ε σ' v) :
    F.comp f = (j.comp x).comp f := by
  refine FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.loc_ext H.ok.locR _ _ fun v g hg => ?_
  have hg' := dgp_le_gal v hg
  have hZ : FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.InAdjointLieAlgebra D.pol (rt g * lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inr (Sum.inl (v, y)))) * rt g⁻¹) := by
    have := FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra.inAdjointLieAlgebra_conj (FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map H.glb.1.lift x).gh hg'
      (lieMatrixOfCoords_self_mem_lieAlgebra (fun y => σ' (Sum.inr (Sum.inl (v, y)))))
    rwa [H.hr _ hg', H.hr _ (inv_mem hg')] at this
  have key := key_rel (hσ.2.1 v ⟨g, hg'⟩ hg) hZ (lift_inv_mul_self H hg')
  have lm := loc_mat (j : Λ.R →+* A.R) ε hd.sq (rt g) _ _ key
  have hc : ((D.ρ v g).map f).map F * (α v).map F = (α v).map F * (r g).map F := by
    have e := congrArg (fun M => M.map (F : R.R →+* A.R)) (H.cls v g hg)
    rw [Matrix.map_mul, Matrix.map_mul] at e
    exact e
  have hx : ((D.ρ v g).map f).map x = rt g := by
    have e := congrArg (fun M => M.map (x : R.R →+* Λ.R)) (H.cls v g hg)
    rw [Matrix.map_mul, Matrix.map_mul] at e
    have e2 : ((D.ρ v g).map f).map x * (α v).map x = (α v).map x * (r g).map x := e
    rwa [H.hα v, Matrix.mul_one, Matrix.one_mul, H.hr g hg'] at e2
  rw [hF2 v, hF1 g hg', rD_eq_one_add_smul_matW_mul hg'] at hc
  simp only [aD] at hc
  have goal : ((D.ρ v g).map f).map F = (((D.ρ v g).map f).map x).map j := by
    rw [hx]
    set aa := (1 + ε • (lieMatrixOfCoords D.pol Λ.R fun y => σ' (Sum.inr (Sum.inl (v, y)))).map (j : Λ.R →+* A.R))
    set bb := (1 - ε • (lieMatrixOfCoords D.pol Λ.R fun y => σ' (Sum.inr (Sum.inl (v, y)))).map (j : Λ.R →+* A.R))
    have hab : aa * bb = 1 := inv_dual ε hd.sq _
    calc ((D.ρ v g).map f).map F = ((D.ρ v g).map f).map F * aa * bb := by rw [Matrix.mul_assoc, hab, Matrix.mul_one]
      _ = (rt g).map j * aa * bb := by rw [hc, ← lm]; rfl
      _ = (rt g).map j := by rw [Matrix.mul_assoc, hab, Matrix.mul_one]
  simp only [Matrix.map_map] at goal
  simp only [AlgHom.coe_comp]
  exact goal

end FramedDeformation.DerivationFromDualLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationFromDualLift
open FramedDeformation.DerivationSelmerStatements FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄

section
variable {Λ I Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]

theorem evalFinsupp_add (u w : I →₀ Λ) (σ : I → Dm) : evalFinsupp (u + w) σ = evalFinsupp u σ + evalFinsupp w σ :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem evalFinsupp_single (a : I) (c : Λ) (σ : I → Dm) : evalFinsupp (Finsupp.single a c) σ = c • σ a :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem evf_finset_sum {ι : Type} (s : Finset ι) (u : ι → I →₀ Λ) (σ : I → Dm) :
    evalFinsupp (∑ i ∈ s, u i) σ = ∑ i ∈ s, evalFinsupp (u i) σ := by
  induction s using Finset.induction_on with
  | empty => simp [evalFinsupp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalFinsupp_add, ih]

theorem evalFinsupp_lieCoord_eq_map {m : ℕ} {pol : Prop} (Y : BlockMatrix₃ m (I →₀ Λ)) (σ : I → Dm) (y : Omg m pol) :
    evalFinsupp (blockCoordinate₂ pol Y y) σ = blockCoordinate₂ pol (Y.map fun c => evalFinsupp c σ) y := by
  unfold blockCoordinate₂
  split_ifs <;> rfl

end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q}
  {R Λ : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R}
  {f : D.R₀.R →ₐ[OE E] R.R} {x : R.R →ₐ[OE E] Λ.R} {rt : G → BlockMatrix₃ m Λ.R} {A : CompleteNoetherianLocalAlgebra E}
  {j : Λ.R →ₐ[OE E] A.R} {p : A.R →ₐ[OE E] Λ.R} {ε : A.R} {σ' : SelmerCoordinateIndex D q k → Λ.R} {F : R.R →ₐ[OE E] A.R}

theorem selmerCoords_epsilonCoeff_eq (H : Hyp n D ex Q R Λ r α η f x rt) (hd : Dual Λ A j p ε)
    (hF1 : ∀ g ∈ Gal D.F, (r g).map F = dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ' g)
    (hF2 : ∀ v, (α v).map F = aD D (j : Λ.R →+* A.R) ε σ' v)
    (hF3 : ∀ i b, F (η i b) = eD D (j : Λ.R →+* A.R) ε σ' i b) :
    selmerCoordinates D r α η rt (fun a => epsilonCoefficient₂ hd (F a)) = σ' := by
  funext c
  rcases c with ⟨⟨g, hg⟩, i⟩ | ⟨v, i⟩ | ⟨i, b⟩
  · simp only [selmerCoordinates, cf]
    rw [evalFinsupp_lieCoord_eq_map]
    have hm : (Matrix.of fun a b => ∑ s, Finsupp.single (r g a s) (rt g⁻¹ s b)).map
        (fun c => evalFinsupp c (fun a => epsilonCoefficient₂ hd (F a))) = lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inl (⟨g, hg⟩, y))) := by
      ext a b
      have e : (lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inl (⟨g, hg⟩, y))) * rt g * rt g⁻¹) a b =
          lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inl (⟨g, hg⟩, y))) a b := by
        rw [Matrix.mul_assoc, rt_mul_rt_inv H hg, Matrix.mul_one]
      rw [← e, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, evf_finset_sum, evalFinsupp_single, smul_eq_mul, F_ent hF1 hg, ecf_add_mul_eps]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hm, lieCoord_lieMatrixOfCoords_self]
  · simp only [selmerCoordinates, cf]
    rw [evalFinsupp_lieCoord_eq_map]
    have hm : (Matrix.of fun a b => Finsupp.single (α v a b) (1 : Λ.R)).map
        (fun c => evalFinsupp c (fun a => epsilonCoefficient₂ hd (F a))) = lieMatrixOfCoords D.pol Λ.R (fun y => σ' (Sum.inr (Sum.inl (v, y)))) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, evalFinsupp_single, one_smul, map_alpha_eq_one_add_matW_mul_eps hF2, ecf_add_mul_eps]
    rw [hm, lieCoord_lieMatrixOfCoords_self]
  · simp only [selmerCoordinates, cf]
    rw [evalFinsupp_single, one_smul, F_eta hF3, ecf_add_mul_eps]

end FramedDeformation.DerivationFromDualLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationSelmerStatements
open FramedDeformation.DerivationFromDualLift

theorem derFrom_holds : DerFrom := by
  intro l _ E m q k n D ex Q R Λ r α η f x rt H A j p ε hd σ' hσ hG
  obtain ⟨F, ⟨hF1, hF2, hF3⟩, -⟩ := H.glb.2 A _ _ _ hG
  have hp := pF H hd hF1 hF2 hF3
  have hpx : ∀ a, p (F a) = x a := fun a => by rw [← AlgHom.comp_apply, hp]
  have hl := comp_eq_of_dual_deformation H hd hσ hF1 hF2
  refine ⟨fun a => epsilonCoefficient₂ hd (F a), ⟨fun a b => ?_, fun a b => ?_, fun r0 => ?_⟩, selmerCoords_epsilonCoeff_eq H hd hF1 hF2 hF3⟩
  · show epsilonCoefficient₂ hd (F (a + b)) = epsilonCoefficient₂ hd (F a) + epsilonCoefficient₂ hd (F b)
    rw [map_add, epsCoeff_add]
  · show epsilonCoefficient₂ hd (F (a * b)) = x a • epsilonCoefficient₂ hd (F b) + x b • epsilonCoefficient₂ hd (F a)
    rw [map_mul, epsCoeff_mul, hpx, hpx, smul_eq_mul, smul_eq_mul]
  · have e : F (f r0) = j (x (f r0)) := by
      rw [← AlgHom.comp_apply, hl]
      rfl
    show epsilonCoefficient₂ hd (F (f r0)) = 0
    rw [e, epsilonCoeff_algebraMap]

end FramedDeformation.DerivationSelmerStatements

end
end
section

theorem FramedDeformation.GlobalPatchedRing.derivationsEqSelmer_holds (h : FramedDeformation.GreenbergWiles₄.QTr) : FramedDeformation.GlobalPatchedRing.DerivationsEqSelmer :=
  FramedDeformation.DerivationSelmerStatements.asm h FramedDeformation.DerivationSelmerStatements.selOf_holds FramedDeformation.DerivationReconstruction.rec_holds FramedDeformation.FiniteDualNumbers.existsDualNumberCNL_holds FramedDeformation.DerivationSelmerStatements.selmerClassGivesDualLift_holds
    FramedDeformation.DerivationSelmerStatements.derFrom_holds

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepPolarizedCase
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction FramedDeformation.BlockRepresentationConclusion FramedDeformation.PolarizationScalarRelation FramedDeformation.PolarizationSymmetry FramedDeformation.PolarizedTraceRelation

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem polCase {m : ℕ} {ϖ : OE E} {pol : Prop} {Δ : Type} [Group Δ] {θ : Δ →* Δ} {a : Δ → OE E}
    {s : Δ → BlockMatrix₃ m (OE E)} {sc : BlockMatrix₃ m (OE E)} (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ) (hm : 0 < m)
    (hθ : ∀ γ, θ (θ γ) = γ) (hs : GRep pol θ a s sc) (hp : pol) (hPZ : FramedDeformation.PatchedFullnessStatements.PointsDetectZero) {c1 c2 : ℕ}
    (hc2 : ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (o : OE E →+* A), o ϖ ≠ 0 →
      o ϖ ∈ maximalIdeal A → ∀ M : ℕ, c2 ≤ M → ∀ t t' : Δ → Matrix (Fin m) (Fin m) A, IsMatrixMonoidHom t → IsMatrixMonoidHom t' →
      (∀ γ, Cng (o ϖ ^ M) (t γ) (((s (θ γ)).toBlocks₁₁).map o)) →
      (∀ γ, Cng (o ϖ ^ M) (t' γ) (((s (θ γ)).toBlocks₁₁).map o)) →
      (∀ Y : Matrix (Fin m) (Fin m) A, (∀ γ, Y * t γ = t γ * Y) → ∃ z : A, Y = z • 1) ∧
      ((∀ γ, (t γ).trace = (t' γ).trace) → ∃ g, Cng (o ϖ ^ (M - c2)) g 1 ∧ ∀ γ, t' γ * g = g * t γ))
    (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (X : Δ → B.R) (g : B.R) (M : ℕ) (hM : c1 + c2 + 1 ≤ M) (hB : IsDomain B.R)
    (hg : g ≠ 0) (hpts : ∀ w : Pt B, w g ≠ 0 → ∃ (t : Δ → BlockMatrix₃ m (Ql l)) (tc : BlockMatrix₃ m (Ql l)),
      GRep pol θ (fun γ => (a γ : Ql l)) t tc ∧ ∀ γ, (t γ).toBlocks₁₁.trace = w (X γ))
    (ρ1 : Δ → Matrix (Fin m) (Fin m) B.R) (hρ1 : IsMatrixMonoidHom ρ1)
    (hρ1' : ∀ γ, (ρ1 γ).map z = (s γ).toBlocks₁₁ ∧ (ρ1 γ).trace = X γ ∧
      Cng (algebraMap (OE E) B.R ϖ ^ (M - c1)) (ρ1 γ) (((s γ).toBlocks₁₁).map (algebraMap (OE E) B.R))) :
    ∃ (ρ : Δ → BlockMatrix₃ m B.R) (ρc : BlockMatrix₃ m B.R), GRep pol θ (fun γ => algebraMap (OE E) B.R (a γ)) ρ ρc ∧
      ρc.map z = sc ∧ Cng (algebraMap (OE E) B.R ϖ ^ (M - (c1 + c2 + 1))) ρc (sc.map (algebraMap (OE E) B.R)) ∧
      ∀ γ, (ρ γ).map z = s γ ∧ (ρ γ).toBlocks₁₁.trace = X γ ∧
        Cng (algebraMap (OE E) B.R ϖ ^ (M - (c1 + c2 + 1))) (ρ γ) ((s γ).map (algebraMap (OE E) B.R)) := by
  obtain ⟨hS1, hS2, hK, hK', cj1, cj2, ho⟩ := blockRep_toBlocks hs
  let alg : OE E →+* B.R := algebraMap (OE E) B.R
  have zc : ∀ N : Matrix (Fin m) (Fin m) (OE E), (N.map alg).map z = N := fun N => by ext i j; simp [alg]
  have za : ∀ r, z (alg r) = r := fun r => z.commutes r
  have ha1 := a_one hm hs hp
  have hamul := a_mul hm hs hp
  have haθ := a_theta hm hs hp
  have hpi := alg_pi_max hϖ z
  have hpi0 := alg_pi_ne hϖ z
  let P2 : Δ → Matrix (Fin m) (Fin m) B.R := fun γ => alg (a γ) • (ρ1 γ⁻¹)ᵀ
  have hinv : ∀ γ, ρ1 γ * ρ1 γ⁻¹ = 1 := fun γ => by rw [← hρ1.1, mul_inv_cancel, hρ1.2]
  have hP2 : IsMatrixMonoidHom P2 := ⟨fun γ γ' => by
      simp only [P2, mul_inv_rev, hρ1.1, Matrix.transpose_mul, hamul, map_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_comm (alg (a γ))], by simp [P2, ha1, hρ1.2]⟩
  have hP12 : ∀ γ, ρ1 γ * (P2 γ)ᵀ = alg (a γ) • 1 := fun γ => by
    simp only [P2, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul, hinv]
  have hzP2 : ∀ γ, (P2 γ).map z = (s γ).toBlocks₂₂ := fun γ => by
    rw [toBlocks22_eq_smul_contragredient hs hp γ, ← (hρ1' γ⁻¹).1]; ext i j; simp [P2, za]
  have hcP2 : ∀ γ, Cng (alg ϖ ^ (M - c1)) (P2 γ) (((s γ).toBlocks₂₂).map alg) := fun γ => by
    rw [toBlocks22_eq_smul_contragredient hs hp γ]
    have := matrixCongr_smul (alg (a γ)) (matrixCongr_transpose (hρ1' γ⁻¹).2.2)
    convert this using 1
    ext i j; simp [alg]
  have htr := trB fd hPZ hp z X g hB hg hpts
  let zr : B.R →+* OE E := z
  have zcr : ∀ N : Matrix (Fin m) (Fin m) (OE E), (N.map alg).map zr = N := zc
  have zar : ∀ r, zr (alg r) = r := za
  let K := sc.toBlocks₁₂.map alg
  let K' := sc.toBlocks₂₁.map alg
  have hKK' : K * K' = 1 := by
    simp only [K, K', ← Matrix.map_mul, hK]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hK'K : K' * K = 1 := by
    simp only [K, K', ← Matrix.map_mul, hK']; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hS1θ : ∀ γ, (s (θ γ)).toBlocks₁₁ = sc.toBlocks₁₂ * (s γ).toBlocks₂₂ * sc.toBlocks₂₁ := fun γ => by
    rw [cj1, Matrix.mul_assoc, hK, Matrix.mul_one]
  have mθ : IsMatrixMonoidHom (fun γ => ρ1 (θ γ)) :=
    ⟨fun γ γ' => by simp only [map_mul]; exact hρ1.1 _ _, by simp only [map_one]; exact hρ1.2⟩
  have mc : IsMatrixMonoidHom (fun γ => K * P2 γ * K') := ⟨fun γ γ' => by
      show K * P2 (γ * γ') * K' = K * P2 γ * K' * (K * P2 γ' * K')
      rw [hP2.1]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc K' K, hK'K, Matrix.one_mul],
    by show K * P2 1 * K' = 1; rw [hP2.2, Matrix.mul_one, hKK']⟩
  obtain ⟨hcent, hconj⟩ := hc2 B.R alg hpi0 hpi (M - c1) (by omega) (fun γ => ρ1 (θ γ))
    (fun γ => K * P2 γ * K') mθ mc (fun γ => (hρ1' (θ γ)).2.2) (fun γ => by
      rw [hS1θ, Matrix.map_mul, Matrix.map_mul]
      exact matrixCongr_mul (matrixCongr_mul (matrixCongr_refl _ _) (hcP2 γ)) (matrixCongr_refl _ _))
  obtain ⟨g0, hg0c, hg0⟩ := hconj fun γ => by
    show (ρ1 (θ γ)).trace = (K * P2 γ * K').trace
    rw [Matrix.trace_mul_cycle, hK'K, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_transpose, (hρ1' _).2.1,
      (hρ1' _).2.1, htr, smul_eq_mul]
  have hzg : ∀ γ, (s (θ γ)).toBlocks₁₁ * g0.map zr = g0.map zr * (s (θ γ)).toBlocks₁₁ := fun γ => by
    have e := congrArg (fun Y => Y.map zr) (hg0 γ)
    simp only [Matrix.map_mul] at e
    rw [zcr, zcr, show (P2 γ).map zr = (s γ).toBlocks₂₂ from hzP2 γ,
      show (ρ1 (θ γ)).map zr = (s (θ γ)).toBlocks₁₁ from (hρ1' (θ γ)).1, ← hS1θ] at e
    exact e
  have mS : IsMatrixMonoidHom (fun γ => ((s (θ γ)).toBlocks₁₁).map alg) := ⟨fun γ γ' => by
      show ((s (θ (γ * γ'))).toBlocks₁₁).map alg = _
      rw [map_mul, show (s (θ γ * θ γ')).toBlocks₁₁ = (s (θ γ)).toBlocks₁₁ * (s (θ γ')).toBlocks₁₁ from
        hS1.1 _ _, Matrix.map_mul],
    by
      show ((s (θ 1)).toBlocks₁₁).map alg = 1
      rw [map_one, show (s 1).toBlocks₁₁ = 1 from hS1.2]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩
  obtain ⟨μ, hμ⟩ := (hc2 B.R alg hpi0 hpi (M - c1) (by omega) _ _ mS mS (fun γ => matrixCongr_refl _ _)
    (fun γ => matrixCongr_refl _ _)).1 ((g0.map zr).map alg) fun γ => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hzg]
  let x := alg ϖ ^ (M - c1 - c2)
  have hx : x ∈ maximalIdeal B.R := Ideal.pow_mem_of_mem _ hpi _ (by omega)
  have c2' : Cng x ((g0.map zr).map alg) 1 := by
    have c1' := matrixCongr_map zr hg0c
    rw [map_pow, zar, Matrix.map_one _ (map_zero _) (map_one _)] at c1'
    have := matrixCongr_map alg c1'
    rwa [map_pow, Matrix.map_one _ (map_zero _) (map_one _)] at this
  have hμ1 : x ∣ μ - 1 := by
    have := c2' ⟨0, hm⟩ ⟨0, hm⟩
    rw [hμ] at this; simpa using this
  have hμu : IsUnit μ := by
    by_contra hn
    have a1 : μ ∈ maximalIdeal B.R := (mem_maximalIdeal _).2 hn
    have a2 : μ - 1 ∈ maximalIdeal B.R := by
      obtain ⟨k, hk⟩ := hμ1; rw [hk]; exact Ideal.mul_mem_right _ _ hx
    exact (maximalIdeal.isMaximal B.R).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.sub_mem _ a1 a2))
  let μi : B.R := ↑hμu.unit⁻¹
  have hμμi : μ * μi = 1 := hμu.mul_val_inv
  let g1 := μi • g0
  have hg1c : Cng x g1 1 := by
    have d : x ∣ μi - 1 := by
      have : μi - 1 = -(μi * (μ - 1)) := by linear_combination hμμi
      rw [this]; exact (dvd_neg).2 (dvd_mul_of_dvd_right hμ1 _)
    refine matrixCongr_trans (matrixCongr_smul μi hg0c) fun i j => ?_
    by_cases hij : i = j
    · subst hij; simpa using d
    · simp [Matrix.one_apply, hij]
  have e0 : g0.map zr = zr μ • 1 := by
    rw [← zcr (g0.map zr), hμ]; ext i j; simp [Matrix.one_apply, apply_ite zr]
  have hzg1 : g1.map zr = 1 := by
    have : zr μi * zr μ = 1 := by rw [← map_mul, mul_comm, hμμi, map_one]
    have e1 : g1.map zr = zr μi • g0.map zr := Matrix.ext fun i j => by simp [g1]
    rw [e1, e0, smul_smul, this, one_smul]
  have hdet : IsUnit g1.det := det_unit' g1 fun i j => by
    obtain ⟨k, hk⟩ := hg1c i j; rw [Matrix.sub_apply, hk]; exact Ideal.mul_mem_right _ _ hx
  let gi := g1⁻¹
  have hgi1 : g1 * gi = 1 := Matrix.mul_nonsing_inv _ hdet
  have hgi2 : gi * g1 = 1 := Matrix.nonsing_inv_mul _ hdet
  have hg1 : ∀ γ, K * P2 γ * K' * g1 = g1 * ρ1 (θ γ) := fun γ => by
    simp only [g1, Matrix.mul_smul, Matrix.smul_mul]; rw [hg0]
  have hzgi : gi.map zr = 1 := by
    have := congrArg (fun Y => Y.map zr) hgi2
    simp only [Matrix.map_mul, hzg1, Matrix.mul_one] at this
    rwa [Matrix.map_one _ (map_zero _) (map_one _)] at this
  let C := gi * K
  let C' := K' * g1
  have hCC' : C * C' = 1 := by
    show gi * K * (K' * g1) = 1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc K K', hKK', Matrix.one_mul, hgi2]
  have hC'C : C' * C = 1 := by
    show K' * g1 * (gi * K) = 1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g1 gi, hgi1, Matrix.one_mul, hK'K]
  have cjC : ∀ γ, C * P2 γ = ρ1 (θ γ) * C := fun γ => by
    show gi * K * P2 γ = ρ1 (θ γ) * (gi * K)
    calc gi * K * P2 γ = gi * (K * P2 γ * K' * g1) * (gi * K) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc g1 gi, hgi1, Matrix.one_mul, hK'K, Matrix.mul_one]
      _ = ρ1 (θ γ) * (gi * K) := by rw [hg1, ← Matrix.mul_assoc gi g1, hgi2, Matrix.one_mul]
  obtain ⟨ν, hν⟩ := sym_mult hθ ρ1 hρ1 (fun γ => alg (a γ))
    (fun γ => by rw [← map_mul, haθ, ← hamul, mul_inv_cancel, ha1, map_one]) hCC' hC'C cjC hcent
  have hzC : C.map zr = sc.toBlocks₁₂ := by
    show (gi * K).map zr = _
    rw [Matrix.map_mul, hzgi, zcr, Matrix.one_mul]
  have hzC' : C'.map zr = sc.toBlocks₂₁ := by
    show (K' * g1).map zr = _
    rw [Matrix.map_mul, hzg1, zcr, Matrix.mul_one]
  have hsym0 : sc.toBlocks₁₂ᵀ = sc.toBlocks₁₂ := by
    have k1 : sc.toBlocks₂₁ᵀ = sc.toBlocks₂₁ := by
      calc sc.toBlocks₂₁ᵀ = sc.toBlocks₂₁ * sc.toBlocks₁₂ * sc.toBlocks₂₁ᵀ := by rw [hK', Matrix.one_mul]
        _ = sc.toBlocks₂₁ := by rw [Matrix.mul_assoc, (ho hp).2, Matrix.mul_one]
    have k2 : sc.toBlocks₂₁ * sc.toBlocks₁₂ᵀ = 1 := by
      have := congrArg Matrix.transpose hK
      rwa [Matrix.transpose_mul, k1, Matrix.transpose_one] at this
    calc sc.toBlocks₁₂ᵀ = sc.toBlocks₁₂ * sc.toBlocks₂₁ * sc.toBlocks₁₂ᵀ := by rw [hK, Matrix.one_mul]
      _ = sc.toBlocks₁₂ := by rw [Matrix.mul_assoc, k2, Matrix.mul_one]
  have hzν : zr ν = 1 := by
    have e := congrArg (fun Y => Y.map zr) hν
    rw [Matrix.transpose_map, hzC, hsym0] at e
    have e2 : (ν • C).map zr = zr ν • sc.toBlocks₁₂ := by
      rw [← hzC]; exact Matrix.ext fun i j => by simp
    rw [e2] at e
    have e3 := congrArg (fun Y => Y * sc.toBlocks₂₁) e
    simp only [Matrix.smul_mul, hK] at e3
    exact (scal_eq hm (by rw [one_smul]; exact e3)).symm
  have hνν : ν * ν = 1 := by
    have e : C = (ν * ν) • C := by
      calc C = Cᵀᵀ := (Matrix.transpose_transpose C).symm
        _ = (ν * ν) • C := by rw [hν, Matrix.transpose_smul, hν, smul_smul]
    have e3 := congrArg (fun Y => Y * C') e
    simp only [Matrix.smul_mul, hCC'] at e3
    exact (scal_eq hm (by rw [one_smul]; exact e3)).symm
  have hν1 : ν = 1 := by
    have : (ν - 1) * (ν + 1) = 0 := by linear_combination hνν
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have hn : ν = -1 := eq_neg_of_add_eq_zero_left h
      rw [hn, map_neg, map_one] at hzν
      have := congrArg (fun o : OE E => (o : Ql l)) hzν
      simp only [NegMemClass.coe_neg, OneMemClass.coe_one] at this
      have h2 : (2 : Ql l) = 0 := by linear_combination -this
      exact two_ne_zero h2
  have hsymC : Cᵀ = C := by rw [hν, hν1, one_smul]
  have hdv : alg ϖ ^ (M - (c1 + c2 + 1)) ∣ alg ϖ ^ (M - c1) := pow_dvd_pow _ (by omega)
  have hdv2 : alg ϖ ^ (M - (c1 + c2 + 1)) ∣ x := pow_dvd_pow _ (by omega)
  have hcC : Cng (alg ϖ ^ (M - (c1 + c2 + 1))) C (sc.toBlocks₁₂.map alg) := by
    have := matrixCongr_mul (matrixCongr_one_of_mul_eq_one hg1c hgi2) (matrixCongr_refl x K)
    rw [Matrix.one_mul] at this
    exact matrixCongr_of_dvd hdv2 this
  have hcC' : Cng (alg ϖ ^ (M - (c1 + c2 + 1))) C' (sc.toBlocks₂₁.map alg) := by
    have := matrixCongr_mul (matrixCongr_refl x K') hg1c
    rw [Matrix.mul_one] at this
    exact matrixCongr_of_dvd hdv2 this
  exact finish zr alg X _ hs ρ1 P2 C C' hρ1 hP2 hCC' hC'C cjC (intertwining_swap_of_inverse hθ hCC' hC'C cjC)
    (fun _ => ⟨hP12, orth_of hC'C hsymC⟩) (fun γ => (hρ1' γ).1) hzP2 hzC hzC' (fun γ => (hρ1' γ).2.1)
    (fun γ => matrixCongr_of_dvd hdv (hρ1' γ).2.2) (fun γ => matrixCongr_of_dvd hdv (hcP2 γ)) hcC hcC'

end FramedDeformation.BlockRepPolarizedCase
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepresentationExistence
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction FramedDeformation.BlockRepresentationConclusion

theorem blockRepresentationFromTraces_of_rigidity (hR : RepOne) (hRig : FramedDeformation.LinearRigidityStatement.GeneralLinearRigidity) (hPZ : FramedDeformation.PatchedFullnessStatements.PointsDetectZero) : BlockRepresentationFromTraces := by
  intro l _ E m ϖ pol Δ _ θ a s sc fd hϖ hm hθ hs hsp hreg
  obtain ⟨hS1, hS2, hC, hC', cj1, cj2, ho⟩ := blockRep_toBlocks hs
  obtain ⟨c1, hc1⟩ := hR l E m ϖ Δ (fun γ => (s γ).toBlocks₁₁) fd hϖ hm hS1 hsp hreg
  have hS1θ : IsMatrixMonoidHom (fun γ => (s (θ γ)).toBlocks₁₁) :=
    ⟨fun γ γ' => by simp only [map_mul]; exact hS1.1 _ _, by simp only [map_one]; exact hS1.2⟩
  have hspθ : Spans (fun γ => (s (θ γ)).toBlocks₁₁) := by
    unfold Spans at hsp ⊢
    rw [← hsp]; congr 1
    ext Y; constructor
    · rintro ⟨γ, rfl⟩; exact ⟨θ γ, rfl⟩
    · rintro ⟨γ, rfl⟩; exact ⟨θ γ, by simp only [hθ]⟩
  obtain ⟨c2, hc2⟩ := hRig l E m ϖ Δ _ fd hϖ hm hS1θ hspθ
  refine ⟨c1 + c2 + 1, fun B z X g M hM hB hg hX hpts => ?_⟩
  obtain ⟨ρ1, hρ1, hρ1'⟩ := hc1 B z X g M (by omega) hB hg hX fun w hw => by
    obtain ⟨t, tc, hgr, htr⟩ := hpts w hw
    exact ⟨_, (blockRep_toBlocks hgr).1, htr⟩
  have hdv : (algebraMap (OE E) B.R ϖ) ^ (M - (c1 + c2 + 1)) ∣ (algebraMap (OE E) B.R ϖ) ^ (M - c1) :=
    pow_dvd_pow _ (by omega)
  have zc : ∀ N : Matrix (Fin m) (Fin m) (OE E), (N.map (algebraMap (OE E) B.R)).map z = N := fun N => by
    ext i j; simp
  by_cases hp : pol
  · exact FramedDeformation.BlockRepPolarizedCase.polCase fd hϖ hm hθ hs hp hPZ hc2 B z X g M hM hB hg hpts ρ1 hρ1 hρ1'
  · let alg : OE E →+* B.R := algebraMap (OE E) B.R
    let C0 := sc.toBlocks₁₂.map alg
    let C0' := sc.toBlocks₂₁.map alg
    have e1 : C0 * C0' = 1 := by
      simp only [C0, C0', ← Matrix.map_mul, hC]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have e2 : C0' * C0 = 1 := by
      simp only [C0, C0', ← Matrix.map_mul, hC']; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hS2e : ∀ γ, (s γ).toBlocks₂₂ = sc.toBlocks₂₁ * (s (θ γ)).toBlocks₁₁ * sc.toBlocks₁₂ := fun γ => by
      rw [Matrix.mul_assoc, ← cj1 γ, ← Matrix.mul_assoc, hC', Matrix.one_mul]
    refine finish (z : B.R →+* OE E) alg X _ hs ρ1 (fun γ => C0' * ρ1 (θ γ) * C0) C0 C0' hρ1 ⟨fun γ γ' => ?_, ?_⟩
      e1 e2 (fun γ => ?_) (fun γ => ?_) (fun h => absurd h hp) (fun γ => (hρ1' γ).1) (fun γ => ?_) (zc _) (zc _)
      (fun γ => (hρ1' γ).2.1) (fun γ => matrixCongr_of_dvd hdv (hρ1' γ).2.2) (fun γ => ?_) (matrixCongr_refl _ _) (matrixCongr_refl _ _)
    · simp only [map_mul, hρ1.1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C0 C0', e1, Matrix.one_mul]
    · simp only [map_one, hρ1.2, Matrix.mul_one, e2]
    · simp only [← Matrix.mul_assoc, e1, Matrix.one_mul]
    · simp only [hθ, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show ((C0' * ρ1 (θ γ) * C0).map z) = _
      rw [Matrix.map_mul, Matrix.map_mul, zc, zc, (hρ1' (θ γ)).1, hS2e]
    · show Cng _ (C0' * ρ1 (θ γ) * C0) _
      rw [hS2e, Matrix.map_mul, Matrix.map_mul]
      exact matrixCongr_mul (matrixCongr_mul (matrixCongr_refl _ _) (matrixCongr_of_dvd hdv (hρ1' (θ γ)).2.2)) (matrixCongr_refl _ _)

end FramedDeformation.BlockRepresentationExistence
end
end
section

namespace FramedDeformation.GlobalPatchedRing

theorem blockRepresentationFromTraces_of_generalLinear (h : RepOne) : BlockRepresentationFromTraces := FramedDeformation.BlockRepresentationExistence.blockRepresentationFromTraces_of_rigidity h generalLinearRigidity_holds FramedDeformation.PatchedFullnessStatements.pointsDetectZero_holds

end FramedDeformation.GlobalPatchedRing

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B} {K : ℕ}

theorem ultra (a b : Ql l) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

theorem hasRepNearIntegers_add {s t : Trc E' (K + 1)} (hs : Gd E s) (ht : Gd E t) : Gd E (s + t) := by
  obtain ⟨o, rfl, o₀, h⟩ := hs
  obtain ⟨o', rfl, o₀', h'⟩ := ht
  refine ⟨o + o', map_add _ _ _, o₀ + o₀', ?_⟩
  push_cast
  calc ‖(o : Ql l) + o' - (o₀ + o₀')‖ = ‖((o : Ql l) - o₀) + ((o' : Ql l) - o₀')‖ := by ring_nf
    _ ≤ _ := ultra _ _
    _ < 1 := max_lt h h'

theorem hasRepNearIntegers_mul {s t : Trc E' (K + 1)} (hs : Gd E s) (ht : Gd E t) : Gd E (s * t) := by
  obtain ⟨o, rfl, o₀, h⟩ := hs
  obtain ⟨o', rfl, o₀', h'⟩ := ht
  refine ⟨o * o', map_mul _ _ _, o₀ * o₀', ?_⟩
  push_cast
  have n1 : ‖(o' : Ql l)‖ ≤ 1 := LocalLiftingRing.nle o'
  have n2 : ‖(o₀ : Ql l)‖ ≤ 1 := LocalLiftingRing.nle o₀
  calc ‖(o : Ql l) * o' - o₀ * o₀'‖ = ‖((o : Ql l) - o₀) * o' + o₀ * ((o' : Ql l) - o₀')‖ := by ring_nf
    _ ≤ _ := ultra _ _
    _ < 1 := by
      rw [norm_mul, norm_mul]
      refine max_lt ?_ ?_
      · nlinarith [norm_nonneg ((o : Ql l) - o₀), norm_nonneg (o' : Ql l)]
      · nlinarith [norm_nonneg ((o' : Ql l) - o₀'), norm_nonneg (o₀ : Ql l)]

theorem hasRepNearIntegers_algebraMap (a : OE E) (ha : (a : Ql l) ∈ OE E') :
    Gd E (Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ (K + 1)}) (⟨a, ha⟩ : OE E')) :=
  ⟨_, rfl, a, by simp⟩

theorem hasRepNearIntegers_zero : Gd E (0 : Trc E' (K + 1)) := ⟨0, map_zero _, 0, by simp⟩
theorem hasRepNearIntegers_one : Gd E (1 : Trc E' (K + 1)) := ⟨1, map_one _, 1, by simp⟩

theorem good_rep (H : IntegralPointHypotheses B j E') {t : Trc E' (K + 1)} (ht : Gd E t) :
    ∃ (o : OE E') (b : B.R), Ideal.Quotient.mk _ o = t ∧ j b = o := by
  obtain ⟨o, ho, h⟩ := ht
  obtain ⟨b, hb⟩ := H.surj o h
  exact ⟨o, b, ho, hb⟩

theorem th_add (H : IntegralPointHypotheses B j E') {s t : Trc E' (K + 1)} (hs : Gd E s) (ht : Gd E t) :
    th j K (s + t) = th j K s + th j K t := by
  obtain ⟨o, b, ho, hb⟩ := good_rep H hs
  obtain ⟨o', b', ho', hb'⟩ := good_rep H ht
  rw [th_eq H ho hb, th_eq H ho' hb', th_eq H (o := o + o') (b := b + b') (by rw [map_add, ho, ho'])
    (by rw [map_add, hb, hb']; push_cast; rfl), map_add]

theorem th_mul (H : IntegralPointHypotheses B j E') {s t : Trc E' (K + 1)} (hs : Gd E s) (ht : Gd E t) :
    th j K (s * t) = th j K s * th j K t := by
  obtain ⟨o, b, ho, hb⟩ := good_rep H hs
  obtain ⟨o', b', ho', hb'⟩ := good_rep H ht
  rw [th_eq H ho hb, th_eq H ho' hb', th_eq H (o := o * o') (b := b * b') (by rw [map_mul, ho, ho'])
    (by rw [map_mul, hb, hb']; push_cast; rfl), map_mul]

theorem th_zero (H : IntegralPointHypotheses B j E') : th j K (0 : Trc E' (K + 1)) = 0 := by
  rw [th_eq H (o := 0) (b := 0) (map_zero _) (by simp), map_zero]
theorem th_one (H : IntegralPointHypotheses B j E') : th j K (1 : Trc E' (K + 1)) = 1 := by
  rw [th_eq H (o := 1) (b := 1) (map_one _) (by simp), map_one]

theorem th_alg (H : IntegralPointHypotheses B j E') (a : OE E) (ha : (a : Ql l) ∈ OE E') :
    th j K (Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ (K + 1)}) (⟨a, ha⟩ : OE E')) =
      algebraMap (OE E) (B.R ⧸ maximalIdeal B.R ^ K) a := by
  rw [th_eq H (o := ⟨a, ha⟩) (b := algebraMap (OE E) B.R a) rfl (by rw [AlgHom.commutes]; rfl)]
  rfl

theorem th_alg' (H : IntegralPointHypotheses B j E') (a : OE E) (o : OE E') (h : (o : Ql l) = a) :
    th j K (Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ (K + 1)}) o) =
      algebraMap (OE E) (B.R ⧸ maximalIdeal B.R ^ K) a := by
  rw [th_eq H (o := o) (b := algebraMap (OE E) B.R a) rfl (by rw [AlgHom.commutes, h]; rfl)]
  rfl

theorem good_alg' (a : OE E) (o : OE E') (h : (o : Ql l) = a) :
    Gd E (Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ (K + 1)}) o) :=
  ⟨_, rfl, a, by simp [h]⟩

theorem th_sum (H : IntegralPointHypotheses B j E') {ι : Type} (s : Finset ι) (f : ι → Trc E' (K + 1)) (hf : ∀ i, Gd E (f i)) :
    Gd E (∑ i ∈ s, f i) ∧ th j K (∑ i ∈ s, f i) = ∑ i ∈ s, th j K (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hasRepNearIntegers_zero, by simpa using th_zero H⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hasRepNearIntegers_add (hf a) ih.1, by rw [th_add H (hf a) ih.1, ih.2]⟩

end FramedDeformation.FramedLiftTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B} {K : ℕ}

theorem condition_neg {t : Trc E' (K + 1)} (ht : Gd E t) : Gd E (-t) := by
  obtain ⟨o, rfl, o₀, h⟩ := ht
  refine ⟨-o, map_neg _ _, -o₀, ?_⟩
  push_cast
  rw [show -(o : Ql l) - -(o₀ : Ql l) = -((o : Ql l) - o₀) by ring, norm_neg]
  exact h

theorem th_neg (H : IntegralPointHypotheses B j E') {t : Trc E' (K + 1)} (ht : Gd E t) : th j K (-t) = -th j K t := by
  have e := th_add H ht (condition_neg ht)
  rw [add_neg_cancel, th_zero H] at e
  exact (neg_eq_of_add_eq_zero_right e.symm).symm

def GdM (E : Cf l) {ι : Type} (M : Matrix ι ι (Trc E' (K + 1))) : Prop := ∀ a b, Gd E (M a b)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gdM_mul (H : IntegralPointHypotheses B j E') {M N : Matrix ι ι (Trc E' (K + 1))} (hM : GdM E M) (hN : GdM E N) :
    GdM E (M * N) ∧ (M * N).map (th j K) = M.map (th j K) * N.map (th j K) := by
  have h := fun a b => th_sum H (K := K) Finset.univ (fun s => M a s * N s b) fun s => hasRepNearIntegers_mul (hM a s) (hN s b)
  refine ⟨fun a b => by simpa [Matrix.mul_apply] using (h a b).1, ?_⟩
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [(h a b).2]
  exact Finset.sum_congr rfl fun s _ => th_mul H (hM a s) (hN s b)

theorem gdM_one (H : IntegralPointHypotheses B j E') : GdM E (1 : Matrix ι ι (Trc E' (K + 1))) ∧
    (1 : Matrix ι ι (Trc E' (K + 1))).map (th j K) = 1 := by
  refine ⟨fun a b => ?_, ?_⟩
  · by_cases h : a = b
    · subst h; simpa using (hasRepNearIntegers_one (E := E) (E' := E') (K := K))
    · simpa [Matrix.one_apply, h] using (hasRepNearIntegers_zero (E := E) (E' := E') (K := K))
  · ext a b
    by_cases h : a = b
    · subst h; simp [th_one H]
    · simp [Matrix.one_apply, h, th_zero H]

theorem gdM_add (H : IntegralPointHypotheses B j E') {M N : Matrix ι ι (Trc E' (K + 1))} (hM : GdM E M) (hN : GdM E N) :
    GdM E (M + N) ∧ (M + N).map (th j K) = M.map (th j K) + N.map (th j K) :=
  ⟨fun a b => hasRepNearIntegers_add (hM a b) (hN a b), by ext a b; exact th_add H (hM a b) (hN a b)⟩

theorem gdM_smul (H : IntegralPointHypotheses B j E') {c : Trc E' (K + 1)} {M : Matrix ι ι (Trc E' (K + 1))} (hc : Gd E c)
    (hM : GdM E M) : GdM E (c • M) ∧ (c • M).map (th j K) = th j K c • M.map (th j K) :=
  ⟨fun a b => hasRepNearIntegers_mul hc (hM a b), by ext a b; exact th_mul H hc (hM a b)⟩

theorem gdM_pow (H : IntegralPointHypotheses B j E') {M : Matrix ι ι (Trc E' (K + 1))} (hM : GdM E M) (e : ℕ) :
    GdM E (M ^ e) ∧ (M ^ e).map (th j K) = M.map (th j K) ^ e := by
  induction e with
  | zero => simpa using gdM_one H
  | succ e ih =>
    rw [pow_succ M e, pow_succ (M.map (th j K)) e]
    obtain ⟨h1, h2⟩ := gdM_mul H ih.1 hM
    exact ⟨h1, by rw [h2, ih.2]⟩

theorem gdM_sum (H : IntegralPointHypotheses B j E') {κ : Type} (s : Finset κ) (M : κ → Matrix ι ι (Trc E' (K + 1)))
    (hM : ∀ c, GdM E (M c)) :
    GdM E (∑ c ∈ s, M c) ∧ (∑ c ∈ s, M c).map (th j K) = ∑ c ∈ s, (M c).map (th j K) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun a b => by simpa using (hasRepNearIntegers_zero (E := E) (E' := E') (K := K)), ?_⟩
    ext a b; simp [th_zero H]
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc]
    obtain ⟨h1, h2⟩ := gdM_add H (hM c) ih.1
    exact ⟨h1, by rw [h2, ih.2]⟩

end FramedDeformation.FramedLiftTruncation
end
end
