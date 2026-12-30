import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing

noncomputable section
namespace FramedDeformation.NearPointGluing
open FramedDeformation.PatchedFullnessStatements
variable {m : ℕ} {pol : Prop}
section
variable {A B : Type} [CommRing A] [CommRing B]
theorem map_splitSymmetricForm₃ (φ : A →+* B) : (SplitSymmetricForm m A).map φ = SplitSymmetricForm m B := by
  ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite φ]
theorem b12 (φ : A →+* B) {X : BlockMatrix₃ m A} (h : X.toBlocks₁₂ = 0) : (X.map φ).toBlocks₁₂ = 0 := by
  ext i j; simpa [Matrix.toBlocks₁₂] using congrArg φ (congrFun (congrFun h i) j)
theorem b21 (φ : A →+* B) {X : BlockMatrix₃ m A} (h : X.toBlocks₂₁ = 0) : (X.map φ).toBlocks₂₁ = 0 := by
  ext i j; simpa [Matrix.toBlocks₂₁] using congrArg φ (congrFun (congrFun h i) j)
theorem b11 (φ : A →+* B) {X : BlockMatrix₃ m A} (h : X.toBlocks₁₁ = 0) : (X.map φ).toBlocks₁₁ = 0 := by
  ext i j; simpa [Matrix.toBlocks₁₁] using congrArg φ (congrFun (congrFun h i) j)
theorem b22 (φ : A →+* B) {X : BlockMatrix₃ m A} (h : X.toBlocks₂₂ = 0) : (X.map φ).toBlocks₂₂ = 0 := by
  ext i j; simpa [Matrix.toBlocks₂₂] using congrArg φ (congrFun (congrFun h i) j)
theorem omap (φ : A →+* B) {X : BlockMatrix₃ m A} {a : A} (h : X * SplitSymmetricForm m A * Xᵀ = a • SplitSymmetricForm m A) :
    X.map φ * SplitSymmetricForm m B * (X.map φ)ᵀ = φ a • SplitSymmetricForm m B := by
  have := congrArg (fun X : BlockMatrix₃ m A => X.map φ) h
  simp only [Matrix.map_mul, map_splitSymmetricForm₃] at this
  rw [Matrix.transpose_map] at this
  rw [this]; ext i j; rw [← map_splitSymmetricForm₃ φ]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
theorem identityComponent_map_block (φ : A →+* B) {X : BlockMatrix₃ m A} (h : IsIdentityComponentMultiplierOne pol X) : IsIdentityComponentMultiplierOne pol (X.map φ) :=
  ⟨b12 φ h.1, b21 φ h.2.1, fun hp => by simpa using omap φ (a := 1) (by simpa using h.2.2 hp)⟩
theorem identityComponent_mul {X Y : BlockMatrix₃ m A} (h : IsIdentityComponentMultiplierOne pol X) (h' : IsIdentityComponentMultiplierOne pol Y) : IsIdentityComponentMultiplierOne pol (X * Y) := by
  have b : (X * Y).toBlocks₁₂ = 0 ∧ (X * Y).toBlocks₂₁ = 0 := by
    rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y, h.1, h.2.1, h'.1, h'.2.1]
    simp [Matrix.fromBlocks_multiply]
  refine ⟨b.1, b.2, fun hp => ?_⟩
  rw [Matrix.transpose_mul, show X * Y * SplitSymmetricForm m A * (Yᵀ * Xᵀ) = X * (Y * SplitSymmetricForm m A * Yᵀ) * Xᵀ by
    simp only [Matrix.mul_assoc], h'.2.2 hp, h.2.2 hp]
theorem identityComponent_one : IsIdentityComponentMultiplierOne pol (1 : BlockMatrix₃ m A) := by
  refine ⟨?_, ?_, fun _ => by simp⟩ <;> ext i j <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
theorem blockRep_map (φ : A →+* B) {Δ : Type} [Group Δ] {θ : Δ →* Δ} {a : Δ → A} {t : Δ → BlockMatrix₃ m A} {tc : BlockMatrix₃ m A}
    (h : GRep pol θ a t tc) : GRep pol θ (fun γ => φ (a γ)) (fun γ => (t γ).map φ) (tc.map φ) := by
  have one : (1 : BlockMatrix₃ m A).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  refine ⟨fun γ γ' => ?_, ?_, fun γ => ⟨b12 φ (h.ev γ).1, b21 φ (h.ev γ).2⟩, ⟨b11 φ h.od.1, b22 φ h.od.2⟩, ?_,
    fun γ => ?_, fun hp => ⟨fun γ => omap φ ((h.orth hp).1 γ), ?_⟩⟩
  · rw [h.hom, Matrix.map_mul]
  · rw [h.one, one]
  · rw [← Matrix.map_mul, h.sq, one]
  · rw [← Matrix.map_mul, h.cj, Matrix.map_mul]
  · simpa using omap φ (a := 1) (by simpa using (h.orth hp).2)
theorem tr_map (φ : A →+* B) (X : BlockMatrix₃ m A) : (X.map φ).toBlocks₁₁.trace = φ X.toBlocks₁₁.trace := by
  simp [Matrix.trace, Matrix.toBlocks₁₁]
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem unit_near {κ : Type} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ (Ql l)} (h : ∀ i j, ‖(X - 1) i j‖ < 1) :
    IsUnit X := by
  refine Matrix.mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero X.mulVecLin).2 fun v hv => ?_)
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) ⟨i₀, Finset.mem_univ _⟩
  have hp : 0 < ‖v i‖ := (norm_pos_iff.2 hi₀).trans_le (hi _ (Finset.mem_univ _))
  have e : -v i = ∑ j, (X - 1) i j * v j := by
    have := congrFun (Matrix.sub_mulVec X 1 v) i
    rw [show X *ᵥ v = 0 from hv, Matrix.one_mulVec] at this
    simpa [Matrix.mulVec, dotProduct] using this.symm
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (⟨i, Finset.mem_univ _⟩ :
    (Finset.univ : Finset κ).Nonempty) fun j => (X - 1) i j * v j
  rw [← e, norm_neg, norm_mul] at hj
  have := (mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg ((X - 1) i j)))
  nlinarith [h i j]
theorem near_pt (fd : FiniteDimensional ℚ_[l] E) {Ω : CompleteNoetherianLocalAlgebra E} (w : Pt Ω) {X : BlockMatrix₃ m Ω.R}
    (h : ∀ i j, (X - 1) i j ∈ maximalIdeal Ω.R) (i j) : ‖(X.map w - 1) i j‖ < 1 := by
  obtain ⟨c, hc, hb⟩ := (LocalLiftingRing.ptInt l E Ω w fd).2.1
  have := hb 1 _ (by rw [pow_one]; exact h i j)
  rw [pow_one] at this
  refine lt_of_le_of_lt (le_of_eq_of_le ?_ this) hc
  simp [Matrix.one_apply, apply_ite w]

theorem glue : Glue := by
  intro l _ E m q k D U ex Q Z c₀ h a ξ₀ ε B' Ω j ρ ρc g g' α ηv Xv g₀ hD hA hC hle hF hn hsq ha1 ha hR hρ hnr htr
    hpt hg hg' e1 e2 hgm hα w hw
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hpt (w.comp j) hw
  have iF : ∀ γ : GaloisSequenceSubgroup₂ D, IsSequenceInSubgroup (Gal D.F) γ.1 := fun γ n => hle (γ.2 n trivial)
  have cF : IsSequenceInSubgroup (Gal D.F) (cst c₀) := fun _ => hF
  have G1 := patchedRingMapShape_holds l E m q k D U Z c₀ h a (Ql l) ψ (fun γ => (a γ.1 : Ql l)) hA hle hF hn hsq ha1 ha
    fun _ => rfl
  have G2 := blockRep_map (w.comp j : B'.R →+* Ql l) hρ
  simp only [RingHom.coe_coe, AlgHom.commutes] at G2
  obtain ⟨κ, k1, k2, k3, k4⟩ := hR _ _ _ _ G1 G2 (fun γ => ⟨a4 _ (iF γ), (hnr (w.comp j)).1 γ⟩) (a4 _ cF)
    (hnr (w.comp j)).2 fun γ => by
      refine (tr_map (ψ : Z.R.R →+* Ql l) _).trans ((a5 γ).trans ?_)
      rw [← htr]; exact (tr_map (w.comp j : B'.R →+* Ql l) _).symm
  have uk := unit_near k2
  obtain ⟨ψ₁, b1, b2, b3⟩ := hC.frm ψ κ (fun _ => 1) k1 k2 fun _ => ⟨identityComponent_one, by simp⟩
  have n1 := near_pt hD.fd w fun i j => (hgm i j).1
  have n2 := fun v => near_pt hD.fd w (hα v).2
  have z1 : IsIdentityComponentMultiplierOne D.pol (g.map w) := identityComponent_map_block (w : Ω.R →+* Ql l) hg
  have z2 : ∀ v, IsIdentityComponentMultiplierOne D.pol ((α v).map w) := fun v => identityComponent_map_block (w : Ω.R →+* Ql l) (hα v).1
  obtain ⟨ψ₂, c1, c2, c3⟩ := hC.frm ψ₁ (g.map w) (fun v => (α v).map w) z1 n1 fun v => ⟨z2 v, n2 v⟩
  have e1' : g.map w * g'.map w = 1 := by
    rw [← Matrix.map_mul, e1]; exact Matrix.map_one _ (map_zero w) (map_one w)
  have fin : ∀ γ (X : BlockMatrix₃ m B'.R), IsSequenceInSubgroup (Gal D.F) γ → X.map (w.comp j) * κ = κ * (Z.r γ).map ψ →
      (Z.r γ).map ψ₂ = (g * X.map j * g').map w := fun γ X hγ hX => by
    have s1 : (Z.r γ).map ψ₁ = X.map (w.comp j) := uk.mul_right_cancel ((b1 γ hγ).trans hX.symm)
    rw [Matrix.map_mul, Matrix.map_mul, show (X.map j).map w = X.map (w.comp j) from rfl, ← s1, ← c1 γ hγ,
      Matrix.mul_assoc, e1', Matrix.mul_one]
  refine ⟨ψ₂, fun γ => fin _ _ (iF γ) (k3 γ), fin _ _ cF k4, c2, fun i b => by rw [c3, b3, a2]; rfl, ?_⟩
  refine hD.inv _ _ (fun v => (α v).map w * g.map w * κ) (fun v => ⟨identityComponent_mul (identityComponent_mul (z2 v) z1) k1,
    ((unit_near (n2 v)).mul (unit_near n1)).mul uk⟩) (fun v x hx => ?_) a3
  have xF : IsSequenceInSubgroup (Gal D.F) fun _ => x := fun _ => NilpotentCoefficientSetting.framedPlace_decompositionGroup_le v hx
  have p0 := congrArg (fun X : BlockMatrix₃ m Z.R.R => X.map ψ) (hA.cls v x hx)
  have p2 := congrArg (fun X : BlockMatrix₃ m Z.R.R => X.map ψ₂) (hA.cls v x hx)
  simp only [Matrix.map_mul, a1, c2, mul_one, one_mul] at p0 p2
  change ((D.ρ v x).map Z.f).map ψ₂ * _ = _ * ((D.ρ v x).map Z.f).map ψ
  rw [p0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p2, Matrix.mul_assoc _ _ (g.map w), c1 _ xF]
  simp only [Matrix.mul_assoc]
  rw [b1 _ xF]
end FramedDeformation.NearPointGluing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing

noncomputable section
namespace FramedDeformation.FramedLiftFibre
open FramedDeformation.PatchedFullnessStatements FramedDeformation.NearPointGluing

theorem eq_one_of_lieCoord_sub_one_eq_zero {m : ℕ} {pol : Prop} {A : Type} [CommRing A] {X : BlockMatrix₃ m A} (h : IsIdentityComponentMultiplierOne pol X)
    (e : ∀ x, blockCoordinate₂ pol (X - 1) x = 0) : X = 1 := by
  have e1 : X.toBlocks₁₁ = 1 := by
    ext i j
    have := e ⟨(true, i, j), fun _ => rfl⟩
    simpa [blockCoordinate₂, Matrix.toBlocks₁₁, sub_eq_zero, Matrix.one_apply] using this
  have e2 : X.toBlocks₂₂ = 1 := by
    by_cases hp : pol
    · have o := h.2.2 hp
      rw [← Matrix.fromBlocks_toBlocks X, h.1, h.2.1, e1] at o
      simp only [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at o
      simpa using congrArg Matrix.toBlocks₂₁ o
    · ext i j
      have := e ⟨(false, i, j), fun h => absurd h hp⟩
      simpa [blockCoordinate₂, Matrix.toBlocks₂₂, sub_eq_zero, Matrix.one_apply] using this
  rw [← Matrix.fromBlocks_toBlocks X, h.1, h.2.1, e1, e2, Matrix.fromBlocks_one]
theorem lieCoord_map_sub_one {m : ℕ} {pol : Prop} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (X : BlockMatrix₃ m A) (x) :
    blockCoordinate₂ pol (X.map φ - 1) x = φ (blockCoordinate₂ pol (X - 1) x) := by
  unfold blockCoordinate₂
  split_ifs <;> simp [Matrix.one_apply, apply_ite φ]

theorem fib : Fib := by
  intro l _ E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ c₀ h a hm B' Ω ι z' j y xs ρ ρc g g' α ψ hC hD hI hα hη htr hG hS
    hz hiso hy hxs hker hρ hρc hg e1 e2 cg cα r1 r2 r3 r4 r5 hψ P hP hle hmap
  have inj : Function.Injective (Algebra.ofId (OE E) (Ql l)) := Subtype.val_injective
  have ker : RingHom.ker y.pt = RingHom.ker y := by
    ext r
    exact ⟨fun h => inj (h.trans (map_zero _).symm), fun h => by
      change Algebra.ofId (OE E) (Ql l) (y r) = 0
      rw [show y r = 0 from h, map_zero]⟩
  have key : ∀ r, ψ r - algebraMap _ _ (ξ₀ r) ∈ P := fun r => by
    have : ψ (r - algebraMap _ _ (ξ₀ r)) ∈ P := hmap (Ideal.mem_map_of_mem _ (by
      rw [RingHom.mem_ker, hψ]
      change Algebra.ofId (OE E) (Ql l) (ξ₀ _) = 0
      simp))
    rwa [map_sub, AlgHom.commutes] at this
  rw [ker] at hle ⊢
  have yj : ∀ b, y (j b) = z' b := fun b => AlgHom.congr_fun hy b
  have zi : ∀ b, z' (ι b) = z₀ b := fun b => AlgHom.congr_fun hz b
  have p0 : P.comap (j.comp ι) = RingHom.ker z₀ := by
    refine hI.iso _ (Ideal.comap_isPrime _ _) (fun b hb => ?_) (fun i b => ?_) fun γ hγ => ?_
    · rw [RingHom.mem_ker, ← zi, ← yj]; exact hle hb
    · have := key (Z.η i b)
      rwa [hη, map_zero, sub_zero, r4] at this
    · have := key (Z.r γ).toBlocks₁₁.trace
      rw [r5 γ hγ, htr γ hγ] at this
      rw [Ideal.mem_comap, map_sub, AlgHom.commutes]; exact this
  have p1 : P.comap j = RingHom.ker z' := by
    refine hiso _ (Ideal.comap_isPrime _ _) (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
    · rw [RingHom.mem_ker, ← yj]; exact hle hb
    · rw [← p0] at hb; exact hb
  have key' : ∀ b, j b - algebraMap _ _ (z' b) ∈ P := fun b => by
    have : b - algebraMap _ _ (z' b) ∈ P.comap j := by rw [p1, RingHom.mem_ker]; simp
    rwa [Ideal.mem_comap, map_sub, AlgHom.commutes] at this
  let mk : Ω.R →+* Ω.R ⧸ P := Ideal.Quotient.mk P
  let π : (Ω.R ⧸ P) →ₐ[OE E] OE E := Ideal.Quotient.liftₐ P y fun _ h => hle h
  have one : (1 : BlockMatrix₃ m Ω.R).map mk = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have com : ∀ (R : BlockMatrix₃ m Z.R.R) (Y : BlockMatrix₃ m B'.R), Y.map z' = R.map ξ₀ → R.map ψ = g * Y.map j * g' →
      (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) * g.map mk = g.map mk * (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) := by
    intro R Y h1 h2
    have s1 : (R.map ψ).map mk = (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) :=
      Matrix.ext fun i i' => Ideal.Quotient.eq.2 (key _)
    have s2 : (Y.map j).map mk = (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) := by
      rw [← h1]; exact Matrix.ext fun i i' => Ideal.Quotient.eq.2 (key' _)
    conv_lhs => rw [← s1, h2]
    rw [← Matrix.map_mul, Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.map_mul, s2]
  have gy : g.map y = 1 := eq_one_of_lieCoord_sub_one_eq_zero (identityComponent_map_block (y : Ω.R →+* OE E) hg) fun x => by
    refine (lieCoord_map_sub_one (y : Ω.R →+* OE E) g x).trans ?_
    rw [cg]; unfold vg
    split_ifs
    · exact hxs _
    · exact map_zero _
  have g1 : g.map mk = 1 := hC l E m D.pol _ _ _ _ _ (Ω.R ⧸ P) π (g.map mk) ⟨0, hm⟩ hD.fd hG hS (identityComponent_map_block mk hg) gy
    (fun γ => com _ _ (hρ γ) (r1 γ)) (com _ _ hρc r2) fun hp => by
      have := cg (x0 m D.pol hm)
      rw [vg, dif_neg (by simp [hp])] at this
      have e : g (Sum.inl ⟨0, hm⟩) (Sum.inl ⟨0, hm⟩) = 1 := by simpa [blockCoordinate₂, x0, sub_eq_zero] using this
      rw [Matrix.map_apply, e, map_one]
  have mem : ∀ (Y : BlockMatrix₃ m Ω.R) x, Y.map mk = 1 → blockCoordinate₂ D.pol (Y - 1) x ∈ P := fun Y x hY => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine (lieCoord_map_sub_one mk Y x).symm.trans ?_
    rw [hY, sub_self]; unfold blockCoordinate₂; split_ifs <;> rfl
  refine le_antisymm hle (hker.trans (sup_le (Ideal.map_le_iff_le_comap.2 p1.ge) (Ideal.span_le.2 ?_)))
  rintro _ ⟨(⟨x, hx⟩ | ⟨v, x⟩), rfl⟩
  · have := mem g x g1
    rwa [cg, vg, dif_pos hx] at this
  · rw [← cα]
    refine mem _ x ?_
    rw [← r3]
    refine Matrix.ext fun i i' => (Ideal.Quotient.eq.2 (key _)).trans ?_
    rw [show ξ₀ (Z.α v i i') = (1 : BlockMatrix₃ m (OE E)) i i' from congrFun (congrFun (hα v) i) i',
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
end FramedDeformation.FramedLiftFibre
end
end
section

open FramedDeformation.PatchedFullnessStatements

theorem FramedDeformation.GlobalPatchedRing.full_holds (hPG : FramedDeformation.GlobalPatchedRing.PtGlue) (hCD : FramedDeformation.GlobalPatchedRing.CopDom) (hCh : FramedDeformation.GlobalPatchedRing.Chart) (hRG : FramedDeformation.GlobalPatchedRing.BlockGroupRigidity)
    (hRp : FramedDeformation.GlobalPatchedRing.BlockRepresentationFromTraces) (hCe : FramedDeformation.GlobalPatchedRing.CentraliserOverDomain) (hD : FramedDeformation.T.Dilate) (hF : FramedDeformation.T.FibDim) : FramedDeformation.GlobalPatchedRing.Full :=
  FramedDeformation.PatchedFullnessProof.full tangentCount_holds uLm_holds patchedRingMapShape_holds seed_holds dilatedPointsGivePatchedPoints_holds congruenceImpliesNear_holds pointsDetectZero_holds FramedDeformation.NearPointGluing.glue
    FramedDeformation.FramedLiftFibre.fib conjugationFrameVariableCount_holds FramedDeformation.PatchedFullnessTrace.trC hPG hCD hCh hRG hRp hCe (FramedDeformation.GlobalPatchedRing.dilInj_of hD hF) hF

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PatchedGenerationStatements

structure Frm {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k)
    (U : Ultrafilter ℕ) : Prop where
  mul : ∀ γ γ', IsSequenceInSubgroup (Gal D.F) γ → IsSequenceInSubgroup (Gal D.F) γ' → Z.r (γ * γ') = Z.r γ * Z.r γ'
  one : Z.r 1 = 1
  ev : ∀ γ, IsSequenceInSubgroup (Gal D.L) γ → (Z.r γ).toBlocks₁₂ = 0 ∧ (Z.r γ).toBlocks₂₁ = 0
  od : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (∀ n, γ n ∉ Gal D.L) → (Z.r γ).toBlocks₁₁ = 0 ∧ (Z.r γ).toBlocks₂₂ = 0
  orth : D.pol → ∀ γ x, IsSequenceInSubgroup (Gal D.F) γ → IsUltrafilterLimit U (fun n => D.a (γ n)) x →
    Z.r γ * SplitSymmetricForm m _ * (Z.r γ)ᵀ = algebraMap _ Z.R.R x • SplitSymmetricForm m _
  gz : ∀ v, IsIdentityComponentMultiplierOne D.pol (Z.α v) ∧ ∀ i j, (Z.α v - 1) i j ∈ maximalIdeal Z.R.R
  eta : ∀ i b, Z.η i b ∈ maximalIdeal Z.R.R
  cls : ClassifiesLocalLifts D (fun g => Z.r fun _ => g) Z.α Z.f

def PatchedFraming : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → Frm W.pat U
def PatchedCoordsGenerate : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → (U : Filter ℕ) ≤ atTop →
  ∀ (v₀ : InfinitePlace D.F) (x : W.pat.R.R) (K : ℕ), ∃ y ∈ Algebra.adjoin (OE E)
    {x | (∃ γ, IsSequenceInSubgroup (Gal D.L) γ ∧ ∃ i j, x = W.pat.r γ i j) ∨ (∃ i j, x = W.pat.r (fun _ => (D.c v₀ : G)) i j) ∨
      (∃ v i j, x = W.pat.α v i j) ∨ ∃ i b, x = W.pat.η i b}, x - y ∈ maximalIdeal W.pat.R.R ^ K
def DenseSequencesSuffice : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → (U : Filter ℕ) ≤ atTop →
  ∀ Dn : ℕ → Set G, (∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) ⊆ closure (Dn n)) → ∀ γ, IsSequenceInSubgroup (Gal D.L) γ →
    ∃ γ', (∀ n, γ' n ∈ Dn n) ∧ W.pat.r γ' = W.pat.r γ

theorem patchedRingGeneration_of (h1 : PatchedFraming) (h2 : PatchedCoordsGenerate) (h3 : DenseSequencesSuffice) : PatchedRingGeneration := by
  intro l _ E m q k D U ex Q W hD hU
  have F := h1 l E m q k D U ex Q W hD
  exact ⟨F.mul, F.one, F.ev, F.od, F.orth, F.gz, F.eta, F.cls, h2 l E m q k D U ex Q W hD hU,
    h3 l E m q k D U ex Q W hD hU⟩
end FramedDeformation.GlobalPatchedRing.PatchedGenerationStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PatchedFramingProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

abbrev evalAtLevel₂ (W : Raw D U ex Q) (n : ℕ) : (∀ n, (W.Rn n).R) →+* (W.Rn n).R :=
  Pi.evalRingHom (fun n => (W.Rn n).R) n
abbrev LL (W : Raw D U ex Q) : (∀ n, (W.Rn n).R) →+* W.R.R := (W.L : (∀ n, (W.Rn n).R) →+* W.R.R)

theorem matrix_pi_ext {W : Raw D U ex Q} {ι κ : Type} {X Y : Matrix ι κ (∀ n, (W.Rn n).R)}
    (h : ∀ n, X.map (evalAtLevel₂ W n) = Y.map (evalAtLevel₂ W n)) : X = Y := by
  ext i j n; exact congrFun (congrFun (h n) i) j

def piRepresentationMatrix (W : Raw D U ex Q) (γ : ℕ → G) : BlockMatrix₃ m (∀ n, (W.Rn n).R) := Matrix.of fun i j n => W.r n (γ n) i j
def piFramingMatrix (W : Raw D U ex Q) (v : FramedPlace D.F D.T) : BlockMatrix₃ m (∀ n, (W.Rn n).R) :=
  Matrix.of fun i j n => W.α n v i j

theorem r_eq (W : Raw D U ex Q) (γ : ℕ → G) : W.pat.r γ = (piRepresentationMatrix W γ).map (LL W) := by ext; rfl
theorem a_eq (W : Raw D U ex Q) (v : FramedPlace D.F D.T) : W.pat.α v = (piFramingMatrix W v).map (LL W) := by ext; rfl
theorem piRepresentationMatrix_map_eval (W : Raw D U ex Q) (γ : ℕ → G) (n : ℕ) : (piRepresentationMatrix W γ).map (evalAtLevel₂ W n) = W.r n (γ n) := by
  ext; rfl
theorem piFramingMatrix_map_eval (W : Raw D U ex Q) (v : FramedPlace D.F D.T) (n : ℕ) : (piFramingMatrix W v).map (evalAtLevel₂ W n) = W.α n v := by
  ext; rfl

theorem one_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (1 : BlockMatrix₃ m A).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)
theorem zero_map {A B ι κ : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (0 : Matrix ι κ A).map f = 0 := Matrix.map_zero _ (map_zero f)
theorem J_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (SplitSymmetricForm m A).map f = SplitSymmetricForm m B := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_map]
theorem b12 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : BlockMatrix₃ m A) :
    (X.map f).toBlocks₁₂ = X.toBlocks₁₂.map f := by ext; rfl
theorem b21 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : BlockMatrix₃ m A) :
    (X.map f).toBlocks₂₁ = X.toBlocks₂₁.map f := by ext; rfl
theorem b11 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : BlockMatrix₃ m A) :
    (X.map f).toBlocks₁₁ = X.toBlocks₁₁.map f := by ext; rfl
theorem b22 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : BlockMatrix₃ m A) :
    (X.map f).toBlocks₂₂ = X.toBlocks₂₂.map f := by ext; rfl
theorem smul_map {A B ι κ : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : A) (X : Matrix ι κ A) :
    (c • X).map f = f c • X.map f := by ext; simp

theorem zero_of {W : Raw D U ex Q} {ι κ : Type} (X : Matrix ι κ (∀ n, (W.Rn n).R))
    (h : ∀ n, X.map (evalAtLevel₂ W n) = 0) : X.map (LL W) = 0 := by
  have hX : X = 0 := matrix_pi_ext fun n => by rw [h n, zero_map]
  rw [hX, zero_map]

theorem L_zero (W : Raw D U ex Q) (y : ∀ n, (W.Rn n).R)
    (h : ∀ K, ∀ᶠ n in (U : Filter ℕ), y n ∈ maximalIdeal (W.Rn n).R ^ K) : W.L y = 0 := by
  have : W.L y ∈ ⨅ K : ℕ, maximalIdeal W.R.R ^ K := Ideal.mem_iInf.2 fun K => (W.lim.iff K y).2 (h K)
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top, Ideal.mem_bot] at this
theorem L_mem (W : Raw D U ex Q) (y : ∀ n, (W.Rn n).R) (K : ℕ)
    (h : ∀ n, y n ∈ maximalIdeal (W.Rn n).R ^ K) : W.L y ∈ maximalIdeal W.R.R ^ K :=
  (W.lim.iff K y).2 (Eventually.of_forall h)

theorem alg_pow (A : CompleteNoetherianLocalAlgebra E) (o : OE E) (K : ℕ) (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    algebraMap (OE E) A.R o ∈ maximalIdeal A.R ^ K := by
  obtain ⟨u, rfl⟩ := LocalLiftingRing.dvd_of_norm (a := (l : OE E) ^ K) (b := o)
    (by push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne) (by push_cast; simpa [norm_pow] using h)
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (A.lam _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one) K)

theorem mem_gal_base_of_mem_gal (hD : D.Ok) {g : G} (h : g ∈ Gal D.L) : g ∈ Gal D.F :=
  IntermediateField.fixingSubgroup_le hD.cm.le h

theorem frm (W : Raw D U ex Q) (hD : D.Ok) : PatchedGenerationStatements.Frm W.pat U where
  mul γ γ' h h' := by
    show (piRepresentationMatrix W (γ * γ')).map (LL W) = (piRepresentationMatrix W γ).map (LL W) * (piRepresentationMatrix W γ').map (LL W)
    rw [← Matrix.map_mul]
    congr 1
    refine matrix_pi_ext fun n => ?_
    rw [Matrix.map_mul, piRepresentationMatrix_map_eval, piRepresentationMatrix_map_eval, piRepresentationMatrix_map_eval]
    exact (W.glb n).1.lift.gh.hom _ (h n) _ (h' n)
  one := by
    show (piRepresentationMatrix W 1).map (LL W) = 1
    rw [← one_map (LL W)]
    congr 1
    refine matrix_pi_ext fun n => ?_
    rw [piRepresentationMatrix_map_eval, one_map]
    exact (W.glb n).1.lift.gh.one
  ev γ h := by
    show ((piRepresentationMatrix W γ).map (LL W)).toBlocks₁₂ = 0 ∧ ((piRepresentationMatrix W γ).map (LL W)).toBlocks₂₁ = 0
    rw [b12, b21]
    exact ⟨zero_of _ fun n => by
        rw [← b12, piRepresentationMatrix_map_eval]; exact ((W.glb n).1.lift.gh.ev _ (mem_gal_base_of_mem_gal hD (h n)) (h n)).1,
      zero_of _ fun n => by
        rw [← b21, piRepresentationMatrix_map_eval]; exact ((W.glb n).1.lift.gh.ev _ (mem_gal_base_of_mem_gal hD (h n)) (h n)).2⟩
  od γ h h' := by
    show ((piRepresentationMatrix W γ).map (LL W)).toBlocks₁₁ = 0 ∧ ((piRepresentationMatrix W γ).map (LL W)).toBlocks₂₂ = 0
    rw [b11, b22]
    exact ⟨zero_of _ fun n => by
        rw [← b11, piRepresentationMatrix_map_eval]; exact ((W.glb n).1.lift.gh.od _ (h n) (h' n)).1,
      zero_of _ fun n => by
        rw [← b22, piRepresentationMatrix_map_eval]; exact ((W.glb n).1.lift.gh.od _ (h n) (h' n)).2⟩
  orth hp γ x h hx := by
    have e1 : piRepresentationMatrix W γ * SplitSymmetricForm m _ * (piRepresentationMatrix W γ)ᵀ =
        (fun n => algebraMap (OE E) (W.Rn n).R (D.a (γ n))) • SplitSymmetricForm m _ := by
      refine matrix_pi_ext fun n => ?_
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, piRepresentationMatrix_map_eval, J_map, smul_map, J_map]
      exact (W.glb n).1.lift.gh.orth hp _ (h n)
    have e2 : W.L (fun n => algebraMap (OE E) (W.Rn n).R (D.a (γ n))) = algebraMap _ W.R.R x := by
      rw [← W.L.commutes x, ← sub_eq_zero, ← map_sub]
      refine L_zero W _ fun K => ?_
      have hK : (0 : ℝ) < ‖(l : Ql l)‖ ^ K := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) K
      filter_upwards [Metric.tendsto_nhds.1 hx _ hK] with n hn
      have : (fun n => algebraMap (OE E) (W.Rn n).R (D.a (γ n))) n - (algebraMap (OE E) (∀ n, (W.Rn n).R) x) n =
          algebraMap (OE E) (W.Rn n).R (D.a (γ n) - x) := by
        rw [map_sub]; rfl
      rw [Pi.sub_apply, this]
      refine alg_pow _ _ K ?_
      rw [dist_eq_norm] at hn
      exact_mod_cast hn.le
    show (piRepresentationMatrix W γ).map (LL W) * SplitSymmetricForm m W.R.R * ((piRepresentationMatrix W γ).map (LL W))ᵀ = algebraMap (OE E) W.R.R x • SplitSymmetricForm m W.R.R
    rw [← J_map (LL W), ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, e1, smul_map]
    exact congrArg₂ _ e2 rfl
  gz v := by
    show IsIdentityComponentMultiplierOne D.pol ((piFramingMatrix W v).map (LL W)) ∧ ∀ i j, ((piFramingMatrix W v).map (LL W) - 1) i j ∈ maximalIdeal W.R.R
    refine ⟨⟨?_, ?_, fun hp => ?_⟩, fun i j => ?_⟩
    · rw [b12]
      exact zero_of _ fun n => by rw [← b12, piFramingMatrix_map_eval]; exact ((W.glb n).1.gz v).1.1
    · rw [b21]
      exact zero_of _ fun n => by rw [← b21, piFramingMatrix_map_eval]; exact ((W.glb n).1.gz v).1.2.1
    · rw [← J_map (LL W), ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
      congr 1
      refine matrix_pi_ext fun n => ?_
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, piFramingMatrix_map_eval, J_map]
      exact ((W.glb n).1.gz v).1.2.2 hp
    · rw [← one_map (LL W), ← Matrix.map_sub _ (map_sub (LL W))]
      have hm := L_mem W ((piFramingMatrix W v - 1) i j) 1 fun n => by
        have e : (piFramingMatrix W v - 1).map (evalAtLevel₂ W n) = W.α n v - 1 := by rw [Matrix.map_sub _ (map_sub (evalAtLevel₂ W n)), piFramingMatrix_map_eval, one_map]
        have := congrFun (congrFun e i) j
        simp only [Matrix.map_apply] at this
        rw [pow_one]
        change evalAtLevel₂ W n ((piFramingMatrix W v - 1) i j) ∈ _
        rw [this]
        exact ((W.glb n).1.gz v).2 i j
      rw [pow_one] at hm
      exact hm
  eta i b := by
    show W.L (fun n => W.η n i b) ∈ maximalIdeal W.R.R
    have := L_mem W (fun n => W.η n i b) 1 fun n => by rw [pow_one]; exact (W.glb n).1.eta i b
    rwa [pow_one] at this
  cls v g hg := by
    show (D.ρ v g).map (W.π₀.comp W.f₀) * (piFramingMatrix W v).map (LL W) = (piFramingMatrix W v).map (LL W) * (piRepresentationMatrix W fun _ => g).map (LL W)
    have e0 : (D.ρ v g).map (W.π₀.comp W.f₀) = ((D.ρ v g).map fun x => (fun n => W.π n (W.f₀ x) : ∀ n, (W.Rn n).R)).map (LL W) := by
      ext i j; exact W.hπ _
    rw [e0, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    refine matrix_pi_ext fun n => ?_
    rw [Matrix.map_mul, Matrix.map_mul, piFramingMatrix_map_eval, piRepresentationMatrix_map_eval]
    exact (W.cls n) v g hg

end FramedDeformation.GlobalPatchedRing.PatchedFramingProof

namespace FramedDeformation.GlobalPatchedRing
theorem patchedFraming_holds : PatchedGenerationStatements.PatchedFraming := fun _ _ _ _ _ _ _ _ _ _ W hD => PatchedFramingProof.frm W hD
end FramedDeformation.GlobalPatchedRing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing.PatchedFramingProof

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.DenseSequenceApproxProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

theorem near (W : Raw D U ex Q) (hD : D.Ok) (S : Set G) (hS : S ⊆ Gal D.L ∧ (Gal D.L : Set G) ⊆ closure S)
    (n : ℕ) (g : G) (hg : g ∈ Gal D.L) : ∃ g' ∈ S, ∀ i j, W.r n g' i j - W.r n g i j ∈ maximalIdeal (W.Rn n).R ^ n := by
  obtain ⟨N, hN, hc⟩ := (W.glb n).1.lift.cont n
  have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (Gal N : Set G)) := (isOpen_Gal N).preimage (continuous_const_mul _)
  have h1 : g ∈ (fun x => g⁻¹ * x) ⁻¹' (Gal N : Set G) := by
    simp only [Set.mem_preimage, inv_mul_cancel]; exact (Gal N).one_mem
  obtain ⟨g', hg'1, hg'2⟩ := mem_closure_iff.1 (hS.2 hg) _ ho h1
  refine ⟨g', hg'2, fun i j => ?_⟩
  have hL : g⁻¹ * g' ∈ Gal D.L := (Gal D.L).mul_mem ((Gal D.L).inv_mem hg) (hS.1 hg'2)
  have e : W.r n g' = W.r n g * W.r n (g⁻¹ * g') := by
    rw [← (W.glb n).1.lift.gh.hom _ (mem_gal_base_of_mem_gal hD hg) _ (mem_gal_base_of_mem_gal hD hL), mul_inv_cancel_left]
  have e2 : W.r n g' - W.r n g = W.r n g * (W.r n (g⁻¹ * g') - 1) := by rw [e, mul_sub, mul_one]
  have := congrFun (congrFun e2 i) j
  rw [Matrix.sub_apply] at this
  rw [this, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (hc _ (mem_gal_base_of_mem_gal hD hL) hg'1 c j)

theorem exists_dense_sequence_eq (W : Raw D U ex Q) (hD : D.Ok) (hU : (U : Filter ℕ) ≤ atTop) (Dn : ℕ → Set G)
    (hDn : ∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) ⊆ closure (Dn n)) (γ : ℕ → G) (hγ : IsSequenceInSubgroup (Gal D.L) γ) :
    ∃ γ', (∀ n, γ' n ∈ Dn n) ∧ W.pat.r γ' = W.pat.r γ := by
  choose γ' h1 h2 using fun n => near W hD (Dn n) (hDn n) n (γ n) (hγ n)
  refine ⟨γ', h1, ?_⟩
  ext i j
  show W.L (fun n => W.r n (γ' n) i j) = W.L (fun n => W.r n (γ n) i j)
  rw [← sub_eq_zero, ← map_sub]
  refine L_zero W _ fun K => ?_
  filter_upwards [hU (Filter.Ici_mem_atTop K)] with n hn
  exact Ideal.pow_le_pow_right hn (h2 n i j)

end FramedDeformation.GlobalPatchedRing.DenseSequenceApproxProof

namespace FramedDeformation.GlobalPatchedRing
theorem denseSequencesSuffice_holds : PatchedGenerationStatements.DenseSequencesSuffice := fun _ _ _ _ _ _ _ _ _ _ W hD hU => DenseSequenceApproxProof.exists_dense_sequence_eq W hD hU
end FramedDeformation.GlobalPatchedRing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.AdicSuccessiveApprox
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def SubalgebraMaximalIdealPow (R : CompleteNoetherianLocalAlgebra E) (A : Subalgebra (OE E) R.R) (K : ℕ) : Set R.R :=
  {a | a ∈ A ∧ a ∈ maximalIdeal R.R ^ K}

theorem pow_le (R : CompleteNoetherianLocalAlgebra E) (A : Subalgebra (OE E) R.R) (h : maximalIdeal R.R ≤ Ideal.span (SubalgebraMaximalIdealPow R A 1))
    (K : ℕ) : maximalIdeal R.R ^ K ≤ Ideal.span (SubalgebraMaximalIdealPow R A K) := by
  induction K with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨A.one_mem, by simp⟩
  | succ K ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih h).trans ?_
    rw [Ideal.span_mul_span']
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩
    exact Ideal.subset_span ⟨A.mul_mem hs.1 ht.1, by
      rw [pow_succ]; exact Ideal.mul_mem_mul hs.2 (by simpa using ht.2)⟩

def ApproximateConductor (R : CompleteNoetherianLocalAlgebra E) (A : Subalgebra (OE E) R.R) (K : ℕ) : Submodule R.R R.R where
  carrier := {e | ∀ r : R.R, ∃ z ∈ A, r * e - z ∈ maximalIdeal R.R ^ (K + 1)}
  add_mem' := fun {a b} ha hb r => by
    obtain ⟨z, hz, h⟩ := ha r
    obtain ⟨z', hz', h'⟩ := hb r
    exact ⟨z + z', A.add_mem hz hz', by convert Ideal.add_mem _ h h' using 1; ring⟩
  zero_mem' := fun _ => ⟨0, A.zero_mem, by simp⟩
  smul_mem' := fun c e he r => by
    obtain ⟨z, hz, h⟩ := he (r * c)
    exact ⟨z, hz, by rw [smul_eq_mul, ← mul_assoc]; exact h⟩

theorem step (R : CompleteNoetherianLocalAlgebra E) (A : Subalgebra (OE E) R.R) (K : ℕ) (e : R.R) (he : e ∈ Ideal.span (SubalgebraMaximalIdealPow R A K)) :
    ∃ z ∈ A, e - z ∈ maximalIdeal R.R ^ (K + 1) := by
  have : Ideal.span (SubalgebraMaximalIdealPow R A K) ≤ ApproximateConductor R A K := by
    refine Ideal.span_le.2 fun a ha r => ?_
    obtain ⟨o, ho⟩ := R.res r
    refine ⟨algebraMap _ _ o * a, A.mul_mem (A.algebraMap_mem o) ha.1, ?_⟩
    rw [← sub_mul, pow_succ']
    exact Ideal.mul_mem_mul ho ha.2
  simpa using this he 1

theorem approx (R : CompleteNoetherianLocalAlgebra E) (A : Subalgebra (OE E) R.R) (h : maximalIdeal R.R ≤ Ideal.span (SubalgebraMaximalIdealPow R A 1))
    (K : ℕ) (x : R.R) : ∃ y ∈ A, x - y ∈ maximalIdeal R.R ^ K := by
  induction K generalizing x with
  | zero => exact ⟨0, A.zero_mem, by simp⟩
  | succ K ih =>
    obtain ⟨y, hy, hxy⟩ := ih x
    obtain ⟨z, hz, hz'⟩ := step R A K (x - y) (pow_le R A h K hxy)
    exact ⟨y + z, A.add_mem hy hz, by rw [← sub_sub]; exact hz'⟩

end FramedDeformation.GlobalPatchedRing.AdicSuccessiveApprox
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.CotangentLinearGeneration
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def ShiftedCoordinateSet (S : CompleteNoetherianLocalAlgebra E) (C : Set S.R) (ϖ : OE E) : Set S.R :=
  {e | e ∈ maximalIdeal S.R ∧ (e = algebraMap _ _ ϖ ∨ ∃ c ∈ C, ∃ o : OE E, e = c - algebraMap _ _ o)}

theorem le_max (S : CompleteNoetherianLocalAlgebra E) (C : Set S.R) (ϖ : OE E) :
    Ideal.span (ShiftedCoordinateSet S C ϖ) ⊔ maximalIdeal S.R ^ 2 ≤ maximalIdeal S.R :=
  sup_le (Ideal.span_le.2 fun _ h => h.1) (Ideal.pow_le_self two_ne_zero)

theorem exists_sub_algebraMap_mem_span_sup_sq (S : CompleteNoetherianLocalAlgebra E) (C : Set S.R) (ϖ : OE E) (y : S.R) (hy : y ∈ Algebra.adjoin (OE E) C) :
    ∃ o : OE E, y - algebraMap _ _ o ∈ Ideal.span (ShiftedCoordinateSet S C ϖ) ⊔ maximalIdeal S.R ^ 2 := by
  induction hy using Algebra.adjoin_induction with
  | mem c hc =>
    obtain ⟨o, ho⟩ := S.res c
    exact ⟨o, Ideal.mem_sup_left (Ideal.subset_span ⟨ho, Or.inr ⟨c, hc, o, rfl⟩⟩)⟩
  | algebraMap o => exact ⟨o, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨o, ho⟩ := hx
    obtain ⟨o', ho'⟩ := hy
    exact ⟨o + o', by convert Ideal.add_mem _ ho ho' using 1; rw [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨o, ho⟩ := hx
    obtain ⟨o', ho'⟩ := hy
    refine ⟨o * o', ?_⟩
    have e : x * y - algebraMap (OE E) S.R (o * o') = algebraMap _ _ o * (y - algebraMap _ _ o') +
        algebraMap _ _ o' * (x - algebraMap _ _ o) + (x - algebraMap _ _ o) * (y - algebraMap _ _ o') := by
      rw [map_mul]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ho') (Ideal.mul_mem_left _ _ ho)) ?_
    exact Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul (le_max S C ϖ ho) (le_max S C ϖ ho'))

theorem lin (S : CompleteNoetherianLocalAlgebra E) (C : Set S.R) (ϖ : OE E) (hϖ : ‖(ϖ : Ql l)‖ < 1)
    (hd : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o)
    (hg : ∀ x : S.R, ∃ y ∈ Algebra.adjoin (OE E) C, x - y ∈ maximalIdeal S.R ^ 2) :
    maximalIdeal S.R ≤ Ideal.span (ShiftedCoordinateSet S C ϖ) ⊔ maximalIdeal S.R ^ 2 := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hg x
  obtain ⟨o, ho⟩ := exists_sub_algebraMap_mem_span_sup_sq S C ϖ y hy
  have h1 : algebraMap (OE E) S.R o ∈ maximalIdeal S.R := by
    have : algebraMap (OE E) S.R o = x - (x - y) - (y - algebraMap _ _ o) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ hx (Ideal.pow_le_self two_ne_zero hxy)) (le_max S C ϖ ho)
  have h2 : ‖(o : Ql l)‖ < 1 := by
    by_contra hc
    exact (maximalIdeal.isMaximal S.R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1
      ((LocalLiftingRing.unit_iff.2 hc).map (algebraMap (OE E) S.R)))
  obtain ⟨u, rfl⟩ := hd o h2
  have h3 : algebraMap (OE E) S.R (ϖ * u) ∈ Ideal.span (ShiftedCoordinateSet S C ϖ) := by
    rw [map_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨S.lam ϖ hϖ, Or.inl rfl⟩)
  have : x = (x - y) + (y - algebraMap _ _ (ϖ * u)) + algebraMap _ _ (ϖ * u) := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mem_sup_right hxy) ho) (Ideal.mem_sup_left h3)

end FramedDeformation.GlobalPatchedRing.CotangentLinearGeneration
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Module

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.NakayamaGeneratorSelection
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem nakayama_maximalIdeal_le_span (S : CompleteNoetherianLocalAlgebra E) (T : Set S.R) (h : maximalIdeal S.R ≤ Ideal.span T ⊔ maximalIdeal S.R ^ 2) :
    maximalIdeal S.R ≤ Ideal.span T := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
  rwa [smul_eq_mul, ← pow_two]

theorem span_top (S : CompleteNoetherianLocalAlgebra E) (s : Set (maximalIdeal S.R))
    (h : maximalIdeal S.R ≤ Ideal.span (Subtype.val '' s)) : Submodule.span S.R s = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : S.R) ∈ (Submodule.span S.R s).map (maximalIdeal S.R).subtype := by
    rw [Submodule.map_span]; exact h x.2
  obtain ⟨y, hy, e⟩ := Submodule.mem_map.1 hx
  rwa [← Subtype.ext e]

theorem le_of_top (S : CompleteNoetherianLocalAlgebra E) (s : Set (maximalIdeal S.R)) (h : Submodule.span S.R s = ⊤) :
    maximalIdeal S.R ≤ Ideal.span (Subtype.val '' s) := by
  intro x hx
  have h1 : (⟨x, hx⟩ : maximalIdeal S.R) ∈ Submodule.span S.R s := h ▸ Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := (maximalIdeal S.R).subtype) h1
  rw [Submodule.map_span] at h2
  exact h2

theorem select (S : CompleteNoetherianLocalAlgebra E) (T : Set S.R) (hT : T ⊆ maximalIdeal S.R) (t0 : S.R) (h0 : t0 ∈ T)
    (hm : maximalIdeal S.R ≤ Ideal.span T ⊔ maximalIdeal S.R ^ 2) (d : ℕ) (b : Fin d → S.R)
    (hb : ∀ k, b k ∈ maximalIdeal S.R) (hbm : maximalIdeal S.R ≤ Ideal.span (Set.range b)) :
    ∃ e : Fin d → S.R, (∀ k, e k ∈ T) ∧ maximalIdeal S.R ≤ Ideal.span (Set.range e) := by
  let s : Set (maximalIdeal S.R) := {x | (x : S.R) ∈ T}
  have hs : Subtype.val '' s = T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hT hx⟩, hx, rfl⟩
  have hsT : Submodule.span (ResidueField S.R) ((maximalIdeal S.R).toCotangent '' s) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.2 (span_top S s (by rw [hs]; exact nakayama_maximalIdeal_le_span S T hm))
  let bm : Fin d → maximalIdeal S.R := fun k => ⟨b k, hb k⟩
  have hbr : Subtype.val '' Set.range bm = Set.range b := by rw [← Set.range_comp]; rfl
  have hbT : Submodule.span (ResidueField S.R) (Set.range ((maximalIdeal S.R).toCotangent ∘ bm)) = ⊤ := by
    rw [Set.range_comp]
    exact CotangentSpace.span_image_eq_top_iff.2 (span_top S _ (by rw [hbr]; exact hbm))
  have : Module.Finite (ResidueField S.R) (CotangentSpace S.R) :=
    ⟨hbT ▸ Submodule.fg_span (Set.finite_range _)⟩
  have hfr : finrank (ResidueField S.R) (CotangentSpace S.R) ≤ d := by
    have := finrank_range_le_card (R := ResidueField S.R) (b := (maximalIdeal S.R).toCotangent ∘ bm)
    unfold Set.finrank at this
    rwa [hbT, finrank_top, Fintype.card_fin] at this
  obtain ⟨bb, hbb, hsp, hli⟩ := exists_linearIndependent (ResidueField S.R)
    ((maximalIdeal S.R).toCotangent '' s)
  have hfin : bb.Finite := hli.set_finite_of_isNoetherian
  have := hfin.fintype
  have hcard : hfin.toFinset.card ≤ d := by
    rw [Set.Finite.card_toFinset hfin]
    convert (hli.fintype_card_le_finrank).trans hfr
  let lst := hfin.toFinset.toList
  have hlen : lst.length ≤ d := by rw [Finset.length_toList]; exact hcard
  have hmem : ∀ w, w ∈ lst ↔ w ∈ bb := fun w => by simp [lst]
  let w0 : CotangentSpace S.R := (maximalIdeal S.R).toCotangent ⟨t0, hT h0⟩
  let f : Fin d → CotangentSpace S.R := fun k => lst.getD k w0
  have hf : ∀ k : Fin d, f k ∈ (maximalIdeal S.R).toCotangent '' s := by
    intro k
    simp only [f, List.getD_eq_getElem?_getD]
    cases hk : lst[(k : ℕ)]? with
    | none => exact ⟨⟨t0, hT h0⟩, h0, rfl⟩
    | some w => exact hbb ((hmem w).1 (List.mem_of_getElem? hk))
  have hbf : bb ⊆ Set.range f := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem w).2 hw)
    exact ⟨⟨i, lt_of_lt_of_le hi hlen⟩, by simp only [f, List.getD_eq_getElem _ _ hi]⟩
  choose x hx hxe using hf
  refine ⟨fun k => (x k : S.R), hx, ?_⟩
  have h1 : Submodule.span (ResidueField S.R) ((maximalIdeal S.R).toCotangent '' Set.range x) = ⊤ := by
    have e1 : (maximalIdeal S.R).toCotangent '' Set.range x = Set.range f := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext hxe)
    rw [e1, eq_top_iff, ← hsT, ← hsp]
    exact Submodule.span_mono hbf
  have h2 := le_of_top S _ (CotangentSpace.span_image_eq_top_iff.1 h1)
  rwa [← Set.range_comp] at h2

end FramedDeformation.GlobalPatchedRing.NakayamaGeneratorSelection
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing.PatchedFramingProof

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.UltrafilterFiniteChoice
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

theorem ultrafilter_exists_eventually_of_finite {α : Type} [Finite α] (P : ℕ → α → Prop) (h : ∀ᶠ n in (U : Filter ℕ), ∃ a, P n a) :
    ∃ a, ∀ᶠ n in (U : Filter ℕ), P n a := by
  by_contra hc
  have hc' : ∀ a, ¬ ∀ᶠ n in (U : Filter ℕ), P n a := fun a h' => hc ⟨a, h'⟩
  have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ a, ¬ P n a :=
    Filter.eventually_all.2 fun a => Ultrafilter.eventually_not.2 (hc' a)
  obtain ⟨n, hn, hn'⟩ := (h.and h1).exists
  obtain ⟨a, ha⟩ := hn
  exact hn' a ha

theorem choose_ev {β : Type} [Inhabited β] (P : ℕ → β → Prop) (h : ∀ᶠ n in (U : Filter ℕ), ∃ b, P n b) :
    ∃ f : ℕ → β, ∀ᶠ n in (U : Filter ℕ), P n (f n) :=
  ⟨fun n => if hn : ∃ b, P n b then hn.choose else default,
    h.mono fun n hn => by dsimp only; rw [dif_pos hn]; exact hn.choose_spec⟩

theorem L_eq (W : Raw D U ex Q) (y y' : ∀ n, (W.Rn n).R) (h : ∀ᶠ n in (U : Filter ℕ), y n = y' n) :
    W.L y = W.L y' := by
  rw [← sub_eq_zero, ← map_sub]
  exact L_zero W _ fun K => h.mono fun n hn => by rw [Pi.sub_apply, hn, sub_self]; exact zero_mem _

theorem L_const (W : Raw D U ex Q) (hD : D.Ok) (o : ℕ → OE E) :
    ∃ u : OE E, W.L (fun n => algebraMap (OE E) (W.Rn n).R (o n)) = algebraMap _ W.R.R u := by
  obtain ⟨x, hx, hxl⟩ := (LocalLiftingRing.isCompact_coefficientRing hD.fd).ultrafilter_le_nhds (U.map fun n => (o n : Ql l))
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun n => (o n).2)))
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [← W.L.commutes, ← sub_eq_zero, ← map_sub]
  refine L_zero W _ fun K => ?_
  have hK : (0 : ℝ) < ‖(l : Ql l)‖ ^ K := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) K
  have ht : Tendsto (fun n => (o n : Ql l)) (U : Filter ℕ) (nhds x) := by
    rw [Ultrafilter.coe_map] at hxl; exact hxl
  filter_upwards [Metric.tendsto_nhds.1 ht _ hK] with n hn
  have e : (fun n => algebraMap (OE E) (W.Rn n).R (o n)) n - (algebraMap (OE E) (∀ n, (W.Rn n).R) ⟨x, hx⟩) n =
      algebraMap (OE E) (W.Rn n).R (o n - ⟨x, hx⟩) := by
    rw [map_sub]; rfl
  rw [Pi.sub_apply, e]
  refine alg_pow _ _ K ?_
  rw [dist_eq_norm] at hn
  exact_mod_cast hn.le

end FramedDeformation.GlobalPatchedRing.UltrafilterFiniteChoice
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing.PatchedFramingProof FramedDeformation.GlobalPatchedRing.UltrafilterFiniteChoice

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PatchedCoordAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

def Alg (W : Raw D U ex Q) (v₀ : InfinitePlace D.F) : Subalgebra (OE E) W.pat.R.R := Algebra.adjoin (OE E)
  {x | (∃ γ, IsSequenceInSubgroup (Gal D.L) γ ∧ ∃ i j, x = W.pat.r γ i j) ∨ (∃ i j, x = W.pat.r (fun _ => (D.c v₀ : G)) i j) ∨
    (∃ v i j, x = W.pat.α v i j) ∨ ∃ i b, x = W.pat.η i b}

theorem coordR (W : Raw D U ex Q) (hD : D.Ok) (v₀ : InfinitePlace D.F) (c : ∀ n, (W.Rn n).R)
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ g ∈ Gal D.F, ∃ i j, c n = W.r n g i j) : W.L c ∈ Alg W v₀ := by
  obtain ⟨⟨i, j⟩, hij⟩ := ultrafilter_exists_eventually_of_finite (U := U)
    (fun n (p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) => ∃ g ∈ Gal D.F, c n = W.r n g p.1 p.2)
    (h.mono fun n ⟨g, hg, i, j, e⟩ => ⟨(i, j), g, hg, e⟩)
  obtain ⟨g, hg⟩ := choose_ev (U := U) (β := G) (fun n g => g ∈ Gal D.F ∧ c n = W.r n g i j)
    (hij.mono fun n ⟨g, h1, h2⟩ => ⟨g, h1, h2⟩)
  rcases Ultrafilter.eventually_or.1 (Filter.Eventually.of_forall (f := (U : Filter ℕ))
    fun n => em (g n ∈ Gal D.L)) with hL | hL
  · let γ : ℕ → G := fun n => if g n ∈ Gal D.L then g n else 1
    have hγ : IsSequenceInSubgroup (Gal D.L) γ := fun n => by
      dsimp only [γ]
      split_ifs with h1
      · exact h1
      · exact (Gal D.L).one_mem
    have e : W.L c = W.L (fun n => W.r n (γ n) i j) :=
      L_eq W _ _ ((hg.and hL).mono fun n ⟨⟨_, e⟩, h1⟩ => by rw [e]; simp only [γ, if_pos h1])
    rw [e]
    exact Algebra.subset_adjoin (Or.inl ⟨γ, hγ, i, j, rfl⟩)
  · let c₀ : G := (D.c v₀ : G)
    have hc0 : c₀ ∈ Gal D.F := (D.c v₀).2
    have hcL : c₀ ∉ Gal D.L := hD.cm.cx _ (by obtain ⟨φ, -, h⟩ := hD.conj v₀; exact ⟨φ, h⟩)
    have hinv : c₀⁻¹ ∉ Gal D.L := fun h1 => hcL (by simpa using (Gal D.L).inv_mem h1)
    let γ : ℕ → G := fun n => if g n ∈ Gal D.F ∧ g n ∉ Gal D.L then g n * c₀⁻¹ else 1
    have hγ : IsSequenceInSubgroup (Gal D.L) γ := fun n => by
      dsimp only [γ]
      split_ifs with h1
      · exact hD.cm.two _ h1.1 _ ((Gal D.F).inv_mem hc0) h1.2 hinv
      · exact (Gal D.L).one_mem
    have e : W.L c = W.L (fun n => ∑ t, W.r n (γ n) i t * W.r n c₀ t j) := by
      refine L_eq W _ _ ((hg.and hL).mono fun n ⟨⟨h1, e⟩, h2⟩ => ?_)
      have hgn : g n = γ n * c₀ := by simp only [γ, if_pos (And.intro h1 h2), inv_mul_cancel_right]
      rw [e, hgn, (W.glb n).1.lift.gh.hom _ (mem_gal_base_of_mem_gal hD (hγ n)) _ hc0, Matrix.mul_apply]
    have e2 : (fun n => ∑ t, W.r n (γ n) i t * W.r n c₀ t j) =
        ∑ t, (fun n => W.r n (γ n) i t) * (fun n => W.r n c₀ t j) := by
      ext n; simp [Finset.sum_apply]
    rw [e, e2, map_sum]
    refine Subalgebra.sum_mem (Alg W v₀) fun t _ => ?_
    rw [map_mul]
    exact Subalgebra.mul_mem (Alg W v₀) (Algebra.subset_adjoin (Or.inl ⟨γ, hγ, i, t, rfl⟩))
      (Algebra.subset_adjoin (Or.inr (Or.inl ⟨t, j, rfl⟩)))

end FramedDeformation.GlobalPatchedRing.PatchedCoordAlgebra
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing.PatchedFramingProof FramedDeformation.GlobalPatchedRing.UltrafilterFiniteChoice FramedDeformation.GlobalPatchedRing.PatchedCoordAlgebra

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PatchedCoordGenerators
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

theorem coord (W : Raw D U ex Q) (hD : D.Ok) (v₀ : InfinitePlace D.F) (c : ∀ n, (W.Rn n).R)
    (h : ∀ᶠ n in (U : Filter ℕ), c n ∈ FramedLiftCoords D (W.r n) (W.α n) (W.η n)) : W.L c ∈ Alg W v₀ := by
  have : NumberField D.F := { to_finiteDimensional := hD.cm.tr.1 }
  rcases Ultrafilter.eventually_or.1 h with h1 | h2
  · exact coordR W hD v₀ c h1
  rcases Ultrafilter.eventually_or.1 h2 with h2 | h3
  · obtain ⟨⟨v, i, j⟩, hv⟩ := ultrafilter_exists_eventually_of_finite (U := U)
      (fun n (p : FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) => c n = W.α n p.1 p.2.1 p.2.2)
      (h2.mono fun n ⟨v, i, j, e⟩ => ⟨(v, i, j), e⟩)
    rw [L_eq W _ (fun n => W.α n v i j) hv]
    exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl ⟨v, i, j, rfl⟩)))
  · obtain ⟨⟨i, b⟩, hv⟩ := ultrafilter_exists_eventually_of_finite (U := U) (fun n (p : Fin q × Fin k) => c n = W.η n p.1 p.2)
      (h3.mono fun n ⟨i, b, e⟩ => ⟨(i, b), e⟩)
    rw [L_eq W _ (fun n => W.η n i b) hv]
    exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr ⟨i, b, rfl⟩)))

theorem coordT (W : Raw D U ex Q) (hD : D.Ok) (v₀ : InfinitePlace D.F) (ϖ : OE E) (e : ∀ n, (W.Rn n).R)
    (h : ∀ n, e n ∈ CotangentLinearGeneration.ShiftedCoordinateSet (W.Rn n) (FramedLiftCoords D (W.r n) (W.α n) (W.η n)) ϖ) : W.L e ∈ Alg W v₀ := by
  rcases Ultrafilter.eventually_or.1 (Filter.Eventually.of_forall (f := (U : Filter ℕ)) fun n => (h n).2)
    with h1 | h2
  · rw [L_eq W _ (fun n => algebraMap (OE E) (W.Rn n).R ϖ) h1]
    have e1 : (fun n => algebraMap (OE E) (W.Rn n).R ϖ) = algebraMap (OE E) (∀ n, (W.Rn n).R) ϖ := rfl
    rw [e1, W.L.commutes]
    exact Subalgebra.algebraMap_mem (Alg W v₀) ϖ
  · have h3 : ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E,
        e n + algebraMap _ _ o ∈ FramedLiftCoords D (W.r n) (W.α n) (W.η n) :=
      h2.mono fun n ⟨c, hc, o, he⟩ => ⟨o, by rw [he, sub_add_cancel]; exact hc⟩
    have : Inhabited (OE E) := ⟨0⟩
    obtain ⟨o, ho⟩ := choose_ev (U := U) (β := OE E) _ h3
    have hc := coord W hD v₀ (fun n => e n + algebraMap _ _ (o n)) ho
    obtain ⟨u, hu⟩ := L_const W hD o
    have e1 : W.L e = W.L (fun n => e n + algebraMap _ _ (o n)) - W.L (fun n => algebraMap _ _ (o n)) := by
      rw [← map_sub]; congr 1; ext n; simp
    rw [e1, hu]
    exact Subalgebra.sub_mem (Alg W v₀) hc (Subalgebra.algebraMap_mem (Alg W v₀) u)

end FramedDeformation.GlobalPatchedRing.PatchedCoordGenerators
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing.PatchedFramingProof FramedDeformation.GlobalPatchedRing.UltrafilterFiniteChoice FramedDeformation.GlobalPatchedRing.PatchedCoordAlgebra FramedDeformation.GlobalPatchedRing.PatchedCoordGenerators

noncomputable section
namespace FramedDeformation.GlobalPatchedRing.PatchedMaxIdealGeneration
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

theorem max_le (W : Raw D U ex Q) (hD : D.Ok) (v₀ : InfinitePlace D.F) :
    maximalIdeal W.pat.R.R ≤ Ideal.span (AdicSuccessiveApprox.SubalgebraMaximalIdealPow W.pat.R (Alg W v₀) 1) := by
  obtain ⟨ϖ, -, hϖ1, hϖd⟩ := LocalLiftingRing.unif hD.fd
  obtain ⟨d, p, hp⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (maximalIdeal W.P.R))
  have hp' : Ideal.span (Set.range p) = maximalIdeal W.P.R := hp
  have hpm : ∀ j, p j ∈ maximalIdeal W.P.R := fun j => hp' ▸ Ideal.subset_span ⟨j, rfl⟩
  have hs := W.lim.surjn
  have hmn : ∀ n, (maximalIdeal W.P.R).map (W.π n : W.P.R →+* (W.Rn n).R) = maximalIdeal (W.Rn n).R :=
    fun n => map_maximalIdeal_of_surjective _ (hs n)
  have hsel : ∀ n, ∃ e : Fin d → (W.Rn n).R,
      (∀ k, e k ∈ CotangentLinearGeneration.ShiftedCoordinateSet (W.Rn n) (FramedLiftCoords D (W.r n) (W.α n) (W.η n)) ϖ) ∧
      maximalIdeal (W.Rn n).R ≤ Ideal.span (Set.range e) := fun n =>
    NakayamaGeneratorSelection.select (W.Rn n) (CotangentLinearGeneration.ShiftedCoordinateSet (W.Rn n) (FramedLiftCoords D (W.r n) (W.α n) (W.η n)) ϖ) (fun _ h => h.1)
      (algebraMap (OE E) _ ϖ) ⟨(W.Rn n).lam ϖ hϖ1, Or.inl rfl⟩
      (CotangentLinearGeneration.lin (W.Rn n) _ ϖ hϖ1 hϖd fun x => W.gen n x 2) d (fun j => W.π n (p j))
      (fun j => hmn n ▸ Ideal.mem_map_of_mem _ (hpm j))
      (by rw [← hmn n, ← hp', Ideal.map_span, ← Set.range_comp]; rfl)
  choose e he1 he2 using hsel
  have ha : ∀ n j, ∃ a : Fin d → (W.Rn n).R, ∑ t, a t * e n t = W.π n (p j) := fun n j =>
    (Ideal.mem_span_range_iff_exists_fun).1 (he2 n (hmn n ▸ Ideal.mem_map_of_mem _ (hpm j)))
  choose a ha using ha
  have hAK : ∀ t, W.L (fun n => e n t) ∈ AdicSuccessiveApprox.SubalgebraMaximalIdealPow W.pat.R (Alg W v₀) 1 := fun t =>
    ⟨coordT W hD v₀ ϖ _ fun n => he1 n t, L_mem W _ 1 fun n => by rw [pow_one]; exact (he1 n t).1⟩
  have hpj : ∀ j, W.π₀ (p j) ∈ Ideal.span (AdicSuccessiveApprox.SubalgebraMaximalIdealPow W.pat.R (Alg W v₀) 1) := fun j => by
    rw [W.hπ]
    have e1 : (fun n => W.π n (p j)) = ∑ t, (fun n => a n j t) * (fun n => e n t) := by
      ext n; simp [Finset.sum_apply, ha]
    rw [e1, map_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hAK t))
  intro r hr
  obtain ⟨p', hp'r⟩ := W.lim.surj r
  have hr' : W.π₀ p' = r := by rw [W.hπ]; exact hp'r
  have hpm' : p' ∈ maximalIdeal W.P.R := by
    by_contra hc
    exact (mem_maximalIdeal _).1 hr (hr' ▸ ((notMem_maximalIdeal.1 hc).map W.π₀))
  have hpm2 : p' ∈ Submodule.span W.P.R (Set.range p) := by rw [hp]; exact hpm'
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hpm2
  rw [← hr', map_sum]
  exact Ideal.sum_mem _ fun j _ => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ (hpj j)

theorem gen (W : Raw D U ex Q) (hD : D.Ok) (v₀ : InfinitePlace D.F) (x : W.pat.R.R) (K : ℕ) :
    ∃ y ∈ Alg W v₀, x - y ∈ maximalIdeal W.pat.R.R ^ K :=
  AdicSuccessiveApprox.approx W.pat.R (Alg W v₀) (max_le W hD v₀) K x

end FramedDeformation.GlobalPatchedRing.PatchedMaxIdealGeneration

namespace FramedDeformation.GlobalPatchedRing
theorem patchedCoordsGenerate_holds : PatchedGenerationStatements.PatchedCoordsGenerate := fun _ _ _ _ _ _ _ _ _ _ W hD _ v₀ x K => PatchedMaxIdealGeneration.gen W hD v₀ x K
end FramedDeformation.GlobalPatchedRing
end
end
section

namespace FramedDeformation.GlobalPatchedRing
theorem patchedRingGeneration_holds : PatchedRingGeneration := PatchedGenerationStatements.patchedRingGeneration_of patchedFraming_holds patchedCoordsGenerate_holds denseSequencesSuffice_holds
end FramedDeformation.GlobalPatchedRing

end
section

open scoped Matrix Classical
open IsLocalRing

noncomputable section
namespace FramedDeformation.BlockMatrixChart
variable {m : ℕ} {A : Type} [CommRing A]

theorem ent_mul_mem (I : Ideal A) (M X : Matrix (Fin m) (Fin m) A) (hX : ∀ i j, X i j ∈ I) :
    ∀ i j, (M * X) i j ∈ I := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hX k j)

theorem det_sub_mem (I : Ideal A) (X : Matrix (Fin m) (Fin m) A) (hX : ∀ i j, X i j ∈ I) :
    (1 + X).det - 1 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det, sub_eq_zero]
  have : (Ideal.Quotient.mk I).mapMatrix (1 + X) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hX i j), add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [this, Matrix.det_one]

variable [IsLocalRing A]

theorem det_unit (X : Matrix (Fin m) (Fin m) A) (hX : ∀ i j, X i j ∈ maximalIdeal A) :
    IsUnit (1 + X).det := by
  by_contra h
  have h1 : (1 + X).det ∈ maximalIdeal A := (mem_maximalIdeal _).mpr h
  have h2 := det_sub_mem _ X hX
  have : (1 : A) ∈ maximalIdeal A := by
    have := Ideal.sub_mem _ h1 h2; simpa using this
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr this)

theorem inv_sub_mem (X : Matrix (Fin m) (Fin m) A) (hX : ∀ i j, X i j ∈ maximalIdeal A) (I : Ideal A)
    (hI : ∀ i j, X i j ∈ I) : ∀ i j, ((1 + X)⁻¹ - 1) i j ∈ I := by
  have h : (1 + X)⁻¹ * (1 + X) = 1 := Matrix.nonsing_inv_mul _ (det_unit X hX)
  have : (1 + X)⁻¹ - 1 = -((1 + X)⁻¹ * X) := by
    rw [mul_add, mul_one] at h
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h, sub_self])
  intro i j; rw [this, Matrix.neg_apply]; exact I.neg_mem (ent_mul_mem I _ X hI i j)


theorem blk_sub {n : ℕ} (P Q : Matrix (Fin n) (Fin n) A) :
    Matrix.fromBlocks P 0 0 Q - 1 = Matrix.fromBlocks (P - 1) 0 0 (Q - 1) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem blk_mem {n : ℕ} (I : Ideal A) (P Q : Matrix (Fin n) (Fin n) A) (hP : ∀ i j, P i j ∈ I)
    (hQ : ∀ i j, Q i j ∈ I) : ∀ i j, Matrix.fromBlocks P 0 0 Q i j ∈ I := by
  rintro (i | i) (j | j) <;> simp [hP, hQ]

def xm (pol : Prop) (v : FramedDeformation.Omg m pol → A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j => v ⟨(true, i, j), fun _ => rfl⟩
def ym (pol : Prop) (v : FramedDeformation.Omg m pol → A) : Matrix (Fin m) (Fin m) A :=
  if h : pol then ((1 + xm pol v)⁻¹)ᵀ - 1 else Matrix.of fun i j => v ⟨(false, i, j), fun p => absurd p h⟩

theorem coordinateMatrix_mem (pol : Prop) (v : FramedDeformation.Omg m pol → A) (I : Ideal A) (hv : ∀ x, v x ∈ I) :
    ∀ i j, xm pol v i j ∈ I := fun i j => hv _

theorem ym_apply_mem_ideal (pol : Prop) (v : FramedDeformation.Omg m pol → A) (hm : ∀ x, v x ∈ maximalIdeal A) (I : Ideal A)
    (hv : ∀ x, v x ∈ I) : ∀ i j, ym pol v i j ∈ I := by
  intro i j; unfold ym; split_ifs with h
  · have e : ((1 + xm pol v)⁻¹)ᵀ - 1 = ((1 + xm pol v)⁻¹ - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [e]
    exact inv_sub_mem _ (coordinateMatrix_mem pol v _ hm) I (coordinateMatrix_mem pol v I hv) j i
  · exact hv _


theorem chart : FramedDeformation.GlobalPatchedRing.Chart := by
  intro m pol A _ _ v hm
  set X := xm pol v with hXd
  set Y := ym pol v with hYd
  have uX := det_unit X (coordinateMatrix_mem pol v _ hm)
  have uY := det_unit Y (ym_apply_mem_ideal pol v hm _ hm)
  refine ⟨Matrix.fromBlocks (1 + X) 0 0 (1 + Y), Matrix.fromBlocks (1 + X)⁻¹ 0 0 (1 + Y)⁻¹, ?_⟩
  have hgg : Matrix.fromBlocks (1 + X) 0 0 (1 + Y) * Matrix.fromBlocks (1 + X)⁻¹ 0 0 (1 + Y)⁻¹ = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp [Matrix.mul_nonsing_inv _ uX, Matrix.mul_nonsing_inv _ uY]
  have hg'g : Matrix.fromBlocks (1 + X)⁻¹ 0 0 (1 + Y)⁻¹ * Matrix.fromBlocks (1 + X) 0 0 (1 + Y) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp [Matrix.nonsing_inv_mul _ uX, Matrix.nonsing_inv_mul _ uY]
  have hJ : pol → Matrix.fromBlocks (1 + X) 0 0 (1 + Y) * FramedDeformation.SplitSymmetricForm m A *
      (Matrix.fromBlocks (1 + X) 0 0 (1 + Y))ᵀ = FramedDeformation.SplitSymmetricForm m A := by
    intro hp
    have eY : 1 + Y = ((1 + X)⁻¹)ᵀ := by
      rw [hYd]; unfold ym; rw [dif_pos hp, ← hXd]; abel
    unfold FramedDeformation.SplitSymmetricForm
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, eY]
    simp only [Matrix.transpose_transpose, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, add_zero, zero_add]
    rw [Matrix.mul_nonsing_inv _ uX, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ uX,
      Matrix.transpose_one]
  refine ⟨⟨by simp, by simp, hJ⟩, ⟨by simp, by simp, fun hp => ?_⟩, hgg, hg'g, ?_, ?_⟩
  · set g := Matrix.fromBlocks (1 + X) 0 0 (1 + Y)
    set g' := Matrix.fromBlocks (1 + X)⁻¹ 0 0 (1 + Y)⁻¹
    calc g' * FramedDeformation.SplitSymmetricForm m A * g'ᵀ = g' * (g * FramedDeformation.SplitSymmetricForm m A * gᵀ) * g'ᵀ := by rw [hJ hp]
      _ = (g' * g) * FramedDeformation.SplitSymmetricForm m A * (g' * g)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = FramedDeformation.SplitSymmetricForm m A := by rw [hg'g, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  · rintro ⟨⟨b, i, j⟩, h⟩
    rw [blk_sub]; cases b
    · have hp : ¬ pol := fun p => Bool.false_ne_true (h p)
      simp [FramedDeformation.blockCoordinate₂, hYd, ym, dif_neg hp]
    · simp [FramedDeformation.blockCoordinate₂, hXd, xm]
  · intro I hI hv
    have mX := coordinateMatrix_mem pol v I hv
    have mY := ym_apply_mem_ideal pol v hm I hv
    intro i j
    rw [blk_sub, blk_sub]
    exact ⟨blk_mem I _ _ (by simpa using mX) (by simpa using mY) i j,
      blk_mem I _ _ (inv_sub_mem X (coordinateMatrix_mem pol v _ hm) I mX) (inv_sub_mem Y (ym_apply_mem_ideal pol v hm _ hm) I mY) i j⟩

end FramedDeformation.BlockMatrixChart
end
end
section

open IsLocalRing

noncomputable section
namespace FramedDeformation.PowerSeriesExtension

theorem ringKrullDim_add_one_le_powerSeries (A : Type) [CommRing A] : ringKrullDim A + 1 ≤ ringKrullDim (PowerSeries A) := by
  have hX : (PowerSeries.X : PowerSeries A) ∈ nonZeroDivisors (PowerSeries A) :=
    MvPowerSeries.X_mem_nonzeroDivisors (R := A) (σ := Unit) (i := ())
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hX
  have h2 : ringKrullDim A ≤ ringKrullDim (PowerSeries A ⧸ Ideal.span {(PowerSeries.X : PowerSeries A)}) := by
    refine ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ PowerSeries.constantCoeff
      (fun a ha => ?_)) (fun a => ⟨Ideal.Quotient.mk _ (PowerSeries.C a), by simp⟩)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp
  exact (add_le_add_left h2 1).trans h1

theorem ringKrullDim_add_le_mvPowerSeries (A : Type) [CommRing A] : ∀ n : ℕ,
    ringKrullDim A + (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) A)
  | 0 => by
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (σ := Fin 0) (R := A)).toRingEquiv]
    simp
  | n + 1 => by
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv A n).toRingEquiv]
    calc ringKrullDim A + ((n + 1 : ℕ) : WithBot ℕ∞) = (ringKrullDim A + (n : WithBot ℕ∞)) + 1 := by
          push_cast; rw [add_assoc]
      _ ≤ ringKrullDim (MvPowerSeries (Fin n) A) + 1 := add_le_add_left (ringKrullDim_add_le_mvPowerSeries A n) 1
      _ ≤ _ := ringKrullDim_add_one_le_powerSeries _

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def psC (B : CompleteNoetherianLocalAlgebra E) (g : ℕ) : CompleteNoetherianLocalAlgebra E :=
  have : IsPrecomplete (maximalIdeal B.R) B.R := B.complete.toIsPrecomplete
  have := LocalLiftingRing.A.ps_prec (σ := Fin g) (O := B.R)
  { R := MvPowerSeries (Fin g) B.R
    complete := ⟨⟩
    lam := fun o ho => LocalLiftingRing.A.mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using B.lam o ho)
    res := fun r => (B.res (MvPowerSeries.constantCoeff r)).imp fun o ho =>
      LocalLiftingRing.A.mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using ho) }

def powerSeriesConstants (B : CompleteNoetherianLocalAlgebra E) (g : ℕ) : B.R →ₐ[OE E] (psC B g).R :=
  { toRingHom := (MvPowerSeries.C : B.R →+* MvPowerSeries (Fin g) B.R)
    commutes' := fun o => by
      change MvPowerSeries.C (algebraMap (OE E) B.R o) = algebraMap (OE E) (MvPowerSeries (Fin g) B.R) o
      rw [MvPowerSeries.algebraMap_apply] }

def yC (B : CompleteNoetherianLocalAlgebra E) (g : ℕ) (z : FramedDeformation.OPt B) : FramedDeformation.OPt (psC B g) :=
  { toRingHom := (z : B.R →+* OE E).comp (MvPowerSeries.constantCoeff : MvPowerSeries (Fin g) B.R →+* B.R)
    commutes' := fun o => by
      change z (MvPowerSeries.constantCoeff (algebraMap (OE E) (MvPowerSeries (Fin g) B.R) o)) = _
      rw [MvPowerSeries.algebraMap_apply]; simp }


theorem xx_le_span_range_X (B : CompleteNoetherianLocalAlgebra E) (g : ℕ) {ι : Type} (e : ι ≃ Fin g) :
    LocalLiftingRing.A.xx (Fin g) B.R ≤ Ideal.span (Set.range fun i => (MvPowerSeries.X (e i) : MvPowerSeries (Fin g) B.R)) := by
  unfold LocalLiftingRing.A.xx MvPolynomial.idealOfVars
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨e.symm i, ?_⟩
  simp [MvPowerSeries.algebraMap_apply']

theorem copDom : FramedDeformation.GlobalPatchedRing.CopDom := by
  intro l _ E B z ι _ D fd hB hD
  refine ⟨psC B (Fintype.card ι), powerSeriesConstants B _, fun i => MvPowerSeries.X (Fintype.equivFin ι i), yC B _ z,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsDomain (MvPowerSeries (Fin (Fintype.card ι)) B.R)
    exact NoZeroDivisors.to_isDomain _
  · intro a b h
    have := congrArg (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card ι)) (R := B.R)) h
    change MvPowerSeries.constantCoeff (MvPowerSeries.C a) =
      MvPowerSeries.constantCoeff (MvPowerSeries.C b) at this
    simpa using this
  · unfold quotientKrullDim at hD ⊢
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)] at hD ⊢
    change _ ≤ ringKrullDim (MvPowerSeries (Fin (Fintype.card ι)) B.R)
    refine le_trans ?_ (ringKrullDim_add_le_mvPowerSeries B.R _)
    rw [Nat.add_right_comm, Nat.cast_add]
    gcongr
  · intro i; exact LocalLiftingRing.A.mem_max.2 (by simp)
  · refine AlgHom.ext fun b => ?_; change z (MvPowerSeries.constantCoeff (MvPowerSeries.C b)) = z b; simp
  · intro i; change z (MvPowerSeries.constantCoeff (MvPowerSeries.X _)) = 0; simp
  · intro (f : MvPowerSeries (Fin (Fintype.card ι)) B.R) hf
    have hf' : MvPowerSeries.constantCoeff f ∈ RingHom.ker z := hf
    have e : f = (show MvPowerSeries (Fin (Fintype.card ι)) B.R from
        powerSeriesConstants B (Fintype.card ι) (MvPowerSeries.constantCoeff f)) +
        (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by
      change f = MvPowerSeries.C _ + _; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf'))
      (Ideal.mem_sup_right (xx_le_span_range_X B _ (Fintype.equivFin ι) (LocalLiftingRing.A.sub_constantCoeff_mem_variableIdeal f)))

end FramedDeformation.PowerSeriesExtension
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DenseSurjectionCriterion
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem small_mem (Ω : CompleteNoetherianLocalAlgebra E) (w : Pt Ω) {u : Ω.R} (hu : ‖w u‖ < 1) : u ∈ maximalIdeal Ω.R := by
  obtain ⟨o, ho⟩ := Ω.res u
  have h1 := LocalLiftingRing.pt_lt w ho
  have h2 : ‖(o : Ql l)‖ < 1 := by
    have e : (o : Ql l) = w u - w (u - algebraMap (OE E) Ω.R o) := by
      rw [map_sub, AlgHom.commutes, sub_sub_cancel]; rfl
    rw [e, sub_eq_add_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hu (by rwa [norm_neg]))
  have h3 := Ideal.add_mem _ ho ((LocalLiftingRing.A.alg_mem Ω).2 h2)
  rwa [sub_add_cancel] at h3

theorem eq_zero_of_forall_point_ne_zero (fd : FiniteDimensional ℚ_[l] E) (Ω : CompleteNoetherianLocalAlgebra E) (hd : IsDomain Ω.R) (hl : (l : Ω.R) ≠ 0)
    (g : Ω.R) (hg : g ≠ 0) (r : Ω.R) (h : ∀ w : Pt Ω, w g ≠ 0 → w r = 0) : r = 0 := by
  by_contra hr
  have hrg : r * g ≠ 0 := mul_ne_zero hr hg
  obtain ⟨w, -, hw⟩ := (LocalLiftingRing.dens l E Ω fd).1 ⊥ Ideal.isPrime_bot (by simpa using hl) (r * g)
    (by simpa using hrg)
  rw [map_mul] at hw
  by_cases h0 : w g = 0
  · exact hw (by rw [h0, mul_zero])
  · exact hw (by rw [h w h0, zero_mul])

theorem exists_pos (fd : FiniteDimensional ℚ_[l] E) (Ω : CompleteNoetherianLocalAlgebra E) (hd : IsDomain Ω.R) (hl : (l : Ω.R) ≠ 0)
    (g : Ω.R) (hg : g ≠ 0) : ∃ w : Pt Ω, w g ≠ 0 := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  exact hg (eq_zero_of_forall_point_ne_zero fd Ω hd hl g hg g fun w hw => absurd (h w) hw)

theorem point_ext_of_generators (fd : FiniteDimensional ℚ_[l] E) {σ : Type} (S : CompleteNoetherianLocalAlgebra E) (z : σ → S.R)
    (hS : ∀ A : CompleteNoetherianLocalAlgebra E, ∀ f f' : S.R →ₐ[OE E] A.R, (∀ i, f (z i) = f' (z i)) → f = f') (p p' : Pt S)
    (h : ∀ i, p (z i) = p' (z i)) : p = p' := by
  obtain ⟨B, j, hj, h5, -⟩ := PolarisedDeformation.ca1.exists_injective_point_cnl fd (fun _ : Bool => S) (fun b => cond b p p')
    (Empty.elim : Empty → Ql l) (fun e => e.elim)
  obtain ⟨u, hu⟩ := h5 true
  obtain ⟨u', hu'⟩ := h5 false
  change j.comp u = p at hu
  change j.comp u' = p' at hu'
  have e : u = u' := hS B u u' fun i => hj (by
    have a := AlgHom.congr_fun hu (z i)
    have b := AlgHom.congr_fun hu' (z i)
    simp only [AlgHom.comp_apply] at a b
    rw [a, b, h i])
  rw [← hu, ← hu', e]

theorem fin_adj {I A : Type} [CommRing A] [Algebra (OE E) A] (y : I → A) {a : A}
    (ha : a ∈ Algebra.adjoin (OE E) (Set.range y)) :
    ∃ F : Finset I, a ∈ Algebra.adjoin (OE E) (y '' (F : Set I)) := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨{i}, Algebra.subset_adjoin ⟨i, by simp, rfl⟩⟩
  | algebraMap r => exact ⟨∅, Subalgebra.algebraMap_mem _ r⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨F', hF'⟩ := hx'
    exact ⟨F ∪ F', add_mem
      (Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_left)) hF)
      (Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_right)) hF')⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨F', hF'⟩ := hx'
    exact ⟨F ∪ F', mul_mem
      (Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_left)) hF)
      (Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_right)) hF')⟩

theorem surj_of (R S : CompleteNoetherianLocalAlgebra E) (Φ : S.R →ₐ[OE E] R.R) {n : ℕ} (s : Fin n → R.R)
    (hs : Ideal.span (Set.range s) = maximalIdeal R.R)
    (h : ∀ k, ∃ a ∈ Φ.range, s k - a ∈ maximalIdeal R.R ^ 2) : Function.Surjective Φ := by
  refine PolarisedDeformation.ca1.surj_hom Φ ?_
  have hfg : (maximalIdeal R.R).FG := (maximalIdeal R.R).fg_of_isNoetherianRing
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
  rw [← hs, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, ⟨b, rfl⟩, hb⟩ := h k
  have hsk : s k ∈ maximalIdeal R.R := hs ▸ Ideal.subset_span ⟨k, rfl⟩
  have ha : Φ b ∈ maximalIdeal R.R := by
    have := Ideal.sub_mem _ hsk (Ideal.pow_le_self two_ne_zero hb)
    rwa [sub_sub_cancel] at this
  have hb' : b ∈ maximalIdeal S.R := by
    by_contra hn
    exact (mem_maximalIdeal _).1 ha (((mem_maximalIdeal _).not.1 hn |> not_not.1).map Φ)
  refine Submodule.mem_sup.2 ⟨Φ b, Ideal.mem_map_of_mem _ hb', s k - Φ b, ?_, by abel⟩
  rw [Ideal.smul_eq_mul, hs, ← pow_two]; exact hb

end FramedDeformation.DenseSurjectionCriterion
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.PointGluingProof

theorem ptGlue : FramedDeformation.GlobalPatchedRing.PtGlue := by
  intro l _ E R Ω I y v g fd hd hl hg hgen hpt
  classical
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (maximalIdeal R.R).fg_of_isNoetherianRing
  choose a ha1 ha2 using fun k => hgen (s k) 2
  choose F hF using fun k => FramedDeformation.DenseSurjectionCriterion.fin_adj y (ha1 k)
  let T : Finset I := Finset.univ.biUnion F
  choose c hc using fun i => R.res (y i)
  obtain ⟨w0, hw0⟩ := FramedDeformation.DenseSurjectionCriterion.exists_pos fd Ω hd hl g hg
  obtain ⟨ψ0, hψ0⟩ := hpt w0 hw0
  have hv : ∀ i, v i - algebraMap (OE E) Ω.R (c i) ∈ maximalIdeal Ω.R := fun i => by
    refine FramedDeformation.DenseSurjectionCriterion.small_mem Ω w0 ?_
    have e : w0 (v i - algebraMap (OE E) Ω.R (c i)) = ψ0 (y i - algebraMap (OE E) R.R (c i)) := by
      rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, hψ0 i]
    rw [e]; exact LocalLiftingRing.pt_lt ψ0 (hc i)
  obtain ⟨S, z, hz, hS⟩ := LocalLiftingRing.A.ps_UP fd {i // i ∈ T}
  obtain ⟨Φ, hΦ⟩ := (hS R).2 (fun j => y j - algebraMap (OE E) R.R (c j)) (fun j => hc j)
  obtain ⟨Φ', hΦ'⟩ := (hS Ω).2 (fun j => v j - algebraMap (OE E) Ω.R (c j)) (fun j => hv j)
  have hsurj : Function.Surjective Φ := by
    refine FramedDeformation.DenseSurjectionCriterion.surj_of R S Φ s hs fun k => ⟨a k, ?_, ha2 k⟩
    refine (Algebra.adjoin_le ?_) (hF k)
    rintro _ ⟨i, hi, rfl⟩
    have hT : i ∈ T := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hi⟩
    refine ⟨z ⟨i, hT⟩ + algebraMap (OE E) S.R (c i), ?_⟩
    change Φ (z ⟨i, hT⟩ + algebraMap (OE E) S.R (c i)) = y i
    rw [map_add, hΦ, AlgHom.commutes, sub_add_cancel]
  have key : ∀ (w : Pt Ω) (ψ' : Pt R), (∀ i, ψ' (y i) = w (v i)) → w.comp Φ' = ψ'.comp Φ :=
    fun w ψ' h => FramedDeformation.DenseSurjectionCriterion.point_ext_of_generators fd S z (fun A => (hS A).1) _ _ fun j => by
      simp only [AlgHom.comp_apply, hΦ, hΦ', map_sub, AlgHom.commutes, h]
  have hker : ∀ b, Φ b = 0 → Φ' b = 0 := fun b hb =>
    FramedDeformation.DenseSurjectionCriterion.eq_zero_of_forall_point_ne_zero fd Ω hd hl g hg _ fun w hw => by
      obtain ⟨ψ', h'⟩ := hpt w hw
      have := AlgHom.congr_fun (key w ψ' h') b
      simp only [AlgHom.comp_apply, hb, map_zero] at this
      exact this
  obtain ⟨ψ, hψ⟩ := FramedDeformation.UltrafilterLimit.descend Φ Φ' hsurj hker
  have hcomp : ∀ (w : Pt Ω) (ψ' : Pt R), (∀ i, ψ' (y i) = w (v i)) → w.comp ψ = ψ' :=
    fun w ψ' h => AlgHom.ext fun r => by
      obtain ⟨b, rfl⟩ := hsurj r
      have := AlgHom.congr_fun (key w ψ' h) b
      simp only [AlgHom.comp_apply] at this ⊢
      rw [hψ]; exact this
  refine ⟨ψ, fun i => ?_, hcomp⟩
  have := FramedDeformation.DenseSurjectionCriterion.eq_zero_of_forall_point_ne_zero fd Ω hd hl g hg (ψ (y i) - v i) fun w hw => by
    obtain ⟨ψ', h'⟩ := hpt w hw
    have := AlgHom.congr_fun (hcomp w ψ' h') (y i)
    simp only [AlgHom.comp_apply] at this
    rw [map_sub, this, h' i, sub_self]
  exact sub_eq_zero.1 this

end FramedDeformation.PointGluingProof
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter

noncomputable section
namespace FramedDeformation.TangentBoundStatements

def FiniteMapsPassToUltralimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (P : CompleteNoetherianLocalAlgebra E) (Rn : ℕ → CompleteNoetherianLocalAlgebra E)
  (π : ∀ n, P.R →ₐ[OE E] (Rn n).R) (R : CompleteNoetherianLocalAlgebra E) (L : (∀ n, (Rn n).R) →ₐ[OE E] R.R) (π₀ : P.R →ₐ[OE E] R.R)
  (Λ : CompleteNoetherianLocalAlgebra E) (xn : ∀ n, (Rn n).R →ₐ[OE E] Λ.R), FiniteDimensional ℚ_[l] E → IsULim U P Rn π R L →
  (∀ p, π₀ p = L fun n => π n p) → Finite Λ.R →
  ∃ x : R.R →ₐ[OE E] Λ.R, (∀ y, ∀ᶠ n in (U : Filter ℕ), x (L y) = xn n (y n)) ∧
    ∀ᶠ n in (U : Filter ℕ), ∀ p, x (π₀ p) = xn n (π n p)

def IntegralPointsPassToUltralimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (P : CompleteNoetherianLocalAlgebra E) (Rn : ℕ → CompleteNoetherianLocalAlgebra E)
  (π : ∀ n, P.R →ₐ[OE E] (Rn n).R) (R : CompleteNoetherianLocalAlgebra E) (L : (∀ n, (Rn n).R) →ₐ[OE E] R.R)
  (ξn : ∀ n, (Rn n).R →ₐ[OE E] OE E), FiniteDimensional ℚ_[l] E → IsULim U P Rn π R L →
  ∃ ξ : R.R →ₐ[OE E] OE E, ∀ y, Tendsto (fun n => ((ξn n (y n) : OE E) : Ql l)) (U : Filter ℕ)
    (nhds ((ξ (L y) : OE E) : Ql l))

def DerivationQuasiProjectorTransfer : Prop := FramedDeformation.GreenbergWiles₄.QTr → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ P R R' Λ : CompleteNoetherianLocalAlgebra E)
  (f₀ : R₀.R →ₐ[OE E] P.R) (π₀ : P.R →ₐ[OE E] R.R) (π' : P.R →ₐ[OE E] R'.R) (x : R.R →ₐ[OE E] Λ.R)
  (x' : R'.R →ₐ[OE E] Λ.R) (K : ℕ) (β : Λ.R) (G₀ : ℕ), FiniteDimensional ℚ_[l] E →
  Function.Surjective π₀ → Function.Surjective π' → Finite Λ.R → maximalIdeal Λ.R ^ K = ⊥ →
  (∀ p, x (π₀ p) = x' (π' p)) →
  (∀ p, π₀ p ∈ maximalIdeal R.R ^ (K + 1) ↔ π' p ∈ maximalIdeal R'.R ^ (K + 1)) →
  FramedDeformation.QuasiProjectiveRepresenting Λ.R (FramedDeformation.DerivationsAlong ((π'.comp f₀ : R₀.R →ₐ[OE E] R'.R) : R₀.R →+* R'.R) (x' : R'.R →+* Λ.R)) β G₀ →
  FramedDeformation.QuasiProjectiveRepresenting Λ.R (FramedDeformation.DerivationsAlong ((π₀.comp f₀ : R₀.R →ₐ[OE E] R.R) : R₀.R →+* R.R) (x : R.R →+* Λ.R)) β G₀

def IntegralLiftIsCNLLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (fd : FiniteDimensional ℚ_[l] E) (pol : Prop)
  (L : Fld) (a : G → OE E) (r₀ : G → FramedDeformation.BlockMatrix₃ m (OE E)) (H : Subgroup G) (r : G → FramedDeformation.BlockMatrix₃ m (OE E)),
  FramedDeformation.IsIntegralLift pol L a r₀ H r → FramedDeformation.IsContinuousLift pol L a r₀ H (integersCompleteLocal E fd) r

end FramedDeformation.TangentBoundStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramingLevelStatements
open FramedDeformation.GlobalPatchedRing

def PtG : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok →
  ∀ (Dn : ℕ → Set G) (ε : ℝ) (η : Fin q → Fin k → Ql l) (x : (ℕ → G) → Ql l), ε < 1 →
    (∀ i b, ‖η i b‖ < 1) → GalPt D U ex Q Dn ε η x → ∃ ψ : Pt W.pat.R, (∀ v, (W.pat.α v).map ψ = 1) ∧
    (∀ i b, ψ (W.pat.η i b) = η i b) ∧ ψ.comp W.pat.f ∈ V D.R₀ D.J ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (W.pat.r γ i j) - s‖ ≤ ε) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.L) γ → ψ (W.pat.r γ).toBlocks₁₁.trace = x γ
def Frm : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok →
  ∀ (ψ : Pt W.pat.R) (g : BlockMatrix₃ m (Ql l)) (α : FramedPlace D.F D.T → BlockMatrix₃ m (Ql l)), IsIdentityComponentMultiplierOne D.pol g →
    (∀ i j, ‖(g - 1) i j‖ < 1) → (∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, ‖(α v - 1) i j‖ < 1) → ∃ ψ' : Pt W.pat.R,
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (W.pat.r γ).map ψ' * g = g * (W.pat.r γ).map ψ) ∧ (∀ v, (W.pat.α v).map ψ' = α v) ∧
    ∀ i b, ψ' (W.pat.η i b) = ψ (W.pat.η i b)

def BEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l), FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ_[l] E' →
  E ≤ E' → ∃ (B : CompleteNoetherianLocalAlgebra E) (j : Pt B), Function.Injective j ∧
    ∀ o : OE E', (∃ o₀ : OE E, ‖(o : Ql l) - o₀‖ < 1) → ∃ b, j b = o

def PtGLvl : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q) (Dn : ℕ → Set G) (ε : ℝ) (η : Fin q → Fin k → Ql l)
  (x : (ℕ → G) → Ql l) (E' : Cf l) (hE : E ≤ E') (y : Pt D.R₀) (B : CompleteNoetherianLocalAlgebra E) (j : Pt B), D.Ok →
  FiniteDimensional ℚ_[l] E' → ε < 1 → (∀ i b, ‖η i b‖ < 1) → Function.Injective j →
  (∀ o : OE E', (∃ o₀ : OE E, ‖(o : Ql l) - o₀‖ < 1) → ∃ b, j b = o) → y ∈ V D.R₀ D.J →
  (∀ K : ℕ, ∃ (r : ℕ → G → BlockMatrix₃ m (Trc E' K)) (η' : Fin q → Fin k → Trc E' K), (∀ i b, HasRepresentativeNear 0 (η' i b) (η i b)) ∧
      (∀ᶠ n in (U : Filter ℕ),
        IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) (r n) ∧
        Sm (Gal D.F) (r n) ∧ UnrO D.F D.T (Q n).P (r n) ∧ TaylorWilesRelation D.pol ex (Q n) (r n) η' ∧
        (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r n g i j) (D.R' g i j)) ∧
        ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j, HasRepresentativeNear 0 (r n g i j) (y (D.ρ v g i j))) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) →
        ∀ᶠ n in (U : Filter ℕ), HasRepresentativeNear 0 (r n (γ n)).toBlocks₁₁.trace (x γ)) →
  ∀ K : ℕ, ∃ ψK : W.R.R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ K,
    (∀ v, (W.pat.α v).map ψK = 1) ∧
    (∀ i b, ∃ c, j c = η i b ∧ ψK (W.pat.η i b) = Ideal.Quotient.mk _ c) ∧
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i i', ∃ c, j c = y (D.ρ v g i i') ∧
      ψK (W.pat.f (D.ρ v g i i')) = Ideal.Quotient.mk _ c) ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i i' (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i i') s → ∀ δ > (0 : ℝ),
      ∃ c, ψK (W.pat.r γ i i') = Ideal.Quotient.mk _ c ∧ ‖j c - s‖ ≤ max ε δ) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.L) γ → ∃ c, j c = x γ ∧
      ψK (W.pat.r γ).toBlocks₁₁.trace = Ideal.Quotient.mk _ c

def FrmLvl : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q) (B : CompleteNoetherianLocalAlgebra E) (ψ₀ : W.R.R →ₐ[OE E] B.R) (g g' : BlockMatrix₃ m B.R)
  (α : FramedPlace D.F D.T → BlockMatrix₃ m B.R), D.Ok → IsIdentityComponentMultiplierOne D.pol g → IsIdentityComponentMultiplierOne D.pol g' → g * g' = 1 → g' * g = 1 →
  (∀ i j, (g - 1) i j ∈ maximalIdeal B.R) → (∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal B.R) →
  ∀ K : ℕ, ∃ S ∈ U, ∃ φ : ∀ n ∈ S, (W.Rn n).R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1),
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S,
      φ n h (W.r n (γ n) i j) = Ideal.Quotient.mk _ ((g * (W.pat.r γ).map ψ₀ * g') i j)) ∧
    (∀ v i j, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S, φ n h (W.α n v i j) = Ideal.Quotient.mk _ (α v i j)) ∧
    ∀ i b, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S, φ n h (W.η n i b) = Ideal.Quotient.mk _ (ψ₀ (W.pat.η i b))

theorem patchedRingPoints_of (h1 : PtG) (h2 : Frm) : PatchedRingPoints := fun l _ E m q k D U ex Q W hD =>
  ⟨fun Dn ε η x hε hη hx => h1 l E m q k D U ex Q W hD Dn ε η x hε hη hx,
   fun ψ g α hg hg1 hα => h2 l E m q k D U ex Q W hD ψ g α hg hg1 hα⟩
end FramedDeformation.FramingLevelStatements
end
end
