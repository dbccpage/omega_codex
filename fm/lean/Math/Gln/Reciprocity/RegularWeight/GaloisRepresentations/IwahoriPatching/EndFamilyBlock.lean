import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace EndFamilyBlock
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def xf {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) (s : Rep m B.R) (δ : G) : Rep m B'.R :=
  fun g => A * push (ι : B.R →+* B'.R) s (δ⁻¹ * g * δ) * A⁻¹

theorem conjugatedBlock_mul {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G}
    {k L' : Fld} {P₀ P : Ideal Zb} (hP : P = δ • P₀) (hkk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L')
    (hsH : IsHom (AutomorphyLiftingStatement.loc k P₀) s) :
    ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ g' ∈ AutomorphyLiftingStatement.loc L' P, xf A ι s δ (g * g') = xf A ι s δ g * xf A ι s δ g' := by
  intro g hg g' hg'
  have e : δ⁻¹ * (g * g') * δ = (δ⁻¹ * g * δ) * (δ⁻¹ * g' * δ) := by group
  unfold xf
  rw [e, LocalLiftingRing.IsHom.push _ hsH _ (ConjugationPushforward.mem_conj hP hkk hg) _ (ConjugationPushforward.mem_conj hP hkk hg')]
  group

theorem exists_field_conjugatedBlock_sub_one_mem_pow {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G}
    {k L' : Fld} {P₀ P : Ideal Zb} (hP : P = δ • P₀) (hkk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L')
    (hsC : Cont (AutomorphyLiftingStatement.loc k P₀) (maximalIdeal B.R) s) (K : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc L' P, g ∈ Gal N → ∀ i j,
      ((xf A ι s δ g).val - 1) i j ∈ maximalIdeal B'.R ^ K := by
  obtain ⟨U0, hU0, hs0⟩ := hsC K
  obtain ⟨N, hN, hN'⟩ := ConjugationPushforward.krull_conj δ hU0
  refine ⟨N, hN, fun g hg hgN i j => ?_⟩
  unfold xf
  rw [Units.val_mul, Units.val_mul]
  refine MaximalIdealLiftMaps.conj_mem _ _ _ (fun i j => ?_) i j
  rw [ConjugationPushforward.push_sub_one]
  exact MaximalIdealLiftMaps.map_maxpow ι K (hs0 _ (hN' g hgN) (ConjugationPushforward.mem_conj hP hkk hg) i j)

theorem xf_sub_one_mem_span_pow {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G}
    {k L' : Fld} {P₀ P : Ideal Zb} (hP : P = δ • P₀) (hkk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L') {c : ℕ}
    (hsl : ∀ g ∈ AutomorphyLiftingStatement.loc k P₀, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) :
    ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ i j, ((xf A ι s δ g).val - 1) i j ∈ Ideal.span {(l : B'.R) ^ c} := by
  intro g hg i j
  unfold xf
  rw [Units.val_mul, Units.val_mul]
  refine MaximalIdealLiftMaps.conj_mem _ _ _ (fun i j => ?_) i j
  rw [ConjugationPushforward.push_sub_one]
  exact MaximalIdealLiftMaps.map_span ι c (hsl _ (ConjugationPushforward.mem_conj hP hkk hg) i j)

theorem xf_point_eq_conj {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G}
    {k L' : Fld} {P₀ P : Ideal Zb} (hP : P = δ • P₀) (hkk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L')
    (y : OPt B') (bs : OPt B) (σ : Rep m (Ol l)) (β : GL (Fin m) (OE E)) (hy : y.comp ι = bs)
    (hσ : IsPt (AutomorphyLiftingStatement.loc k P₀) s (bs.pt : B.R →+* Ql l) σ)
    (hA : Matrix.GeneralLinearGroup.map (((OE E).subtype).comp (y : B'.R →+* OE E)) A =
      Matrix.GeneralLinearGroup.map (OE E).subtype β) :
    ∀ g ∈ AutomorphyLiftingStatement.loc L' P, push (((OE E).subtype).comp (y : B'.R →+* OE E)) (xf A ι s δ) g =
      Matrix.GeneralLinearGroup.map (OE E).subtype β * gen σ (δ⁻¹ * g * δ) *
        (Matrix.GeneralLinearGroup.map (OE E).subtype β)⁻¹ := by
  intro g hg
  subst hy
  have hS : push ((((OE E).subtype).comp (y : B'.R →+* OE E)).comp (ι : B.R →+* B'.R)) s
      (δ⁻¹ * g * δ) = gen σ (δ⁻¹ * g * δ) := by
    rw [← hσ _ (ConjugationPushforward.mem_conj hP hkk hg)]; rfl
  have := ConjugationPushforward.map_conj (((OE E).subtype).comp (y : B'.R →+* OE E)) A
    (push (ι : B.R →+* B'.R) s (δ⁻¹ * g * δ))
  rw [ConjugationPushforward.map_push, hA, hS] at this
  exact Units.ext this

end EndFamilyBlock
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace EndFamilyBlockContinuity
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem exists_rep_eq_xf_map_point (C : LocalRepCondition l m) (hInv : C.Inv) (hTr : C.Tr) {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R)
    (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G} {k L' : Fld} {P₀ P : Ideal Zb} (hP : P = δ • P₀)
    (hkk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L') (hk : FiniteDimensional ℚ k) (hL' : FiniteDimensional ℚ L')
    (hC : ∀ (z : Pt B) σ, IsPt (AutomorphyLiftingStatement.loc k P₀) s (z : B.R →+* Ql l) σ → C k P₀ σ) (z : Pt B') :
    ∃ ρz : Rep m (Ol l), (∀ g ∈ AutomorphyLiftingStatement.loc L' P, (gen ρz g).val = (EndFamilyBlock.xf A ι s δ g).val.map z) ∧ C L' P ρz := by
  let zO : B'.R →+* Ol l := (z : B'.R →+* Ql l).codRestrict (Ol l) fun r => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le B' z r)
  let σ : Rep m (Ol l) := push (zO.comp (ι : B.R →+* B'.R)) s
  have hσ : C k P₀ σ := hC (z.comp ι) σ (fun g _ => by ext i j; rfl)
  have hσ2 : C L' (δ • P₀) (fun g => σ (δ⁻¹ * g * δ)) :=
    hTr δ k L' P₀ σ _ hk hL' hkk (fun g _ => by
      show σ (δ⁻¹ * (δ * g * δ⁻¹) * δ) = σ g
      congr 1; group) hσ
  rw [← hP] at hσ2
  refine ⟨fun g => Matrix.GeneralLinearGroup.map zO (EndFamilyBlock.xf A ι s δ g), fun g _ => by ext i j; rfl, ?_⟩
  refine hInv L' P _ _ ⟨Matrix.GeneralLinearGroup.map (z : B'.R →+* Ql l) A, fun g _ => ?_⟩ hσ2
  have e1 : ∀ M : GL (Fin m) B'.R, Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))
      (Matrix.GeneralLinearGroup.map zO M) = Matrix.GeneralLinearGroup.map (z : B'.R →+* Ql l) M :=
    fun M => by ext i j; rfl
  show Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (Matrix.GeneralLinearGroup.map zO
    (A * push (ι : B.R →+* B'.R) s (δ⁻¹ * g * δ) * A⁻¹)) = _
  rw [e1, map_mul, map_mul, map_inv]
  congr 2

theorem cont_conjugatedBlock {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G}
    {k L' : Fld} {P₀ P : Ideal Zb} (hP : P = δ • P₀) (hkk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L')
    (hsC : Cont (AutomorphyLiftingStatement.loc k P₀) (maximalIdeal B.R) s) :
    Cont (AutomorphyLiftingStatement.loc L' P) (maximalIdeal B'.R) (EndFamilyBlock.xf A ι s δ) := by
  intro K
  obtain ⟨U0, hU0, hs0⟩ := hsC K
  have hc : Continuous fun g : G => δ⁻¹ * g * δ := by fun_prop
  have h1 : (fun g : G => δ⁻¹ * g * δ) ⁻¹' U0 ∈ nhds (1 : G) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU0)
  refine ⟨_, h1, fun g hgU hg i j => ?_⟩
  unfold EndFamilyBlock.xf
  rw [Units.val_mul, Units.val_mul]
  refine MaximalIdealLiftMaps.conj_mem _ _ _ (fun i j => ?_) i j
  rw [ConjugationPushforward.push_sub_one]
  exact MaximalIdealLiftMaps.map_maxpow ι K (hs0 _ hgU (ConjugationPushforward.mem_conj hP hkk hg) i j)

theorem fromBlocks_diagonal_sub_one₂ {A : Type} [CommRing A] (X Y : Matrix (Fin m) (Fin m) A) :
    Matrix.fromBlocks X 0 0 Y - 1 = Matrix.fromBlocks (X - 1) 0 0 (Y - 1) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem fromBlocks_diagonal_mem_ideal {A : Type} [CommRing A] (I : Ideal A) (X Y : Matrix (Fin m) (Fin m) A)
    (hX : ∀ a b, X a b ∈ I) (hY : ∀ a b, Y a b ∈ I) : ∀ i j, Matrix.fromBlocks X 0 0 Y i j ∈ I := by
  rintro (i | i) (j | j)
  · exact hX i j
  · simp
  · simp
  · exact hY i j

theorem fromBlocks_diagonal_sub_one_mem_pow {A : Type} [CommRing A] (I : Ideal A) (H : Subgroup G) (X Y : Rep m A)
    (hX : Cont H I X) (hY : Cont H I Y) (K : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j,
      (Matrix.fromBlocks (X g).val 0 0 (Y g).val - 1) i j ∈ I ^ K := by
  obtain ⟨U, hU, hXU⟩ := hX K
  obtain ⟨V, hV, hYV⟩ := hY K
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (Filter.inter_mem hU hV)
  refine ⟨N, hN, fun g hg hgN => ?_⟩
  rw [fromBlocks_diagonal_sub_one₂]
  exact fromBlocks_diagonal_mem_ideal _ _ _ (hXU g (hs hgN).1 hg) (hYV g (hs hgN).2 hg)

end EndFamilyBlockContinuity
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing FramedDeformation.GlobalPatchedRing.PatchedFramingProof

noncomputable section
namespace FramedDeformation.CosetFastApproximation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

theorem cosetNear (W : Raw D U ex Q) (n : ℕ) (N : Fld)
    (hc : ∀ g ∈ Gal D.F, g ∈ Gal N → ∀ i j, (W.r n g - 1) i j ∈ maximalIdeal (W.Rn n).R ^ n)
    (g g' : G) (hg : g ∈ Gal D.F) (hg' : g' ∈ Gal D.F) (hN : g⁻¹ * g' ∈ Gal N) :
    ∀ i j, W.r n g' i j - W.r n g i j ∈ maximalIdeal (W.Rn n).R ^ n := by
  intro i j
  have hF : g⁻¹ * g' ∈ Gal D.F := (Gal D.F).mul_mem ((Gal D.F).inv_mem hg) hg'
  have e : W.r n g' = W.r n g * W.r n (g⁻¹ * g') := by
    rw [← (W.glb n).1.lift.gh.hom _ hg _ hF, mul_inv_cancel_left]
  have e2 : W.r n g' - W.r n g = W.r n g * (W.r n (g⁻¹ * g') - 1) := by rw [e, mul_sub, mul_one]
  have := congrFun (congrFun e2 i) j
  rw [Matrix.sub_apply] at this
  rw [this, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (hc _ hF hN c j)

theorem fast_convergence : FramedDeformation.IwahoriSelfPatching.T.FastConvergence := by
  intro l _ E m q k D U ex Q W hU
  choose N hN hc using fun n => (W.glb n).1.lift.cont n
  refine ⟨N, hN, fun γ γ' hγ hγ' hγγ' => ?_⟩
  ext i j
  show W.L (fun n => W.r n (γ n) i j) = W.L (fun n => W.r n (γ' n) i j)
  rw [← sub_eq_zero, ← map_sub]
  refine L_zero W _ fun K => ?_
  filter_upwards [hU (Filter.Ici_mem_atTop K)] with n hn
  have h := cosetNear W n (N n) (hc n) (γ' n) (γ n) (hγ' n) (hγ n) ?_ i j
  · exact Ideal.pow_le_pow_right hn h
  · have : (γ' n)⁻¹ * γ n = ((γ n)⁻¹ * γ' n)⁻¹ := by group
    rw [this]; exact (Gal (N n)).inv_mem (hγγ' n)

end FramedDeformation.CosetFastApproximation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight.GaloisClosureLevelApprox

lemma galois_closure (N : Fld) [FiniteDimensional ℚ N] :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ IsGalois ℚ N' ∧ Gal N' ≤ Gal N := by
  refine ⟨IntermediateField.normalClosure ℚ N Qb, inferInstance, ?_, ?_⟩
  · exact { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
            to_normal := normalClosure.normal ℚ N Qb }
  · exact IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure N)

lemma patchedRingFactorsThroughLevels_of_fastConvergence (hA : FramedDeformation.IwahoriSelfPatching.T.FastConvergence) : ChangeOfWeight.T.PatchedRingFactorsThroughLevels := by
  intro l _ E m q k D U ex Q W _ hU
  obtain ⟨N, hN, h⟩ := hA l E m q k D U ex Q W hU
  have hc : ∀ n, ∃ N' : Fld, FiniteDimensional ℚ N' ∧ IsGalois ℚ N' ∧ Gal N' ≤ Gal (N n) :=
    fun n => haveI := hN n; galois_closure (N n)
  choose F hF1 hF2 hF3 using hc
  exact ⟨F, fun n => ⟨hF1 n, hF2 n⟩, fun γ γ' hγ hγ' hg => h γ γ' hγ hγ' fun n => hF3 n (hg n)⟩

end ChangeOfWeight.GaloisClosureLevelApprox

theorem ChangeOfWeight.rawLvHolds : ChangeOfWeight.T.PatchedRingFactorsThroughLevels := ChangeOfWeight.GaloisClosureLevelApprox.patchedRingFactorsThroughLevels_of_fastConvergence FramedDeformation.CosetFastApproximation.fast_convergence

end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.ZAsSt
open FramedDeformation.IwahoriSelfPatching

def WeightBoxExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)), Ready K ι wt π r B U →
  ∃ lo hi : ℤ, lo ≤ hi ∧ (crystallineBoxCondition l m lo hi).Aut False K ι wt ∧ (crystallineBoxCondition l m lo hi).Inv ∧ (crystallineBoxCondition l m lo hi).Lim

def TaylorWilesHypotheses : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)) (E : Cf l) (D : GlobalLiftingData l E m),
  Ready K ι wt π r B U → D.Ok → D.L = K → D.F = kp K →
  (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  Fd D.L ∧ Submodule.span (Ql l) ((fun h => (D.R' h).toBlocks₁₁.map ((↑) : OE E → Ql l)) ''
    RegSet D.L fun g => (D.R' g).map ((↑) : OE E → Ql l)) = ⊤

def Core : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R),
  EichlerShimuraAllForms l m K ι → Ready K ι wt π r B₀ U₀ → P₀ ∈ U₀ → TameTaylorWilesSystems.Ov w P₀ → TameTaylorWilesSystems.Unif ϖ → HasIwahoriEigenvector₂ ι π w ϖ u →
  φ ∈ loc K P₀ → TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ → lo ≤ hi →
  D.pol → D.F = kp K → D.L = K → D.Ok → P₀ ∈ D.T →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E K P) →
  (∀ g ∈ Gal K, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B₀ P)) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
    ∀ P : D.T, (l : Zb) ∈ P.1 → (crystallineBoxCondition l m lo hi).up K P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  TaylorWilesConstantPath D Q → (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) →
  AutIn D U (fun _ => 1) Q Dn B η X z₀ q → (∀ j ≤ m, (z₀ (ub j) : Ql l) = u j) →
  (∀ n, FiniteDimensional ℚ (N n)) →
  (∀ P ∈ U₀, ∀ s ∈ Ine P ⊓ Gal K, ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * s ∈ Gal (N n)) → X γ = m) →
  (∀ γ : ℕ → ℕ → G, (∀ k n, γ k n ∈ Dn n ∧ (γ k n)⁻¹ * φ⁻¹ ^ k ∈ Gal (N n)) → ∀ j, 0 < j →
      ((iwahoriLinearFactorProduct m (Ideal.absNorm w.asIdeal) ub ^ j).sum fun k c => c * X (γ k)) = 0) →
  (∀ n, FiniteDimensional ℚ (N' n)) → IsDomain Ω.R → Function.Injective ι' → D.J ≤ RingHom.ker ph →
  (∀ d : ℕ, d + q + (if D.pol then 0 else 1) ≤ q + Nat.card (Omg m D.pol) * Nat.card (FramedPlace D.F D.T) →
      (d + 1 : ℕ) ≤ quotientKrullDim D.R₀ (RingHom.ker ph)) →
  (∀ (P : D.T), ∀ g ∈ loc D.F P.1, ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * g ∈ Gal (N' n)) →
      ph (D.ρ (Sum.inl P) g).toBlocks₁₁.trace = ι' (X γ)) →
  (gen r φ⁻¹).val.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (aU w u i))

theorem assemble (hS : WeightBoxExists) (hT : TaylorWilesHypotheses) (hC : Core) (hG : T.GlobalDataWithPrescribedPlace) (hW : T.TaylorWilesDataExist) (hA : T.AutEndU)
    (hP : T.LargePrimeWithTraces) : T.MultiplicitiesOfEichlerShimura := by
  intro l _ m K _ ι wt π r B U w P ϖ u φ es rd hPU ov un ie hφ rc
  obtain ⟨lo, hi, hlh, aut, inv, lim⟩ := hS l m K ι wt π r B U rd
  obtain ⟨E₀, fd₀, hE₀⟩ :=
    hA l m K ι wt π r B U w P ϖ u φ (crystallineBoxCondition l m lo hi) es rd hPU ov un ie hφ rc aut inv lim
  obtain ⟨E, D, hle, pol, hF, hL, ok, hPT, lar, ha, hR, hout, hV⟩ :=
    hG l m K ι wt π r B U P lo hi E₀ rd hPU hlh fd₀
  obtain ⟨fdL, sp⟩ := hT l m K ι wt π r B U E D rd ok hL hF hR
  obtain ⟨q, Q, δ, hδ, tw, hQ⟩ := hW l E m D ok fdL (by rw [hL]; exact hF) sp
  have hQ' : ∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L :=
    fun n => ⟨(hQ n).1, fun i => ((hQ n).2 i).1⟩
  obtain ⟨Uf, Dn, Bc, η, X, z₀, ub, N, ai, hz, fdN, huni, hes⟩ :=
    hE₀ E D hle hF hL q Q δ ok pol ha hR hout hV hQ' hδ (fun n i => ((hQ n).2 i).2)
  obtain ⟨N', Ω, ι', ph, fdN', dom, inj, hJ, hdim, htr⟩ := hP l E m q q D Q Uf Dn Bc η X z₀ ok tw ai
  exact hC l m K ι wt π r B U w P ϖ u φ lo hi E D q Q Uf Dn Bc η X z₀ ub N N' Ω ι' ph es rd hPU ov un ie hφ rc
    hlh pol hF hL ok hPT lar ha hR hout hV tw hQ' ai hz fdN huni hes fdN' dom inj hJ hdim htr

end FramedDeformation.ZAsSt
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.ZAsTw

theorem taylorWilesHypotheses_holds : FramedDeformation.ZAsSt.TaylorWilesHypotheses := by
  intro l _ m K _ ι wt π r B U E D rd ok hL hF hR
  refine ⟨hL ▸ rd.seed.bf.fd, ?_⟩
  have hS : FramedDeformation.RegSet D.L (fun g => (D.R' g).map ((↑) : OE E → Ql l)) = FramedDeformation.RegularSemisimpleElements K r := by
    ext h
    simp only [FramedDeformation.RegSet, FramedDeformation.RegularSemisimpleElements, Set.mem_setOf_eq]
    rw [hL]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← hR h (Subgroup.mem_inf.1 h1).1]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← hR h (Subgroup.mem_inf.1 h1).1] at h2
      exact h2
  rw [hS, ← rd.big]
  congr 1
  refine Set.image_congr fun h hh => ?_
  exact hR h (Subgroup.mem_inf.1 hh.1).1

end FramedDeformation.ZAsTw
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
set_option linter.unusedVariables false
namespace FramedDeformation.ZAsSt2
open FramedDeformation.IwahoriSelfPatching

structure Hyp (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R) : Prop where
  es : EichlerShimuraAllForms l m K ι
  rd : Ready K ι wt π r B₀ U₀
  pu : P₀ ∈ U₀
  ov : TameTaylorWilesSystems.Ov w P₀
  un : TameTaylorWilesSystems.Unif ϖ
  ie : HasIwahoriEigenvector₂ ι π w ϖ u
  fl : φ ∈ loc K P₀
  rc : TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ
  lh : lo ≤ hi
  pol : D.pol
  hF : D.F = kp K
  hL : D.L = K
  ok : D.Ok
  pt : P₀ ∈ D.T
  lar : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E K P
  ha : ∀ g ∈ Gal K, (D.a g : Ql l) * eps l g ^ (m - 1) = 1
  hR : ∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val
  out : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B₀ P)
  hV : ∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
    ∀ P : D.T, (l : Zb) ∈ P.1 → (crystallineBoxCondition l m lo hi).up K P.1 fun g => (D.ρ (Sum.inl P) g).map y
  tw : TaylorWilesConstantPath D Q
  hQ : ∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L
  ai : AutIn D U (fun _ => 1) Q Dn B η X z₀ q
  hz : ∀ j ≤ m, (z₀ (ub j) : Ql l) = u j
  fdN : ∀ n, FiniteDimensional ℚ (N n)
  uni : ∀ P ∈ U₀, ∀ s ∈ Ine P ⊓ Gal K, ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * s ∈ Gal (N n)) → X γ = m
  auxTermOne : ∀ γ : ℕ → ℕ → G, (∀ k n, γ k n ∈ Dn n ∧ (γ k n)⁻¹ * φ⁻¹ ^ k ∈ Gal (N n)) → ∀ j, 0 < j →
             ((iwahoriLinearFactorProduct m (Ideal.absNorm w.asIdeal) ub ^ j).sum fun k c => c * X (γ k)) = 0
  fdN' : ∀ n, FiniteDimensional ℚ (N' n)
  dom : IsDomain Ω.R
  inj : Function.Injective ι'
  hJ : D.J ≤ RingHom.ker ph
  dim : ∀ d : ℕ, d + q + (if D.pol then 0 else 1) ≤ q + Nat.card (Omg m D.pol) * Nat.card (FramedPlace D.F D.T) →
      (d + 1 : ℕ) ≤ quotientKrullDim D.R₀ (RingHom.ker ph)
  tr : ∀ (P : D.T), ∀ g ∈ loc D.F P.1, ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * g ∈ Gal (N' n)) →
      ph (D.ρ (Sum.inl P) g).toBlocks₁₁.trace = ι' (X γ)

def ApproximatingTraceSequences (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R) : Prop := ∀ g ∈ Gal K, ∃ γ : ℕ → G,
  (∀ n, γ n ∈ Dn n ∧ (γ n)⁻¹ * g ∈ Gal (N n) ∧ (γ n)⁻¹ * g ∈ Gal (N' n)) ∧ z₀ (X γ) = (D.R' g).toBlocks₁₁.trace
def UnipotentOnInertiaAtPlaces (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R) : Prop := ∀ P : D.T, P.1 ∈ U₀ → ∀ s ∈ Ine P.1 ⊓ Gal K,
  ((D.ρ (Sum.inl P) s).toBlocks₁₁.map ph - 1) ^ m = 0

def IwahoriApproximation : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph → ApproximatingTraceSequences l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph
def Uni : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph → ApproximatingTraceSequences l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph → UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph
def DiscriminantDimensionCount : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  ((D.ρ (Sum.inl ⟨P₀, h.pt⟩) φ⁻¹).toBlocks₁₁.map ph).charpoly.discr ≠ 0
def FinalAlgebraicStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, ApproximatingTraceSequences l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  ((D.ρ (Sum.inl ⟨P₀, h.pt⟩) φ⁻¹).toBlocks₁₁.map ph).charpoly.discr ≠ 0 →
  (gen r φ⁻¹).val.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (aU w u i))

theorem core_of (h1 : IwahoriApproximation) (h2 : Uni) (h3 : DiscriminantDimensionCount) (h4 : FinalAlgebraicStep) : FramedDeformation.ZAsSt.Core := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph
    es rd pu ov un ie fl rc lh pol hF hL ok pt lar ha hR out hV tw hQ ai hz fdN uni auxTermOne fdN' dom inj hJ dim tr
  have h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph := ⟨es, rd, pu, ov, un, ie, fl, rc, lh, pol, hF, hL, ok, pt, lar, ha, hR, out, hV, tw, hQ,
    ai, hz, fdN, uni, auxTermOne, fdN', dom, inj, hJ, dim, tr⟩
  have a := h1 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h
  exact h4 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h a (h3 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h (h2 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h a))

end FramedDeformation.ZAsSt2
end
end
section

open scoped Matrix Classical
open Polynomial
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.ZAsLm2

theorem psum_map {A C : Type} [CommRing A] [CommRing C] (g : A →+* C) (p : A[X]) (f : ℕ → A) :
    g (p.sum fun k c => c * f k) = (p.map g).sum fun k c => c * g (f k) := by
  have h1 : (p.map g).natDegree < p.natDegree + 1 := Nat.lt_succ_of_le (natDegree_map_le)
  rw [sum_over_range' p (f := fun k c => c * f k) (fun n => zero_mul _) (p.natDegree + 1) (Nat.lt_succ_self _),
    sum_over_range' (p.map g) (f := fun k c => c * g (f k)) (fun n => zero_mul _) (p.natDegree + 1) h1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, coeff_map]

theorem psum_C_mul {A : Type} [CommRing A] (a : A) (p : A[X]) (f : ℕ → A) :
    ((C a * p).sum fun k c => c * f k) = a * p.sum fun k c => c * f k := by
  have h1 : (C a * p).natDegree < p.natDegree + 1 := Nat.lt_succ_of_le (natDegree_C_mul_le a p)
  rw [sum_over_range' p (f := fun k c => c * f k) (fun n => zero_mul _) (p.natDegree + 1) (Nat.lt_succ_self _),
    sum_over_range' (C a * p) (f := fun k c => c * f k) (fun n => zero_mul _) (p.natDegree + 1) h1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, mul_assoc]

theorem map_iwahoriLinearFactorProduct_eq_C_mul_prod {B F : Type} [CommRing B] [Field F] (g : B →+* F) (m q : ℕ) (ub : ℕ → B)
    (hu : ∀ i : Fin m, g (ub i) ≠ 0) :
    (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q ub).map g = C (∏ i : Fin m, g (ub i)) *
      ∏ i : Fin m, (X - C (g ((q : B) ^ i.val * ub (i + 1)) / g (ub i))) := by
  unfold FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct
  rw [Polynomial.map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, mul_sub, ← C_mul,
    mul_div_cancel₀ _ (hu i)]

theorem clr {F : Type} [Field F] {m : ℕ} (k : ℕ) (x : F) (n d : Fin m → F) (hd : ∀ i, d i ≠ 0) :
    x = ∑ i, (n i / d i) ^ k ↔
      x * ∏ i, d i ^ k - ∑ i, n i ^ k * ∏ i' ∈ Finset.univ.erase i, d i' ^ k = 0 := by
  have hP : ∏ i, d i ^ k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd i)
  have e : (∑ i, (n i / d i) ^ k) * ∏ i, d i ^ k = ∑ i, n i ^ k * ∏ i' ∈ Finset.univ.erase i, d i' ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => d i' ^ k) (Finset.mem_univ i), ← mul_assoc, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ (hd i))]
  rw [← e, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hP h⟩

theorem tr_div {B F F' : Type} [CommRing B] [Field F] [Field F'] (j : B →+* F) (hj : Function.Injective j)
    (z : B →+* F') {m : ℕ} (k : ℕ) (x : B) (n d : Fin m → B) (hz : ∀ i, z (d i) ≠ 0)
    (h : j x = ∑ i, (j (n i) / j (d i)) ^ k) : z x = ∑ i, (z (n i) / z (d i)) ^ k := by
  have hjd : ∀ i, j (d i) ≠ 0 := fun i e => hz i (by
    rw [show d i = 0 from hj (by rw [e, map_zero]), map_zero])
  rw [clr k _ _ _ hjd] at h
  rw [clr k _ _ _ hz]
  have e : x * ∏ i, d i ^ k - ∑ i, n i ^ k * ∏ i' ∈ Finset.univ.erase i, d i' ^ k = 0 := by
    apply hj
    simpa [map_sub, map_mul, map_prod, map_sum, map_pow] using h
  simpa [map_sub, map_mul, map_prod, map_sum, map_pow] using congrArg z e

end FramedDeformation.ZAsLm2
end
end
