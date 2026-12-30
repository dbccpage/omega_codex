import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.HermitianProjector
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.SchwarzPick
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor CorrespondenceBaseChange₃)
namespace Ctx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def UniMat (A : Matrix BlockIndex₅ BlockIndex₅ F) : Prop := (A.map (cmConjugation F))ᵀ * Sfm F * A = Sfm F

theorem UniMat.mul {A B : Matrix BlockIndex₅ BlockIndex₅ F} (hA : UniMat A) (hB : UniMat B) : UniMat (A * B) := by
  unfold UniMat at *
  rw [Matrix.map_mul, transpose_mul]
  calc (B.map (cmConjugation F))ᵀ * (A.map (cmConjugation F))ᵀ * Sfm F * (A * B)
      = (B.map (cmConjugation F))ᵀ * ((A.map (cmConjugation F))ᵀ * Sfm F * A) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA, hB]

theorem UniMat.inv {A P : Matrix BlockIndex₅ BlockIndex₅ F} (hA : UniMat A) (e : A * P = 1) : UniMat P := by
  unfold UniMat at *
  have h1 : (P.map (cmConjugation F))ᵀ * (A.map (cmConjugation F))ᵀ = 1 := by
    rw [← transpose_mul, ← Matrix.map_mul, e]
    simp
  calc (P.map (cmConjugation F))ᵀ * Sfm F * P
      = (P.map (cmConjugation F))ᵀ * ((A.map (cmConjugation F))ᵀ * Sfm F * A) * P := by rw [hA]
    _ = ((P.map (cmConjugation F))ᵀ * (A.map (cmConjugation F))ᵀ) * Sfm F * (A * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, e]; simp

theorem uni_diag (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 0 < T) :
    UniMat (diagonal (fun i => (T : F) ^ wtW one i) : Matrix BlockIndex₅ BlockIndex₅ F) := by
  have hT' : (T : F) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  unfold UniMat
  have hc : (diagonal (fun i => (T : F) ^ wtW one i) : Matrix BlockIndex₅ BlockIndex₅ F).map (cmConjugation F) =
      diagonal (fun i => (T : F) ^ wtW one i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [map_zpow₀]
    · simp [h]
  rw [hc, diagonal_transpose]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mul_diagonal, diagonal_mul, Sfm, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, one_apply] <;>
    by_cases h : i = j <;> simp only [h, if_true, if_false, mul_zero, zero_mul, mul_one] <;>
    subst_vars <;> by_cases h' : j ≤ one <;> simp [wtW, hT', h']

theorem uni_lev (g : GL BlockIndex₅ F) (hg : IsUni g) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 0 < T) : UniMat (cuspLeviElement g one T) := by
  have h1 : UniMat g.val := hg
  exact (h1.mul (uni_diag one T hT)).mul (h1.inv (by simp))

theorem uni_at {A : Matrix BlockIndex₅ BlockIndex₅ F} (hg : UniMat A) (w : InfinitePlace F) :
    (A.map w.embedding)ᴴ * Sfm ℂ * A.map w.embedding = Sfm ℂ := by
  have hS : (Sfm F).map w.embedding = Sfm ℂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]
  have h1 := congrArg (fun M => M.map w.embedding) hg
  simp only [Matrix.map_mul, hS] at h1
  have h2 : ((A.map (cmConjugation F))ᵀ).map w.embedding = (A.map w.embedding)ᴴ := by
    ext i j
    simp [cmConjugation, conjTranspose_apply, IsCMField.complexEmbedding_complexConj]
  rwa [h2] at h1

theorem neg_act {A : Matrix BlockIndex₅ BlockIndex₅ F} (hA : UniMat A) {Z : InfiniteFrame F} (hZ : IsNeg Z) : IsNeg (actF A Z) := by
  intro w
  have e : (actF A Z w)ᴴ * Sfm ℂ * actF A Z w = (Z w)ᴴ * Sfm ℂ * Z w := by
    simp only [actF, conjTranspose_mul]
    calc (Z w)ᴴ * (A.map w.embedding)ᴴ * Sfm ℂ * (A.map w.embedding * Z w)
        = (Z w)ᴴ * ((A.map w.embedding)ᴴ * Sfm ℂ * A.map w.embedding) * Z w := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [uni_at hA w]
  rw [e]
  exact hZ w

def adaptBC (x : BaseVarietyData F) {l : ℕ} (c : Cor l x.f x.ω) {YC : SmallScheme₂} (gC : YC ⟶ Sp ℂ) (b' : YC ⟶ c.Y)
    (sq : IsPullback b' gC (c.p₁ ≫ x.f) (specMapOfRingHom₂ (algebraMap x.R ℂ))) : CorrespondenceBaseChange₃ c (algebraMap x.R ℂ) x.fC x.b where
  Y := YC
  g := gC
  b := b'
  sq := sq
  q₁ := x.sq.lift (b' ≫ c.p₁) gC (by rw [Category.assoc]; exact sq.w)
  q₂ := x.sq.lift (b' ≫ c.p₂) gC (by rw [Category.assoc, c.ov]; exact sq.w)
  q₁a := x.sq.lift_fst ..
  q₂a := x.sq.lift_fst ..
  q₁h := x.sq.lift_snd ..
  q₂h := x.sq.lift_snd ..
  σ δ := sq.lift (b' ≫ c.σ δ) gC (by
    rw [Category.assoc, ← Category.assoc (c.σ δ), c.gal.ovr]; exact sq.w)
  σb δ := sq.lift_fst ..
  σq δ := x.sq.hom_ext (by
      rw [Category.assoc, x.sq.lift_fst, ← Category.assoc, sq.lift_fst, Category.assoc, c.gal.ovr])
    (by rw [Category.assoc, x.sq.lift_snd, sq.lift_snd])

end Ctx
open Ctx

theorem adaptedCorrespondenceSituation_holds : AdaptedCorrespondenceSituation := by
  intro F _ _ _ x l c j g one T hg hT hA
  obtain ⟨YC, gC, b', sq, u', ι, j', κ, rfl, hκ, h1, h2, h3, h4⟩ := hA
  have hlev := uni_lev g hg one T hT
  have extX : ∀ p p' : Sp ℂ ⟶ x.XC, p ≫ x.b = p' ≫ x.b → p ≫ x.fC = 𝟙 _ → p' ≫ x.fC = 𝟙 _ → p = p' :=
    fun p p' e e1 e2 => x.sq.hom_ext e (e1.trans e2.symm)
  have extY : ∀ p p' : Sp ℂ ⟶ YC, p ≫ b' = p' ≫ b' → p ≫ gC = 𝟙 _ → p' ≫ gC = 𝟙 _ → p = p' :=
    fun p p' e e1 e2 => sq.hom_ext e (e1.trans e2.symm)
  let y := adaptBC x c gC b' sq
  have hq₁ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₁) ≫ x.b = p ≫ b' ≫ c.p₁ := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₁ x.b).trans (congrArg (p ≫ ·) y.q₁a)
  have hq₂ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₂) ≫ x.b = p ≫ b' ≫ c.p₂ := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₂ x.b).trans (congrArg (p ≫ ·) y.q₂a)
  have hf₁ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₁) ≫ x.fC = p ≫ gC := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₁ x.fC).trans (congrArg (p ≫ ·) y.q₁h)
  have hf₂ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₂) ≫ x.fC = p ≫ gC := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₂ x.fC).trans (congrArg (p ≫ ·) y.q₂h)
  have hσ : ∀ (p : Sp ℂ ⟶ YC) δ, (p ≫ y.σ δ) ≫ b' = p ≫ b' ≫ c.σ δ := fun p δ =>
    (Category.assoc (W := Sp ℂ) (X := YC) (Y := YC) p (y.σ δ) b').trans (congrArg (p ≫ ·) (y.σb δ))
  have hσg : ∀ (p : Sp ℂ ⟶ YC) δ, (p ≫ y.σ δ) ≫ gC = p ≫ gC := fun p δ =>
    (Category.assoc (W := Sp ℂ) (X := YC) (Y := YC) p (y.σ δ) gC).trans (congrArg (p ≫ ·) (sq.lift_snd _ _ _))
  refine ⟨{ y := y, u' := u', ι := ι, j' := j', κ := κ, g := g, one := one, T := T, uni := hg, ParameterPos := hT, κne := hκ,
            sub := fun m => (h1 m).1, π₁ := ?_, φeq := ?_, π₂ := ?_, θeq := ?_, gal := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro m Z hZ
    exact extX _ _ ((hq₁ _).trans ((h1 m).2 Z hZ).1) ((hf₁ _).trans (u'.ovr m Z hZ)) (x.u.ovr _ Z hZ)
  · intro m Z hZ i
    exact ((h1 m).2 Z hZ).2 i
  · intro Z hZ
    exact extX _ _ ((hq₂ _).trans (h2 Z hZ)) ((hf₂ _).trans (u'.ovr j' Z hZ)) (x.u.ovr _ _ (neg_act hlev hZ))
  · intro i i' Z h hZ
    exact h3 i i' Z h hZ
  · intro δ
    rcases h4 δ with ⟨m, hm, γ, hγ, e⟩ | ⟨γ, hγ, e, e'⟩
    · exact Or.inl ⟨m, hm, γ, hγ, fun Z hZ => extY _ _ ((hσ _ δ).trans (e Z hZ))
        ((hσg _ δ).trans (u'.ovr j' Z hZ)) (u'.ovr m _ (neg_act hγ hZ))⟩
    · exact Or.inr ⟨γ, hγ, fun Z hZ => extY _ _ ((hσ _ δ).trans (e Z hZ))
        ((hσg _ δ).trans (u'.ovr j' Z hZ)) (u'.ovr j' _ (neg_act ((x.u.ari _).uni γ hγ) hZ)), e'⟩
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem standardSequenceProperties_holds : StandardSequenceProperties := standardSequenceProperties_of_forall fun F _ _ _ => stdA F (htInfA F) wittIsotropicSubspaceIsCusp_holds
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace ArcDecayEstimates

theorem arcFr_lev (g : GL BlockIndex₅ F) (hg : IsUni g) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 1 ≤ T) (E : Matrix BlockIndex₅ BlockIndex₅ F)
    (hsk : (E.map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * E)) (hW : ∀ v, E *ᵥ v ∈ cuspSubspace g one) (Zf : ℂ → InfiniteFrame F)
    (u w : ℂ) : arcFr E (cuspLeviMatrix g one T) Zf u w = actF (cuspLeviMatrix g one T) (complexFrameAction (placewiseUnipotent E (w / (T : ℂ) ^ 2)) (Zf u)) := by
  have h := lev_mul_E g hg one T hT E hsk hW
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  funext pl
  have hp : (cuspLeviMatrix g one T).map pl.embedding * E.map pl.embedding =
      ((T : ℂ) ^ 2) • (E.map pl.embedding * (cuspLeviMatrix g one T).map pl.embedding) := by
    rw [← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (fun x y => map_mul _ x y), Matrix.map_mul]
    simp
  simp only [arcFr, actF, complexFrameAction, placewiseUnipotent]
  set A := (cuspLeviMatrix g one T).map pl.embedding
  set E' := E.map pl.embedding
  calc (1 + w • E') * (A * Zf u pl) = A * Zf u pl + w • (E' * A * Zf u pl) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = A * Zf u pl + (w / (T : ℂ) ^ 2) • (A * E' * Zf u pl) := by
        rw [hp, Matrix.smul_mul, smul_smul]; congr 2; field_simp
    _ = A * ((1 + (w / (T : ℂ) ^ 2) • E') * Zf u pl) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

end ArcDecayEstimates

def StripNegativity (F : Type) [Field F] [NumberField F] [IsCMField F] (κ : ℝ) : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∃ b y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 → ∀ σ : ℂ, -(κ * u.im - b) ≤ σ.im →
      IsNeg (complexFrameAction (placewiseUnipotent (γ.1.val - 1) σ) (Zf u))

def StripBound (F : Type) [Field F] [NumberField F] [IsCMField F] (κ : ℝ) : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ b C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 → ∀ w : ℂ, -(κ * (T : ℝ) ^ 2 * u.im - b) ≤ w.im → w.im ≤ 0 →
        ‖f (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u w)‖ ^ 2 * petF (Zf u) ^ k ≤ C * u.im ^ c'

def StripVanishingAtInfinity (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f → VanishesAlongUnipotents Γ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        Tendsto (fun w => f (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u w)) (comap Complex.im atTop) (𝓝 0)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem arcEstimates_of_strip (hMon : DiscMonodromyDichotomy F) (hNB : ∃ κ > 0, StripNegativity F κ ∧ StripBound F κ) (hV : StripVanishingAtInfinity F) : ArcDiscEstimates F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  obtain ⟨κ, hκ, hN, hB⟩ := hNB
  refine ⟨κ, hκ, ?_⟩
  intro Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  obtain ⟨bN, yN, hN'⟩ := hN Γ Λ n hA Zf c γ harc hγ
  obtain ⟨bB, C, c', yB, hB'⟩ := hB Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  obtain ⟨yV, hV'⟩ := hV Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  have hE2 : (γ.1.val - 1) * (γ.1.val - 1) = 0 := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1.2.1
  have hsk := ArcDecayEstimates.skew_of_uni γ.1.val (hA.uni γ γ.2) hE2
  have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT)
  set b := max bB ((T : ℝ) ^ 2 * bN) with hb
  have hκT : 0 < κ * (T : ℝ) ^ 2 := by positivity
  refine ⟨b, C, c', max (max yN yB) (max yV ((b + 1) / (κ * (T : ℝ) ^ 2))), fun u hu hre => ?_⟩
  have hyN : yN ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hyB : yB ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hyV : yV ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hyP : (b + 1) / (κ * (T : ℝ) ^ 2) ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hpos : b + 1 ≤ κ * (T : ℝ) ^ 2 * u.im := by rwa [div_le_iff₀' hκT] at hyP
  refine ⟨by linarith, fun w hw => ?_, fun w hw => ?_, hV' u hyV hre⟩
  · rw [ArcDecayEstimates.arcFr_lev g hg one T hT _ hsk hW]
    refine UnitaryCusps.Ctx.neg_act (UnitaryCusps.Ctx.uni_lev g hg one T (by omega)) (hN' u hyN hre _ ?_)
    have him : (w / (T : ℂ) ^ 2).im = w.im / (T : ℝ) ^ 2 := by
      rw [show ((T : ℂ)) ^ 2 = (((T : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    rw [him, le_div_iff₀ (by linarith)]
    have : (T : ℝ) ^ 2 * bN ≤ b := le_max_right _ _
    nlinarith
  · exact hB' u hyB hre w (by have : bB ≤ b := le_max_left _ _; linarith) (by linarith)

theorem uniformArcDecay_of_neg_bound_vanishing (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hNB : ∃ κ > 0, StripNegativity F κ ∧ StripBound F κ) (hV : StripVanishingAtInfinity F) : TDecArcU F :=
  uniformArcDecay_of_arcEstimates hDisc hMon hWitt hHt hSieg (arcEstimates_of_strip hMon hNB hV)

theorem decArcA2 (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hNB : ∃ κ > 0, StripNegativity F κ ∧ StripBound F κ) (hV : StripVanishingAtInfinity F) : TDecArc F :=
  decArcA hDisc hMon hWitt hHt hSieg (arcEstimates_of_strip hMon hNB hV)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace ArcDecayEstimates

lemma herm_swap {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : Mᴴ = M) (a b : n → ℂ) :
    star b ⬝ᵥ (M *ᵥ a) = star (star a ⬝ᵥ (M *ᵥ b)) := by
  rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hM]

lemma quad_add (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hM : Mᴴ = M) (a b : BlockIndex₅ → ℂ) :
    (star (a + b) ⬝ᵥ (M *ᵥ (a + b))).re =
      (star a ⬝ᵥ (M *ᵥ a)).re + (star b ⬝ᵥ (M *ᵥ b)).re + 2 * (star a ⬝ᵥ (M *ᵥ b)).re := by
  rw [star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, herm_swap M hM a b]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring

lemma dot_conj (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (A : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    star x ⬝ᵥ ((Zᴴ * A * Z) *ᵥ x) = star (Z *ᵥ x) ⬝ᵥ (A *ᵥ (Z *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Zᴴ, star_mulVec]

lemma majorantMatrix_mul_frame_of_posDef (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : majorantMatrix Z * Z = -(Sfm ℂ * Z) := by
  have hA : IsUnit (Zᴴ * Sfm ℂ * Z) := by simpa using hZ.isUnit.neg
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  unfold majorantMatrix
  rw [Matrix.sub_mul, Matrix.smul_mul]
  have : Sfm ℂ * Z * (Zᴴ * Sfm ℂ * Z)⁻¹ * Zᴴ * Sfm ℂ * Z = Sfm ℂ * Z := by
    rw [show Sfm ℂ * Z * (Zᴴ * Sfm ℂ * Z)⁻¹ * Zᴴ * Sfm ℂ * Z =
      Sfm ℂ * Z * ((Zᴴ * Sfm ℂ * Z)⁻¹ * (Zᴴ * Sfm ℂ * Z)) by simp only [Matrix.mul_assoc]]
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [this, two_smul]; abel

end ArcDecayEstimates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace ArcDecayEstimates

theorem neg_pert (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq Z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq Z v) (s : ℂ) (hs : s.im ^ 2 * ε ^ 2 ≤ 1 / 64) :
    (-(((1 + s • E) * Z)ᴴ * Sfm ℂ * ((1 + s • E) * Z))).PosDef := by
  set S := Sfm ℂ with hS
  have hSh : Sᴴ = S := MonodromySchwarzBound.hermitian_conjTranspose_splitForm
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hH : (-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))).IsHermitian :=
    (isHermitian_conjTranspose_mul_mul _ hSh).neg
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  set M := majorantMatrix Z with hMd
  have hMh : Mᴴ = M := MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose Z
  set v := Z *ᵥ x with hv
  set w := E *ᵥ v with hw
  have hSv : S *ᵥ v = -(M *ᵥ v) := by rw [hv, mulVec_mulVec, mulVec_mulVec, majorantMatrix_mul_frame_of_posDef Z hZ, neg_mulVec, neg_neg]
  have hx2 : star v ⬝ᵥ (S *ᵥ w) = -(star v ⬝ᵥ (M *ᵥ w)) := by
    rw [herm_swap S hSh w v, hSv, dotProduct_neg, star_neg, ← herm_swap M hMh w v]
  have hval : star x ⬝ᵥ ((-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))) *ᵥ x) =
      star v ⬝ᵥ (M *ᵥ v) + (s - star s) * (star v ⬝ᵥ (M *ᵥ w)) := by
    rw [hc, inner, neg_mulVec, dotProduct_neg, dot_conj, ← hv, add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, ← mulVec_mulVec, ← hw, hSv, hx2]
    simp only [dotProduct_neg, smul_eq_mul]; ring
  have hmv : 0 < majorantNormSq Z v := by
    refine MajorantFreeAction.majorantNormSq_pos Z hZ fun h0 => ?_
    have := (posDef_iff_dotProduct_mulVec.1 hZ).2 hx
    rw [neg_mulVec, dotProduct_neg, dot_conj, ← hv, h0] at this
    simp at this
  set c := star v ⬝ᵥ (M *ᵥ w) with hcd
  have hre : (star x ⬝ᵥ ((-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))) *ᵥ x)).re = majorantNormSq Z v - 2 * s.im * c.im := by
    rw [hval]
    simp only [majorantNormSq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, ← hMd]
    ring
  have hq := quad_add M hMh v ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w)
  have hq0 : 0 ≤ (star (v + (((2 * s.im : ℝ) : ℂ) * Complex.I) • w) ⬝ᵥ
      (M *ᵥ (v + (((2 * s.im : ℝ) : ℂ) * Complex.I) • w))).re := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame Z hZ _
  have hqb : (star ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w) ⬝ᵥ (M *ᵥ ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w))).re =
      4 * s.im ^ 2 * majorantNormSq Z w := by
    simp only [majorantNormSq, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hMd,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, RCLike.star_def]
    ring_nf
  have hqc : (star v ⬝ᵥ (M *ᵥ ((((2 * s.im : ℝ) : ℂ) * Complex.I) • w))).re = -(2 * s.im) * c.im := by
    rw [mulVec_smul, dotProduct_smul, ← hcd, smul_eq_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw1 : s.im ^ 2 * majorantNormSq Z w ≤ s.im ^ 2 * (ε ^ 2 * majorantNormSq Z v) := mul_le_mul_of_nonneg_left (hb v) (sq_nonneg _)
  have hw2 : s.im ^ 2 * ε ^ 2 * majorantNormSq Z v ≤ 1 / 64 * majorantNormSq Z v := mul_le_mul_of_nonneg_right hs hmv.le
  have him : (star x ⬝ᵥ ((-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))) *ᵥ x)).im = 0 := by
    have e := herm_swap _ hH x x
    rw [Complex.ext_iff] at e
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith [e.2]
  rw [Complex.pos_iff]
  refine ⟨?_, him.symm⟩
  have hmaj : (star v ⬝ᵥ (M *ᵥ v)).re = majorantNormSq Z v := rfl
  rw [hre]
  nlinarith

end ArcDecayEstimates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem stripNegative_of_monodromy (hMon : DiscMonodromyDichotomy F) : ∃ κ > 0, ∀ κ' : ℝ, 0 < κ' → κ' ≤ κ → StripNegativity F κ' := by
  obtain ⟨C₀, hC₀, hMo⟩ := hMon
  refine ⟨1 / (8 * C₀), by positivity, fun κ' hκ' hle => ?_⟩
  intro Γ Λ n hA Zf c γ harc hγ
  obtain ⟨hIM, hbd⟩ := (hMo Γ Λ n hA Zf c γ harc).2 hγ
  refine ⟨κ' * c, c + 1, fun u hu _ σ hσ => ?_⟩
  have hy : 0 < u.im - c := by linarith
  by_cases ht : 0 ≤ σ.im
  · exact hIM.2.2 σ ht _ (harc.neg u (by linarith))
  · intro pl
    set E := γ.1.val - 1 with hE
    have hU : (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
      have h := UnitaryCusps.Ctx.uni_at (hA.uni γ γ.2) pl
      have hT' : (γ.1.val).map pl.embedding = 1 + E.map pl.embedding := by
        ext i j; by_cases h : i = j <;> simp [hE, Matrix.one_apply, h]
      rwa [hT'] at h
    have hsq : E.map pl.embedding * E.map pl.embedding = 0 := by
      rw [← Matrix.map_mul, hIM.2.1, Matrix.map_zero _ (map_zero _)]
    have hk : κ' * C₀ ≤ 1 / 8 := by
      rw [le_div_iff₀ (by positivity)] at hle
      have : κ' * (8 * C₀) ≤ 1 := by simpa using hle
      linarith
    have hs1 : -σ.im ≤ κ' * (u.im - c) := by linarith
    have h0 : 0 ≤ -σ.im * (C₀ / (u.im - c)) := mul_nonneg (by linarith) (div_nonneg hC₀.le hy.le)
    have h1 : -σ.im * (C₀ / (u.im - c)) ≤ 1 / 8 := by
      rw [mul_div_assoc', div_le_iff₀ hy]
      nlinarith
    have hs : σ.im ^ 2 * (C₀ / (u.im - c)) ^ 2 ≤ 1 / 64 := by
      calc σ.im ^ 2 * (C₀ / (u.im - c)) ^ 2 = (-σ.im * (C₀ / (u.im - c))) ^ 2 := by ring
        _ ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 1 / 64 := by norm_num
    exact ArcDecayEstimates.neg_pert (Zf u pl) (E.map pl.embedding) (harc.neg u (by linarith) pl) hU hsq _
      (fun v => hbd u hu pl v) σ hs

theorem stripBound_mono {κ κ' : ℝ} (h : StripBound F κ) (h0 : 0 ≤ κ') (hle : κ' ≤ κ) : StripBound F κ' := by
  intro Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  obtain ⟨b, C, c', y₀, hb⟩ := h Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  refine ⟨b, C, c', max y₀ 0, fun u hu hre w hw hw' => hb u (le_trans (le_max_left _ _) hu) hre w ?_ hw'⟩
  have hy : 0 ≤ u.im := le_trans (le_max_right _ _) hu
  have : κ' * (T : ℝ) ^ 2 * u.im ≤ κ * (T : ℝ) ^ 2 * u.im := by gcongr
  linarith

theorem uniformArcDecay_of_bound_vanishing (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hV : StripVanishingAtInfinity F) : TDecArcU F := by
  obtain ⟨κN, hκN, hN⟩ := stripNegative_of_monodromy hMon
  obtain ⟨κB, hκB, hBB⟩ := hB
  exact uniformArcDecay_of_neg_bound_vanishing hDisc hMon hWitt hHt hSieg ⟨min κN κB, lt_min hκN hκB,
    hN _ (lt_min hκN hκB) (min_le_left _ _), stripBound_mono hBB (le_min hκN.le hκB.le) (min_le_right _ _)⟩ hV

theorem decArcA3 (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hV : StripVanishingAtInfinity F) : TDecArc F := by
  obtain ⟨c₁, hc₁, h⟩ := uniformArcDecay_of_bound_vanishing hDisc hMon hWitt hHt hSieg hB hV
  exact fun Γ Λ n hA => ⟨c₁, hc₁, h Γ Λ n hA⟩

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def RayVanishingAtInfinity (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f → VanishesAlongUnipotents Γ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        Tendsto (fun y : ℝ => f (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u (y * Complex.I))) atTop (𝓝 0)

def PGrowS (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T → (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 → ∃ (C : ℝ) (N : ℕ), ∀ w : ℂ, 1 ≤ w.im →
        ‖f (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u w)‖ ≤ C * w.im ^ N

theorem stripVanishing_of_ray_growth (hMon : DiscMonodromyDichotomy F) (hR : RayVanishingAtInfinity F) (hGr : PGrowS F) : StripVanishingAtInfinity F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  intro Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  obtain ⟨yR, hR'⟩ := hR Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  obtain ⟨yG, hG'⟩ := hGr Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  have hIM := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1
  have hsk := ArcDecayEstimates.skew_of_uni γ.1.val (hA.uni γ γ.2) hIM.2.1
  refine ⟨max (max yR yG) (c + 1), fun u hu hre => ?_⟩
  have hyR : yR ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hyG : yG ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hyc : c < u.im := by linarith [le_trans (le_max_right _ _) hu]
  obtain ⟨C, N, hgr⟩ := hG' u hyG hre
  set Φ := ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u with hΦ
  have hneg : ∀ w : ℂ, 0 ≤ w.im → IsNeg (Φ w) := by
    intro w hw
    rw [hΦ, ArcDecayEstimates.arcFr_lev g hg one T hT _ hsk hW]
    refine UnitaryCusps.Ctx.neg_act (UnitaryCusps.Ctx.uni_lev g hg one T (by omega)) (hIM.2.2 _ ?_ _ (harc.neg u hyc))
    have him : (w / (T : ℂ) ^ 2).im = w.im / (T : ℝ) ^ 2 := by
      rw [show ((T : ℂ)) ^ 2 = (((T : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    rw [him]; positivity
  set P := actF (cuspLeviMatrix g one T) (Zf u)
  set Q : InfiniteFrame F := fun pl => (γ.1.val - 1).map pl.embedding * actF (cuspLeviMatrix g one T) (Zf u) pl
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => ArcDecayEstimates.arcFr_eq _ _ _ _ _
  let ψ : ℂ → ℂ := fun w => if 0 ≤ w.im then f (Φ w) else 0
  have hψ : ∀ w, 0 ≤ w.im → ψ w = f (Φ w) := fun w h => if_pos h
  have hE : (1 : Matrix BlockIndex₅ BlockIndex₅ F) + (γ.1.val - 1) = (γ : GL BlockIndex₅ F).val := by abel
  have hper : ∀ w, ψ (w + 1) = ψ w := fun w => by
    by_cases h : 0 ≤ w.im
    · have h' : 0 ≤ (w + 1).im := by simpa using h
      rw [hψ w h, hψ _ h', hΦ, ArcDecayEstimates.arcFr_succ _ _ hIM.2.1, hE]
      exact hf.inv _ γ.2 _ (hneg w h)
    · have h' : ¬ 0 ≤ (w + 1).im := by simpa using h
      simp only [ψ, if_neg h, if_neg h']
  have hd : DifferentiableOn ℂ ψ {w | 0 < w.im} := by
    refine DifferentiableOn.congr (f := fun w => f (Φ w)) ?_ fun w hw => hψ w (le_of_lt hw)
    exact (ArcDecayEstimates.comp_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w (le_of_lt hw)).congr
      fun w _ => by rw [hΦe]
  have hgψ : ∀ w, 1 ≤ w.im → ‖ψ w‖ ≤ C * w.im ^ N := fun w hw => by
    rw [hψ w (by linarith)]; exact hgr w hw
  have hray : Tendsto (fun y : ℝ => ψ (y * Complex.I)) atTop (𝓝 0) := by
    refine (hR' u hyR hre).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact (hψ _ (by simpa using hy)).symm
  refine (ArcDecayEstimates.ray_van ψ hper hd C N hgψ hray).congr' ?_
  have : ∀ᶠ w in comap Complex.im atTop, 0 ≤ w.im := tendsto_comap.eventually (eventually_ge_atTop 0)
  exact this.mono fun w hw => hψ w hw

theorem uniformArcDecay_of_bound_ray_growth (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hR : RayVanishingAtInfinity F) (hGr : PGrowS F) : TDecArcU F :=
  uniformArcDecay_of_bound_vanishing hDisc hMon hWitt hHt hSieg hB (stripVanishing_of_ray_growth hMon hR hGr)

theorem decArcA4 (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hR : RayVanishingAtInfinity F) (hGr : PGrowS F) : TDecArc F :=
  decArcA3 hDisc hMon hWitt hHt hSieg hB (stripVanishing_of_ray_growth hMon hR hGr)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace ArcDecayEstimates

theorem det_mono (P B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hP : P.PosDef) (hB : B.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    P.det.re ≤ (P + (t : ℂ) • B).det.re := by
  refine ComplexMatrixInequalities.det_mono hP.posSemidef ?_
  rw [add_sub_cancel_left]
  exact hB.smul (Complex.zero_le_real.2 ht)

end ArcDecayEstimates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace ArcDecayEstimates

theorem form_id (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ)
    (hsq : E * E = 0) (s : ℂ) :
    -(((1 + s • E) * Z)ᴴ * Sfm ℂ * ((1 + s • E) * Z)) =
      -(Zᴴ * Sfm ℂ * Z) + ((2 * s.im : ℝ) : ℂ) • (Zᴴ * ((-Complex.I) • (Sfm ℂ * E)) * Z) := by
  set S := Sfm ℂ
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hsc : s - star s = -(((2 * s.im : ℝ) : ℂ) * (-Complex.I)) := by
    apply Complex.ext <;> simp; ring
  have ea : Zᴴ * (S + (s - star s) • (S * E)) * Z = Zᴴ * S * Z + (s - star s) • (Zᴴ * (S * E) * Z) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have eb : Zᴴ * ((-Complex.I) • (S * E)) * Z = (-Complex.I) • (Zᴴ * (S * E) * Z) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hc, inner, ea, eb, smul_smul, neg_add, ← neg_smul, hsc, neg_neg]

theorem posSemidef_frame_monodromy_form (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0)
    (hmon : ∀ y : ℝ, 0 ≤ y → (-(((1 + ((y : ℂ) * Complex.I) • E) * Z)ᴴ * Sfm ℂ *
      ((1 + ((y : ℂ) * Complex.I) • E) * Z))).PosDef) :
    (Zᴴ * ((-Complex.I) • (Sfm ℂ * E)) * Z).PosSemidef := by
  have hSh : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromySchwarzBound.hermitian_conjTranspose_splitForm
  have h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E) := by
    have := form_id Z E hU hsq 0
    have h1 : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = 0 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
      have e : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = (1 + Eᴴ) * Sfm ℂ * (1 + E) - Sfm ℂ := by noncomm_ring
      rw [e, hU, sub_self]
    have h2 : Eᴴ * Sfm ℂ * E = 0 := by
      have e : Eᴴ * Sfm ℂ * E = (Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E) * E - Sfm ℂ * (E * E)
          - Eᴴ * Sfm ℂ * (E * E) := by noncomm_ring
      rw [e, h1, hsq]; simp
    have e : Eᴴ * Sfm ℂ = (Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E) - Sfm ℂ * E - Eᴴ * Sfm ℂ * E := by abel
    rw [e, h1, h2]; abel
  have hK : ((-Complex.I) • (Sfm ℂ * E)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_mul, hSh, h3]
    simp
  have hH := isHermitian_conjTranspose_mul_mul Z hK
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  set B := Zᴴ * ((-Complex.I) • (Sfm ℂ * E)) * Z with hBd
  have him : (star x ⬝ᵥ (B *ᵥ x)).im = 0 := by
    have e := herm_swap B hH x x
    rw [Complex.ext_iff] at e
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith [e.2]
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  by_cases hx : x = 0
  · simp [hx]
  by_contra hneg
  push Not at hneg
  set z := (star x ⬝ᵥ (B *ᵥ x)).re
  set p := (star x ⬝ᵥ ((-(Zᴴ * Sfm ℂ * Z)) *ᵥ x)).re
  have hp : 0 < p := (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 hZ).2 hx)).1
  set y : ℝ := p / (-2 * z) + 1
  have hy : 0 ≤ y := by
    have : 0 ≤ p / (-2 * z) := div_nonneg hp.le (by linarith)
    linarith
  have hpos := (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 (hmon y hy)).2 hx)).1
  rw [form_id Z E hU hsq, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, Complex.add_re,
    smul_eq_mul, Complex.mul_re, ← hBd] at hpos
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im] at hpos
  have hz2 : -2 * z ≠ 0 := by intro h; linarith
  have hr : p / (-2 * z) * (-2 * z) = p := div_mul_cancel₀ p hz2
  have e2 : 2 * y * z = -p + 2 * z := by
    simp only [y]; linear_combination (-1 : ℝ) * hr
  nlinarith

end ArcDecayEstimates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace ArcDecayEstimates

theorem peterssonFactor_le_unipotent_act (Z' : InfiniteFrame F) (hZ : IsNeg Z') (E : Matrix BlockIndex₅ BlockIndex₅ F)
    (hU : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ)
    (hsq : ∀ pl : InfinitePlace F, E.map pl.embedding * E.map pl.embedding = 0)
    (hmon : ∀ s : ℂ, 0 ≤ s.im → IsNeg (complexFrameAction (placewiseUnipotent E s) Z')) (y : ℝ) (hy : 0 ≤ y) :
    petF Z' ≤ petF (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z') := by
  unfold petF
  refine Finset.prod_le_prod₀ (fun pl _ => ?_) (fun pl _ => ?_)
  · exact (by simpa using (Complex.lt_def.1 (hZ pl).det_pos).1 : (0 : ℝ) < _).le
  · show _ ≤ (-(((1 + ((y : ℂ) * Complex.I) • E.map pl.embedding) * Z' pl)ᴴ * Sfm ℂ *
      ((1 + ((y : ℂ) * Complex.I) • E.map pl.embedding) * Z' pl))).det.re
    rw [form_id (Z' pl) (E.map pl.embedding) (hU pl) (hsq pl)]
    refine det_mono _ _ (hZ pl) (posSemidef_frame_monodromy_form (Z' pl) (E.map pl.embedding) (hZ pl) (hU pl) (hsq pl)
      fun y' hy' => hmon ((y' : ℂ) * Complex.I) (by simpa using hy') pl) _ ?_
    simp [hy]

end ArcDecayEstimates

theorem rayVanishingAtInfinity_of_monodromy (hMon : DiscMonodromyDichotomy F) : RayVanishingAtInfinity F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  intro Γ Λ n hA k f hf hG hVc Zf c γ harc hγ g one T hg hT hW
  have hIM := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1
  refine ⟨c + 1, fun u hu _ => ?_⟩
  set E := γ.1.val - 1 with hE
  set Z' := actF (cuspLeviMatrix g one T) (Zf u) with hZ'd
  have hZ' : IsNeg Z' := UnitaryCusps.Ctx.neg_act (UnitaryCusps.Ctx.uni_lev g hg one T (by omega)) (harc.neg u (by linarith))
  have hU : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
    intro pl
    have h := UnitaryCusps.Ctx.uni_at (hA.uni γ γ.2) pl
    have hT' : (γ.1.val).map pl.embedding = 1 + E.map pl.embedding := by
      ext i j; by_cases h : i = j <;> simp [hE, Matrix.one_apply, h]
    rwa [hT'] at h
  have hsq : ∀ pl : InfinitePlace F, E.map pl.embedding * E.map pl.embedding = 0 := fun pl => by
    rw [← Matrix.map_mul, hIM.2.1, Matrix.map_zero _ (map_zero _)]
  have hv := hVc E hIM ⟨γ.1, γ.2, by rw [hE]; abel⟩ Z' hZ'
  have hp0 : 0 < petF Z' ^ k := pow_pos (ArcDecayEstimates.peterssonFactor_pos hZ') k
  have hsq2 : Tendsto (fun y : ℝ => ‖f (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z')‖ ^ 2) atTop (𝓝 0) := by
    have h2 := hv.div_const (petF Z' ^ k)
    rw [zero_div] at h2
    refine squeeze_zero' (Eventually.of_forall fun y => sq_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop 0] with y hy
    rw [le_div_iff₀ hp0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ArcDecayEstimates.peterssonFactor_pos hZ').le
      (ArcDecayEstimates.peterssonFactor_le_unipotent_act Z' hZ' E hU hsq (fun s hs => hIM.2.2 s hs Z' hZ') y hy) k) (sq_nonneg _)
  show Tendsto (fun y : ℝ => f (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z')) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hsq2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

theorem uniformArcDecay_of_bound_growth (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hGr : PGrowS F) : TDecArcU F :=
  uniformArcDecay_of_bound_ray_growth hDisc hMon hWitt hHt hSieg hB (rayVanishingAtInfinity_of_monodromy hMon) hGr

theorem decArcA5 (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hB : ∃ κ > 0, StripBound F κ) (hGr : PGrowS F) : TDecArc F :=
  decArcA4 hDisc hMon hWitt hHt hSieg hB (rayVanishingAtInfinity_of_monodromy hMon) hGr

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantPairingBound
open MajorantFreeAction (matrixRealQuadForm₂)

lemma blockQuadForm_add_matrix (A B : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) : matrixRealQuadForm₂ (A + B) x = matrixRealQuadForm₂ A x + matrixRealQuadForm₂ B x := by
  simp only [matrixRealQuadForm₂, add_mulVec, dotProduct_add, Complex.add_re]

lemma blockQuadForm_sub_matrix (A B : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) : matrixRealQuadForm₂ (A - B) x = matrixRealQuadForm₂ A x - matrixRealQuadForm₂ B x := by
  simp only [matrixRealQuadForm₂, sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma blockQuadForm_two_smul (A : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) : matrixRealQuadForm₂ ((2 : ℂ) • A) x = 2 * matrixRealQuadForm₂ A x := by
  simp only [matrixRealQuadForm₂, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  simp

lemma blockQuadForm_smul_vector (A : Matrix BlockIndex₅ BlockIndex₅ ℂ) (c : ℂ) (x : BlockIndex₅ → ℂ) : matrixRealQuadForm₂ A (c • x) = ‖c‖ ^ 2 * matrixRealQuadForm₂ A x := by
  have h : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have e : star (c • x) ⬝ᵥ (A *ᵥ (c • x)) = (star c * c) * (star x ⬝ᵥ (A *ᵥ x)) := by
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [matrixRealQuadForm₂, e, h, Complex.re_ofReal_mul]; rfl

section
variable (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

lemma sq_plus : (1 + Sfm ℂ * majorantMatrix z)ᴴ * majorantMatrix z * (1 + Sfm ℂ * majorantMatrix z) = (2 : ℂ) • majorantMatrix z + (2 : ℂ) • Sfm ℂ := by
  have hp := MonodromySchwarzBound.psp z hz
  have hs := MonodromySchwarzBound.splitForm_complex_mul_self
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose, MonodromySchwarzBound.hermitian_conjTranspose_splitForm]
  set M := majorantMatrix z
  set S := Sfm ℂ
  have e : (1 + M * S) * M * (1 + S * M) = M + M * S * M + M * S * M + M * S * M * (S * M) := by noncomm_ring
  rw [e, hp, ← Matrix.mul_assoc, hs, Matrix.one_mul, two_smul, two_smul]; abel

lemma sq_minus : (1 - Sfm ℂ * majorantMatrix z)ᴴ * majorantMatrix z * (1 - Sfm ℂ * majorantMatrix z) = (2 : ℂ) • majorantMatrix z - (2 : ℂ) • Sfm ℂ := by
  have hp := MonodromySchwarzBound.psp z hz
  have hs := MonodromySchwarzBound.splitForm_complex_mul_self
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose, MonodromySchwarzBound.hermitian_conjTranspose_splitForm]
  set M := majorantMatrix z
  set S := Sfm ℂ
  have e : (1 - M * S) * M * (1 - S * M) = M - M * S * M - M * S * M + M * S * M * (S * M) := by noncomm_ring
  rw [e, hp, ← Matrix.mul_assoc, hs, Matrix.one_mul, two_smul, two_smul]; abel

lemma neg_splitForm_le_majorantNormSq (x : BlockIndex₅ → ℂ) : -matrixRealQuadForm₂ (Sfm ℂ) x ≤ majorantNormSq z x := by
  have h := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz ((1 + Sfm ℂ * majorantMatrix z) *ᵥ x)
  rw [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm, MajorantFreeAction.matrixRealQuadForm_mulVec₂, sq_plus z hz, blockQuadForm_add_matrix, blockQuadForm_two_smul, blockQuadForm_two_smul] at h
  rw [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm]; linarith

lemma splitForm_le_majorantNormSq (x : BlockIndex₅ → ℂ) : matrixRealQuadForm₂ (Sfm ℂ) x ≤ majorantNormSq z x := by
  have h := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz ((1 - Sfm ℂ * majorantMatrix z) *ᵥ x)
  rw [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm, MajorantFreeAction.matrixRealQuadForm_mulVec₂, sq_minus z hz, blockQuadForm_sub_matrix, blockQuadForm_two_smul, blockQuadForm_two_smul] at h
  rw [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm]; linarith

lemma pair_le (a b : BlockIndex₅ → ℂ) : 2 * (star a ⬝ᵥ (Sfm ℂ *ᵥ b)).re ≤ majorantNormSq z a + majorantNormSq z b := by
  have hS : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromySchwarzBound.hermitian_conjTranspose_splitForm
  have h1 := ArcDecayEstimates.quad_add (Sfm ℂ) hS a b
  have h2 := ArcDecayEstimates.quad_add (Sfm ℂ) hS a (-b)
  have h3 := splitForm_le_majorantNormSq z hz (a + b)
  have h4 := neg_splitForm_le_majorantNormSq z hz (a + -b)
  have h5 := MajorantFreeAction.matrixRealQuadForm_parallelogram₂ (majorantMatrix z) a b
  have h6 : (star (-b) ⬝ᵥ (Sfm ℂ *ᵥ -b)).re = (star b ⬝ᵥ (Sfm ℂ *ᵥ b)).re := by
    simp [star_neg, mulVec_neg]
  have h7 : (star a ⬝ᵥ (Sfm ℂ *ᵥ -b)).re = -(star a ⬝ᵥ (Sfm ℂ *ᵥ b)).re := by
    simp [mulVec_neg]
  simp only [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm, matrixRealQuadForm₂] at *
  rw [← sub_eq_add_neg] at h2 h4
  linarith

end

lemma form_conj_one_add_smul_square_zero (E : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (s : ℂ) :
    (1 + s • E)ᴴ * Sfm ℂ * (1 + s • E) = Sfm ℂ + (s - star s) • (Sfm ℂ * E) := by
  set S := Sfm ℂ
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
    neg_zero, smul_zero, add_zero, smul_neg]
  rw [sub_smul]; abel

lemma delta_le (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq z v) (s : ℂ) (hs : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024) (x : BlockIndex₅ → ℂ) :
    |matrixRealQuadForm₂ (Sfm ℂ) ((1 + s • E) *ᵥ x) - matrixRealQuadForm₂ (Sfm ℂ) x| ≤ majorantNormSq z x / 16 := by
  have hm : 0 ≤ majorantNormSq z x := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz x
  set c := s - star s with hc
  have hcn : ‖c‖ ≤ 2 * ‖s‖ := by
    have := norm_sub_le s (star s)
    rwa [norm_star, ← two_mul] at this
  have e1 : matrixRealQuadForm₂ (Sfm ℂ) ((1 + s • E) *ᵥ x) - matrixRealQuadForm₂ (Sfm ℂ) x = (star x ⬝ᵥ (Sfm ℂ *ᵥ (c • (E *ᵥ x)))).re := by
    rw [MajorantFreeAction.matrixRealQuadForm_mulVec₂, form_conj_one_add_smul_square_zero E hU hsq, blockQuadForm_add_matrix]
    simp only [matrixRealQuadForm₂, smul_mulVec, mulVec_smul, ← mulVec_mulVec]
    ring
  have key : ∀ (d : ℂ), ‖d‖ = ‖c‖ → 2 * (star ((1 / 4 : ℂ) • x) ⬝ᵥ (Sfm ℂ *ᵥ ((4 : ℂ) • d • (E *ᵥ x)))).re ≤
      majorantNormSq z x / 8 := by
    intro d hd
    have h := pair_le z hz ((1 / 4 : ℂ) • x) ((4 : ℂ) • d • (E *ᵥ x))
    have h1 : majorantNormSq z ((1 / 4 : ℂ) • x) = majorantNormSq z x / 16 := by
      rw [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm, blockQuadForm_smul_vector, ← MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm]; norm_num; ring
    have h2 : majorantNormSq z ((4 : ℂ) • d • (E *ᵥ x)) = 16 * ‖c‖ ^ 2 * majorantNormSq z (E *ᵥ x) := by
      rw [MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm, blockQuadForm_smul_vector, blockQuadForm_smul_vector, ← MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm, hd]; norm_num; ring
    have h3 : ‖c‖ ^ 2 * ε ^ 2 ≤ 1 / 256 := by
      have : ‖c‖ ^ 2 ≤ (2 * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcn 2
      nlinarith [sq_nonneg ε]
    have h4 : ‖c‖ ^ 2 * majorantNormSq z (E *ᵥ x) ≤ ‖c‖ ^ 2 * (ε ^ 2 * majorantNormSq z x) :=
      mul_le_mul_of_nonneg_left (hb x) (by positivity)
    have h5 : ‖c‖ ^ 2 * ε ^ 2 * majorantNormSq z x ≤ 1 / 256 * majorantNormSq z x := mul_le_mul_of_nonneg_right h3 hm
    rw [h1, h2] at h
    nlinarith
  have e2 : ∀ d : ℂ, (star ((1 / 4 : ℂ) • x) ⬝ᵥ (Sfm ℂ *ᵥ ((4 : ℂ) • d • (E *ᵥ x)))).re =
      (star x ⬝ᵥ (Sfm ℂ *ᵥ (d • (E *ᵥ x)))).re := by
    intro d
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have : star (1 / 4 : ℂ) = 1 / 4 := by simp
    rw [this]; ring_nf
  rw [e1, abs_le]
  have k1 := key c rfl
  have k2 := key (-c) (norm_neg c)
  rw [e2] at k1 k2
  have e3 : (star x ⬝ᵥ (Sfm ℂ *ᵥ ((-c) • (E *ᵥ x)))).re = -(star x ⬝ᵥ (Sfm ℂ *ᵥ (c • (E *ᵥ x)))).re := by
    simp [neg_smul, mulVec_neg]
  rw [e3] at k2
  constructor <;> linarith

end MajorantPairingBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantPairingBound
open MajorantFreeAction (matrixRealQuadForm₂)

lemma im_sq_le (s : ℂ) : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
  have := Complex.abs_im_le_norm s
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

lemma trans_id (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : BlockIndex₅ → ℂ) (p : Fin IwahoriModel.Rank.r → ℂ) :
    majorantNormSq z (v + z *ᵥ p) + matrixRealQuadForm₂ (Sfm ℂ) (v + z *ᵥ p) = majorantNormSq z v + matrixRealQuadForm₂ (Sfm ℂ) v := by
  have hM := MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose z
  have hS : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromySchwarzBound.hermitian_conjTranspose_splitForm
  have h1 := ArcDecayEstimates.quad_add (majorantMatrix z) hM v (z *ᵥ p)
  have h2 := ArcDecayEstimates.quad_add (Sfm ℂ) hS v (z *ᵥ p)
  have hc : majorantMatrix z *ᵥ (z *ᵥ p) = -(Sfm ℂ *ᵥ (z *ᵥ p)) := by
    rw [mulVec_mulVec, ArcDecayEstimates.majorantMatrix_mul_frame_of_posDef z hz, neg_mulVec, mulVec_mulVec]
  rw [hc] at h1
  simp only [dotProduct_neg, Complex.neg_re] at h1
  simp only [majorantNormSq, matrixRealQuadForm₂]
  linarith

lemma two_mul_sub_le_majorantNormSq (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : BlockIndex₅ → ℂ) (p : Fin IwahoriModel.Rank.r → ℂ) :
    2 * matrixRealQuadForm₂ (Sfm ℂ) (v + z *ᵥ p) - matrixRealQuadForm₂ (Sfm ℂ) v ≤ majorantNormSq z v := by
  have h1 := trans_id z hz v p
  have h2 := MajorantPairingBound.splitForm_le_majorantNormSq z hz (v + z *ᵥ p)
  linarith

lemma orth_dec (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : BlockIndex₅ → ℂ) :
    ∃ p : Fin IwahoriModel.Rank.r → ℂ, majorantNormSq z v = matrixRealQuadForm₂ (Sfm ℂ) (v - z *ᵥ p) - matrixRealQuadForm₂ (Sfm ℂ) (z *ᵥ p) ∧
      matrixRealQuadForm₂ (Sfm ℂ) v = matrixRealQuadForm₂ (Sfm ℂ) (v - z *ᵥ p) + matrixRealQuadForm₂ (Sfm ℂ) (z *ᵥ p) ∧
      majorantNormSq z (v - z *ᵥ p) = matrixRealQuadForm₂ (Sfm ℂ) (v - z *ᵥ p) := by
  have hM := MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose z
  have hS : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromySchwarzBound.hermitian_conjTranspose_splitForm
  have hA : IsUnit (zᴴ * Sfm ℂ * z) := by simpa using hz.isUnit.neg
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  set B := zᴴ * Sfm ℂ * z with hB
  set p := B⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v) with hp
  refine ⟨p, ?_⟩
  set x := v - z *ᵥ p with hx
  set c := z *ᵥ p with hc
  have horth : (zᴴ * Sfm ℂ) *ᵥ x = 0 := by
    rw [hx, mulVec_sub, hc, mulVec_mulVec, ← hB, hp, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec, sub_self]
  have hMx : majorantMatrix z *ᵥ x = Sfm ℂ *ᵥ x := by
    unfold majorantMatrix
    rw [sub_mulVec, smul_mulVec, ← hB]
    have : (Sfm ℂ * z * B⁻¹ * zᴴ * Sfm ℂ) *ᵥ x = (Sfm ℂ * z * B⁻¹) *ᵥ ((zᴴ * Sfm ℂ) *ᵥ x) := by
      rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
    rw [this, horth]; simp
  have hMz : ∀ q : Fin IwahoriModel.Rank.r → ℂ, majorantMatrix z *ᵥ (z *ᵥ q) = -(Sfm ℂ *ᵥ (z *ᵥ q)) := fun q => by
    rw [mulVec_mulVec, ArcDecayEstimates.majorantMatrix_mul_frame_of_posDef z hz, neg_mulVec, mulVec_mulVec]
  have hMc : majorantMatrix z *ᵥ c = -(Sfm ℂ *ᵥ c) := hMz p
  have hxc : star x ⬝ᵥ (Sfm ℂ *ᵥ c) = 0 := by
    have e : star x ⬝ᵥ (Sfm ℂ *ᵥ c) = star ((zᴴ * Sfm ℂ) *ᵥ x) ⬝ᵥ p := by
      rw [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, hS, hc, mulVec_mulVec,
        dotProduct_mulVec]
    rw [e, horth]; simp
  have hv : v = x + c := by rw [hx]; abel
  have h1 := ArcDecayEstimates.quad_add (majorantMatrix z) hM x c
  have h2 := ArcDecayEstimates.quad_add (Sfm ℂ) hS x c
  rw [hMc, dotProduct_neg, dotProduct_neg, hxc] at h1
  rw [hxc] at h2
  rw [← hv] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [majorantNormSq, matrixRealQuadForm₂]
    rw [h1, hMx]
    simp [sub_eq_add_neg]
  · simp only [matrixRealQuadForm₂]
    rw [h2]; simp
  · simp only [majorantNormSq, matrixRealQuadForm₂]; rw [hMx]

theorem majorantNormSq_div_four_le_perturb (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq z v) (s : ℂ) (hs : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024) (v : BlockIndex₅ → ℂ) :
    majorantNormSq z v / 4 ≤ majorantNormSq ((1 + s • E) * z) v := by
  have hs' : s.im ^ 2 * ε ^ 2 ≤ 1 / 64 := by nlinarith [im_sq_le s, sq_nonneg ε]
  have hz' := ArcDecayEstimates.neg_pert z E hz hU hsq ε hb s hs'
  set G := 1 + s • E with hG
  set v₀ := v - s • (E *ᵥ v) with hv₀
  have hEv₀ : E *ᵥ v₀ = E *ᵥ v := by
    rw [hv₀, mulVec_sub, mulVec_smul, mulVec_mulVec, hsq]; simp
  have hGv : G *ᵥ v₀ = v := by
    rw [hG, add_mulVec, one_mulVec, smul_mulVec, hEv₀, hv₀]; abel
  obtain ⟨p, h1, h2, h3⟩ := orth_dec z hz v₀
  set x := v₀ - z *ᵥ p with hx
  set c := z *ᵥ p with hc
  have hy : G *ᵥ x = v + (G * z) *ᵥ (-p) := by
    rw [hx, mulVec_sub, hGv, hc, mulVec_neg, mulVec_mulVec, sub_eq_add_neg]
  have hge := two_mul_sub_le_majorantNormSq (G * z) hz' v (-p)
  rw [← hy] at hge
  have d1 := delta_le z hz E hU hsq ε hb s hs x
  have d2 := delta_le z hz E hU hsq ε hb s hs v₀
  rw [← hG] at d1 d2
  rw [hGv] at d2
  have a1 := (abs_le.1 d1).1
  have a2 := (abs_le.1 d2).2
  have hm0 : 0 ≤ majorantNormSq z v₀ := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz _
  have hcq : matrixRealQuadForm₂ (Sfm ℂ) c ≤ 0 := by
    have := (Matrix.posDef_iff_dotProduct_mulVec.1 hz).2
    by_cases hp0 : p = 0
    · simp [hc, hp0, matrixRealQuadForm₂]
    have h := Complex.pos_iff.1 (this hp0)
    have e := ArcDecayEstimates.dot_conj z (Sfm ℂ) p
    rw [neg_mulVec, dotProduct_neg, e] at h
    simp only [Complex.neg_re] at h
    have : matrixRealQuadForm₂ (Sfm ℂ) c = (star (z *ᵥ p) ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ p))).re := rfl
    linarith [h.1]
  have hxm : majorantNormSq z x ≤ majorantNormSq z v₀ := by linarith
  have hvv : majorantNormSq z v ≤ 3 * majorantNormSq z v₀ := by
    have e : v = v₀ + s • (E *ᵥ v₀) := by rw [hEv₀, hv₀]; abel
    have q := MajorantFreeAction.matrixRealQuadForm_parallelogram₂ (majorantMatrix z) v₀ (s • (E *ᵥ v₀))
    have q1 : 0 ≤ matrixRealQuadForm₂ (majorantMatrix z) (v₀ - s • (E *ᵥ v₀)) := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz _
    rw [← e, blockQuadForm_smul_vector] at q
    have q2 : ‖s‖ ^ 2 * majorantNormSq z (E *ᵥ v₀) ≤ ‖s‖ ^ 2 * (ε ^ 2 * majorantNormSq z v₀) :=
      mul_le_mul_of_nonneg_left (hb v₀) (by positivity)
    have q3 : ‖s‖ ^ 2 * ε ^ 2 * majorantNormSq z v₀ ≤ 1 / 1024 * majorantNormSq z v₀ := mul_le_mul_of_nonneg_right hs hm0
    simp only [← MajorantFreeAction.majorantNormSq_eq_matrixRealQuadForm] at q q1
    nlinarith
  linarith

end MajorantPairingBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantPairingBound
open MajorantFreeAction (matrixRealQuadForm₂)

theorem det_re_perturb_lower_bound (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (ε : ℝ)
    (hb : ∀ v, majorantNormSq z (E *ᵥ v) ≤ ε ^ 2 * majorantNormSq z v) (s : ℂ) (hs : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024) :
    (-(zᴴ * Sfm ℂ * z)).det.re / 2 ^ IwahoriModel.Rank.r ≤ (-(((1 + s • E) * z)ᴴ * Sfm ℂ * ((1 + s • E) * z))).det.re := by
  have hSh : (Sfm ℂ)ᴴ = Sfm ℂ := MonodromySchwarzBound.hermitian_conjTranspose_splitForm
  set G := 1 + s • E with hG
  set A := -(zᴴ * Sfm ℂ * z) with hA
  set A' := -((G * z)ᴴ * Sfm ℂ * (G * z)) with hA'
  have hHA : A.IsHermitian := (isHermitian_conjTranspose_mul_mul z hSh).neg
  have hHA' : A'.IsHermitian := (isHermitian_conjTranspose_mul_mul (G * z) hSh).neg
  set P := (1 / 2 : ℂ) • A with hP
  have hPd : P.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · unfold IsHermitian
      rw [hP, conjTranspose_smul, hHA.eq]; simp
    · have h := (posDef_iff_dotProduct_mulVec.1 hz).2 hx
      rw [hP, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) h
  have hB : (A' - P).PosSemidef := by
    have hH : (A' - P).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_sub, hHA'.eq, hPd.1.eq]
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    have him : (star x ⬝ᵥ ((A' - P) *ᵥ x)).im = 0 := by
      have e := ArcDecayEstimates.herm_swap _ hH x x
      rw [Complex.ext_iff] at e
      simp only [Complex.star_def, Complex.conj_im] at e
      linarith [e.2]
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    set v := z *ᵥ x with hv
    have e1 : (star x ⬝ᵥ (A *ᵥ x)).re = -matrixRealQuadForm₂ (Sfm ℂ) v := by
      rw [hA, neg_mulVec, dotProduct_neg, ArcDecayEstimates.dot_conj]; simp [matrixRealQuadForm₂, hv]
    have e2 : (star x ⬝ᵥ (A' *ᵥ x)).re = -matrixRealQuadForm₂ (Sfm ℂ) (G *ᵥ v) := by
      rw [hA', neg_mulVec, dotProduct_neg, ArcDecayEstimates.dot_conj, hv, mulVec_mulVec]; simp [matrixRealQuadForm₂]
    have e3 : majorantNormSq z v = -matrixRealQuadForm₂ (Sfm ℂ) v := by
      simp only [majorantNormSq, matrixRealQuadForm₂, hv]
      rw [mulVec_mulVec, ArcDecayEstimates.majorantMatrix_mul_frame_of_posDef z hz, neg_mulVec, mulVec_mulVec]; simp
    have hd := delta_le z hz E hU hsq ε hb s hs v
    rw [← hG] at hd
    have hd1 := (abs_le.1 hd).2
    have hm : 0 ≤ majorantNormSq z v := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz v
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, hP, smul_mulVec, dotProduct_smul, smul_eq_mul, e2,
      Complex.mul_re, e1]
    simp
    linarith
  have h := ArcDecayEstimates.det_mono P (A' - P) hPd hB 1 zero_le_one
  have e : P + ((1 : ℝ) : ℂ) • (A' - P) = A' := by simp
  rw [e, hP, det_smul] at h
  simp only [Fintype.card_fin] at h
  have e2 : ((1 / 2 : ℂ) ^ IwahoriModel.Rank.r * A.det).re = A.det.re / 2 ^ IwahoriModel.Rank.r := by
    rw [show ((1 / 2 : ℂ) ^ IwahoriModel.Rank.r) = (((1 / 2 : ℝ) ^ IwahoriModel.Rank.r : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, one_div, inv_pow]
    field_simp
  rwa [e2] at h

lemma majorantNormSq_le_mul_left (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (z z' : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℝ)
    (h : ∀ v, c * majorantNormSq z v ≤ majorantNormSq z' v) (v : BlockIndex₅ → ℂ) : c * majorantNormSq (P * z) v ≤ majorantNormSq (P * z') v := by
  have hl : (Sfm ℂ * Pᴴ * Sfm ℂ) * P = 1 := by
    rw [show Sfm ℂ * Pᴴ * Sfm ℂ * P = Sfm ℂ * (Pᴴ * Sfm ℂ * P) by simp only [Matrix.mul_assoc], hU, MonodromySchwarzBound.splitForm_complex_mul_self]
  have hr : P * (Sfm ℂ * Pᴴ * Sfm ℂ) = 1 := mul_eq_one_comm.1 hl
  have := h ((Sfm ℂ * Pᴴ * Sfm ℂ) *ᵥ v)
  rwa [← FrameStability.majorantNormSq_unitary_invariant P hU z, ← FrameStability.majorantNormSq_unitary_invariant P hU z', mulVec_mulVec, hr, one_mulVec] at this

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

structure SmallAt (Z : InfiniteFrame F) (E : Matrix BlockIndex₅ BlockIndex₅ F) (ε : ℝ) (s : ℂ) : Prop where
  neg : IsNeg Z
  uni : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ
  sq : E * E = 0
  bd : ∀ (pl : InfinitePlace F) v, majorantNormSq (Z pl) (E.map pl.embedding *ᵥ v) ≤ ε ^ 2 * majorantNormSq (Z pl) v
  sm : ‖s‖ ^ 2 * ε ^ 2 ≤ 1 / 1024

lemma SmallAt.sq_at {Z : InfiniteFrame F} {E : Matrix BlockIndex₅ BlockIndex₅ F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s)
    (pl : InfinitePlace F) : E.map pl.embedding * E.map pl.embedding = 0 := by
  rw [← Matrix.map_mul, h.sq, Matrix.map_zero _ (map_zero _)]

theorem peterssonFactor_le_of_small {Z : InfiniteFrame F} {E : Matrix BlockIndex₅ BlockIndex₅ F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s) :
    petF Z ≤ (2 ^ IwahoriModel.Rank.r) ^ Fintype.card (InfinitePlace F) * petF (complexFrameAction (placewiseUnipotent E s) Z) := by
  have h1 : ∏ pl : InfinitePlace F, ((-((Z pl)ᴴ * Sfm ℂ * Z pl)).det.re / 2 ^ IwahoriModel.Rank.r) ≤ petF (complexFrameAction (placewiseUnipotent E s) Z) := by
    unfold petF
    refine Finset.prod_le_prod₀ (fun pl _ => ?_) fun pl _ =>
      det_re_perturb_lower_bound (Z pl) (h.neg pl) _ (h.uni pl) (h.sq_at pl) ε (h.bd pl) s h.sm
    have := (h.neg pl).det_pos
    have := (Complex.lt_def.1 this).1
    simp only [Complex.zero_re] at this
    positivity
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ] at h1
  have h4 : (0 : ℝ) < (2 ^ IwahoriModel.Rank.r) ^ Fintype.card (InfinitePlace F) := by positivity
  rw [div_le_iff₀ h4] at h1
  unfold petF at *
  linarith

theorem nrm_cmp {Z : InfiniteFrame F} {E : Matrix BlockIndex₅ BlockIndex₅ F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s)
    (a : Matrix BlockIndex₅ BlockIndex₅ F) (ha : Ctx.UniMat a) (v : BlockIndex₅ → F) :
    nrmF (actF a Z) v ≤ 4 ^ Fintype.card (InfinitePlace F) * nrmF (actF a (complexFrameAction (placewiseUnipotent E s) Z)) v := by
  have h1 : ∏ pl : InfinitePlace F, (majorantNormSq (actF a Z pl) (fun i => pl.embedding (v i)) / 4) ≤
      nrmF (actF a (complexFrameAction (placewiseUnipotent E s) Z)) v := by
    unfold nrmF
    refine Finset.prod_le_prod₀ (fun pl _ => ?_) fun pl _ => ?_
    · have := MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame (actF a Z pl) (Ctx.neg_act ha h.neg pl) (fun i => pl.embedding (v i))
      positivity
    · have := majorantNormSq_le_mul_left (a.map pl.embedding) (Ctx.uni_at ha pl) (Z pl) (placewiseUnipotent E s pl * Z pl) (1 / 4)
        (fun x => by
          have := majorantNormSq_div_four_le_perturb (Z pl) (h.neg pl) _ (h.uni pl) (h.sq_at pl) ε (h.bd pl) s h.sm x
          simp only [placewiseUnipotent]
          linarith) (fun i => pl.embedding (v i))
      simp only [actF, complexFrameAction]
      linarith
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ] at h1
  have h4 : (0 : ℝ) < 4 ^ Fintype.card (InfinitePlace F) := by positivity
  rw [div_le_iff₀ h4] at h1
  unfold nrmF at *
  linarith

theorem peterssonFactor_act_unitary_matrix {a : Matrix BlockIndex₅ BlockIndex₅ F} (ha : Ctx.UniMat a) (Z : InfiniteFrame F) : petF (actF a Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun pl _ => ?_
  have e : (actF a Z pl)ᴴ * Sfm ℂ * actF a Z pl = (Z pl)ᴴ * Sfm ℂ * Z pl := by
    simp only [actF, conjTranspose_mul]
    calc (Z pl)ᴴ * (a.map pl.embedding)ᴴ * Sfm ℂ * (a.map pl.embedding * Z pl)
        = (Z pl)ᴴ * ((a.map pl.embedding)ᴴ * Sfm ℂ * a.map pl.embedding) * Z pl := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Ctx.uni_at ha pl]
  rw [e]

end MajorantPairingBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantPairingBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

lemma nrm_nonneg {Z : InfiniteFrame F} (hZ : IsNeg Z) (v : BlockIndex₅ → F) : 0 ≤ nrmF Z v :=
  Finset.prod_nonneg fun w _ => MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame _ (hZ w) _

lemma act_diff (g : Matrix BlockIndex₅ BlockIndex₅ F) {Zf : ℂ → InfiniteFrame F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) :
    DifferentiableOn ℂ (fun u => actF g (Zf u)) s := by
  let _ : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
  let L : InfiniteFrame F →ₗ[ℂ] InfiniteFrame F :=
    { toFun := actF g
      map_add' := fun a b => by funext w; simp [actF, Matrix.mul_add]
      map_smul' := fun c a => by funext w; simp [actF] }
  exact (LinearMap.toContinuousLinearMap L).differentiable.comp_differentiableOn h

lemma mod_bound {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {k : ℕ} {f : InfiniteFrame F → ℂ} (hm : HasLatticeModerateGrowth Λ k f) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ X, IsNeg X → ∀ H : ℝ, 1 ≤ H →
      (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF X v) → ‖f X‖ ^ 2 * petF X ^ k ≤ C * H ^ n := by
  obtain ⟨C2, c2, hb⟩ := hm
  refine ⟨max C2 0, ⌈c2⌉₊, le_max_right _ _, fun X hX H hH hv => ?_⟩
  have hr : H ^ c2 ≤ H ^ ((⌈c2⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (Nat.le_ceil c2)
  rw [Real.rpow_natCast] at hr
  calc _ ≤ C2 * H ^ c2 := hb X hX H hH hv
    _ ≤ max C2 0 * H ^ c2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (le_max_right _ _)

theorem arc_low {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) {a : Matrix BlockIndex₅ BlockIndex₅ F} (ha : Ctx.UniMat a)
    {Zf : ℂ → InfiniteFrame F} {c : ℝ} (hd : DifferentiableOn ℂ Zf {u | c < u.im}) (hn : ∀ u, c < u.im → IsNeg (Zf u)) :
    ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧ ∀ u : ℂ, c + 1 ≤ u.im → 1 ≤ u.im → |u.re| ≤ 1 → ∀ v ∈ Λ, v ≠ 0 →
      1 ≤ K * u.im ^ N * nrmF (actF a (Zf u)) v := by
  obtain ⟨N, hN⟩ := majorant_polynomial_growth_along_disc F
  set u₀ : ℂ := ((c + 1 : ℝ) : ℂ) * Complex.I with hu₀
  have hu₀i : u₀.im = c + 1 := by simp [hu₀]
  have hu₀r : u₀.re = 0 := by simp [hu₀]
  have hn' : ∀ u : ℂ, c < u.im → IsNeg (actF a (Zf u)) := fun u hu => Ctx.neg_act ha (hn u hu)
  obtain ⟨C, hC, hb⟩ := hN (fun u => actF a (Zf u)) c (act_diff a hd) hn' u₀ (by rw [hu₀i])
  obtain ⟨μ, hμ, hev⟩ := MajorantFreeAction.nrm_low hfg (hn' u₀ (by rw [hu₀i]; linarith))
  have hlow := hev.self_of_nhds
  refine ⟨C * (1 + |c|) ^ N / μ + 1, N, ?_, fun u hc h1 hre v hv hv0 => ?_⟩
  · have : 0 ≤ C * (1 + |c|) ^ N / μ := by positivity
    linarith
  set y := u.im with hy
  have ht : 0 < y - c := by linarith
  have hb1 := (hb u (by rw [hu₀i]; exact hc) (by rw [hu₀r, sub_zero]; exact hre) v).1
  have hnn : 0 ≤ nrmF (actF a (Zf u)) v := nrm_nonneg (hn' u (by linarith)) v
  have hz : (y - c) ^ (-(N : ℤ)) * (y - c) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have h2 : C⁻¹ * (y - c) ^ (-(N : ℤ)) * μ ≤ nrmF (actF a (Zf u)) v :=
    le_trans (mul_le_mul_of_nonneg_left (hlow v hv hv0) (by positivity)) hb1
  have h3 : C * (y - c) ^ N / μ * (C⁻¹ * (y - c) ^ (-(N : ℤ)) * μ) = 1 := by
    field_simp
    rw [mul_comm ((y - c) ^ N), hz]
  have h4 : (y - c) ^ N ≤ (1 + |c|) ^ N * y ^ N := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ ht.le ?_ N
    have := neg_abs_le c
    nlinarith [abs_nonneg c]
  have h5 : C * (y - c) ^ N / μ ≤ (C * (1 + |c|) ^ N / μ + 1) * y ^ N := by
    have e : C * ((1 + |c|) ^ N * y ^ N) / μ = C * (1 + |c|) ^ N / μ * y ^ N := by ring
    have h6 : C * (y - c) ^ N / μ ≤ C * (1 + |c|) ^ N / μ * y ^ N := by
      rw [← e]; gcongr
    have : 0 ≤ y ^ N := by positivity
    linarith
  calc (1 : ℝ) = C * (y - c) ^ N / μ * (C⁻¹ * (y - c) ^ (-(N : ℤ)) * μ) := h3.symm
    _ ≤ C * (y - c) ^ N / μ * nrmF (actF a (Zf u)) v := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hnn

lemma SmallAt.neg_unip {Z : InfiniteFrame F} {E : Matrix BlockIndex₅ BlockIndex₅ F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s) :
    IsNeg (complexFrameAction (placewiseUnipotent E s) Z) := fun pl =>
  ArcDecayEstimates.neg_pert (Z pl) _ (h.neg pl) (h.uni pl) (h.sq_at pl) ε (h.bd pl) s
    (by nlinarith [im_sq_le s, sq_nonneg ε, h.sm])

theorem small_bound {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) {k : ℕ} {f : InfiniteFrame F → ℂ} (hm : HasLatticeModerateGrowth Λ k f)
    {a : Matrix BlockIndex₅ BlockIndex₅ F} (ha : Ctx.UniMat a)
    {Zf : ℂ → InfiniteFrame F} {c : ℝ} (hd : DifferentiableOn ℂ Zf {u | c < u.im}) (hn : ∀ u, c < u.im → IsNeg (Zf u)) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ u : ℂ, c + 1 ≤ u.im → 1 ≤ u.im → |u.re| ≤ 1 → ∀ (E : Matrix BlockIndex₅ BlockIndex₅ F) (ε : ℝ) (s : ℂ),
      SmallAt (Zf u) E ε s → ‖f (actF a (complexFrameAction (placewiseUnipotent E s) (Zf u)))‖ ^ 2 * petF (Zf u) ^ k ≤ C * u.im ^ n := by
  obtain ⟨Cm, n, hCm, hb⟩ := mod_bound hm
  obtain ⟨K, N, hK, hl⟩ := arc_low hfg ha hd hn
  set D : ℝ := 4 ^ Fintype.card (InfinitePlace F) with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  set D₂ : ℝ := (2 ^ IwahoriModel.Rank.r) ^ Fintype.card (InfinitePlace F) with hD₂
  have hD₂0 : 0 < D₂ := by positivity
  refine ⟨D₂ ^ k * Cm * (D * K) ^ n, N * n, by positivity, fun u hc h1 hre E ε s hS => ?_⟩
  set y := u.im with hy
  have hy0 : 0 < y := by linarith
  set X := actF a (complexFrameAction (placewiseUnipotent E s) (Zf u)) with hX
  have hXn : IsNeg X := Ctx.neg_act ha hS.neg_unip
  have hyN : 1 ≤ y ^ N := one_le_pow₀ h1
  have hH : 1 ≤ D * K * y ^ N := by
    have : 1 ≤ D * K := by nlinarith
    nlinarith
  have hv : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ D * K * y ^ N * nrmF X v := by
    intro v hv hv0
    have h2 := hl u hc h1 hre v hv hv0
    have h3 := nrm_cmp hS a ha v
    calc (1 : ℝ) ≤ K * y ^ N * nrmF (actF a (Zf u)) v := h2
      _ ≤ K * y ^ N * (D * nrmF X v) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h4 := hb X hXn _ hH hv
  have hp : petF (Zf u) ≤ D₂ * petF X := by
    have := peterssonFactor_le_of_small hS
    rwa [← peterssonFactor_act_unitary_matrix ha (complexFrameAction (placewiseUnipotent E s) (Zf u))] at this
  have hp0 : 0 ≤ petF (Zf u) := (ArcDecayEstimates.peterssonFactor_pos hS.neg).le
  calc ‖f X‖ ^ 2 * petF (Zf u) ^ k ≤ ‖f X‖ ^ 2 * (D₂ * petF X) ^ k := by gcongr
    _ = D₂ ^ k * (‖f X‖ ^ 2 * petF X ^ k) := by rw [mul_pow]; ring
    _ ≤ D₂ ^ k * (Cm * (D * K * y ^ N) ^ n) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end MajorantPairingBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantPairingBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

lemma norm_sq_mul_div_sq_le (C₀ c y : ℝ) (hC₀ : 0 < C₀) (hy : 64 * C₀ + 2 * c ≤ y) (hyc : c + 1 ≤ y) (s : ℂ) (hr : |s.re| ≤ 1)
    (hi : |s.im| ≤ y / (64 * C₀)) : ‖s‖ ^ 2 * (C₀ / (y - c)) ^ 2 ≤ 1 / 1024 := by
  have ht : 0 < y - c := by linarith
  have hn : ‖s‖ ≤ 1 + y / (64 * C₀) := (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hr hi)
  have h1 : ‖s‖ * (C₀ / (y - c)) ≤ 1 / 32 := by
    rw [mul_div_assoc', div_le_iff₀ ht]
    have h2 : ‖s‖ * C₀ ≤ (1 + y / (64 * C₀)) * C₀ := mul_le_mul_of_nonneg_right hn hC₀.le
    have e : (1 + y / (64 * C₀)) * C₀ = C₀ + y / 64 := by field_simp
    linarith
  have h0 : 0 ≤ ‖s‖ * (C₀ / (y - c)) := by positivity
  calc _ = (‖s‖ * (C₀ / (y - c))) ^ 2 := by ring
    _ ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / 1024 := by norm_num

lemma sq_cast (T : ℕ) : ((T : ℂ)) ^ 2 = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring

lemma div_im (w : ℂ) (T : ℕ) : (w / (T : ℂ) ^ 2).im = w.im / (T : ℝ) ^ 2 := by
  rw [sq_cast, Complex.div_ofReal_im]

lemma div_re (w : ℂ) (T : ℕ) : (w / (T : ℂ) ^ 2).re = w.re / (T : ℝ) ^ 2 := by
  rw [sq_cast, Complex.div_ofReal_re]

end MajorantPairingBound

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

open MajorantPairingBound in
theorem exists_stripBound_of_monodromy (hMon : DiscMonodromyDichotomy F) : ∃ κ > 0, StripBound F κ := by
  obtain ⟨C₀, hC₀, hMo⟩ := hMon
  refine ⟨1 / (64 * C₀), by positivity, ?_⟩
  intro Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  obtain ⟨hIM, hbd⟩ := (hMo Γ Λ n hA Zf c γ harc).2 hγ
  have hsk := ArcDecayEstimates.skew_of_uni γ.1.val (hA.uni γ γ.2) hIM.2.1
  have ha : Ctx.UniMat (cuspLeviMatrix g one T) := Ctx.uni_lev g hg one T (by omega)
  obtain ⟨C, m, hC, hsm⟩ := small_bound hA.fg hG ha harc.hol harc.neg
  have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT)
  have hT0 : (0 : ℝ) < (T : ℝ) ^ 2 := by linarith
  refine ⟨0, C, m, max (c + 1) (max 1 (64 * C₀ + 2 * c)), fun u hu hre w hw hw0 => ?_⟩
  have hy1 : c + 1 ≤ u.im := le_trans (le_max_left _ _) hu
  have hy2 : 1 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hy3 : 64 * C₀ + 2 * c ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  rw [Real.rpow_natCast]
  rw [sub_zero] at hw
  set E := γ.1.val - 1 with hE
  set Y := 1 / (64 * C₀) * (T : ℝ) ^ 2 * u.im with hY
  have hU : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
    intro pl
    have h := UnitaryCusps.Ctx.uni_at (hA.uni γ γ.2) pl
    have hT' : (γ.1.val).map pl.embedding = 1 + E.map pl.embedding := by
      ext i j; by_cases h : i = j <;> simp [hE, h]
    rwa [hT'] at h
  have hsq : ∀ pl : InfinitePlace F, E.map pl.embedding * E.map pl.embedding = 0 := fun pl => by
    rw [← Matrix.map_mul, hIM.2.1, Matrix.map_zero _ (map_zero _)]
  have hZ := harc.neg u (by linarith)
  have hstrip : ∀ x : ℂ, -Y ≤ x.im → x.im ≤ 0 → |(x / (T : ℂ) ^ 2).im| ≤ u.im / (64 * C₀) := by
    intro x h1 h2
    rw [div_im, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h2 hT0.le), ← neg_div, div_le_iff₀ hT0]
    have e : u.im / (64 * C₀) * (T : ℝ) ^ 2 = Y := by rw [hY]; ring
    rw [e]; linarith
  have hneg : ∀ x : ℂ, -Y ≤ x.im → x.im ≤ 0 → IsNeg (ArcDecayEstimates.arcFr E (cuspLeviMatrix g one T) Zf u x) := by
    intro x h1 h2
    rw [ArcDecayEstimates.arcFr_lev g hg one T hT _ hsk hW]
    refine Ctx.neg_act ha fun pl => ArcDecayEstimates.neg_pert (Zf u pl) _ (hZ pl) (hU pl) (hsq pl) (C₀ / (u.im - c))
      (fun v => hbd u hy1 pl v) _ ?_
    set s : ℂ := ⟨0, (x / (T : ℂ) ^ 2).im⟩ with hs
    have h3 := norm_sq_mul_div_sq_le C₀ c u.im hC₀ hy3 hy1 s (by simp [hs]) (hstrip x h1 h2)
    have h4 := im_sq_le s
    have h5 : s.im = (x / (T : ℂ) ^ 2).im := rfl
    rw [h5] at h4
    nlinarith [sq_nonneg (C₀ / (u.im - c))]
  have hper : ∀ x : ℂ, -Y ≤ x.im → x.im ≤ 0 → f (ArcDecayEstimates.arcFr E (cuspLeviMatrix g one T) Zf u (x + 1)) =
      f (ArcDecayEstimates.arcFr E (cuspLeviMatrix g one T) Zf u x) := by
    intro x h1 h2
    rw [ArcDecayEstimates.arcFr_succ _ _ hIM.2.1]
    have e1 : (1 : Matrix BlockIndex₅ BlockIndex₅ F) + E = (γ : GL BlockIndex₅ F).val := by rw [hE]; abel
    rw [e1]
    exact hf.inv _ γ.2 _ (hneg x h1 h2)
  set w' : ℂ := w - (⌊w.re⌋ : ℂ) with hwd
  have him' : w'.im = w.im := by simp [hwd]
  have hperZ : ∀ j : ℤ, f (ArcDecayEstimates.arcFr E (cuspLeviMatrix g one T) Zf u (w' + j)) =
      f (ArcDecayEstimates.arcFr E (cuspLeviMatrix g one T) Zf u w') := by
    intro j
    have him : ∀ i : ℤ, (w' + (i : ℂ)).im = w.im := fun i => by simp [him']
    refine Int.induction_on j (by simp) (fun i ih => ?_) (fun i ih => ?_)
    · have := hper (w' + ((i : ℤ) : ℂ)) (by rw [him]; exact hw) (by rw [him]; exact hw0)
      rw [← ih, ← this]; congr 2; push_cast; ring
    · have := hper (w' + ((-(i : ℤ) - 1 : ℤ) : ℂ)) (by rw [him]; exact hw) (by rw [him]; exact hw0)
      rw [← ih, ← this]; congr 2; push_cast; ring
  have hww : w = w' + ((⌊w.re⌋ : ℤ) : ℂ) := by rw [hwd]; ring
  rw [hww, hperZ, ArcDecayEstimates.arcFr_lev g hg one T hT _ hsk hW]
  have hre' : |(w' / (T : ℂ) ^ 2).re| ≤ 1 := by
    have e : w'.re = Int.fract w.re := by
      show _ = w.re - ⌊w.re⌋
      simp [hwd]
    rw [div_re, e, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) hT0.le), div_le_one hT0]
    linarith [(Int.fract_lt_one w.re).le]
  exact hsm u hy1 hy2 hre E (C₀ / (u.im - c)) _ ⟨hZ, hU, hIM.2.1, fun pl v => hbd u hy1 pl v,
    norm_sq_mul_div_sq_le C₀ c u.im hC₀ hy3 hy1 _ hre' (hstrip w' (by rw [him']; exact hw) (by rw [him']; exact hw0))⟩

end UnitaryCusps
end
end
