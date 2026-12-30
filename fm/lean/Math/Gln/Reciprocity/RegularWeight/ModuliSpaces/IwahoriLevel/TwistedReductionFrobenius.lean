import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.TorsionPointValuations
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DegreeIdentity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralPointUniqueness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralEchelonForm
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def dOne (ϖ : Ew k w) (i : Fin N) : Matrix (Fin N) (Fin N) (Ew k w) := diagonal fun l => if l = i then ϖ⁻¹ else 1

def diagInvUniformizerSwap (ϖ : Ew k w) (i : Fin N) : Matrix (Fin N) (Fin N) (Ew k w) :=
  (IntegralBaseValuation.dgMat ϖ N i.val).submatrix id (Equiv.swap 0 i)

section
variable (E₀ T K ψ) (KI : Subgroup (UnitarySimilitudeGroupType B C))
def CjK : Prop := GoodAt E₀ K ψ → ∀ t x : UnitarySimilitudeGroupType B C, AtW w t → x ∈ K → IsIntegralLocalMatrix₂ (cw ψ (t⁻¹ * x * t)) → t⁻¹ * x * t ∈ K

def ExistsLineFixingTranslate : Prop := ∀ hs : IsStandardIwahoriSetup E₀ T K KI ψ, ∀ a ∈ K, (∀ l : Fin N, l ≠ 0 → Valued.v (cw ψ a⁻¹ l 0) ≤ WithZero.exp (-2 : ℤ)) →
  ∃ j ∈ DegreeCellExistence.kpG hs.2.1 2, InP ψ (a * j)

def LineStabilizerConjugateMemIwahori : Prop := ∀ hs : IsStandardIwahoriSetup E₀ T K KI ψ, ∀ (ϖ : Ew k w) (i : Fin N) (t : UnitarySimilitudeGroupType B C), Valued.v ϖ = WithZero.exp (-1 : ℤ) →
  AtW w t → cw ψ t = diagInvUniformizerSwap ϖ i → ∀ e ∈ K, (InP ψ e ∧ IsOneModOnQuotient ψ 2 e) ∨ e ∈ DegreeCellExistence.kpG hs.2.1 2 → t * e * t⁻¹ ∈ KI
end

section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C)
def IwahoriLevelFrobenius : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → ∀ (σ : primeResidueField v.P →+* primeResidueField v.P) (q : T.Pt) (i : Fin N) (ϖ : Ew k w)
  (d : UnitarySimilitudeGroupType B C), (∀ x, σ x = x ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ 1) → Valued.v ϖ = WithZero.exp (-1 : ℤ) →
  M.W v q = Submodule.span (Ew k w) {Pi.single i 1} → AtW w d → cw ψ d = dOne ϖ i →
  (∀ x y : UnitarySimilitudeGroupType B C, Z.rd KI v (T.act q y) = spectrumMap₂ σ ≫ Z.rd KI v (T.act q x) →
    FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ x⁻¹ *ᵥ Pi.single i 1) → FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ y⁻¹ *ᵥ Pi.single i 1)) →
  Z.rd KI v (T.act q (d * c)) = spectrumMap₂ σ ≫ Z.rd KI v q
end

def AbstractCosetCount : Prop := ∀ (Γ : Type) [Group Γ] (H P : Subgroup Γ) (s₁ s₀ h : Γ), P ≤ H → h ∈ H →
  (∀ y ∈ H, ∃ x ∈ P, s₁⁻¹ * (y⁻¹ * x) * s₁ ∈ H) → (∀ x ∈ P, s₁⁻¹ * x * s₁ ∈ H → s₀⁻¹ * x * s₀ ∈ H) →
  ∃ φ : Γ ⧸ H → Γ ⧸ H, (∀ δ : Γ ⧸ H, δ.out ∈ IwahoriDoubleCosetMatrices.doubleCosetSet H s₁ → ∃ x ∈ P, δ = ↑(h * x * s₁) ∧ φ δ = ↑(h * x * s₀)) ∧
    ∀ x₁ ∈ P, {δ : Γ ⧸ H | δ.out ∈ IwahoriDoubleCosetMatrices.doubleCosetSet H s₁ ∧ φ δ = ↑(h * x₁ * s₀)}.ncard =
      {δ : Γ ⧸ H | ∃ x ∈ P, s₀⁻¹ * x * s₀ ∈ H ∧ δ = ↑(x * s₁)}.ncard

section
variable (E₀ T K ψ) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C)
def UnitaryCosetCount : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (ϖ : Ew k w) (u : Fin N → Ew k w) (i : Fin N),
  Valued.v ϖ = WithZero.exp (-1 : ℤ) → (∀ l, Valued.v (u l) ≤ 1) → u i = 1 → (∀ l : Fin N, i < l → Valued.v (u l) < 1) →
  ∃ (d : UnitarySimilitudeGroupType B C) (φ : UnitarySimilitudeGroupType B C ⧸ KI → UnitarySimilitudeGroupType B C ⧸ KI), AtW w d ∧ cw ψ d = dOne ϖ i ∧
    (∀ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c (i.val + 1) false δ.out ≠ 0 → EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c i.val true (φ δ).out ≠ 0 ∧
      ∃ (x : UnitarySimilitudeGroupType B C) (s : Ew k w), s ≠ 0 ∧ cw ψ x⁻¹ *ᵥ u = s • Pi.single i 1 ∧ δ = ↑x ∧ φ δ = ↑(x * (d * c))) ∧
    ∀ δ₀ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c i.val true δ₀.out ≠ 0 → FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ δ₀.out⁻¹ *ᵥ u) →
      {δ : UnitarySimilitudeGroupType B C ⧸ KI | EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c (i.val + 1) false δ.out ≠ 0 ∧ φ δ = δ₀}.ncard = qw w ^ (N - 1 - i.val)
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)

theorem CellFrobeniusCount.hasLastUnitCoordAt_smul_single (i : Fin N) {s : Ew k w} (hs : s ≠ 0) :
    FrobeniusReducedCount.HasLastUnitCoordAt i (s • (Pi.single i 1 : Fin N → Ew k w)) := by
  have e : s⁻¹ • (s • (Pi.single i 1 : Fin N → Ew k w)) = Pi.single i 1 := by
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  refine ⟨s⁻¹, inv_ne_zero hs, fun l => ?_, ?_, fun l hl => ?_⟩
  · rw [e, Pi.single_apply]; split_ifs <;> simp
  · rw [e]; simp
  · rw [e, Pi.single_eq_of_ne (ne_of_gt hl)]; simp

theorem CellFrobeniusCount.cellFrobeniusMatching₂_of (hF : IwahoriLevelFrobenius Z KI v c) (hG : UnitaryCosetCount E₀ T K ψ KI c) : CellFrobeniusMatching₂ Z KI v c D := by
  intro hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p hy tq htq
  have hC : LocalComponentSurjective C ψ := hs.1.2.2.2.2
  have hK : GoodAt E₀ K ψ := hs.1.2.1
  have hI : IsIwahoriSubgroup K KI ψ := hs.1.2.2.1
  have htm := FrobeniusReducedCount.twist_mem_cell_iff Z KI v c b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw htw hs g hg d hd p tq htq
  have hcf := FrobeniusReducedCount.cell_frob hC hs.2 D v p d ((FrobeniusReducedCount.mem_cell b D hΔ (lim d hd) p).1 hy)
  obtain ⟨u, ϖ, -, hW, hu, hu1, hlt, hϖ, -⟩ := hcf
  have hgr := hG hs ϖ u (FrobeniusReducedCount.cellIndex₂ d) hϖ hu hu1 hlt
  obtain ⟨d₁, φ, hAt, hd₁, hφ, hn⟩ := hgr
  have hpv := FrobeniusReducedCount.mem_cell_iff_hasLastUnitCoordAt hC b D hΔ (lim d hd) p hy hW hu hu1 hlt
  have hred : ∀ q : T.Pt, (b.ptI q).red.1 ≫ b.e = Z.rd KI v q := fun q => by
    simp only [NearbyCycles.IntegralModel₂.Pt.red, Category.assoc, b.ptI_e]; rfl
  have hext : ∀ x x' : b.X.SpecialFibrePoints₂, x.1 ≫ b.e = x'.1 ≫ b.e → x = x' := fun x x' h =>
    Subtype.ext (b.e_isPullback.hom_ext h (by rw [x.2, x'.2]))
  have hσ := FrobeniusReducedCount.res_frob v (tw g hg).σ g hg hf (htw.1 g hg)
  have htq' : ∀ x y : UnitarySimilitudeGroupType B C, Z.rd KI v (T.act p y) =
      spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ Z.rd KI v (T.act p x) →
      tq (b.ptI (T.act p x)).red = (b.ptI (T.act p y)).red := fun x y h =>
    hext _ _ ((htq x).trans ((congrArg _ (hred _)).trans (h.symm.trans (hred _).symm)))
  have hout : ∀ x : UnitarySimilitudeGroupType B C, b.ptI (T.act p (x : UnitarySimilitudeGroupType B C ⧸ KI).out) = b.ptI (T.act p x) := fun x => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul KI x
    exact ((b.ptI_eq _ _).2 ⟨a, a.2, by rw [ha, T.act_mul]⟩).symm
  have key : ∀ (x : UnitarySimilitudeGroupType B C) (s : Ew k w), s ≠ 0 → cw ψ x⁻¹ *ᵥ u = s • Pi.single (FrobeniusReducedCount.cellIndex₂ d) 1 →
      (b.ptI (T.act p x)).red.pt ∈ (Y d : Set b.X.M) ∧
      tq (b.ptI (T.act p x)).red = (b.ptI (T.act p (x * (d₁ * c)))).red := by
    intro x s hs0 hx
    have hin : (b.ptI (T.act p x)).red.pt ∈ (Y d : Set b.X.M) := (hpv x).2 (hx ▸ CellFrobeniusCount.hasLastUnitCoordAt_smul_single _ hs0)
    have hWx : M.W v (T.act p x) = Submodule.span (Ew k w) {Pi.single (FrobeniusReducedCount.cellIndex₂ d) 1} := by
      rw [FrobeniusReducedCount.W_act_line v p hW x, hx, Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs0)]
    have hpx := FrobeniusReducedCount.mem_cell_iff_hasLastUnitCoordAt hC b D hΔ (lim d hd) (T.act p x) hin hWx
      (fun l => by rw [Pi.single_apply]; split_ifs <;> simp) (i := FrobeniusReducedCount.cellIndex₂ d) (by simp)
      (fun l hl => by rw [Pi.single_eq_of_ne (ne_of_gt hl)]; simp)
    have hm : ∀ y, T.act (T.act p x) y = T.act p (x * y) := fun y => (T.act_mul _ _ _).symm
    have hA := hF hs hX _ (T.act p x) (FrobeniusReducedCount.cellIndex₂ d) ϖ d₁ hσ hϖ hWx hAt hd₁ (fun x' y' h hp => by
      have h1 := (hpx x').2 hp
      rw [hm, hm] at h
      rw [hm] at h1
      have h2 := (htm _).2 h1
      rw [htq' _ _ h, ← hm] at h2
      exact (hpx y').1 h2)
    rw [hm] at hA
    exact ⟨hin, htq' _ _ hA⟩
  refine ⟨φ, fun δ h1 _ => ?_, fun δ₀ h1 h2 => ?_⟩
  · have h3 := hφ δ h1
    obtain ⟨h4, x, s, hs0, hx, e1, e2⟩ := h3
    have h5 := key x s hs0 hx
    have e3 : b.ptI (T.act p δ.out) = b.ptI (T.act p x) := e1 ▸ hout x
    have e4 : b.ptI (T.act p (φ δ).out) = b.ptI (T.act p (x * (d₁ * c))) := e2 ▸ hout _
    refine ⟨h4, ?_, ?_⟩
    · rw [e4, ← h5.2]; exact (htm x).2 h5.1
    · rw [e3, e4]; exact h5.2
  · have h3 := hn δ₀ h1 ((hpv _).1 h2)
    have e : {δ : UnitarySimilitudeGroupType B C ⧸ KI | EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out ≠ 0 ∧
        (b.ptI (T.act p δ.out)).red.pt ∈ (Y d : Set b.X.M) ∧ φ δ = δ₀} =
        {δ : UnitarySimilitudeGroupType B C ⧸ KI | EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).val + 1) false δ.out ≠ 0 ∧ φ δ = δ₀} := by
      ext δ
      refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
      have h4 := hφ δ h.1
      obtain ⟨-, x, s, hs0, hx, e1, -⟩ := h4
      have e3 : b.ptI (T.act p δ.out) = b.ptI (T.act p x) := e1 ▸ hout x
      rw [e3]; exact (key x s hs0 hx).1
    rw [e, h3]; push_cast; rfl

theorem CellFrobeniusCount.frCnt_of (hF : IwahoriLevelFrobenius Z KI v c) (hG : UnitaryCosetCount E₀ T K ψ KI c) : FrCnt Z KI v c D :=
  frobeniusCount_of_cellFrobeniusMatching Z KI v c D (CellFrobeniusCount.cellFrobeniusMatching₂_of Z KI v c D hF hG)
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def twRes {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {v : Over c.k w} (X : Cx l v) (σ : primeResidueField v.P →+* primeResidueField v.P) :
    IsLocalRing.ResidueField X.𝒪 →+* IsLocalRing.ResidueField X.𝒪 :=
  X.ρ.symm.toRingHom.comp (σ.comp X.ρ.toRingHom)

def TorLevF : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (j : Lev c.D) (a : ℕ) (v : Over c.k w) (q q' : T.Pt) (σ : primeResidueField v.P →+* primeResidueField v.P),
    c.b.K j ≤ c.b.K i → (∀ x, σ x = x ^ Nat.card (𝓞 c.k ⧸ w.asIdeal) ^ a) →
    Z.rd (c.b.K j) v q' = UnitarySimilitudeShimura.spectrumMap₂ σ ≫ Z.rd (c.b.K j) v q →
    IntegralPointModel.FrMatch ((Cx.fam (X v) hi S hp L H hN).M q) ((Cx.fam (X v) hi S hp L H hN).M q') (twRes (X v) σ)
      (fun y => i.Pts y ∨ j.Pts y)

def FrAll : Prop := ∀ (c : Ctx) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G) (a : ℕ)
  (σ : c.κ →+* c.κ), Rel δ p p' → c.l.FrT δ a → (∀ x, σ x = x ^ UnitaryShimuraModels.qw c.w ^ a) →
  (∀ y, IntV y → ∃ y', IntV y' ∧ c.l.cw δ *ᵥ y - y' ∈ M.W c.l) →
  ∃ g : M'.v.X.A ⟶ M.v.X.A, M.v.IsPolarisedObjectBaseChange σ M'.v g ∧ ∀ y, (M'.sp y).1 ≫ g = UnitaryShimuraModels.spm σ ≫ (M.sp (δ • y)).1

def LevelMatchingRigidity : Prop := ∀ (c : Ctx) (i : Lev c.D) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p')
  (θ θ' : Hom M.v.X M'.v.X), c.l.Good i → M.Match M' i.Pts θ → M.Match M' i.Pts θ' → θ = θ'

def OrdinaryFrobeniusTranslate : Prop := ∀ (c : Ctx) (i : Lev c.D) (B B₀ B' : c.B) (p p₀ q : c.P) (M : c.M B p) (M₀ : c.M B₀ p₀)
  (N : c.M B' q) (δ b : c.D.G) (a : ℕ) (σ : c.κ →+* c.κ) (ϖ : Kw c.w), c.l.Good i → M.Std c.l → Rel δ p p₀ →
  Rel b p₀ q → b ∈ i.K → c.l.FrT δ a → (∀ r s, r ≠ 0 → c.l.cw δ r s = if r = s then 1 else 0) →
  (∀ x, σ x = x ^ UnitaryShimuraModels.qw c.w ^ a) → ϖ ≠ 0 →
  M.FrMatch N σ (fun y => i.Pts y ∨ y = c.l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w)))) →
  ∀ r s, r ≠ 0 → Valued.v ((c.l.cw b - 1) r s) ≤ Valued.v ϖ

def RowAdj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) [NeZero D.N] (w : FinitePlace₂ k) (l : Loc D w)
  (i : Lev D) (b : D.G) (m : ℕ), l.Good i → b ∈ i.K →
  (∀ r s, r ≠ 0 → Valued.v ((l.cw b - 1) r s) ≤ WithZero.exp (-(m : ℤ))) →
  ∃ g ∈ i.K, (∀ r s, Valued.v ((l.cw g - 1) r s) ≤ WithZero.exp (-(m : ℤ))) ∧
    ∀ r s, r ≠ 0 → l.cw (b * g) r s = if r = s then 1 else 0
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel
namespace IntegralLevelGroup
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Cl UnitaryShimuraModels.IgusaPoints
variable {c : Ctx}

theorem frAll_of (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (la : LocAlg) (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange) (fr : Frob)
    (fo : FrobOrd) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {δ : c.D.G} {a : ℕ} {σ : c.κ →+* c.κ}
    (hr : Rel δ p p') (hF : c.l.FrT δ a) (hσ : ∀ x, σ x = x ^ qw c.w ^ a)
    (hI : ∀ y, IntV y → ∃ y', IntV y' ∧ c.l.cw δ *ᵥ y - y' ∈ M.W c.l) :
    ∃ g : M'.v.X.A ⟶ M.v.X.A, M.v.IsPolarisedObjectBaseChange σ M'.v g ∧ ∀ y, (M'.sp y).1 ≫ g = spm σ ≫ (M.sp (δ • y)).1 := by
  have hΛ : ∀ y ∈ c.D.Λ, 1 • δ⁻¹ • y ∈ c.D.Λ := fun y hy => by rw [one_nsmul]; exact hF.1 y hy
  obtain ⟨f, hf⟩ := residueCard_eq_prime_pow₂ c.l
  have hq : 0 < qw c.w := by rw [hf]; exact pow_pos c.l.prime.pos _
  have hQ : 0 < qw c.w ^ a := pow_pos hq a
  have hPQ : c.l.p ^ (f * a) = qw c.w ^ a := by rw [hf, pow_mul]
  obtain ⟨u', gA, hb⟩ := (ob c.k c.D c.κ c.κ σ).2.1 c.t M.v
  obtain ⟨F, hFr, -, ⟨V, hV⟩, hL, hβ⟩ := fr c.κ c.l.p (f * a) c.D.g σ M.v.X u'.X gA c.l.prime (p_zero c)
    (fun y => by rw [hσ, hPQ]) hb.1
  rw [hPQ] at hFr hV hL
  have hd : Valued.v (((1 : ℕ) : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-(a : ℤ)) := by
    rw [Nat.cast_one, one_smul, WithZero.exp_neg]
    have h2 := congrArg (fun A => Valued.v (Matrix.det A)) (localComponent_mul_inv₃ c.l δ)
    simp only [Matrix.det_mul, map_mul, hF.2.2.2, Matrix.det_one, map_one] at h2
    exact eq_inv_of_mul_eq_one_right h2
  have hq' : (0 : ℚ) < qw c.w := by exact_mod_cast hq
  have hc : ((qw c.w ^ a : ℕ) : ℚ) * ((qw c.w : ℚ) ^ a)⁻¹ = ((1 : ℕ) : ℚ) ^ 2 * ((1 : ℕ) : ℚ) := by
    push_cast; rw [mul_inv_cancel₀ (by positivity)]; simp
  obtain ⟨φ, P, hφ⟩ := exists_isogenyOfObjectsData hi M M' hr one_pos hΛ hF.2.2.1 (by positivity) one_pos hc hd
  rw [Int.toNat_natCast] at P
  have PF : IsogenyOfObjectsData (c := c) (u := M.v) (u₁ := u') F (qw c.w ^ a) 1 (qw c.w ^ (a * c.D.N)) := by
    refine ⟨fun b => hβ _ _ (hb.2.1 b), ⟨V, _, hQ, hV⟩, ?_, a, fun j hj =>
      fo c.k c.D c.w c.l c.κ (sk c) σ a M.v.X u'.X gA M.v.i F (liesOver_sk c) (kottwitzCondition_specialFibre ob M) hσ hb.1 hFr j hj⟩
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff F u'.inv M.v.inv]
    intro T t x y
    have h1 := bil_of_mem_loc ((locIso_iff _ (invertible_pullback _ (invertible_pullback _ M.v.inv)) (invertible_tensorPower M.v.inv _)).1 (hL _ M.v.inv)) x y
    rw [bil_sub, sub_eq_zero, cl_pullback₂ _ (invertible_pullback _ M.v.inv), bil_picPullback_eq_bil_app, cl_tensorPower M.v.inv, bil_nsmul] at h1
    have h2 := bil_of_mem_loc ((locIso_iff _ (invertible_pullback _ M.v.inv) u'.inv).1 hb.2.2) (Hom.app F t x) (Hom.app F t y)
    rw [bil_sub, sub_eq_zero] at h2
    rw [one_nsmul, ← h2, h1]
  have hinj := frob_inj hQ hσ hb.1 hFr
  have hB : ∀ y, c.l.HasTrivialConjugateComponent y → Hom.app φ _ (M.sp y) = 0 → M.sp y = 0 := by
    intro y hy h0
    have h1 : M'.sp (δ⁻¹ • y) = 0 := by
      have := hφ (δ⁻¹ • y)
      rw [smul_inv_smul, one_nsmul] at this
      rw [← this]; exact h0
    obtain ⟨e, Y, he, hm⟩ := ((la c.k c.D c.w c.l).1 y).1 hy
    set t := y - e - c.l.ι Y with ht
    have hy' : y = e + c.l.ι Y + t := by rw [ht]; abel
    have h2 : δ⁻¹ • y - (e + c.l.ι (c.l.cw δ⁻¹ * Y)) ∈ c.D.Λ := by
      have e1 := et_act la hF.2.1 hΛ he
      rw [one_nsmul, one_nsmul] at e1
      have : δ⁻¹ • y - (e + c.l.ι (c.l.cw δ⁻¹ * Y)) = (δ⁻¹ • e - e) + δ⁻¹ • t := by
        conv_lhs => rw [hy']
        rw [← c.l.smul_embedding_eq_localMatrix_mul]
        simp only [smul_add]
        abel
      rw [this]; exact c.D.Λ.add_mem e1 (hF.1 _ hm)
    rw [sp_eq hw M' h2] at h1
    obtain ⟨he0, hcols⟩ := ((hw c B' p' M').2.2.2.1 e _ he).1 h1
    have h3 : M.sp y = M.sp (e + c.l.ι Y) := sp_eq hw M (by rwa [← sub_sub])
    rw [h3]
    refine ((hw c B p M).2.2.2.1 e Y he).2 ⟨he0, fun j => ?_⟩
    obtain ⟨a', ha', z, hz, ez⟩ := hcols j
    obtain ⟨y', hy'', hyw⟩ := hI z hz
    refine ⟨c.l.cw δ *ᵥ a' + (c.l.cw δ *ᵥ z - y'), ?_, y', hy'', ?_⟩
    · rw [W_rel hi M M' hr] at ha'
      exact (M.W c.l).add_mem ha' hyw
    · have e5 : c.l.cw δ *ᵥ (fun i => (c.l.cw δ⁻¹ * Y) i j) = fun i => Y i j := by
        have : (fun i => (c.l.cw δ⁻¹ * Y) i j) = c.l.cw δ⁻¹ *ᵥ (fun i => Y i j) := rfl
        rw [this, Matrix.mulVec_mulVec, localComponent_mul_inv₃, Matrix.one_mulVec]
      rw [← e5, ez, Matrix.mulVec_add]
      abel
  obtain ⟨θ, hθ, e⟩ := master f0 f1 (kottwitzCondition_specialFibre ob M) φ F hQ one_pos P PF
    (pts hw M φ F P.2.1 PF.2.1 fun y hy => ⟨fun h0 => by rw [hB y hy h0, map_zero],
      fun h0 => by rw [hinj _ h0, map_zero]⟩)
  refine ⟨Hom.m θ ≫ gA, baseChange_iso_comp hb θ hθ, fun y => ?_⟩
  have h1 : M'.sp y = Hom.app φ _ (M.sp (δ • y)) := by
    have e3 := hφ y
    rw [one_nsmul] at e3
    exact e3.symm
  have h2 := hFr c.κ σ (M.sp (δ • y)) hσ
  rw [← e, Hom.comp_app, ← h1, Hom.app_val, Category.assoc] at h2
  exact h2
end IntegralLevelGroup

namespace IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.Done
theorem frAll_holds : FrAll := fun c B B' p p' M M' δ a σ hr hF hσ hI =>
  IntegralLevelGroup.frAll_of isogMdl wSpec locAlg_holds isogenyDeterminedByVisibleKernel_holds fact1 moduliObjectBaseChange_holds frob_holds frobOrd M M' hr hF hσ hI
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.IgusaReduction UnitaryShimuraModels.Done

theorem ordinaryFrobeniusTranslate_of (fa : FrAll) (mu : LevelMatchingRigidity) : OrdinaryFrobeniusTranslate := by
  intro c i B B₀ B' p p₀ q M M₀ N δ b a σ ϖ gd hS hδ hb hbK hF hT hσ hϖ hm r s hr
  have hP : c.l.InP δ := fun j hj => by rw [hT j 0 hj, if_neg hj]
  have hS₀ : M₀.Std c.l := by
    have h := IgusaPoints.W_rel isogMdl M M₀ hδ
    rw [show M.W c.l = _ from hS, PointsWithModels.comap_std hP] at h
    exact h
  have hI : ∀ y, IntV y → ∃ y', IntV y' ∧ c.l.cw δ *ᵥ y - y' ∈ M.W c.l := fun y hy => by
    refine ⟨y, hy, ?_⟩
    rw [show M.W c.l = _ from hS, IgusaPoints.mem_span_iff]
    intro j hj
    rw [Pi.sub_apply, IgusaPoints.tri_vec (fun t ht u => hT t u ht) y hj, sub_self]
  have h0 := fa c B B₀ p p₀ M M₀ δ a σ hδ hF hσ hI
  obtain ⟨g₀, b₀, e₀⟩ := h0
  obtain ⟨g, b₁, e₁⟩ := hm
  have h1 := ReductionValuativeLifting.exists_iso_of_baseChange b₁ b₀
  obtain ⟨θ, hθ, eθ⟩ := h1
  have key : ∀ y y', (N.sp y).1 ≫ g = spm σ ≫ (M.sp y).1 → M.sp (δ • y') = M.sp y →
      Hom.app θ _ (N.sp y) = M₀.sp y' := fun y y' h h' => by
    apply Subtype.ext
    apply b₀.1.pb.hom_ext
    · rw [Hom.app_val, Category.assoc, eθ, h, e₀, h']
    · exact (Hom.app θ _ (N.sp y)).2.trans (M₀.sp y').2.symm
  have m1 : ∀ y, i.Pts y → Hom.app θ _ (N.sp y) = M₀.sp y := fun y hy => by
    have e1 := IgusaPoints.et_act (m := 1) locAlg_holds hF.2.1 (fun z hz => by rw [one_nsmul]; exact hF.1 z hz)
      (pts_et c.l gd hy)
    rw [one_nsmul, one_nsmul] at e1
    rw [key y (δ⁻¹ • y) (e₁ y (.inl hy)) (by rw [smul_inv_smul])]
    exact IgusaPoints.sp_eq wSpec M₀ e1
  have m2 := key _ (c.l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w)))) (e₁ _ (.inr rfl)) (by
    rw [← sub_eq_zero, c.l.smul_embedding_eq_localMatrix_mul, ← map_sub, ← map_sub, (spD M wSpec hS).low]
    intro t u ht
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hT t u ht,
      Matrix.one_apply, sub_self, map_zero]
    exact zero_le)
  have h2 := exists_iso_comp_level_action M₀ N wSpec isogMdl relCalc isogenyDeterminedByVisibleKernel_holds hbK.1 hb M₀.v (Hom.id _) (ReductionValuativeLifting.isoBy_id _)
  obtain ⟨χ, g1, g2⟩ := h2
  have m3 : ∀ y, i.Pts y → Hom.app χ _ (N.sp y) = M₀.sp y := fun y hy => by
    rw [g2, HeckeRelationCalculus.hom_app_id]
    refine IgusaPoints.sp_eq wSpec M₀ ?_
    rcases hy with ⟨j, rfl⟩ | ⟨t, rfl⟩
    · exact hbK.2.1 j
    · exact hbK.2.2 t
  have e := mu c i B' B₀ q p₀ N M₀ θ χ gd ⟨hθ, m1⟩ ⟨g1, m3⟩
  rw [e, g2, HeckeRelationCalculus.hom_app_id, ← sub_eq_zero, c.l.smul_embedding_eq_localMatrix_mul, ← map_sub, ← map_sub, (spD M₀ wSpec hS₀).low] at m2
  have h3 := m2 r s hr
  rw [Matrix.mul_smul, Matrix.mul_one, ← smul_sub, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀] at h3
  have hp : 0 < Valued.v ϖ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hϖ)
  rwa [inv_mul_le_iff₀ hp, mul_one] at h3
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel
namespace IntegralLevelGroup
open UnitaryShimuraModels UnitaryShimuraModels.IgusaReduction
variable {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k}

theorem exists_level_elt_of_integral_invertible (l : Loc D w) {i : Lev D} (gd : l.Good i) {Y Y' : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h1 : Y * Y' = 1)
    (h2 : Y' * Y = 1) (hY : UnitaryShimuraModels.IsIntegralMatrix₅ Y) (hY' : UnitaryShimuraModels.IsIntegralMatrix₅ Y') : ∃ g ∈ i.K, l.cw g = Y := by
  obtain ⟨g, e1, e2, e3⟩ := l.sec ⟨Y, Y', h1, h2⟩ 0
  have e1 : l.cw g = Y := e1
  have hinv : l.cw g⁻¹ = Y' := by
    have e : l.cw g⁻¹ * l.cw g = 1 := by rw [← map_mul]; simp
    calc l.cw g⁻¹ = l.cw g⁻¹ * (l.cw g * Y') := by rw [e1, h1, mul_one]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  have sim : D.Sim g 1 := by simpa using e2
  have hL := (locAlg_holds _ D w l).2.2.2.2.1 g sim e3 (e1 ▸ hY) (hinv ▸ hY')
  have h8 := (locAlg_holds _ D w l).2.2.2.2.2.2.2.1 g 1 e3 (fun y hy => by simpa using (hL y).2 hy)
  exact ⟨g, ⟨hL, fun j => by simpa using h8 _ (pts_et l gd (Or.inl ⟨j, rfl⟩)),
    fun s => by simpa using h8 _ (pts_et l gd (Or.inr ⟨s, rfl⟩))⟩, e1⟩

theorem intM_cw_of_mem_levelGroup (l : Loc D w) {i : Lev D} {δ : D.G} (hδ : δ ∈ i.K) : UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw δ) := by
  have h1 : l.ι 1 ∈ D.Λ := (l.ι_mem 1).2 fun r s => by
    by_cases h : r = s <;> simp [Matrix.one_apply, h]
  have h2 := (hδ.1 (l.ι 1)).2 h1
  rwa [l.smul_embedding_eq_localMatrix_mul, Matrix.mul_one, l.ι_mem] at h2

theorem smallL {A X : Matrix (Fin D.N) (Fin D.N) (Kw w)} {ε : WithZero (Multiplicative ℤ)} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ A)
    (hX : ∀ i j, Valued.v (X i j) ≤ ε) : ∀ i j, Valued.v ((A * X) i j) ≤ ε := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (hA i t) (hX t j)).trans (by rw [one_mul])
end IntegralLevelGroup

namespace IwahoriLevelModel₂
open UnitaryShimuraModels IntegralLevelGroup
theorem rowAdj_holds : RowAdj := by
  intro k _ _ D _ w l i b m gd hb hr
  have hbi := intM_cw_of_mem_levelGroup l (i.K.inv_mem hb)
  have one_le : ∀ r s : Fin D.N, Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (Kw w)) r s) ≤ 1 := fun r s => by
    by_cases h : r = s <;> simp [Matrix.one_apply, h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨b⁻¹, i.K.inv_mem hb, fun r s => ?_, fun r s _ => by rw [mul_inv_cancel, map_one, Matrix.one_apply]⟩
    rw [Matrix.sub_apply]
    exact (Valuation.map_sub _ _ _).trans (max_le ((hbi r s).trans (by simp)) ((one_le r s).trans (by simp)))
  let E : Matrix (Fin D.N) (Fin D.N) (Kw w) := Matrix.of fun r s => if r = 0 then 0 else (l.cw b - 1) r s
  have hE : ∀ r s, Valued.v (E r s) ≤ WithZero.exp (-(m : ℤ)) := fun r s => by
    by_cases h : r = 0
    · simp [E, h]
    · simpa only [E, Matrix.of_apply, if_neg h] using hr r s h
  have hA := smallL hbi hE
  obtain ⟨Y, h1, h2, h3, -⟩ := IwahoriLevelReduction.invCong hm _ hA
  have le1 : WithZero.exp (-(m : ℤ)) ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  obtain ⟨g, hg, e⟩ := exists_level_elt_of_integral_invertible l gd h1 h2 (fun r s => by
    rw [Matrix.sub_apply]
    exact (Valuation.map_sub _ _ _).trans (max_le (one_le r s) ((hA r s).trans le1))) h3
  refine ⟨g, hg, fun r s => ?_, fun r s h => ?_⟩
  · rw [e, sub_sub_cancel_left, Matrix.neg_apply, Valuation.map_neg]
    exact hA r s
  · have e2 : l.cw b * l.cw b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [map_mul, e, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e2, Matrix.one_mul, Matrix.sub_apply]
    simp only [E, Matrix.of_apply, if_neg h, Matrix.sub_apply, sub_sub_cancel, Matrix.one_apply]
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

theorem twRes_pow {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {v : Over c.k w} (X : Cx l v) {σ : primeResidueField v.P →+* primeResidueField v.P} {n : ℕ}
    (hσ : ∀ x, σ x = x ^ n) (x) : twRes X σ x = x ^ n := by
  show X.ρ.symm (σ (X.ρ x)) = _
  rw [hσ, map_pow, RingEquiv.symm_apply_apply]

theorem principal_level_has_inv_uniformizer_point {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w} (hloc : c.b.IsLoc l ψ) (i : Lev c.D)
    (m : ℕ) {J : Subgroup (UnitarySimilitudeGroupType c.B c.C)} (hJ : (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m) {ϖ : Kw w}
    (hϖ : Valued.v ϖ = WithZero.exp (-(m : ℤ))) :
    ∃ j : Lev c.D, J = c.b.K j ∧ j.Pts (l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw w)))) := by
  obtain ⟨i', rfl⟩ := FrobeniusCosetAdjustment.principal_level_is_moduli_level hloc i m hJ
  obtain ⟨n, hn, hy⟩ := c.D.tors (l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw w))))
  refine ⟨FrobeniusCosetAdjustment.addPt i' _ n hn hy, ?_, Or.inr ⟨Fin.last _, (Fin.snoc_last (α := fun _ => c.D.V) _ _).symm⟩⟩
  ext g
  obtain ⟨δ, rfl⟩ := c.b.eG.surjective g
  rw [mem_K, mem_K, FrobeniusCosetAdjustment.mem_addPt]
  refine (and_iff_left_of_imp fun h => ?_).symm
  have hδ : c.b.eG δ ∈ ((c.b.K i' : Subgroup _) : Set (UnitarySimilitudeGroupType c.B c.C)) := mem_K.2 h
  rw [hJ] at hδ
  rw [l.smul_embedding_eq_localMatrix_mul, ← map_sub, l.ι_mem, Matrix.mul_smul, Matrix.mul_one, ← smul_sub]
  intro r s
  have e := hδ.2 r s
  rw [← hloc.1 δ] at e
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (FrobeniusCosetAdjustment.vle_iff hϖ _).2 e

theorem intM_cw_inv_of_diagonal {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
    {d : UnitarySimilitudeGroupType B C} {a : ℕ} (hd1 : ∀ i j, i ≠ j → cw ψ d i j = 0) (hd2 : ∀ i, i ≠ 0 → cw ψ d i i = 1)
    (hd3 : Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ)) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (cw ψ d⁻¹) := by
  have h0 : cw ψ d 0 0 ≠ 0 := fun h => by rw [h, map_zero] at hd3; exact WithZero.exp_ne_zero hd3.symm
  rw [IwahoriLevelReduction.cw_inv_eq_dg_inv hd1 hd2 h0]
  intro i j
  by_cases h : i = j
  · subst h
    by_cases hi : i = 0
    · subst hi
      simp only [IwahoriLevelReduction.dg, Matrix.diagonal_apply_eq, if_true, map_inv₀, hd3]
      rw [← WithZero.exp_neg, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.2 (by omega)
    · simp [IwahoriLevelReduction.dg, hi]
  · simp [IwahoriLevelReduction.dg, Matrix.diagonal_apply_ne _ h]

theorem frobAdj_of (tf : TorLevF) (rs : OrdinaryFrobeniusTranslate) (ra : RowAdj) : FrobAdj := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m a J v p d e b σ hJ hIp hσ hAt hd1 hd2 hd3 hcz hb h
  have hs1 := c.b.eG.surjective d
  obtain ⟨δ, rfl⟩ := hs1
  have hs2 := c.b.eG.surjective e
  obtain ⟨ε, rfl⟩ := hs2
  have hs3 := c.b.eG.surjective b
  obtain ⟨β, rfl⟩ := hs3
  have hv := IwahoriLevelReduction.exV (k := c.k) (w := w) m
  obtain ⟨ϖ, hϖ⟩ := hv
  have hl := principal_level_has_inv_uniformizer_point hloc i m hJ hϖ
  obtain ⟨j, hj, hy⟩ := hl
  have hLv : IsOpenCompactConjugateInto (c.b.K i) J := IwahoriLevelReduction.lv_of_eq_principalLevel (UnitaryShimuraModels.PointsWithModels.smK L i) hJ
  have hjK : c.b.K j ≤ c.b.K i := fun g hg => by
    have h1 : g ∈ (J : Set (UnitarySimilitudeGroupType c.B c.C)) := by rw [hj]; exact hg
    rw [hJ] at h1
    exact h1.1
  have hint := intM_cw_inv_of_diagonal hd1 hd2 hd3
  have hdet := IwahoriLevelReduction.det_d hd1 hd2 hd3
  rw [← map_inv, ← hloc.1] at hint
  rw [← hloc.1] at hdet hd1 hd2
  have hF := ((pelDatumDictionary_holds₂ c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.2 w l ψ hloc hspl).2.2.2.1 δ ε a hAt hint hdet hcz
  rw [← map_mul] at h ⊢
  have hm := tf c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z j a v p _ σ hjK hσ (hj ▸ h)
  obtain ⟨g, g1, g2⟩ := hm
  have hrow := rs ((X v).ctx hi) i _ _ _ _ _ _ ((Cx.fam (X v) hi S hp L H hN).M p)
    ((Cx.fam (X v) hi S hp L H hN).M (T.act p (c.b.eG (δ * ε))))
    ((Cx.fam (X v) hi S hp L H hN).M (T.act (T.act p (c.b.eG (δ * ε))) (c.b.eG β))) (δ * ε) β a (twRes (X v) σ) ϖ hi
    ((hff.Ig v p p).1 hIp).1 ((Cx.fam (X v) hi S hp L H hN).rel' p _)
    ((Cx.fam (X v) hi S hp L H hN).rel' _ β) (mem_K.1 hb) hF.1
    (fun r s hr => by
      show l.cw (δ * ε) r s = _
      rw [hF.2]
      by_cases e : r = s
      · subst e; rw [hd2 r hr, if_pos rfl]
      · rw [hd1 r s e, if_neg e])
    (twRes_pow (X v) hσ) (fun e => by rw [e, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm)
    ⟨g, g1, fun y hy' => g2 y (hy'.elim .inl fun e => .inr (by rw [e]; exact hy))⟩
  have hr := ra c.k c.D w l i β m hi (mem_K.1 hb) fun r s hr => (hrow r s hr).trans hϖ.le
  obtain ⟨γ, hγ, c1, c2⟩ := hr
  have hγJ : c.b.eG γ ∈ J := by
    rw [← SetLike.mem_coe, hJ]
    exact ⟨mem_K.2 hγ, fun r s => by rw [← hloc.1 γ]; exact c1 r s⟩
  refine ⟨c.b.eG (β * γ), mem_K.2 (i.K.mul_mem (mem_K.1 hb) hγ), fun r hr => ?_, fun r s hr _ => ?_, ?_⟩
  · rw [← hloc.1, c2 r 0 hr, if_neg hr]
  · rw [← hloc.1, Matrix.sub_apply, c2 r s hr, Matrix.one_apply, sub_self, map_zero]
    exact zero_le
  · have e := (Z.pt_eq J v (T.act (T.act p (c.b.eG (δ * ε))) (c.b.eG β))
      (T.act (T.act p (c.b.eG (δ * ε))) (c.b.eG (β * γ))) hLv).2 ⟨_, hγJ, by rw [map_mul c.b.eG β, T.act_mul]⟩
    exact (congrArg (fun z => UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue _) ≫ z.1) e).symm
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

theorem levelMatchingRigidity_holds : LevelMatchingRigidity := fun c i B B' p p' M M' θ θ' gd h h' =>
  FrobeniusCosetAdjustment.special_fibre_iso_unique_of_match UnitaryShimuraModels.Done.wSpec gd M M' θ θ' h h'

theorem ordinaryFrobeniusTranslate_holds : OrdinaryFrobeniusTranslate := ordinaryFrobeniusTranslate_of frAll_holds levelMatchingRigidity_holds

theorem frobAdj_of_torLevF (tf : TorLevF) : FrobAdj := frobAdj_of tf ordinaryFrobeniusTranslate_holds rowAdj_holds

theorem match_of_frMatch {c : Ctx} {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {σ : c.κ →+* c.κ}
    (hσ : ∀ x, σ x = x) {P : c.D.V → Prop} (h : M.FrMatch M' σ P) : ∃ θ, M.Match M' P θ := by
  obtain rfl : σ = RingHom.id _ := RingHom.ext hσ
  obtain ⟨g, g1, g2⟩ := h
  have hid : UnitaryShimuraModels.spm (RingHom.id c.κ) = 𝟙 _ := by simp [UnitaryShimuraModels.spm]
  have b0 : M.v.IsPolarisedObjectBaseChange (RingHom.id _) M.v (Hom.m (Hom.id M.v.X)) :=
    ⟨ShimuraModelExistence.isBaseChange_id_of_isIso _ (ReductionValuativeLifting.isoBy_id M.v).1, fun b => by simp, (ReductionValuativeLifting.isoBy_id M.v).2.2⟩
  have h1 := ReductionValuativeLifting.exists_iso_of_baseChange b0 g1
  obtain ⟨θ, hθ, e⟩ := h1
  refine ⟨θ, hθ, fun y hy => Subtype.ext ?_⟩
  apply g1.1.pb.hom_ext
  · rw [Hom.app_val, Category.assoc, e, g2 y hy, Hom.m_id, Category.comp_id]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ (M.sp y).1) hid.symm)
  · exact (Hom.app θ _ (M.sp y)).2.trans (M'.sp y).2.symm

theorem torLevEx_of_torLevF (tf : TorLevF) {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} {L : ShimuraTowerIdentification₂ c T} {w : Pl c.k} {l : Loc c.D w}
    {ψ : Spl c.B c.D.N w} {i : Lev c.D} {hi : l.Good i} {S : Sh i (sW w)} {hp : IsProper S.f} {X : ∀ v, Cx l v}
    {H : PointsWithModels.Hy} {hN : HNd l} {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} (hloc : c.b.IsLoc l ψ) (hspl : UnitarySimilitudeShimura.SplitE c.E₀ w)
    (hpj : UnitaryShimuraModels.IsProj S.f) (hff : FromFam L hi S hp X H hN M) (Z : ITower M) (j : Lev c.D)
    (hjK : c.b.K j ≤ c.b.K i) (v : Over c.k w) (q q' : T.Pt) (hrd : Z.rd (c.b.K j) v q = Z.rd (c.b.K j) v q') :
    ∃ θ, IntegralPointModel.Match ((Cx.fam (X v) hi S hp L H hN).M q) ((Cx.fam (X v) hi S hp L H hN).M q')
      (fun y => i.Pts y ∨ j.Pts y) θ := by
  have hid : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id (primeResidueField v.P)) = 𝟙 _ := Spec.map_id _
  refine match_of_frMatch (c := (X v).ctx hi) _ _ (σ := twRes (X v) (RingHom.id _)) (fun x => ?_)
    (tf c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z j 0 v q q' _ hjK (fun x => by simp)
      (hrd.symm.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ _) hid.symm))))
  exact (X v).ρ.symm_apply_apply x

theorem torSec_of_torLevF (tf : TorLevF) : TorSec := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v q q' hJ hrd
  have h0 := FrobeniusCosetAdjustment.matchK hff Z m J v q q' hJ hrd
  obtain ⟨θ, hθ⟩ := h0
  refine ⟨θ, hθ.1, fun y hy => ?_⟩
  have h1 := FrobeniusCosetAdjustment.principal_level_is_moduli_level hloc i m hJ
  obtain ⟨i', rfl⟩ := h1
  have h2 := c.D.tors y
  obtain ⟨n, hn, hny⟩ := h2
  have hK : c.b.K (FrobeniusCosetAdjustment.addPt i' y n hn hny) = c.b.K i' := by
    ext g
    obtain ⟨δ, rfl⟩ := c.b.eG.surjective g
    rw [mem_K, mem_K, FrobeniusCosetAdjustment.mem_addPt]
    exact and_iff_left_of_imp fun h => hy δ (mem_K.2 h)
  have hJK : c.b.K (FrobeniusCosetAdjustment.addPt i' y n hn hny) ≤ c.b.K i := fun a ha => by
    rw [hK] at ha
    have h3 : a ∈ ((c.b.K i') : Set (UnitarySimilitudeGroupType c.B c.C)) := ha
    rw [hJ] at h3
    exact h3.1
  rw [← hK] at hrd
  have h4 := torLevEx_of_torLevF tf hloc hspl hpj hff Z _ hJK v q q' hrd
  obtain ⟨θ₀, a0, a1⟩ := h4
  have e := FrobeniusCosetAdjustment.special_fibre_iso_unique_of_match (c := (X v).ctx hi) H.ws hi _ _ θ₀ θ ⟨a0, fun z hz => a1 z (.inl hz)⟩ hθ
  rw [← e]
  exact a1 y (.inr (Or.inr ⟨Fin.last _, (Fin.snoc_last (α := fun _ => c.D.V) _ _).symm⟩))
end IwahoriLevelModel₂
end IwahoriModel
end
end
