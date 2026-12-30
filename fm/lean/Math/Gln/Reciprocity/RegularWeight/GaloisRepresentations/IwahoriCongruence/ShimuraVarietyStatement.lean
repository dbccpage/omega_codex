import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.GaloisRepresentations
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter UnitarySimilitudeShimura
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.J
section
variable {E : Fld} [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] {N : ℕ} (C : AdConj E) {ι : Type} [Fintype ι] [DecidableEq ι]
def IwahoriPreimage {w : Pl E} (ψ : Spl B N w) : Set (FiniteAdelicUnitaryGroup₄ B C) := {g | g ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ g ∈ V.IwahoriSet w N}
def IwT (w : Pl E) (N : ℕ) (a : Fin N → ℤ) : Set (GL (Fin N) (Ew E w)) :=
  {g | ∃ x ∈ V.IwahoriSet w N, ∃ y ∈ V.IwahoriSet w N, ∃ ϖ : Ew E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    g.val = x.val * Matrix.diagonal (fun i => ϖ ^ a i) * y.val}
def IsIwahoriHeckeEigenfunction (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) {w : Pl E} (ψ : Spl B N w) (a : Fin N → ℤ) (f : FiniteAdelicUnitaryGroup₄ B C → ι → ℂ) (t : ℂ) :
    Prop := ∃ J : Finset (FiniteAdelicUnitaryGroup₄ B C), (∀ b ∈ J, b ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ b ∈ IwT w N a) ∧
  (∀ g ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ g ∈ IwT w N a → ∃! b, b ∈ J ∧ b⁻¹ * g ∈ IwahoriPreimage C ψ) ∧ ∑ b ∈ J, act τ b f = t • f
def HasIwahoriRefinement (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) {w : Pl E} (ψ : Spl B N w) (α : Fin N → ℂ) :
    Prop := (∀ i, α i ≠ 0) ∧ ∃ f ∈ π, f ≠ 0 ∧ (∀ u ∈ IwahoriPreimage C ψ, act τ u f = f) ∧
  ∀ a : Fin N → ℤ, Antitone a → IsIwahoriHeckeEigenfunction C τ ψ a f (NonPolarizableAndCovers.refinementEigenvalue w α a)
end
def ShVarI : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k)
  (S : Finset (Pl k)), UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → ∃ (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I),
  (∀ (w : Pl k) (ψ : Spl B N w) (K₁ : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)), UnitarySimilitudeShimura.SplitE E₀ w →
    IsOpen (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → IsCompact (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → UnitarySimilitudeShimura.GoodAt E₀ K₁ ψ →
    ∃ K ≤ K₁, T.sm K ∧ UnitarySimilitudeShimura.GoodAt E₀ K ψ ∧ Nonempty (UnitarySimilitudeShimura.Model T E₀ K ψ)) ∧
  (∀ K, T.sm K → (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.GoodAt E₀ K ψ →
      Nonempty (UnitarySimilitudeShimura.Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.GoodAt E₀ K ψ ∧
      ∃ M : UnitarySimilitudeShimura.Model T E₀ K ψ, M.Aff) ∧
  ∀ (w : Pl k) (ψ : Spl B N w) (v : UnitarySimilitudeShimura.Over k w) (K₁ : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C), UnitarySimilitudeShimura.SplitE E₀ w →
    IsOpen (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → IsCompact (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → V.IsIwahoriLevelAt E₀ K₁ ψ → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c →
    ∃ K ≤ K₁, IsOpen (K : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) ∧ V.IsIwahoriLevelAt E₀ K ψ ∧
      Nonempty (V.IwahoriLevelModel T E₀ K ψ v c)
def ConstituentRepIwahoriLevel : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (I : Inf k B N) (T : Tower C I) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), Hyp k E₀ B N C S → T.Full E₀ → (∃ X : Pack T E₀ l, V.PIw X) → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
  (∃ K', T.sm K' ∧ K' ≤ K) →
  ConstU P → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → HasMultiplicityOneRegular P → HasGenericSplitParameters N P →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    (∀ (w : Pl k) (ψ : Spl B N w) (K' : Subgroup (UnitarySimilitudeGroupType B C)) (_ : Model T E₀ K' ψ) (v : Over k w), T.sm K' → K' ≤ K →
      SplitE E₀ w → GoodAt E₀ K' ψ → (l : Zb) ∉ v.P →
      ∀ a y α c (z : ℂ), IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c →
        rt _ c y = z • y → HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i)))) ∧
    ∀ (w : Pl k) (ψ : Spl B N w) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (y : UnitarySimilitudeGroupType B C → ℂ) (u : ℕ → Bool → ℂ), SplitE E₀ w →
      V.IsIwahoriLevelAt E₀ K ψ → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → Nonempty (V.IwahoriLevelModel T E₀ K ψ v c) → (l : Zb) ∉ v.P →
      y ∈ P ⊓ subgroupFixedVectors K (rt _) → y ≠ 0 → (∀ j ≤ N, ∀ b, hk K (rt _) (V.IwahoriHeckeFunction K ψ c j b) y = u j b • y) →
      (∀ j ≤ N, ∀ b, u j b ≠ 0) →
      IwN ι k v.P r (∏ i ∈ Finset.range N, (X * Polynomial.C (u (i + 1) false) - Polynomial.C ((qw w : ℂ) ^ (N - 1 - i) * u i true)))
def ConstituentRepIwahoriLevelOfInputs : Prop := V.IwahoriEichlerShimuraPackage → RDw → (∀ (l : ℕ) [Fact l.Prime], SemisimplificationKilling l ∧ Laws l) → ConstituentRepIwahoriLevel
def UnitaryGaloisRepIwahoriRelation : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
  UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π → UnitarySimilitudeShimura.MultOne C (UnitarySimilitudeShimura.tr1 _) π →
  UnitarySimilitudeShimura.Gen C N (UnitarySimilitudeShimura.tr1 _) π →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (ψ : Spl B N w) (H : Polynomial ℂ), UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasHeckePolynomialAt C (UnitarySimilitudeShimura.tr1 _) π ψ H →
      (l : Zb) ∉ v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r H) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (ψ : Spl B N w) (α : Fin N → ℂ), UnitarySimilitudeShimura.SplitE E₀ w → (l : Zb) ∉ v.P →
      HasIwahoriRefinement C (UnitarySimilitudeShimura.tr1 _) π ψ α → IwN ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (ms α))
def UnitaryIwahoriRelationOfInputs : Prop := V.IwahoriEichlerShimuraPackage → ConstituentRepIwahoriLevel → UnitarySimilitudeShimura.HasCoh → ShVarI → RDw → (∀ (l : ℕ) [Fact l.Prime], Laws l) → UnitaryGaloisRepIwahoriRelation
def OddRankIwahoriOfUnitary : Prop := UnitaryGaloisRepIwahoriRelation → NonPolarizableAndCovers.IwahoriRefinements → RefinementsAsMultisets → IwahoriRelationWeightZeroOddRank
end EichlerShimuraIwahori.J
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriLevelSubgroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ} {E₀ : Fld}
  {hF : ReducedNormProperties N k B} {hN : Odd N} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {χ : AdelicCentre₂ C →* ℂˣ}
  {lam : U1 C →* ℂˣ}

theorem iwahori_level_properties (D : UnitarySimilitudeShimura.Ex.Dat hF hN π χ lam) {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1)
    {w : Pl k} (hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1) (ψ : Spl B N w) {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hI : IsInc ψ a) (ha : Continuous a) (hcw : Continuous (cwG (C := C) ψ))
    (hcomm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) {f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ} (hf : f ∈ π) (f0 : f ≠ 0)
    (hK : ∀ u ∈ J.IwahoriPreimage C ψ, act (tr1 _) u f = f) :
    ∃ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeGroupType B C)) ∧ V.IsIwahoriLevelAt E₀ K ψ ∧
      ExtendedForm hF hN χ f ∈ subgroupFixedVectors K (rt _) := by
  obtain ⟨-, h0 | ⟨V, hVo, hVc, hfix⟩⟩ := form_left_invariant_and_smooth (D.hπ.1 hf)
  · exact absurd h0 f0
  set T := (OppositeSimilitudeUnits C E₀ w).topologicalClosure with hT
  set K₄ := mulCentralLevel (UnitarySimilitudeShimura.Ex.lev hF hN V M) T with hK₄
  have pa : ∀ g, cwG ψ (a g) = g := fun g => (hI g).2
  let K := HeckeEigenvectors.lev (cwG ψ) a pa hcomm (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) K₄
  have o₄ : IsOpen (K₄ : Set (UnitarySimilitudeGroupType B C)) := isOpen_mulCentralLevel (UnitarySimilitudeShimura.Ex.lev_open hF hN hVo hM) _
  have c₄ : IsCompact (K₄ : Set (UnitarySimilitudeGroupType B C)) := isCompact_mulCentralLevel (UnitarySimilitudeShimura.Ex.lev_cpt hF hN hVo hVc hM) (isCompact_closure_oppositeSimilitudeUnits w)
  have hc3 : ∀ {δ : UnitarySimilitudeGroupType B C}, cwG ψ δ = 1 → δ ∈ K₄ → δ ∈ K := fun {δ} h1 h2 => by
    refine HeckeEigenvectors.mem_lev.2 ⟨by rw [h1]; exact one_mem _, ?_⟩
    rw [h1, map_one, inv_one, one_mul]
    exact h2
  refine ⟨K, HeckeEigenvectors.lev_open hcw ha IwahoriSubgroupCompactOpen.isOpen_iwahoriSubgroupGL o₄, HeckeEigenvectors.lev_cpt hcw ha IwahoriSubgroupCompactOpen.isCompact_iwahoriSubgroupGL c₄,
    ⟨fun δ hδ => ?_, fun δ hx h1 h2 h3 => ?_, fun b δ hb hz => ?_⟩, ?_⟩
  · have := (HeckeEigenvectors.mem_lev.1 hδ).1
    exact ⟨this.1.1, this.2⟩
  · have e : a (cwG ψ δ) = δ := LocalHeckeLift.isLocalAtPlace_ext ψ (hI _).1 hx (hI _).2
    refine HeckeEigenvectors.mem_lev.2 ⟨⟨⟨h1, ?_⟩, h3⟩, ?_⟩
    · rw [← map_inv]; exact h2
    · rw [e, inv_mul_cancel]; exact one_mem _
  · obtain ⟨z, hz1, hz2⟩ := hz
    obtain ⟨y, e1, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
    have hy : y ∈ OppositeSimilitudeUnits C E₀ w := ⟨b, hb, by rw [e1]; exact hz2⟩
    have h1 : cwG ψ (iZ y) = 1 := by
      refine Units.ext ?_
      change ψ (pr B w (((iZ (B := B) y).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val)) = 1
      rw [hz1, localComponent_tmul, hz2, if_neg (opp_self w)]
      change ψ 1 = 1
      exact map_one ψ
    exact hc3 h1 ⟨y, subset_closure hy, by simp [one_mem]⟩
  · refine HeckeEigenvectors.fix_lev (fun g hg => ?_) (Hk.mem_subgroupFixedVectors₂.2 fun b hb => ?_)
    · obtain ⟨u, hu, e⟩ := (hI g).1
      have e1 : a g = unitaryToSimilitude₃ u := Subtype.ext e.symm
      have e2 : splitPlaceProjection C ψ u = g := by
        have := (hI g).2
        rw [e1] at this
        exact this
      rw [e1, rt_toGU_Yf D hf, hK u ⟨hu, by rw [e2]; exact hg⟩]
    · obtain ⟨t, ht, hc⟩ := hb
      have hb' : b = ((iZ t)⁻¹ * b) * iZ t := by
        rw [mul_assoc, ← iZ_mul_comm, ← mul_assoc]; simp
      funext x
      rw [rightTranslation_apply_eq, hb', ← mul_assoc, Yf_mul_iZ_eq_char_mul D hf, chi_closure hM hW hY t ht, Units.val_one, one_mul]
      have := Hk.mem_subgroupFixedVectors₂.1 (Yf_mem_AF D hM hW hf hfix).1 _ hc
      exact congrFun this x

end IwahoriLevelSubgroup
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace GlobalIwahoriHeckeFunctions
open UnitarySimilitudeShimura Hk LocalHeckeLift
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k}
  {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}

theorem map_mem_globalIwahori (Jj : HeckeEigenvectors.IsLocalSection ψ j) {g : GLw w N} (hg : g ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) : j g ∈ EichlerShimuraIwahori.J.IwahoriPreimage C ψ :=
  ⟨Jj.gv g, by rw [Jj.ii]; exact hg⟩

theorem inv_mul_mem_globalIwahori {a g : FiniteAdelicUnitaryGroup₄ B C} (ha : a ∈ LocalUnitarySubgroup₂ B C w) (hg : g ∈ LocalUnitarySubgroup₂ B C w)
    (h : (splitPlaceProjection C ψ a)⁻¹ * splitPlaceProjection C ψ g ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) : a⁻¹ * g ∈ EichlerShimuraIwahori.J.IwahoriPreimage C ψ :=
  ⟨mul_mem (inv_mem ha) hg, by rw [map_mul, map_inv]; exact h⟩

theorem iw_mem_iwg_of_mem_IwG {u : FiniteAdelicUnitaryGroup₄ B C} (h : u ∈ EichlerShimuraIwahori.J.IwahoriPreimage C ψ) : splitPlaceProjection C ψ u ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N := h.2

def IsIwahoriCosetRepresentatives (ψ : Spl B N w) (A : Set (GLw w N)) (J : Finset (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  (∀ a ∈ J, a ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ a ∈ A) ∧ ∀ g ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ g ∈ A → ∃! a, a ∈ J ∧ a⁻¹ * g ∈ EichlerShimuraIwahori.J.IwahoriPreimage C ψ

theorem mk_of (Jj : HeckeEigenvectors.IsLocalSection ψ j) {A : Set (GLw w N)} {J : Finset (FiniteAdelicUnitaryGroup₄ B C)} (hJ : IsIwahoriCosetRepresentatives ψ A J)
    (δ : GLw w N ⧸ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (h : δ.out ∈ A) :
    ∃ b ∈ J, (splitPlaceProjection C ψ b : GLw w N ⧸ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) = δ := by
  obtain ⟨b, ⟨hb, h1⟩, -⟩ := hJ.2 (j δ.out) (Jj.gv _) (by rw [Jj.ii]; exact h)
  refine ⟨b, hb, ?_⟩
  have := iw_mem_iwg_of_mem_IwG h1
  rw [map_mul, map_inv, Jj.ii] at this
  rw [← QuotientGroup.out_eq' δ]
  exact QuotientGroup.eq.2 this

theorem heckeFunction_indicator₂ (Jj : HeckeEigenvectors.IsLocalSection ψ j) {A : Set (GLw w N)}
    (hl : ∀ x ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, ∀ g, x * g ∈ A ↔ g ∈ A) (hr : ∀ x ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, ∀ g, g * x ∈ A ↔ g ∈ A)
    {J : Finset (FiniteAdelicUnitaryGroup₄ B C)} (hJ : IsIwahoriCosetRepresentatives ψ A J) : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (A.indicator 1) := by
  refine ⟨fun x hx g => ⟨?_, ?_⟩, ?_⟩
  · simp only [Set.indicator, hl x hx g, Pi.one_apply]
  · simp only [Set.indicator, hr x hx g, Pi.one_apply]
  · refine ((J.image fun b => (splitPlaceProjection C ψ b : GLw w N ⧸ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N)).finite_toSet).subset fun δ hδ => ?_
    have h : δ.out ∈ A := by
      by_contra h'
      exact hδ (by simp [Set.indicator, h'])
    obtain ⟨b, hb, e⟩ := mk_of Jj hJ δ h
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b, hb, e⟩)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : FiniteAdelicUnitaryGroup₄ B C →* Module.End ℂ V}

theorem sum_representatives_eq_iwahoriHecke (Jj : HeckeEigenvectors.IsLocalSection ψ j) {D : GLw w N → ℤ} (hD : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) D) {A : Set (GLw w N)}
    (hA : ∀ g, D g = if g ∈ A then 1 else 0) {J : Finset (FiniteAdelicUnitaryGroup₄ B C)} (hJ : IsIwahoriCosetRepresentatives ψ A J) {f : V}
    (hf : f ∈ subgroupFixedVectors (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (ρ.comp j)) : ∑ a ∈ J, ρ a f = hk (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (ρ.comp j) D f := by
  have hA' : ∀ δ ∉ sup hD, D δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hD).2 h')
  have hmem : ∀ g, g ∈ A → (g : GLw w N ⧸ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) ∈ sup hD := fun g hg => (mem_sup hD).2 (by
    have := phi_out hD 1 g
    rw [one_mul, one_mul] at this
    rw [this, hA, if_pos hg]; exact one_ne_zero)
  have hout : ∀ δ ∈ sup hD, δ.out ∈ A := fun δ h => by
    by_contra h'
    exact (mem_sup hD).1 h (by rw [hA, if_neg h'])
  rw [hk_apply_eq_sum_of_support_subset D _ hA']
  refine Finset.sum_bij (fun a _ => (splitPlaceProjection C ψ a : GLw w N ⧸ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N)) (fun a ha => hmem _ (hJ.1 a ha).2)
    (fun a ha a' ha' e => ?_) (fun δ hδ => ?_) (fun a ha => ?_)
  · have h1 := QuotientGroup.eq.1 e
    obtain ⟨b, -, hb⟩ := hJ.2 a' (hJ.1 a' ha').1 (hJ.1 a' ha').2
    rw [hb a ⟨ha, inv_mul_mem_globalIwahori (hJ.1 a ha).1 (hJ.1 a' ha').1 h1⟩, hb a' ⟨ha', by
      rw [inv_mul_cancel]; exact ⟨one_mem _, by rw [map_one]; exact one_mem (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N)⟩⟩]
  · obtain ⟨a, ha, e⟩ := mk_of Jj hJ δ (hout δ hδ)
    exact ⟨a, ha, e⟩
  · obtain ⟨c, hc, e⟩ := HeckeEigenvectors.out_mk (K := IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (splitPlaceProjection C ψ a)
    have h1 : D (splitPlaceProjection C ψ a : GLw w N ⧸ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N).out = 1 := by
      rw [e, (hD.1 c hc _).2, hA, if_pos (hJ.1 a ha).2]
    rw [h1, one_smul, e]
    change _ = ρ (j (splitPlaceProjection C ψ a * c)) f
    rw [map_mul, HeckeEigenvectors.IsLocalSection.localSection_localComponent Jj (hJ.1 a ha).1, map_mul, Module.End.mul_apply]
    congr 1
    exact (mem_subgroupFixedVectors₂.1 hf c hc).symm
end

end GlobalIwahoriHeckeFunctions
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriDominantCocharacters
open UnitarySimilitudeShimura Hk LocalHeckeLift UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {E₀ : Fld}
  {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}

def tailNegOneExponents (N m : ℕ) : Fin N → ℤ := fun i => if (i : ℕ) < m then 0 else -1

theorem antitone_tailNegOneExponents (N m : ℕ) : Antitone (tailNegOneExponents N m) := by
  intro i i' h
  simp only [tailNegOneExponents]
  have h' : (i : ℕ) ≤ i' := h
  split_ifs with h1 h2 h2 <;> omega

theorem iwahoriDoubleCoset_tailNegOneExponents (m : ℕ) : EichlerShimuraIwahori.J.IwT w N (tailNegOneExponents N m) = V.IwahoriDoubleCoset₂ w N m := by
  ext g
  simp only [EichlerShimuraIwahori.J.IwT, V.IwahoriDoubleCoset₂, Set.mem_ofPred_eq]
  have e : ∀ ϖ : Ew k w, (Matrix.diagonal fun i : Fin N => ϖ ^ tailNegOneExponents N m i) =
      Matrix.diagonal fun i : Fin N => if (i : ℕ) < m then 1 else ϖ⁻¹ := fun ϖ => by
    congr 1; funext i; simp only [tailNegOneExponents]; split_ifs <;> simp
  simp only [e]

theorem mul_mem_iwahoriDoubleCoset_left (m : ℕ) {x : GLw w N} (hx : x ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (g : GLw w N) :
    x * g ∈ V.IwahoriDoubleCoset₂ w N m ↔ g ∈ V.IwahoriDoubleCoset₂ w N m := by
  constructor
  · rintro ⟨a, ha, b, hb, ϖ, hϖ, e⟩
    refine ⟨x⁻¹ * a, mul_mem (inv_mem hx) ha, b, hb, ϖ, hϖ, ?_⟩
    rw [Units.val_mul, mul_assoc, mul_assoc, ← mul_assoc (a : Matrix (Fin N) (Fin N) (Ew k w)), ← e, ← Units.val_mul,
      inv_mul_cancel_left]
  · rintro ⟨a, ha, b, hb, ϖ, hϖ, e⟩
    refine ⟨x * a, mul_mem hx ha, b, hb, ϖ, hϖ, ?_⟩
    rw [Units.val_mul, e, Units.val_mul, mul_assoc, mul_assoc, mul_assoc]

theorem mul_mem_iwahoriDoubleCoset_right (m : ℕ) {x : GLw w N} (hx : x ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (g : GLw w N) :
    g * x ∈ V.IwahoriDoubleCoset₂ w N m ↔ g ∈ V.IwahoriDoubleCoset₂ w N m := by
  constructor
  · rintro ⟨a, ha, b, hb, ϖ, hϖ, e⟩
    refine ⟨a, ha, b * x⁻¹, mul_mem hb (inv_mem hx), ϖ, hϖ, ?_⟩
    rw [Units.val_mul, ← mul_assoc, ← e, ← Units.val_mul, mul_inv_cancel_right]
  · rintro ⟨a, ha, b, hb, ϖ, hϖ, e⟩
    refine ⟨a, ha, b * x, mul_mem hb hx, ϖ, hϖ, ?_⟩
    rw [Units.val_mul, e, Units.val_mul, mul_assoc]

theorem sp_iwahori_of_iwAt {K : Subgroup (UnitarySimilitudeGroupType B C)} {a : GLw w N →* UnitarySimilitudeGroupType B C} (hK : V.IsIwahoriLevelAt E₀ K ψ) (hI : IsInc ψ a)
    (hc : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) : Sp (cwG ψ) a K (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) where
  pa g := (hI g).2
  comm := hc
  aK g hg := by
    refine hK.2.1 _ (hI g).1 ?_ ?_ ?_
    · rw [← splitComponentGL_val, (hI g).2]; exact hg.1.1
    · rw [← splitComponentGL_val, map_inv, (hI g).2]; exact hg.1.2
    · rw [← splitComponentGL_val, (hI g).2]; exact hg.2
  pK δ hδ := ⟨⟨(hK.1 δ hδ).1, by rw [← map_inv, splitComponentGL_val]; exact (hK.1 _ (inv_mem hδ)).1⟩, (hK.1 δ hδ).2⟩

end IwahoriDominantCocharacters
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField Matrix Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriFiniteCosets
open UnitarySimilitudeShimura Hk LocalHeckeLift

theorem fin_cos {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) {S : Set G} (hS : IsCompact S) : {δ : G ⧸ H | δ.out ∈ S}.Finite := by
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun s : S => (s : G) • (H : Set G)) (fun s => hH.smul _)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Set.mem_smul_set.2 ⟨1, H.one_mem, mul_one x⟩⟩)
  refine ((t.image fun s : S => ((s : G) : G ⧸ H)).finite_toSet).subset fun δ hδ => ?_
  obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.1 (ht hδ)
  obtain ⟨h, hh, e⟩ := Set.mem_smul_set.1 hmem
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, ?_⟩)
  rw [← QuotientGroup.out_eq' δ, ← e]
  exact QuotientGroup.eq.2 (by rw [smul_eq_mul, inv_mul_cancel_left]; exact hh)

variable {E : Fld} [NumberField E] {w : Pl E} {N : ℕ}

theorem inv_diag {d : GLw w N} {u : Fin N → Ew E w} (hu : ∀ i, u i ≠ 0) (h : d.val = Matrix.diagonal u) :
    (d⁻¹).val = Matrix.diagonal u⁻¹ := by
  have h1 : Matrix.diagonal u * Matrix.diagonal u⁻¹ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp [hu i]
  calc (d⁻¹).val = (d⁻¹).val * (Matrix.diagonal u * Matrix.diagonal u⁻¹) := by rw [h1, mul_one]
    _ = ((d⁻¹).val * d.val) * Matrix.diagonal u⁻¹ := by rw [h, mul_assoc]
    _ = Matrix.diagonal u⁻¹ := by rw [Units.inv_mul, one_mul]

theorem diag_mem {d : GLw w N} {u : Fin N → Ew E w} (hu : ∀ i, Valued.v (u i) = 1)
    (h : d.val = Matrix.diagonal u) : d ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by have := hu i; rw [h0, map_zero] at this; exact zero_ne_one this
  have hi := inv_diag hu0 h
  have hint : ∀ v : Fin N → Ew E w, (∀ i, Valued.v (v i) = 1) → ∀ i j, Valued.v (Matrix.diagonal v i j) ≤ 1 :=
    fun v hv i j => by
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, hv]
      · rw [Matrix.diagonal_apply_ne _ hij, map_zero]; exact zero_le
  refine (IwahoriSubgroupCompactOpen.mem_iwahoriSubgroupGL _).2 ⟨⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [h]; exact hint u hu
  · rw [hi]; exact hint u⁻¹ fun i => by rw [Pi.inv_apply, map_inv₀, hu]; exact inv_one
  · rw [h, Matrix.diagonal_apply_ne _ (ne_of_gt hij), map_zero]; exact zero_lt_one

end IwahoriFiniteCosets
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField Matrix Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriDoubleCosetHeckeFunction
open UnitarySimilitudeShimura Hk LocalHeckeLift

variable {E : Fld} [NumberField E] {w : Pl E} {N : ℕ}

theorem val_conj {a b g : GLw w N} {D : Matrix (Fin N) (Fin N) (Ew E w)} (e : g.val = a.val * D * b.val) :
    (a⁻¹ * g * b⁻¹).val = D := by
  rw [Units.val_mul, Units.val_mul, e]
  simp only [← mul_assoc, Units.inv_mul, one_mul]
  rw [mul_assoc, Units.mul_inv, mul_one]

theorem iwahoriDoubleCoset_cover (m : ℕ) {g₀ : GLw w N} (h₀ : g₀ ∈ V.IwahoriDoubleCoset₂ w N m) : ∃ t₀ : GLw w N, V.IwahoriDoubleCoset₂ w N m ⊆
    (fun p : GLw w N × GLw w N => p.1 * t₀ * p.2) '' ((IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N : Set (GLw w N)) ×ˢ
      (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N : Set (GLw w N))) := by
  obtain ⟨a₀, -, b₀, -, ϖ₀, hϖ₀, e₀⟩ := h₀
  refine ⟨a₀⁻¹ * g₀ * b₀⁻¹, fun g hg => ?_⟩
  obtain ⟨a, ha, b, hb, ϖ, hϖ, e⟩ := hg
  set t₀ := a₀⁻¹ * g₀ * b₀⁻¹
  have ht₀ := val_conj e₀
  have hϖ0 : ∀ x : Ew E w, Valued.v x = WithZero.exp (-1 : ℤ) → x ≠ 0 := fun x hx h0 => by
    rw [h0, map_zero] at hx; exact WithZero.zero_ne_coe hx
  have hne : ∀ i : Fin N, (if i.val < m then (1 : Ew E w) else ϖ₀⁻¹) ≠ 0 := fun i => by
    split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero (hϖ0 _ hϖ₀)
  have hti := IwahoriFiniteCosets.inv_diag hne ht₀
  set d := a⁻¹ * g * b⁻¹ * t₀⁻¹
  have hd : d.val = Matrix.diagonal fun i : Fin N =>
      (if i.val < m then (1 : Ew E w) else ϖ⁻¹) * (if i.val < m then (1 : Ew E w) else ϖ₀⁻¹)⁻¹ := by
    rw [Units.val_mul, val_conj e, hti, Matrix.diagonal_mul_diagonal]; rfl
  have hdm : d ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N := IwahoriFiniteCosets.diag_mem (fun i => by
    split_ifs
    · simp
    · rw [map_mul, map_inv₀, map_inv₀, map_inv₀, hϖ, hϖ₀, inv_inv, inv_mul_cancel₀]
      exact WithZero.coe_ne_zero) hd
  refine ⟨(a * d, b), ⟨(IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N).mul_mem ha hdm, hb⟩, ?_⟩
  simp only [d]
  group

theorem hFn_indicator_IwD [IsCMField E] (m : ℕ) : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) ((V.IwahoriDoubleCoset₂ w N m).indicator 1) := by
  refine ⟨fun x hx g => ⟨?_, ?_⟩, ?_⟩
  · simp only [Set.indicator, IwahoriDominantCocharacters.mul_mem_iwahoriDoubleCoset_left m hx g, Pi.one_apply]
  · simp only [Set.indicator, IwahoriDominantCocharacters.mul_mem_iwahoriDoubleCoset_right m hx g, Pi.one_apply]
  · by_cases hn : (V.IwahoriDoubleCoset₂ w N m).Nonempty
    · obtain ⟨g₀, h₀⟩ := hn
      obtain ⟨t₀, ht₀⟩ := iwahoriDoubleCoset_cover m h₀
      have hS : IsCompact ((fun p : GLw w N × GLw w N => p.1 * t₀ * p.2) ''
          ((IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N : Set (GLw w N)) ×ˢ (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N : Set (GLw w N)))) :=
        (IwahoriSubgroupCompactOpen.isCompact_iwahoriSubgroupGL.prod IwahoriSubgroupCompactOpen.isCompact_iwahoriSubgroupGL).image
          ((continuous_fst.mul continuous_const).mul continuous_snd)
      refine (IwahoriFiniteCosets.fin_cos _ IwahoriSubgroupCompactOpen.isOpen_iwahoriSubgroupGL hS).subset fun δ hδ => ht₀ ?_
      by_contra h
      exact hδ (by simp [Set.indicator, h])
    · rw [Set.not_nonempty_iff_eq_empty] at hn
      simp [hn]

theorem heckeFunction_mul_central_inv {Γ : Type} [Group Γ] {K : Subgroup Γ} {φ : Γ → ℤ} (hφ : HFn K φ) {c : Γ}
    (hc : ∀ g, c * g = g * c) : HFn K fun δ => φ (δ * c⁻¹) := by
  have hc' : ∀ g, c⁻¹ * g = g * c⁻¹ := fun g => by
    have := hc g
    calc c⁻¹ * g = c⁻¹ * (g * c) * c⁻¹ := by group
      _ = c⁻¹ * (c * g) * c⁻¹ := by rw [this]
      _ = g * c⁻¹ := by group
  refine ⟨fun a ha g => ⟨by simp only [mul_assoc, (hφ.1 a ha _).1], ?_⟩, ?_⟩
  · simp only
    rw [mul_assoc, ← hc' a, ← mul_assoc, (hφ.1 a ha _).2]
  · refine (hφ.2.image fun δ => c • δ).subset fun δ hδ => ⟨c⁻¹ • δ, ?_, smul_inv_smul c δ⟩
    simp only [Set.mem_ofPred_eq] at hδ ⊢
    rw [smul_out, ← one_mul (QuotientGroup.mk _ : Γ ⧸ K).out, phi_out hφ, one_mul, hc']
    exact hδ

end IwahoriDoubleCosetHeckeFunction
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField Matrix Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriHeckeIntertwiningRestriction
open UnitarySimilitudeShimura Hk LocalHeckeLift

section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {E₀ : Fld} {ψ : Spl B N w}

theorem hFn_UF_of_central {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : V.IsIwahoriLevelAt E₀ K ψ) {a : GLw w N →* UnitarySimilitudeGroupType B C} (hI : IsInc ψ a)
    (hc : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) {c : UnitarySimilitudeGroupType B C} (hcc : ∀ g, c * g = g * c) (j : ℕ) (b : Bool) :
    HFn K (V.IwahoriHeckeFunction K ψ c j b) := by
  have S := IwahoriDominantCocharacters.sp_iwahori_of_iwAt hK hI hc
  have h0 : HFn K (V.IwahoriHeckeFunction K ψ c j false) := by
    have e0 : V.IwahoriHeckeFunction K ψ c j false = upW K ψ ((V.IwahoriDoubleCoset₂ w N j).indicator 1) := by funext δ; simp [V.IwahoriHeckeFunction]
    rw [e0, localLift_eq_lift hI]; exact S.heckeFunction_lift (IwahoriDoubleCosetHeckeFunction.hFn_indicator_IwD j)
  cases b
  · exact h0
  · have e1 : V.IwahoriHeckeFunction K ψ c j true = fun δ => V.IwahoriHeckeFunction K ψ c j false (δ * c⁻¹) := by funext δ; simp [V.IwahoriHeckeFunction]
    rw [e1]; exact IwahoriDoubleCosetHeckeFunction.heckeFunction_mul_central_inv h0 hcc
end

section
variable {l : ℕ} [Fact l.Prime] {V₀ : Type} [AddCommGroup V₀] [Module ℚ_[l] V₀] {W₀ : Submodule ℚ_[l] V₀}

def IsRestrictionOfEnd (AW : Module.End ℚ_[l] W₀) (A : Module.End ℚ_[l] V₀) : Prop := ∀ x : W₀, (AW x : V₀) = A x

theorem IsRestrictionOfEnd.mul {AW BW : Module.End ℚ_[l] W₀} {A B' : Module.End ℚ_[l] V₀} (h : IsRestrictionOfEnd AW A) (h' : IsRestrictionOfEnd BW B') :
    IsRestrictionOfEnd (AW * BW) (A * B') := fun x => by rw [Module.End.mul_apply, h, h']; rfl

theorem IsRestrictionOfEnd.sub {AW BW : Module.End ℚ_[l] W₀} {A B' : Module.End ℚ_[l] V₀} (h : IsRestrictionOfEnd AW A) (h' : IsRestrictionOfEnd BW B') :
    IsRestrictionOfEnd (AW - BW) (A - B') := fun x => by simp [h x, h' x]

theorem IsRestrictionOfEnd.smul {AW : Module.End ℚ_[l] W₀} {A : Module.End ℚ_[l] V₀} (h : IsRestrictionOfEnd AW A) (c : ℚ_[l]) :
    IsRestrictionOfEnd (c • AW) (c • A) := fun x => by simp [h x]

theorem IsRestrictionOfEnd.one : IsRestrictionOfEnd (1 : Module.End ℚ_[l] W₀) (1 : Module.End ℚ_[l] V₀) := fun _ => rfl

theorem IsRestrictionOfEnd.pow {AW : Module.End ℚ_[l] W₀} {A : Module.End ℚ_[l] V₀} (h : IsRestrictionOfEnd AW A) (n : ℕ) : IsRestrictionOfEnd (AW ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using IsRestrictionOfEnd.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem IsRestrictionOfEnd.prod {fW : ℕ → Module.End ℚ_[l] W₀} {f : ℕ → Module.End ℚ_[l] V₀} (h : ∀ i, IsRestrictionOfEnd (fW i) (f i))
    (s : List ℕ) : IsRestrictionOfEnd ((s.map fW).prod) ((s.map f).prod) := by
  induction s with
  | nil => simpa using IsRestrictionOfEnd.one
  | cons a s ih => simp only [List.map_cons, List.prod_cons]; exact (h a).mul ih

theorem IsRestrictionOfEnd.aeval {AW : Module.End ℚ_[l] W₀} {A : Module.End ℚ_[l] V₀} (h : IsRestrictionOfEnd AW A) (Q : ℚ_[l][X]) :
    IsRestrictionOfEnd (aeval AW Q) (aeval A Q) := by
  induction Q using Polynomial.induction_on with
  | C a => intro x; simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => intro x; simp [hp x, hq x]
  | monomial n a ih =>
    have e1 : ∀ {M : Type} [AddCommGroup M] [Module ℚ_[l] M] (T : Module.End ℚ_[l] M),
        Polynomial.aeval T (C a * X ^ (n + 1)) = Polynomial.aeval T (C a * X ^ n) * T := fun T => by
      rw [pow_succ, ← mul_assoc, map_mul _ (C a * X ^ n), aeval_X]
    rw [e1, e1]; exact ih.mul h

theorem restricted_operator_eq_zero_of_kilO (N q : ℕ) {uW : ℕ → Bool → Module.End ℚ_[l] W₀} {u : ℕ → Bool → Module.End ℚ_[l] V₀}
    (hu : ∀ j b, IsRestrictionOfEnd (uW j b) (u j b)) {gW : Module.End ℚ_[l] W₀} {g : Module.End ℚ_[l] V₀} (hg : IsRestrictionOfEnd gW g) {B' : ℕ}
    (h : V.KillsOrdinaryPart W₀ (V.ProdUOperators N u) (V.eichlerShimuraOperator N q u g ^ B')) :
    ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ i < Q.natDegree, ‖Q.coeff i‖ < 1) ∧
      V.eichlerShimuraOperator N q uW gW ^ B' * aeval (V.ProdUOperators N uW) Q = 0 := by
  obtain ⟨Q, hQ, hQc, hK⟩ := h
  refine ⟨Q, hQ, hQc, LinearMap.ext fun x => Subtype.ext ?_⟩
  have hE : IsRestrictionOfEnd (V.eichlerShimuraOperator N q uW gW) (V.eichlerShimuraOperator N q u g) :=
    IsRestrictionOfEnd.prod (fun i => ((hu _ _).mul hg).sub ((hu _ _).smul _)) _
  have hA : IsRestrictionOfEnd (V.ProdUOperators N uW) (V.ProdUOperators N u) := IsRestrictionOfEnd.prod (fun j => (hu _ _).mul (hu _ _)) _
  rw [Module.End.mul_apply, (hE.pow B') _, (hA.aeval Q) x]
  exact hK x x.2
end

end IwahoriHeckeIntertwiningRestriction
end EichlerShimuraIwahori
end
end
section
open scoped Classical TensorProduct
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace CongruenceOperatorEigenvalues
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk

section
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem list_eig {G : Module.End L M} {β : L} (A B' : ℕ → Module.End L M) (c : ℕ → L)
    (hA : ∀ i, A i * G = G * A i) (hB : ∀ i, B' i * G = G * B' i) (s : List ℕ) {z : M} (hz : G z = β • z) :
    (s.map fun i => A i * G - c i • B' i).prod z = (s.map fun i => β • A i - c i • B' i).prod z ∧
      G ((s.map fun i => β • A i - c i • B' i).prod z) = β • (s.map fun i => β • A i - c i • B' i).prod z := by
  induction s with
  | nil => simp [hz]
  | cons a s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih1]
    set w := (s.map fun i => β • A i - c i • B' i).prod z
    refine ⟨by simp [ih2], ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
    rw [← Module.End.mul_apply G (A a), ← hA, Module.End.mul_apply, ih2, ← Module.End.mul_apply G (B' a), ← hB,
      Module.End.mul_apply, ih2, map_smul, map_smul, smul_sub, smul_comm β (c a) ((B' a) w)]

theorem pow_eig {G T T' : Module.End L M} {β : L} (h : ∀ z, G z = β • z → T z = T' z ∧ G (T' z) = β • T' z)
    (n : ℕ) {z : M} (hz : G z = β • z) : (T ^ n) z = (T' ^ n) z ∧ G ((T' ^ n) z) = β • (T' ^ n) z := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih.1]
    exact ⟨(h _ ih.2).1, (h _ ih.2).2⟩
end

section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {l : ℕ} [Fact l.Prime] {L V₀ : Type} [Field L] [Algebra ℚ_[l] L]
  [AddCommGroup V₀] [Module ℚ_[l] V₀] {R₀ : Γ →* Module.End ℚ_[l] V₀}

def uGen (Uh : ℕ → Bool → LevelHeckeFunctions K) (j : ℕ) (b : Bool) : RR K L := FreeAlgebra.ι L (Uh j b)

def scalarEichlerShimuraOperator (Uh : ℕ → Bool → LevelHeckeFunctions K) (N q : ℕ) (β : L) : RR K L :=
  ((List.range N).map fun i => β • uGen Uh (i + 1) false - ((q : L) ^ (N - 1 - i)) • uGen Uh i true).prod

def heckeUProduct (Uh : ℕ → Bool → LevelHeckeFunctions K) (N : ℕ) : RR K L :=
  ((List.range (N + 1)).map fun j => uGen (L := L) Uh j false * uGen Uh j true).prod

theorem act_scalarEichlerShimura_eq_zero_of_eigenvector (Uh : ℕ → Bool → LevelHeckeFunctions K) (N q : ℕ) {g : Module.End ℚ_[l] V₀} (hg : CommutesWithGroup R₀ g) {B' : ℕ} {Q : ℚ_[l][X]}
    (h0 : V.eichlerShimuraOperator N q (fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b)) (galoisRestrictFixedVectors K hg) ^ B' *
      aeval (V.ProdUOperators N fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b)) Q = 0)
    {β : L} {x : L ⊗[ℚ_[l]] subgroupFixedVectors K R₀} (hx : galoisRestrictFixedVectorsBaseChange L K hg x = β • x) :
    act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β ^ B' * aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L))) x = 0 := by
  set Φ := Module.End.baseChangeHom ℚ_[l] L (subgroupFixedVectors K R₀)
  have hΦ := congrArg Φ h0
  rw [map_zero, map_mul, map_pow, ← Polynomial.aeval_algHom_apply] at hΦ
  have eE : Φ (V.eichlerShimuraOperator N q (fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b)) (galoisRestrictFixedVectors K hg)) =
      ((List.range N).map fun i => genV L R₀ (Uh (i + 1) false) * galoisRestrictFixedVectorsBaseChange L K hg -
        ((q : L) ^ (N - 1 - i)) • genV L R₀ (Uh i true)).prod := by
    simp only [V.eichlerShimuraOperator, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, map_sub, map_mul, map_smul, ← algebraMap_smul L, map_pow, map_natCast]
    rfl
  have eU : Φ (V.ProdUOperators N fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b)) = act (genV L R₀) (heckeUProduct Uh N) := by
    simp only [V.ProdUOperators, heckeUProduct, uGen, UnitarySimilitudeShimura.D.act, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_mul, FreeAlgebra.lift_ι_apply]
    rfl
  have eS : act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β) = ((List.range N).map fun i => β • genV L R₀ (Uh (i + 1) false) -
        ((q : L) ^ (N - 1 - i)) • genV L R₀ (Uh i true)).prod := by
    simp only [scalarEichlerShimuraOperator, uGen, UnitarySimilitudeShimura.D.act, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, map_sub, map_smul, FreeAlgebra.lift_ι_apply]
  rw [eE, eU] at hΦ
  have eZ : act (genV L R₀) (aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L))) =
      aeval (act (genV L R₀) (heckeUProduct Uh N)) Q := by
    rw [UnitarySimilitudeShimura.D.act, ← Polynomial.aeval_algHom_apply, ← UnitarySimilitudeShimura.D.act, Polynomial.aeval_map_algebraMap]
  have hy : galoisRestrictFixedVectorsBaseChange L K hg (act (genV L R₀) (aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L))) x) =
      β • act (genV L R₀) (aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L))) x := by
    have hc := act_comm (fun g' => gen_gal_comm (L := L) hg g') (aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L)))
    rw [← Module.End.mul_apply, ← hc, Module.End.mul_apply, hx, map_smul]
  have hstep : ∀ z, galoisRestrictFixedVectorsBaseChange L K hg z = β • z →
      ((List.range N).map fun i => genV L R₀ (Uh (i + 1) false) * galoisRestrictFixedVectorsBaseChange L K hg -
        ((q : L) ^ (N - 1 - i)) • genV L R₀ (Uh i true)).prod z = act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β) z ∧
      galoisRestrictFixedVectorsBaseChange L K hg (act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β) z) = β • act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β) z := by
    intro z hz
    rw [eS]
    exact list_eig _ _ _ (fun i => gen_gal_comm hg _) (fun i => gen_gal_comm hg _) _ hz
  have hp := (pow_eig hstep B' hy).1
  have eA : act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β ^ B' * aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L))) =
      act (genV L R₀) (scalarEichlerShimuraOperator Uh N q β) ^ B' * act (genV L R₀) (aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] L))) := by
    simp only [UnitarySimilitudeShimura.D.act, map_mul, map_pow]
  rw [eA, Module.End.mul_apply, ← hp, eZ, ← Module.End.mul_apply, hΦ]
  rfl
end

end CongruenceOperatorEigenvalues
end EichlerShimuraIwahori
end
end
