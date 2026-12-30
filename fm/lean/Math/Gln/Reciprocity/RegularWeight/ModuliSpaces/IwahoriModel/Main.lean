import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.ShimuraVarietyStatement
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
theorem iwahoriLevelModel_of [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) (D : TorsionValuationDeterminantData M) (KI : Subgroup (UnitarySimilitudeGroupType B C))
    (v : Over k w) (c : UnitarySimilitudeGroupType B C) (hK : T.sm K) (hG : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ)
    (hLv : IwahoriConjugatesAreLevels K KI) (hCw : LocalComponentSurjective C ψ) (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M)
    (hic : IntCrit) (het : EtOne)
    (h1 : IwahoriBaseExists Z KI v) (h2 : OpEx Z KI v c) (h3 : DegreeFunctionsExist Z KI v D) (h3b : HeckeDegreeMonotone Z KI v c D) (h3c : SubgroupDegreeLeOne D)
    (h4 : DegreeCellsExist Z KI v D) (h5 : HeckeOperatorsCommute₂ Z KI v c) (h6 : TwEx Z KI v c D) (h7 : FrCnt Z KI v c D) :
    Nonempty (EichlerShimuraIwahori.V.IwahoriLevelModel T E₀ KI ψ v c) := by
  have s0 : IsStandardIwahoriSetup E₀ T K KI ψ := ⟨hK, hG, hI, hLv, hCw⟩
  have s : IsStandardIwahoriCentralSetup E₀ T K KI ψ c := ⟨s0, hc⟩
  obtain ⟨b⟩ := h1 s0
  obtain ⟨U, hU⟩ := h2 s b
  obtain ⟨ν, Δ, hΔ, hZΔ⟩ := h3 s0 hic b
  obtain ⟨mono, strict⟩ := h3b s b U ν Δ hU hΔ
  obtain ⟨Cl, card, rounding₂, ext, cl1⟩ := clOf D b Δ (h3c hCw) hΔ
  obtain ⟨Y, lim⟩ := h4 s0 het hic hX hW b ν Δ Cl hΔ hZΔ cl1
  have comm := h5 s b U hU
  obtain ⟨tw, htw⟩ := h6 s b ν _ Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ
  have hfr := h7 s hX hW het b ν _ Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw
  exact ⟨{
    tr := inferInstance
    ν := ν
    Bd := 2 ^ (N - 1)
    S := mkIwahoriSystem b _ Δ U Cl Y mono strict comm card rounding₂ lim ext
    proj := b.proj
    sm := b.sm
    eJ := Equiv.refl _
    eG := Equiv.refl _
    st := fun j => rfl
    K' := b.K'
    smK' := b.smK'
    le := b.le
    nor := b.nor
    π := b.π
    ovπ := b.ovπ
    fin := b.fin
    et := b.et
    ptI := b.ptI
    ptI_gen := b.ptI_gen
    ptI_surj := b.ptI_surj
    ptI_eq := b.ptI_eq
    free := fun p a ha h => T.pt_free K p a hK ((hI a).1 ha).1 h
    hk := hU.1
    tw := tw
    tw_gal := htw.2.1
    twistCondition := htw.2.2.1
    fr := hfr
    ine := htw.2.2.2 }⟩
theorem iwahoriLevelModel_of' [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) (D : TorsionValuationDeterminantData M) (KI : Subgroup (UnitarySimilitudeGroupType B C))
    (v : Over k w) (c : UnitarySimilitudeGroupType B C) (hK : T.sm K) (hG : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ)
    (hLv : IwahoriConjugatesAreLevels K KI) (hCw : LocalComponentSurjective C ψ) (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M)
    (hic : IntCrit) (het : EtOne)
    (h1 : IwahoriBaseExists Z KI v) (h2 : OpEx Z KI v c) (h3 : DegreeFunctionsExist Z KI v D) (hm : SumMono KI c D) (hs : SumStr KI c D)
    (h3c : SubgroupDegreeLeOne D) (h4 : DegreeCellsExist Z KI v D) (h5 : HeckeSumsCommute (E₀ := E₀) (K := K) T KI ψ c) (h6 : TwEx Z KI v c D)
    (h7 : FrCnt Z KI v c D) : Nonempty (EichlerShimuraIwahori.V.IwahoriLevelModel T E₀ KI ψ v c) :=
  iwahoriLevelModel_of Z D KI v c hK hG hI hLv hCw hc hX hW hic het h1 h2 h3 (heckeDegreeMonotone_of_sum_mono_of_strict Z KI v c D hm hs) h3c h4 (comP_of_heckeSumsCommute Z KI v c h5) h6 h7
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
def TrAll : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (v : Over k w), IsTraitValuationRing v
def Parts : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (_ : ∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb) (Z : ITower M)
  (D : TorsionValuationDeterminantData M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C),
  IwahoriBaseExists Z KI v ∧ OpEx Z KI v c ∧ DegreeFunctionsExist Z KI v D ∧ SumMono KI c D ∧ SumStr KI c D ∧ SubgroupDegreeLeOne D ∧ DegreeCellsExist Z KI v D ∧
    HeckeSumsCommute (E₀ := E₀) (K := K) T KI ψ c ∧ TwEx Z KI v c D ∧ FrCnt Z KI v c D
def HullEx : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (w : Pl k) (ψ : Spl B N w)
  (K₁ : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → IsOpen (K₁ : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K₁ : Set (UnitarySimilitudeGroupType B C)) →
  EichlerShimuraIwahori.V.IsIwahoriLevelAt E₀ K₁ ψ → ∃ K₂ : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K₂ : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K₂ : Set (UnitarySimilitudeGroupType B C)) ∧
    GoodAt E₀ K₂ ψ ∧ ∀ δ ∈ K₂, (∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1) → δ ∈ K₁
def IwahoriSubgroupExists : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (w : Pl k) (ψ : Spl B N w)
  (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ →
  ∃ KI : Subgroup (UnitarySimilitudeGroupType B C), IsIwahoriSubgroup K KI ψ ∧ IsOpen (KI : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (KI : Set (UnitarySimilitudeGroupType B C)) ∧
    EichlerShimuraIwahori.V.IsIwahoriLevelAt E₀ KI ψ ∧ IwahoriConjugatesAreLevels K KI
def LocalComponentSurjectiveSplit : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (w : Pl k) (ψ : Spl B N w),
  SplitE E₀ w → LocalComponentSurjective C ψ
theorem shVarI_of (hX : ShVarX) (hIT : IntegralTowerExists) (hic : IntCrit) (het : EtOne) (htr : TrAll) (hp : Parts)
    (hh : HullEx) (hs : IwahoriSubgroupExists) (hcw : LocalComponentSurjectiveSplit) : EichlerShimuraIwahori.J.ShVarI := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hb hu ho h1 hd
  obtain ⟨I, T, hA, hB⟩ := hX k E₀ B N C S hb hu ho h1 hd
  refine ⟨I, T, fun w ψ K₁ hsp hop hco hg => ?_, hB, ?_⟩
  · obtain ⟨K, hK, hsm, hgK, M, -, -, -⟩ := hA w ψ K₁ hsp hop hco hg
    exact ⟨K, hK, hsm, hgK, ⟨M⟩⟩
  · intro w ψ v K₁ c hsp hop hco hiw hc
    obtain ⟨K₂, ho2, hc2, hg2, hsub⟩ := hh k E₀ B N C w ψ K₁ hsp hop hco hiw
    obtain ⟨K, hK2, hsm, hgK, M, ⟨D⟩, hXM, hWM⟩ := hA w ψ K₂ hsp ho2 hc2 hg2
    obtain ⟨KI, hIw, hoI, hcI, hIwAt, hLv⟩ := hs k E₀ B N C w ψ K hsp (T.small_isOpen_isCompact K hsm).1 (T.small_isOpen_isCompact K hsm).2 hgK
    obtain ⟨Z⟩ := hIT k E₀ B N C I T K w ψ M hsm
    haveI : ∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb := fun v => htr k w v
    obtain ⟨p1, p2, p3, p4, p4', p5, p6, p7, p8, p9⟩ := hp k E₀ B N C I T K w ψ M inferInstance Z D KI v c
    refine ⟨KI, fun δ hδ => hsub δ (hK2 ((hIw δ).1 hδ).1) ((hIw δ).1 hδ).2, hoI, hcI, hIwAt,
      iwahoriLevelModel_of' Z D KI v c hsm hgK hIw hLv (hcw k E₀ B N C w ψ hsp) hc hXM hWM hic het p1 p2 p3 p4 p4' p5 p6 p7 p8 p9⟩
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel
namespace IwahoriLevelModel₂
omit [Rank] in
theorem trAll_holds : TrAll := fun _ _ _ v => EtaleCohomologyTheory.Van.trait_OP' v.P
end IwahoriLevelModel₂
end IwahoriModel
end
section
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel.IwahoriModelAssembly

theorem conj_coe {G : Type*} [Group G] (J : Subgroup G) (g : G) :
    ((J.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' (J : Set G) := by
  ext x
  simp only [Subgroup.coe_map, Set.mem_image, Set.mem_preimage, SetLike.mem_coe, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
  · intro h; exact ⟨_, h, by group⟩

theorem iwahoriConjugatesAreLevels_of {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G)
    (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (g : G) :
    IsOpen ((J ⊓ J.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ∧
      IsCompact ((J ⊓ J.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  have hcont : Continuous fun x : G => g⁻¹ * x * g := by fun_prop
  rw [Subgroup.coe_inf, conj_coe]
  exact ⟨ho.inter (ho.preimage hcont), hc.inter_right ((Subgroup.isClosed_of_isOpen J ho).preimage hcont)⟩

end IwahoriModel.IwahoriModelAssembly

namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura IwahoriModel.IwahoriModelAssembly

theorem iwSub_holds : IwahoriSubgroupExists := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C w ψ K hsp ho hc hg
  have hoI := isOpen_iwahoriSubgroup₂ ψ K hg.1 ho
  have hcI := isCompact_iwahoriSubgroup₂ ψ K hg.1 hc
  have hle : ∀ J : Subgroup (UnitarySimilitudeGroupType B C), J ≤ iwG ψ K hg.1 → ∀ a ∈ J, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun J hJ a ha => by
    simpa using ((mem_iwahoriSubgroup ψ).1 (hJ ha)).1
  refine ⟨iwG ψ K hg.1, fun δ => Iff.rfl, hoI, hcI, ?_, ⟨hoI, hcI, 1, hle _ le_rfl⟩, fun g => ?_⟩
  · unfold EichlerShimuraIwahori.V.IsIwahoriLevelAt
    refine ⟨fun δ hδ => ⟨hg.1 δ hδ.1, hδ.2⟩, fun δ hw h1 h2 hl => ⟨hg.2.1 δ hw h1 h2, hl⟩,
      fun a δ ha hz => ⟨hg.2.2 a δ ha hz, fun i j hij => ?_⟩⟩
    rw [localComponent_eq_one_of_isCentralScalar ψ hz, Matrix.one_apply_ne (ne_of_lt hij).symm]
    simp
  · obtain ⟨h1, h2⟩ := iwahoriConjugatesAreLevels_of _ hoI hcI g
    exact ⟨h1, h2, 1, hle _ inf_le_left⟩

end IwahoriModel.IwahoriLevelModel₂
end
end
