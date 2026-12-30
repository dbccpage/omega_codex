import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.ConvexCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.Statement
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.IntegralAdelesLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Purity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace ParahoricSwapConstruction
open IwahoriModel (Rank)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {ν : TraitValuation O} {n : ℕ}

theorem red_map_eq {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) :
    (y.map a ha).red = y.red.map a ha :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem side_false (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : side d i false = d := by
  funext j; simp

theorem side_true (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : side d i true = bump d i := by
  funext j; simp [bump]

theorem side_ne (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) (ε : Bool) (j : InnerVertexIndex ι) (h : j ≠ i) : side d i ε j = d j := by
  simp [h]

theorem side_mem {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (hs : Swb d i) (ε : Bool) : side d i ε ∈ cells ι := by
  cases ε
  · rw [side_false]; exact hs.1
  · rw [side_true]; exact hs.2

theorem blk (hw : WordsAndTubes) (T : Tow v l) {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (hs : Swb d i) (p : T.P)
    (h : ∀ j, j ≠ i → T.dg p j.1 (j.2.val + 1) = d j) : T.Blk p i.1 := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, h11⟩ := hw E ι v l T
  obtain ⟨I, hI, hd, hat, -⟩ := h7 d i hs
  have := (h11 p I hI).2.2 i hat
  exact (this.2 (fun j hj => by rw [h j hj, hd])).1


section
variable (G : GeometricHeckeSystem v l K ν n) {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι}

theorem block_of_mem_parahoric_cell (hw : WordsAndTubes) (hs : Swb d i) (q : G.T.P)
    (hq : ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d) : G.T.Blk q i.1 := by
  have hm := (((G.ParahoricLevels i).lim d hs).mem ((G.ParahoricLevels i).LP.pt q)).1 hq
  refine blk hw G.T hs q fun j hj => ?_
  have := hm ⟨j, hj⟩
  rw [(G.ParahoricLevels i).pt_p, (G.ParahoricLevels i).deg_p, G.deg_eq] at this
  exact this

theorem blkL (hw : WordsAndTubes) (hs : Swb d i) (ε : Bool) (q : G.T.P)
    (hq : (G.L.pt q).red.pt ∈ G.Y (side d i ε)) : G.T.Blk q i.1 := by
  have hm := ((G.lim _ (side_mem hs ε)).mem (G.L.pt q)).1 hq
  refine blk hw G.T hs q fun j hj => ?_
  have := hm j
  rw [G.deg_eq, side_ne _ _ _ _ hj] at this
  exact this

theorem cell_pt (hl : NonOrdinaryLocusTwoCells) (hs : Swb d i) (ε : Bool) (x : G.X.SpecialFibrePoints₂) (hx : x.pt ∈ G.Y (side d i ε)) :
    (x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).pt ∈ (G.ParahoricLevels i).YP d ∧
      (x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).pt ∉ (G.ParahoricLevels i).Z := by
  obtain ⟨y, rfl⟩ := G.L.lift x
  have hm := ((G.lim _ (side_mem hs ε)).mem y).1 hx
  have hY : (y.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).red.pt ∈ (G.ParahoricLevels i).YP d :=
    (((G.ParahoricLevels i).lim d hs).mem _).2 fun j => by rw [(G.ParahoricLevels i).deg_p, hm j.1, side_ne _ _ _ _ j.2]
  rw [← red_map_eq]
  refine ⟨hY, ((hl E ι v l O K ν n G d i hs).1 y hY).2 ?_⟩
  have := hm i
  cases ε
  · left; simpa using this
  · right; simpa using this

end


section
variable (G : GeometricHeckeSystem v l K ν n) (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι)

def rhoP (g : Option {g : UOperatorIndex ι // g ≠ stI i}) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ :=
  Classical.epsilon fun ρ => ((G.ParahoricLevels i).UP g).Red ((G.ParahoricLevels i).YP d : Set _) ((G.ParahoricLevels i).YP d : Set _) ρ

def parahoricTransposeReducedCount (g : Option {g : UOperatorIndex ι // g ≠ stI i}) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ :=
  Classical.epsilon fun ρ => ((G.ParahoricLevels i).UP g).Der ((G.ParahoricLevels i).YP d : Set _) ((G.ParahoricLevels i).YP d : Set _) ρ

def strictCellReducedCount (ε : Bool) : G.X.SpecialFibrePoints₂ → G.X.SpecialFibrePoints₂ →₀ ℤ :=
  Classical.epsilon fun ρ => (G.U (stI i)).Red (G.Y (side d i ε) : Set _) (G.Y (side d i ε) : Set _) ρ

def transportedStrictReducedCount (hl : NonOrdinaryLocusTwoCells) (hs : Swb d i) (ε : Bool) (x : (G.ParahoricLevels i).XP.SpecialFibrePoints₂) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ :=
  if h : x.pt ∈ (G.ParahoricLevels i).YP d ∧ x.pt ∉ (G.ParahoricLevels i).Z then
    (strictCellReducedCount G d i ε ((hl E ι v l O K ν n G d i hs).2.2.2 ε x h.1 h.2).exists.choose).mapDomain
      fun x => x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov
  else 0

variable {G d i}

theorem exP (hw : WordsAndTubes) (hr : ReducedCountsExist) (hs : Swb d i) (g : Option {g : UOperatorIndex ι // g ≠ stI i})
    (hg : g = none ∨ g = some (succOperatorIndex i) ∨ g = some (predOperatorIndex i)) :
    (∃ ρ, ((G.ParahoricLevels i).UP g).Red ((G.ParahoricLevels i).YP d : Set _) ((G.ParahoricLevels i).YP d : Set _) ρ) ∧
      (∃ ρ, ((G.ParahoricLevels i).UP g).Der ((G.ParahoricLevels i).YP d : Set _) ((G.ParahoricLevels i).YP d : Set _) ρ) := by
  have hb := block_of_mem_parahoric_cell G hw hs
  rcases hg with rfl | rfl | rfl
  · obtain ⟨h1, h2, -⟩ := hr E ι v l O K G.T _ (G.ParahoricLevels i).XP (G.ParahoricLevels i).LP i.1 _ _ ((G.ParahoricLevels i).YP d : Set _)
      (G.ParahoricLevels i).rd (G.ParahoricLevels i).cntT hb
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hr E ι v l O K G.T _ (G.ParahoricLevels i).XP (G.ParahoricLevels i).LP i.1 _ _ ((G.ParahoricLevels i).YP d : Set _)
      (G.ParahoricLevels i).rd ((G.ParahoricLevels i).cntU (succOperatorIndex i)) hb
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hr E ι v l O K G.T _ (G.ParahoricLevels i).XP (G.ParahoricLevels i).LP i.1 _ _ ((G.ParahoricLevels i).YP d : Set _)
      (G.ParahoricLevels i).rd ((G.ParahoricLevels i).cntU (predOperatorIndex i)) hb
    exact ⟨h1, h2⟩

theorem rho_spec (hw : WordsAndTubes) (hr : ReducedCountsExist) (hs : Swb d i) (g : Option {g : UOperatorIndex ι // g ≠ stI i})
    (hg : g = none ∨ g = some (succOperatorIndex i) ∨ g = some (predOperatorIndex i)) :
    ((G.ParahoricLevels i).UP g).Red ((G.ParahoricLevels i).YP d : Set _) ((G.ParahoricLevels i).YP d : Set _) (rhoP G d i g) ∧
      ((G.ParahoricLevels i).UP g).Der ((G.ParahoricLevels i).YP d : Set _) ((G.ParahoricLevels i).YP d : Set _) (parahoricTransposeReducedCount G d i g) :=
  ⟨Classical.epsilon_spec (exP hw hr hs g hg).1, Classical.epsilon_spec (exP hw hr hs g hg).2⟩

theorem strictCellReducedCount_spec (hw : WordsAndTubes) (hr : ReducedCountsExist) (hs : Swb d i) (ε : Bool) :
    (G.U (stI i)).Red (G.Y (side d i ε) : Set _) (G.Y (side d i ε) : Set _) (strictCellReducedCount G d i ε) := by
  refine Classical.epsilon_spec ?_
  obtain ⟨h1, -⟩ := hr E ι v l O K G.T _ G.X G.L i.1 _ _ (G.Y (side d i ε) : Set _)
    (G.rd i.1) (G.cnt (stI i)) (blkL G hw hs ε)
  exact h1

theorem transportedStrictReducedCount_eq_mapDomain (hl : NonOrdinaryLocusTwoCells) (hs : Swb d i) (ε : Bool) (x : G.X.SpecialFibrePoints₂) (hx : x.pt ∈ G.Y (side d i ε)) :
    transportedStrictReducedCount G d i hl hs ε (x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) =
      (strictCellReducedCount G d i ε x).mapDomain fun x => x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov := by
  have hp := cell_pt G hl hs ε x hx
  unfold transportedStrictReducedCount
  rw [dif_pos hp]
  have hu := (hl E ι v l O K ν n G d i hs).2.2.2 ε _ hp.1 hp.2
  have hc : hu.exists.choose = x := hu.unique hu.exists.choose_spec ⟨hx, rfl⟩
  rw [hc]

end

section
variable {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι}

theorem deg_le_add_one_of_swappable (hw : WordsAndTubes) (hs : Swb d i) (y : G.X.Pt) (h : ∀ j, j ≠ i → G.Δ.deg j y ≤ d j) :
    G.Δ.deg i y ≤ d i + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hw E ι v l G.T
  obtain ⟨p, rfl⟩ := G.L.surj y
  rw [G.deg_eq]
  exact (h10 p d i hs).1 fun j hj => by have := h j hj; rwa [G.deg_eq] at this

theorem sub_lt_deg_of_swappable (hw : WordsAndTubes) (hs : Swb d i) (y : G.X.Pt) (c : ℝ) (hc : 0 < c)
    (h : ∀ j, j ≠ i → (d j : ℝ) - c < G.Δ.deg j y) : (d i : ℝ) - c < G.Δ.deg i y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hw E ι v l G.T
  obtain ⟨p, rfl⟩ := G.L.surj y
  rw [G.deg_eq]
  exact (h10 p d i hs).2 c hc fun j hj => by have := h j hj; rwa [G.deg_eq] at this

def parahoricSwap (hw : WordsAndTubes) (hr : ReducedCountsExist) (hc : GeometricCommutation) (hl : NonOrdinaryLocusTwoCells) (hz : CountsOnZ) (ho : OrdinaryPartCounts) (ha : ParahoricPolynomialExists)
    (G : GeometricHeckeSystem v l K ν n) (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) (hs : Swb d i) :
    DegreeSwap ν n l G.X G.Δ G.U stI G.Y (clearedRootDifferenceProduct ι l) d i where
  XP := (G.ParahoricLevels i).XP
  qp := (G.ParahoricLevels i).qp
  p := (G.ParahoricLevels i).p
  ΔP := (G.ParahoricLevels i).ΔP
  deg_p := (G.ParahoricLevels i).deg_p
  hi := deg_le_add_one_of_swappable hw hs
  lo := sub_lt_deg_of_swappable hw hs
  UP := (G.ParahoricLevels i).UP
  mono := (G.ParahoricLevels i).mono
  comm := ((hc E ι v l O K ν n G).2 i).1
  p_comm := ((hc E ι v l O K ν n G).2 i).2
  YP := (G.ParahoricLevels i).YP d
  lim := (G.ParahoricLevels i).lim d hs
  Z := (G.ParahoricLevels i).Z
  clZ := (G.ParahoricLevels i).clZ
  Zs := (G.ParahoricLevels i).Zs
  Z_iff := (hl E ι v l O K ν n G d i hs).1
  Z_st := fun g y' y h _ _ => (hl E ι v l O K ν n G d i hs).2.1 g y' y h
  keep := (hl E ι v l O K ν n G d i hs).2.2.1
  Z_loc := (G.ParahoricLevels i).Z_loc d hs
  bij := (hl E ι v l O K ν n G d i hs).2.2.2
  g₁ := succOperatorIndex i
  g₂ := predOperatorIndex i
  ρ := rhoP G d i
  σ := parahoricTransposeReducedCount G d i
  hρ := rho_spec hw hr hs
  c := ((l : ℤ) + 1) ^ 2
  Z_ρ := fun x hx hzx => (hz E ι v l O K ν n G d i hs _ _ (rho_spec hw hr hs) x hx hzx).1
  Z_σ := fun x hx hzx => (hz E ι v l O K ν n G d i hs _ _ (rho_spec hw hr hs) x hx hzx).2
  ρU := strictCellReducedCount G d i
  ρS := transportedStrictReducedCount G d i hl hs
  hρU := strictCellReducedCount_spec hw hr hs
  hρS := transportedStrictReducedCount_eq_mapDomain hl hs
  a := fun _ => 1
  b := fun _ => 1
  rel := fun ε x hx hzx => ho E ι v l O K ν n G d i hs _ _ _ (fun g hg => (rho_spec hw hr hs g hg).1)
    (strictCellReducedCount_spec hw hr hs) (transportedStrictReducedCount_eq_mapDomain hl hs) ε x hx hzx
  QP := Classical.choose (ha ι l i)
  alg := fun _ R _ u t h1 h2 => Classical.choose_spec (ha ι l i) R u t h1 h2

end

end ParahoricSwapConstruction

theorem restAll_of [IwahoriModel.Rank] (hw : WordsAndTubes) (hr : ReducedCountsExist) (hc : GeometricCommutation) (hl : NonOrdinaryLocusTwoCells) (hz : CountsOnZ) (ho : OrdinaryPartCounts)
    (ha : ParahoricPolynomialExists) : RestAll := by
  intro E _ _ ι _ _ v l O K _ _ _ _ ν n G
  obtain ⟨h1, h2, h3, -, -, h6, -, h8, h9, -, -⟩ := hw E ι v l G.T
  exact
    { st_inj := h1
      comm := (hc E ι v l O K ν n G).1
      card := h2
      rounding₂ := fun y d h => by
        obtain ⟨p, rfl⟩ := G.L.surj y
        exact h8 p d fun j => by have := h j; rwa [G.deg_eq] at this
      lo₀ := fun y j => by
        obtain ⟨p, rfl⟩ := G.L.surj y
        rw [G.deg_eq]
        exact h9 p j
      rk_le := h3
      swp := fun d' hd' hne => by
        obtain ⟨d, i, hs, rfl⟩ := h6 d' hd' hne
        refine ⟨d, hs.1, i, rfl, ?_, ⟨ParahoricSwapConstruction.parahoricSwap hw hr hc hl hz ho ha G d i hs⟩⟩
        simp [bump, Finset.sum_add_distrib] }

end UnitaryVanishing

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (HasImagQuadraticSplitAtTwo)
namespace NegativeRealPartHermitian
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
abbrev negRe (A : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := -(A + Aᴴ)
theorem negRe_herm (A : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : (negRe A).IsHermitian := by
  simp [negRe, IsHermitian, conjTranspose_add, add_comm]
theorem pos_of_re {M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hM : M.IsHermitian) (x : Fin Rank.r → ℂ)
    (h : 0 < (star x ⬝ᵥ M *ᵥ x).re) : 0 < star x ⬝ᵥ M *ᵥ x := by
  have := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h, by simpa using this.symm⟩
theorem open_negRe : IsOpen {A : Matrix (Fin Rank.r) (Fin Rank.r) ℂ | (negRe A).PosDef} := by
  rw [isOpen_iff_eventually]
  intro A₀ hA
  have hc : Continuous fun p : Matrix (Fin Rank.r) (Fin Rank.r) ℂ × (Fin Rank.r → ℂ) => (star p.2 ⬝ᵥ (negRe p.1) *ᵥ p.2).re := by
    refine Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd) ?_)
    exact Continuous.matrix_mulVec (((continuous_fst.add continuous_fst.matrix_conjTranspose)).neg) continuous_snd
  have hK : IsCompact (Metric.sphere (0 : Fin Rank.r → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun A x => 0 < (star x ⬝ᵥ (negRe A) *ᵥ x).re) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < (star x ⬝ᵥ (negRe A₀) *ᵥ x).re := (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx0)).1
    exact (hc.tendsto (A₀, x)).eventually (lt_mem_nhds h0)
  filter_upwards [h1] with A hA'
  refine PosDef.of_dotProduct_mulVec_pos (negRe_herm A) fun x hx => pos_of_re (negRe_herm A) x ?_
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 := hA' (((‖x‖ : ℂ)⁻¹) • x) (by
    simp [norm_smul, hr])
  have e : star (((‖x‖ : ℂ)⁻¹) • x) ⬝ᵥ (negRe A) *ᵥ (((‖x‖ : ℂ)⁻¹) • x) =
      (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (negRe A) *ᵥ x) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [smul_eq_mul, ← mul_assoc]
    left
    field_simp
  rw [e, Complex.re_ofReal_mul] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)
def hermitianDomainSet (F : Type) [Field F] [NumberField F] [IsCMField F] : Set (UnitaryCusps.PlacewiseMatrix F) := {ζ | UnitaryCusps.InDom ζ}
theorem isOpen_hermitianDomainSet : IsOpen (hermitianDomainSet F) := by
  have : hermitianDomainSet F = ⋂ w, (fun ζ : UnitaryCusps.PlacewiseMatrix F => ζ w) ⁻¹' {A | (negRe A).PosDef} := by
    ext ζ
    simp [hermitianDomainSet, UnitaryCusps.InDom, negRe]
  rw [this]
  exact isOpen_iInter_of_finite fun w => open_negRe.preimage (continuous_apply w)
theorem convex_hermitianDomainSet : Convex ℝ (hermitianDomainSet F) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ w => ?_
  have e : -((a • x + b • y) w + ((a • x + b • y) w)ᴴ) = ((a : ℂ) • negRe (x w)) + ((b : ℂ) • negRe (y w)) := by
    ext i j
    simp [negRe, conjTranspose_apply]
    ring
  rw [e]
  exact ((hx w).smul (by exact_mod_cast ha)).add ((hy w).smul (by exact_mod_cast hb))
theorem hermitianDomainSet_nonempty : (hermitianDomainSet F).Nonempty := by
  refine ⟨fun _ => -1, fun w => ?_⟩
  have e : -((-1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) + (-1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)ᴴ) = (2 : ℂ) • 1 := by
    rw [conjTranspose_neg, conjTranspose_one, two_smul]
    abel
  rw [e]
  exact PosDef.one.smul (by norm_num)
theorem finrank_mat : Module.finrank ℝ (UnitaryCusps.PlacewiseMatrix F) = 2 * (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, Complex.finrank_real_complex]
  ring
theorem dom_cell (F : Type) [Field F] [NumberField F] [IsCMField F] :
    Nonempty ({ζ : UnitaryCusps.PlacewiseMatrix F // UnitaryCusps.InDom ζ} ≃ₜ (Fin (2 * (Rank.r ^ 2 * Fintype.card (InfinitePlace F))) → ℝ)) := by
  obtain ⟨h⟩ := UniformisedCohomology.convexCell (UnitaryCusps.PlacewiseMatrix F) (hermitianDomainSet F) isOpen_hermitianDomainSet convex_hermitianDomainSet hermitianDomainSet_nonempty
  rw [finrank_mat] at h
  exact ⟨h⟩
theorem star_eq_conj (x : F) : star x = IsCMField.complexConj F x := rfl
theorem star_neg_of_sq {d : ℕ} {δ : F} (h0 : 0 < d) (h : δ ^ 2 = -(d : F)) : star δ = -δ := by
  have hs : (star δ) ^ 2 = -(d : F) := by
    rw [star_eq_conj, ← map_pow, h, map_neg, map_natCast]
  have e : (star δ - δ) * (star δ + δ) = 0 := by
    linear_combination hs - h
  rcases mul_eq_zero.1 e with e | e
  · obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have e1 : φ δ = (starRingEnd ℂ) (φ δ) := by
      have := IsCMField.complexEmbedding_complexConj F φ δ
      rw [← star_eq_conj, sub_eq_zero.1 e] at this
      simpa using this
    have e2 : (φ δ) ^ 2 = -(d : ℂ) := by
      rw [← map_pow, h, map_neg, map_natCast]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ δ = r := ⟨_, (Complex.conj_eq_iff_real.1 e1.symm).choose_spec⟩
    rw [hr] at e2
    have e3 : r ^ 2 = -(d : ℝ) := by exact_mod_cast e2
    have : (0 : ℝ) < d := by exact_mod_cast h0
    nlinarith [sq_nonneg r]
  · exact eq_neg_of_add_eq_zero_left e
theorem exists_add_star_eq_one_and_mul_star_int (h : HasImagQuadraticSplitAtTwo F) : ∃ a : 𝓞 F, (a : F) + star (a : F) = 1 ∧ ∃ m : ℤ, (a : F) * star (a : F) = m := by
  obtain ⟨d, δ, hd, hδ⟩ := h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d + 1 = 4 * m := ⟨(d + 1) / 4, by omega⟩
  have hs := star_neg_of_sq (by omega) hδ
  have hmF : (d : F) + 1 = 4 * m := by exact_mod_cast hm
  have hsa : star ((1 + δ) / 2 : F) = (1 - δ) / 2 := by
    rw [star_eq_conj, map_div₀, map_add, map_one, map_ofNat, ← star_eq_conj, hs]
    ring
  have hq : ((1 + δ) / 2 : F) ^ 2 - (1 + δ) / 2 + m = 0 := by
    linear_combination (1 / 4 : F) * hδ + (-1 / 4 : F) * hmF
  have hi : IsIntegral ℤ ((1 + δ) / 2 : F) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (m : ℤ), by monicity!, ?_⟩
    simpa using hq
  refine ⟨⟨_, hi⟩, ?_, m, ?_⟩
  · show (1 + δ) / 2 + star ((1 + δ) / 2 : F) = 1
    rw [hsa]
    ring
  · show (1 + δ) / 2 * star ((1 + δ) / 2 : F) = ((m : ℤ) : F)
    rw [hsa]
    push_cast
    linear_combination (-1 / 4 : F) * hδ + (1 / 4 : F) * hmF
end NegativeRealPartHermitian
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel
namespace MatrixMoebiusCocycle
def complexMoebiusMap (G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ :=
  (G.toBlocks₁₁ * z + G.toBlocks₁₂) * (G.toBlocks₂₁ * z + G.toBlocks₂₂)⁻¹
def moebiusDenominator (G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ :=
  G.toBlocks₂₁ * z + G.toBlocks₂₂
abbrev stackedBlockRows (N M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ := fromRows N M
theorem mul_rows (G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) :
    G * stackedBlockRows z 1 = stackedBlockRows (G.toBlocks₁₁ * z + G.toBlocks₁₂) (moebiusDenominator G z) := by
  conv_lhs => rw [← fromBlocks_toBlocks G]
  rw [fromBlocks_mul_fromRows]; simp [moebiusDenominator]
theorem form_rows (N M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) :
    (stackedBlockRows N M)ᴴ * UnitaryCusps.Sfm ℂ * stackedBlockRows N M = Nᴴ * M + Mᴴ * N := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, UnitaryCusps.Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]
theorem form_std (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : (stackedBlockRows z 1)ᴴ * UnitaryCusps.Sfm ℂ * stackedBlockRows z 1 = zᴴ + z := by
  rw [form_rows]; simp
theorem rows_mul (N M h : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : stackedBlockRows N M * h = stackedBlockRows (N * h) (M * h) := by
  exact fromRows_mul N M h
open scoped ComplexOrder in
theorem neg_rows (N M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hQ : (-(Nᴴ * M + Mᴴ * N)).PosDef) :
    M.det ≠ 0 ∧ (-(N * M⁻¹ + (N * M⁻¹)ᴴ)).PosDef := by
  have hd : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := hQ.dotProduct_mulVec_pos hv
    rw [neg_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMv, mulVec_zero, zero_add, dotProduct_neg,
      dotProduct_mulVec, ← star_mulVec, hMv, star_zero, zero_dotProduct, neg_zero] at this
    exact lt_irrefl _ this
  refine ⟨hd, ?_⟩
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
  have hinj : Function.Injective (M⁻¹).mulVec := by
    intro a b hab
    have := congrArg (M.mulVec) hab
    simpa only [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] using this
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have e2 : (M⁻¹)ᴴ * (-(Nᴴ * M + Mᴴ * N)) * M⁻¹ =
      -((M⁻¹)ᴴ * Nᴴ * (M * M⁻¹) + ((M⁻¹)ᴴ * Mᴴ) * N * M⁻¹) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [h1, h2, Matrix.mul_one, Matrix.one_mul, ← conjTranspose_mul, add_comm ((N * M⁻¹)ᴴ) (N * M⁻¹)] at e2
  rw [← e2]
  exact hQ.conjTranspose_mul_mul_same hinj
open scoped ComplexOrder in
theorem neg_step (G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (c : ℝ) (hc : 0 < c)
    (hG : Gᴴ * UnitaryCusps.Sfm ℂ * G = (c : ℂ) • UnitaryCusps.Sfm ℂ) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hz : (-(z + zᴴ)).PosDef) :
    (moebiusDenominator G z).det ≠ 0 ∧ (-(complexMoebiusMap G z + (complexMoebiusMap G z)ᴴ)).PosDef := by
  have hW : (G.toBlocks₁₁ * z + G.toBlocks₁₂)ᴴ * moebiusDenominator G z + (moebiusDenominator G z)ᴴ * (G.toBlocks₁₁ * z + G.toBlocks₁₂) =
      (c : ℂ) • (zᴴ + z) := by
    rw [← form_rows, ← mul_rows, ← form_std, conjTranspose_mul]
    calc _ = (stackedBlockRows z 1)ᴴ * (Gᴴ * UnitaryCusps.Sfm ℂ * G) * stackedBlockRows z 1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hG, Matrix.mul_smul, Matrix.smul_mul]
  refine neg_rows _ _ ?_
  rw [hW, ← smul_neg, add_comm]
  exact hz.smul (show (0 : ℂ) < (c : ℂ) by exact_mod_cast hc)
theorem rows_split (N M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hM : M.det ≠ 0) : stackedBlockRows N M = stackedBlockRows (N * M⁻¹) 1 * M := by
  rw [rows_mul, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), Matrix.mul_one, Matrix.one_mul]
theorem moebius_blocks_mul_cocycle (G H : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hH : (moebiusDenominator H z).det ≠ 0) :
    (G * H).toBlocks₁₁ * z + (G * H).toBlocks₁₂ = (G.toBlocks₁₁ * complexMoebiusMap H z + G.toBlocks₁₂) * moebiusDenominator H z ∧
      moebiusDenominator (G * H) z = moebiusDenominator G (complexMoebiusMap H z) * moebiusDenominator H z := by
  have e : (G * H) * stackedBlockRows z 1 = G * (H * stackedBlockRows z 1) := Matrix.mul_assoc _ _ _
  rw [mul_rows, mul_rows, rows_split _ _ hH, ← Matrix.mul_assoc, mul_rows, rows_mul] at e
  exact fromRows_inj e
theorem complexMoebiusMap_mul (G H : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hH : (moebiusDenominator H z).det ≠ 0) :
    complexMoebiusMap (G * H) z = complexMoebiusMap G (complexMoebiusMap H z) := by
  obtain ⟨e1, e2⟩ := moebius_blocks_mul_cocycle G H z hH
  show _ * (moebiusDenominator (G * H) z)⁻¹ = _
  rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (moebiusDenominator H z),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hH), Matrix.one_mul]; rfl
theorem rows_iff (G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (z z' h : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hG : (moebiusDenominator G z).det ≠ 0) :
    stackedBlockRows z' 1 = G * stackedBlockRows z 1 * h ↔ h = (moebiusDenominator G z)⁻¹ ∧ z' = complexMoebiusMap G z := by
  rw [mul_rows, rows_mul]
  constructor
  · intro e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    have hh : h = (moebiusDenominator G z)⁻¹ := (Matrix.inv_eq_right_inv e2.symm).symm
    exact ⟨hh, by rw [e1, hh]; rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG)]; rfl
end MatrixMoebiusCocycle
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
set_option warn.classDefReducibility false
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace HermitianDomainMoebiusAction
open MatrixMoebiusCocycle
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem emb_star (φ : F →+* ℂ) (a : F) : φ (star a) = (starRingEnd ℂ) (φ a) :=
  IsCMField.complexEmbedding_complexConj F φ a
theorem hermitianFormMatrix_map_complex (φ : F →+* ℂ) : (UnitaryLift.EvenFormMatrix Rank.r F).map φ = UnitaryCusps.Sfm ℂ := by
  simp [UnitaryLift.EvenFormMatrix, UnitaryCusps.Sfm, fromBlocks_map]
def fac (γ : GUq F) : ℚ := γ.2.choose
theorem fac_pos (γ : GUq F) : 0 < fac γ := γ.2.choose_spec.1
theorem fac_spec (γ : GUq F) : γ.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.1.val = (fac γ : F) • UnitaryLift.EvenFormMatrix Rank.r F := γ.2.choose_spec.2
theorem emb_sim (γ : GUq F) (w : InfinitePlace F) :
    (γ.1.val.map w.embedding)ᴴ * UnitaryCusps.Sfm ℂ * γ.1.val.map w.embedding = (((fac γ : ℝ)) : ℂ) • UnitaryCusps.Sfm ℂ := by
  rw [← conjTranspose_map _ (fun a => emb_star w.embedding a), ← hermitianFormMatrix_map_complex w.embedding, ← Matrix.map_mul,
    ← Matrix.map_mul, fac_spec]
  ext i j; simp
theorem bot_ne (γ : GUq F) (w : InfinitePlace F) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hz : (-(z + zᴴ)).PosDef) :
    (moebiusDenominator (γ.1.val.map w.embedding) z).det ≠ 0 :=
  (neg_step _ _ (by exact_mod_cast fac_pos γ) (emb_sim γ w) z hz).1
theorem moebiusAction_dom (γ : GUq F) (ζ : HermitianDomain F) : UnitaryCusps.InDom (moebiusAction γ.1.val ζ.1) := fun w =>
  (neg_step _ _ (by exact_mod_cast fac_pos γ) (emb_sim γ w) _ (ζ.2 w)).2
def moebiusDomainMulAction : MulAction (GUq F) (HermitianDomain F) where
  smul γ ζ := ⟨moebiusAction γ.1.val ζ.1, moebiusAction_dom γ ζ⟩
  one_smul ζ := Subtype.ext (by
    funext w
    show complexMoebiusMap ((1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val.map w.embedding) (ζ.1 w) = ζ.1 w
    have h11 : toBlocks₁₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 1 := by ext i j; simp [toBlocks₁₁, one_apply]
    have h12 : toBlocks₁₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 0 := by ext i j; simp [toBlocks₁₂, one_apply]
    have h21 : toBlocks₂₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 0 := by ext i j; simp [toBlocks₂₁, one_apply]
    have h22 : toBlocks₂₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 1 := by ext i j; simp [toBlocks₂₂, one_apply]
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    simp [complexMoebiusMap, h11, h12, h21, h22])
  mul_smul γ δ ζ := Subtype.ext (by
    funext w
    show complexMoebiusMap ((γ * δ).1.val.map w.embedding) (ζ.1 w) =
      complexMoebiusMap (γ.1.val.map w.embedding) (complexMoebiusMap (δ.1.val.map w.embedding) (ζ.1 w))
    rw [show (γ * δ).1.val.map w.embedding = γ.1.val.map w.embedding * δ.1.val.map w.embedding by
      simp [Matrix.map_mul]]
    exact complexMoebiusMap_mul _ _ _ (bot_ne δ w _ (ζ.2 w)))
end HermitianDomainMoebiusAction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace RationalStabilizerTriviality
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem datum_discriminant_ne_zero {k : Type} [Field k] [NumberField k] (D : IwahoriModel.SG.Dat k) : D.dis ≠ 0 := by
  unfold IwahoriModel.SG.Dat.dis
  refine mul_ne_zero (by exact_mod_cast D.dZ_ne_zero) (Finset.prod_ne_zero_iff.2 fun j _ =>
    Finset.prod_ne_zero_iff.2 fun j' hj' => sub_ne_zero.2 fun h => ?_)
  exact (Finset.mem_erase.1 hj').1 (D.sep h).symm
theorem isUnit_complex_discriminant (c : UnitaryPELSetting F) : IsUnit (c.sC c.D.dis) :=
  isUnit_iff_ne_zero.2 fun h => datum_discriminant_ne_zero c.D (c.sC_inj (h.trans (map_zero _).symm))
theorem over_one {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D} {s₀ : 𝓞 k →+* ℂ}
    (S : IwahoriModel.SG.Sh i s₀) (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ S.X) (hy : y ≫ S.c = S.pt (RingHom.id ℂ) o) :
    y ≫ S.f = 𝟙 _ := by
  show y ≫ S.c ≫ S.π = _
  rw [← Category.assoc, hy, S.pt_over]
  simp
theorem pt_ex (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
    (S : IwahoriModel.SG.Sh i c.sC) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (hZ : UnitaryCusps.IsNeg Z) : ∃ y, PtOf c i S Z x y := by
  obtain ⟨p, hp⟩ := us F c Z x hZ
  obtain ⟨o, ho⟩ := en _ c.D ℂ c.sC i p
  have hadm : o.Adm c.sC := ((lc _ c.D ℂ c.sC i (isUnit_complex_discriminant c)).1 o).2 ⟨p, ho⟩
  obtain ⟨y, hy⟩ := (S.adm (RingHom.id ℂ) o Function.injective_id).2 (by simpa using hadm)
  exact ⟨y, over_one S o y hy, p, o, ho, hp, hy⟩
theorem pt_eq_iff (ui : UnIff) (lc : IwahoriModel.SG.LevelStructureCalculus) (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (S : IwahoriModel.SG.Sh i c.sC)
    {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {y y' : Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z')
    (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') : y = y' ↔ ∃ γ ∈ GUq F,
      (∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) hh) ∧
      ∃ k ∈ (i.K).map c.eG.toMonoidHom, x'.1 = rationalToAdelicGL₂ γ * x.1 * k.1 := by
  obtain ⟨_, p, o, ho, hp, hy⟩ := h
  obtain ⟨_, p', o', ho', hp', hy'⟩ := h'
  have := S.cl
  have e1 : y = y' ↔ o.Iso o' := by
    rw [← S.pt_iff (RingHom.id ℂ), ← hy, ← hy']
    exact (cancel_mono S.c).symm
  rw [e1, (lc _ c.D ℂ c.sC i (isUnit_complex_discriminant c)).2.2 p p' o o' ho ho']
  constructor
  · rintro ⟨a, ha, hr⟩
    obtain ⟨γ, hγ, hf, hx⟩ := (ui F c p p' Z Z' x x' a hZ hZ' hp hp').1 hr
    exact ⟨γ, hγ, hf, c.eG a, ⟨a, ha, rfl⟩, hx⟩
  · rintro ⟨γ, hγ, hf, k, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ha, (ui F c p p' Z Z' x x' a hZ hZ' hp hp').2 ⟨γ, hγ, hf, hx⟩⟩
instance nontrivialFiniteAdeles : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨v⟩ : Nonempty (AutomorphyLiftingStatement.Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (DefiniteUnitaryGroup.ev v).toRingHom.domain_nontrivial
theorem eq_one_of_ratGL_eq_one {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (h : rationalToAdelicGL₂ γ = 1) : γ = 1 := by
  ext a b
  have := congrArg (fun g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val a b) h
  simp only [rationalToAdelicGL₂, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
  apply (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective
  rw [this]; simp [Matrix.one_apply]
theorem fix_one (ui : UnIff) (us : UniformisationSurjective) (rc : IwahoriModel.SG.RelCalc) (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
    {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (x : GUa F) {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ GUq F)
    (hf : ∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ Z = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) hh) {k : GUa F}
    (hk : k ∈ (i.K).map c.eG.toMonoidHom) (hx : x.1 = rationalToAdelicGL₂ γ * x.1 * k.1) : γ = 1 := by
  obtain ⟨p, hp⟩ := us F c Z x hZ
  obtain ⟨a, ha, rfl⟩ := hk
  have hr := (ui F c p p Z Z x x a hZ hZ hp hp).2 ⟨γ, hγ, hf, hx⟩
  have e := (rc _ c.D ℂ c.sC).2.2.2.2.2 i a p ha hr
  subst e
  apply eq_one_of_ratGL_eq_one
  simpa using hx
end RationalStabilizerTriviality
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option warn.classDefReducibility false
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace NegativeFrameRationalAction
open MatrixMoebiusCocycle HermitianDomainMoebiusAction RationalStabilizerTriviality
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem neg_std (ζ : HermitianDomain F) : UnitaryCusps.IsNeg (UnitaryCusps.standardFrame ζ.1) := fun w => by
  show (-((stackedBlockRows (ζ.1 w) 1)ᴴ * UnitaryCusps.Sfm ℂ * stackedBlockRows (ζ.1 w) 1)).PosDef
  rw [form_std, add_comm]; exact ζ.2 w
theorem frame_iff (γ : GUq F) (ζ ζ' : HermitianDomain F) :
    (∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ UnitaryCusps.standardFrame ζ'.1 = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.1.val (UnitaryCusps.standardFrame ζ.1)) hh) ↔
      ζ'.1 = moebiusAction γ.1.val ζ.1 := by
  constructor
  · rintro ⟨hh, -, e⟩
    funext w
    exact ((rows_iff _ _ _ _ (bot_ne γ w _ (ζ.2 w))).1 (congrFun e w)).2
  · intro e
    refine ⟨fun w => (moebiusDenominator (γ.1.val.map w.embedding) (ζ.1 w))⁻¹, ?_,
      funext fun w => (rows_iff _ _ _ _ (bot_ne γ w _ (ζ.2 w))).2 ⟨rfl, congrFun e w⟩⟩
    exact Finset.prod_ne_zero_iff.2 fun w _ =>
      (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (bot_ne γ w _ (ζ.2 w)))).ne_zero
theorem std_of_neg (Z : UnitaryCusps.InfiniteFrame F) (hZ : UnitaryCusps.IsNeg Z) :
    ∃ ζ : HermitianDomain F, ∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧
      UnitaryCusps.standardFrame ζ.1 = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val Z) hh := by
  have hZw : ∀ w, Z w = stackedBlockRows (Z w).toRows₁ (Z w).toRows₂ := fun w => (fromRows_toRows _).symm
  have hn : ∀ w, (Z w).toRows₂.det ≠ 0 ∧
      (-((Z w).toRows₁ * ((Z w).toRows₂)⁻¹ + ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹)ᴴ)).PosDef := fun w =>
    neg_rows _ _ (by rw [← form_rows, ← hZw]; exact hZ w)
  refine ⟨⟨fun w => (Z w).toRows₁ * ((Z w).toRows₂)⁻¹, fun w => (hn w).2⟩, fun w => ((Z w).toRows₂)⁻¹,
    Finset.prod_ne_zero_iff.2 fun w _ => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hn w).1)).ne_zero, ?_⟩
  funext w
  show stackedBlockRows _ 1 = (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val.map w.embedding * Z w * _
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hZw w, rows_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hn w).1)]
def qUnit (c : ℚ) (hc : c ≠ 0) : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ where
  val := ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F), Subring.le_topologicalClosure _ ⟨c, by simp⟩⟩
  inv := ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F), Subring.le_topologicalClosure _ ⟨c⁻¹, by simp⟩⟩
  val_inv := Subtype.ext (by
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) = 1
    rw [← map_mul, ← Rat.cast_mul, mul_inv_cancel₀ hc, Rat.cast_one, map_one])
  inv_val := Subtype.ext (by
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) = 1
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc, Rat.cast_one, map_one])
theorem rat_mem (γ : GUq F) : rationalToAdelicGL₂ γ.1 ∈ GUa F := by
  refine ⟨qUnit (fac γ) (fac_pos γ).ne', ?_⟩
  have e : (rationalToAdelicGL₂ γ.1).val = γ.1.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  have s : (UnitaryLift.EvenFormMatrix Rank.r F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
  rw [e, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), ← s, ← Matrix.map_mul, ← Matrix.map_mul, fac_spec]
  ext a b; simp [qUnit]
def iota : GUq F →* GUa F where
  toFun γ := ⟨rationalToAdelicGL₂ γ.1, rat_mem γ⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) a.1 b.1)
def adelicQuotientMulAction (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : MulAction (GUq F) (GUa F ⧸ Kof c i) := MulAction.compHom _ iota
theorem smul_iff (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (γ : GUq F) (q q' : GUa F ⧸ Kof c i) :
    (adelicQuotientMulAction c i).smul γ q = q' ↔ ∃ k ∈ Kof c i, q'.out.1 = rationalToAdelicGL₂ γ.1 * q.out.1 * k.1 := by
  conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  show ((iota γ * q.out : GUa F) : GUa F ⧸ Kof c i) = q'.out ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    show q'.out.1 = rationalToAdelicGL₂ γ.1 * q.out.1 * ((iota γ * q.out)⁻¹ * q'.out).1
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul]
    simp [iota, mul_assoc]
  · rintro ⟨k, hk, e⟩
    have e' : q'.out = iota γ * q.out * k := Subtype.ext e
    rw [e']; simpa [mul_assoc] using hk
end NegativeFrameRationalAction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
def UniformisationLocalHomeomorph : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC), UnitaryLift.Unr F → ∀ u : HermitianDomain F → GUa F → UniformisedCohomology.Pts S.f,
  (∀ ζ x, PtOf c i S (UnitaryCusps.standardFrame ζ.1) x (u ζ x).1) → ∀ x, IsLocalHomeomorph fun ζ => u ζ x
def OrU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], ∃ (H : Type) (_ : Group H)
  (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : MulAction H (HermitianDomain F)) (_ : ContinuousSMul H (HermitianDomain F))
  (ρ : GUq F →* H), ∀ g, (∀ x : HermitianDomain F, (ρ g • x).1 = moebiusAction g.1.val x.1) ∧ Joined 1 (ρ g)
namespace UniformizationMapSurjective
open MatrixMoebiusCocycle HermitianDomainMoebiusAction RationalStabilizerTriviality NegativeFrameRationalAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def uP (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (S : IwahoriModel.SG.Sh i c.sC)
    (ζ : HermitianDomain F) (q : GUa F ⧸ Kof c i) : UniformisedCohomology.Pts S.f :=
  ⟨(pt_ex us en lc c i S _ q.out (neg_std ζ)).choose, (pt_ex us en lc c i S _ q.out (neg_std ζ)).choose_spec.1⟩
variable {us : UniformisationSurjective} {en : IwahoriModel.SG.Entry} {lc : IwahoriModel.SG.LevelStructureCalculus} {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {S : IwahoriModel.SG.Sh i c.sC}
theorem uP_spec (ζ : HermitianDomain F) (q : GUa F ⧸ Kof c i) : PtOf c i S (UnitaryCusps.standardFrame ζ.1) q.out (uP us en lc c i S ζ q).1 :=
  (pt_ex us en lc c i S _ q.out (neg_std ζ)).choose_spec
theorem frame_one (Z : UnitaryCusps.InfiniteFrame F) :
    ∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ Z = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val Z) hh :=
  ⟨fun _ => 1, by simp [UnitaryCusps.placeDetProduct], by funext w; simp [UnitaryCusps.changeFrame₂, UnitaryCusps.actF]⟩
theorem uP_mk (ui : UnIff) (ζ : HermitianDomain F) (x : GUa F) :
    PtOf c i S (UnitaryCusps.standardFrame ζ.1) x (uP us en lc c i S ζ (x : GUa F ⧸ Kof c i)).1 := by
  obtain ⟨y, hy⟩ := pt_ex us en lc c i S _ x (neg_std ζ)
  have hk : ((x : GUa F ⧸ Kof c i).out)⁻¹ * x ∈ Kof c i := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have e : (uP us en lc c i S ζ (x : GUa F ⧸ Kof c i)).1 = y :=
    (pt_eq_iff ui lc c i S (neg_std ζ) (neg_std ζ) (uP_spec _ _) hy).2
      ⟨1, (GUq F).one_mem, frame_one _, _, hk, by simp [rationalToAdelicGL₂]⟩
  rw [e]; exact hy
theorem fib (ui : UnIff) (ζ ζ' : HermitianDomain F) (q q' : GUa F ⧸ Kof c i) :
    uP us en lc c i S ζ q = uP us en lc c i S ζ' q' ↔
      ∃ g : GUq F, moebiusDomainMulAction.smul g ζ = ζ' ∧ (adelicQuotientMulAction c i).smul g q = q' := by
  have ex : ∀ a b : UniformisedCohomology.Pts S.f, a = b ↔ a.1 = b.1 := fun a b => Subtype.ext_iff
  rw [ex, pt_eq_iff ui lc c i S (neg_std ζ) (neg_std ζ') (uP_spec _ _) (uP_spec _ _)]
  constructor
  · rintro ⟨γ, hγ, hf, hk⟩
    exact ⟨⟨γ, hγ⟩, Subtype.ext ((frame_iff ⟨γ, hγ⟩ ζ ζ').1 hf).symm, (smul_iff c i _ q q').2 hk⟩
  · rintro ⟨g, e1, e2⟩
    exact ⟨g.1, g.2, (frame_iff g ζ ζ').2 (congrArg Subtype.val e1).symm, (smul_iff c i g q q').1 e2⟩
theorem fre (ui : UnIff) (hs : UniformisationSurjective) (rc : IwahoriModel.SG.RelCalc) (g : GUq F) (ζ : HermitianDomain F) (q : GUa F ⧸ Kof c i)
    (h1 : moebiusDomainMulAction.smul g ζ = ζ) (h2 : (adelicQuotientMulAction c i).smul g q = q) : g = 1 := by
  obtain ⟨k, hk, e⟩ := (smul_iff c i g q q).1 h2
  exact Subtype.ext (fix_one ui hs rc c i (neg_std ζ) q.out g.2
    ((frame_iff g ζ ζ).2 (congrArg Subtype.val h1).symm) hk e)
theorem srj (ui : UnIff) (ue : ComplexPointsUniformised) (hF : UnitaryLift.Unr F) (y : UniformisedCohomology.Pts S.f) :
    ∃ ζ q, uP us en lc c i S ζ q = y := by
  have hy2 : y.1 ≫ S.c ≫ S.π = 𝟙 _ := y.2
  obtain ⟨o, ho⟩ := S.pt_surj (RingHom.id ℂ) (y.1 ≫ S.c) (by rw [Category.assoc, hy2]; exact (Spec.map_id _).symm)
  have hadm := (S.adm (RingHom.id ℂ) o Function.injective_id).1 ⟨y.1, ho.symm⟩
  obtain ⟨p, hp⟩ := ((lc _ c.D ℂ c.sC i (isUnit_complex_discriminant c)).1 o).1 (by simpa using hadm)
  obtain ⟨Z, x, hZ, hu⟩ := ue F c p hF
  obtain ⟨ζ, hh, hd, e⟩ := std_of_neg Z hZ
  refine ⟨ζ, x, Subtype.ext ?_⟩
  exact ((pt_eq_iff ui lc c i S hZ (neg_std ζ) ⟨y.2, p, o, hp, hu, ho.symm⟩ (uP_mk ui ζ x)).2
    ⟨1, (GUq F).one_mem, ⟨hh, hd, e⟩, 1, (Kof c i).one_mem, by simp [rationalToAdelicGL₂]⟩).symm
end UniformizationMapSurjective
theorem uniformisationQuotientInputs_of_localHomeomorph (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (rc : IwahoriModel.SG.RelCalc)
    (lo : UniformisationLocalHomeomorph) (ori : OrU) : UniformisationQuotientInputs := by
  intro F _ _ _ c i S hF
  let A1 : MulAction (GUq F) (HermitianDomain F) := HermitianDomainMoebiusAction.moebiusDomainMulAction
  let A2 : MulAction (GUq F) (GUa F ⧸ Kof c i) := NegativeFrameRationalAction.adelicQuotientMulAction c i
  refine ⟨A1, A2, UniformizationMapSurjective.uP us en lc c i S, ⟨fun q => ?_, UniformizationMapSurjective.srj ui ue hF,
    fun ζ q ζ' q' => UniformizationMapSurjective.fib ui ζ ζ' q q', fun g ζ q => UniformizationMapSurjective.fre ui us rc g ζ q⟩, ?_, fun γ ζ => rfl,
    fun γ x => ⟨(NegativeFrameRationalAction.iota γ * x).2, rfl⟩, fun ζ x => UniformizationMapSurjective.uP_mk ui ζ x⟩
  · have := lo F c i S hF (fun ζ x => UniformizationMapSurjective.uP us en lc c i S ζ x) (fun ζ x => UniformizationMapSurjective.uP_mk ui ζ x) q.out
    simpa only [QuotientGroup.out_eq'] using this
  · obtain ⟨H, i1, i2, i3, i4, i5, ρ, hρ⟩ := ori F
    exact ⟨H, i1, i2, i3, i4, i5, ρ, fun g => ⟨fun x => Subtype.ext ((hρ g).1 x), (hρ g).2⟩⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
section
open NumberField Set Metric Module Topology
noncomputable section
namespace IwahoriModel
namespace LowRankChartMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable (F) in
abbrev FrameNormedSpace : Type := InfinitePlace F → UnitaryCusps.BlockIndex₅ → Fin Rank.r → ℂ
variable (F) in
abbrev FrameChangeNormedSpace : Type := InfinitePlace F → Fin Rank.r → Fin Rank.r → ℂ
def toE (Z : UnitaryCusps.InfiniteFrame F) : FrameNormedSpace F := Z
def toM (g : FrameChangeNormedSpace F) : UnitaryCusps.PlacewiseMatrix F := g
def toH (g : UnitaryCusps.PlacewiseMatrix F) : FrameChangeNormedSpace F := g
def phi {e : ℕ} (γ : Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F) (p : (Fin e → ℂ) × FrameChangeNormedSpace F) : FrameNormedSpace F :=
  toE (UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ (v p.1)) (toM p.2))

theorem phi_apply {e : ℕ} (γ : Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F) (p : (Fin e → ℂ) × FrameChangeNormedSpace F)
    (w : InfinitePlace F) (a : UnitaryCusps.BlockIndex₅) (b : Fin Rank.r) :
    phi γ v p w a b = ∑ k, (∑ l, w.embedding (γ a l) * toE (v p.1) w l k) * p.2 w k b := by
  show (γ.map w.embedding * v p.1 w * toM p.2 w) a b = _
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rfl

theorem phi_diff {e : ℕ} (γ : Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F) {s : Set (Fin e → ℂ)}
    (hv : DifferentiableOn ℂ v s) : DifferentiableOn ℂ (phi γ v) (s ×ˢ univ) := by
  have h : DifferentiableOn ℂ (fun z => toE (v z)) s := hv
  have hc : ∀ w l k, DifferentiableOn ℂ (fun p : (Fin e → ℂ) × FrameChangeNormedSpace F => toE (v p.1) w l k) (s ×ˢ univ) :=
    fun w l k => (differentiableOn_pi.1 (differentiableOn_pi.1 (differentiableOn_pi.1 h w) l) k).comp
      differentiableOn_fst fun p hp => hp.1
  refine differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_
  simp only [phi_apply]
  refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul ?_ ?_
  · exact DifferentiableOn.fun_sum fun l _ => (hc w l k).const_mul _
  · exact Differentiable.differentiableOn (by fun_prop)

omit [IsCMField F] in
theorem rank_lt {e : ℕ} (h : e < Rank.r ^ 2 * Fintype.card (InfinitePlace F)) :
    finrank ℝ ((Fin e → ℂ) × FrameChangeNormedSpace F) < finrank ℝ (FrameNormedSpace F) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  nlinarith [h]
theorem chart_meagre {e : ℕ} {r : ℝ} (hr : 0 < r) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F) (hv : DifferentiableOn ℂ v (ball 0 r))
    (G : Set (Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F)) (hG : G.Countable) (W : Set (FrameNormedSpace F))
    (h : e < Rank.r ^ 2 * Fintype.card (InfinitePlace F) ∨ ∃ D : Set (FrameNormedSpace F), W ⊆ closure D ∧
      ∀ u ∈ D, ∀ γ ∈ G, ∀ z ∈ ball (0 : Fin e → ℂ) r, ∀ g : UnitaryCusps.PlacewiseMatrix F, u ≠ toE (UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ (v z)) g)) :
    IsMeagre {u | u ∈ W ∧ ∃ γ ∈ G, ∃ z ∈ ball (0 : Fin e → ℂ) (r / 2), ∃ g : UnitaryCusps.PlacewiseMatrix F,
      u = toE (UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ (v z)) g)} := by
  have hsub : closedBall (0 : Fin e → ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  let K : Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F → ℕ → Set (FrameNormedSpace F) := fun γ m =>
    phi γ v '' (closedBall 0 (r / 2) ×ˢ closedBall 0 m)
  have hss : ∀ m : ℕ, closedBall (0 : Fin e → ℂ) (r / 2) ×ˢ closedBall (0 : FrameChangeNormedSpace F) m ⊆ ball 0 r ×ˢ univ :=
    fun m => prod_mono hsub (subset_univ _)
  have hK : ∀ γ m, IsClosed (K γ m) := fun γ m =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((phi_diff γ v hv).continuousOn.mono (hss m))).isClosed
  have hM : ∀ γ ∈ G, IsMeagre (⋃ m : ℕ, K γ m ∩ W) := fun γ hγ => by
    refine isMeagre_iUnion fun m => UnitarySimilitudeShimura.UniformisationPurity.meagre_of (hK γ m) ?_
    rcases h with h | ⟨D, hD, h⟩
    · rw [UnitarySimilitudeShimura.UniformisationPurity.int_empty (rank_lt h) (phi γ v) _ (((phi_diff γ v hv).mono (hss m)).restrictScalars ℝ),
        empty_inter]
    · rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨u, hu1, huD⟩ := mem_closure_iff.1 (hD hw.2) _ isOpen_interior hw.1
      obtain ⟨⟨z, g⟩, ⟨hz, -⟩, rfl⟩ := interior_subset hu1
      exact h _ huD γ hγ z (hsub hz) (toM g) rfl
  refine (isMeagre_biUnion hG hM).mono ?_
  rintro u ⟨hu, γ, hγ, z, hz, g, rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ‖toH g‖
  exact mem_biUnion hγ (mem_iUnion.2 ⟨m, ⟨(z, toH g), ⟨ball_subset_closedBall hz, by simpa using hm⟩, rfl⟩, hu⟩)

end LowRankChartMeagre
end IwahoriModel
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace IwahoriModel
namespace AffineSubvarietyMeagre
open _root_.IwahoriModel.SG _root_.IwahoriModel.LowRankChartMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessHypotheses) {c : UnitaryPELSetting F} {i : Lev c.D}
  (S : Sh i c.sC) (x₀ : GUa F)
def toF (u : FrameNormedSpace F) : UnitaryCusps.InfiniteFrame F := u
def FramesOverSubset (Sx : Set S.X) : Set (FrameNormedSpace F) :=
  {u | UnitaryCusps.IsNeg (toF u) ∧ ∃ y, PtOf c i S (toF u) x₀ y ∧ UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ Sx}

omit [IsCMField F] in
theorem neg_det {Z : UnitaryCusps.InfiniteFrame F} {g : UnitaryCusps.PlacewiseMatrix F} (h : UnitaryCusps.IsNeg (UnitaryCusps.changeFrame₂ Z g)) : UnitaryCusps.placeDetProduct g ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun w _ h0 => ?_
  obtain ⟨x, hx, hgx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hw : (-((Z w * g w)ᴴ * UnitaryCusps.Sfm ℂ * (Z w * g w))).PosDef := h w
  have e : (-((Z w * g w)ᴴ * UnitaryCusps.Sfm ℂ * (Z w * g w))) *ᵥ x = 0 := by
    rw [← Matrix.mul_assoc, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hgx, Matrix.mulVec_zero, neg_zero]
  have := hw.dotProduct_mulVec_pos hx
  rw [e, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem isMeagre_framesOverSubset_of_local [IsNoetherian S.X] (Sx : Set S.X)
    (h : ∀ p ∈ Sx, ∃ O : Set S.X, IsOpen O ∧ p ∈ O ∧ IsMeagre (FramesOverSubset S x₀ (O ∩ Sx))) : IsMeagre (FramesOverSubset S x₀ Sx) := by
  refine (TopologicalSpace.NoetherianSpace.isCompact Sx).induction_on (p := fun s => IsMeagre (FramesOverSubset S x₀ s))
    ?_ ?_ ?_ ?_
  · exact IsMeagre.empty.mono fun u hu => (hu.2.choose_spec.2 : _ ∈ (∅ : Set S.X)).elim
  · intro s t hst ht
    refine ht.mono fun u hu => ?_
    obtain ⟨h1, y, h2, h3⟩ := hu
    exact ⟨h1, y, h2, hst h3⟩
  · intro s t hs ht
    refine (hs.union ht).mono fun u hu => ?_
    obtain ⟨h1, y, h2, h3⟩ := hu
    exact h3.imp (fun h => ⟨h1, y, h2, h⟩) fun h => ⟨h1, y, h2, h⟩
  · intro p hp
    obtain ⟨O, h1, h2, h3⟩ := h p hp
    exact ⟨_, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2)) self_mem_nhdsWithin, h3⟩

include H in
theorem aff_meagre (hU' : UnitaryLift.Unr F) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (a : EtaleCohomologyTheory.Sp T ⟶ S.X) (ha : a ≫ S.f = EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap ℂ T))
    (h : n < Rank.r ^ 2 * Fintype.card (InfinitePlace F) ∨ ∃ D : Set (FrameNormedSpace F), {u | UnitaryCusps.IsNeg (toF u)} ⊆ closure D ∧
      ∀ u ∈ D, UnitaryCusps.IsNeg (toF u) ∧ ∀ y, PtOf c i S (toF u) x₀ y → ∀ σ : T →ₐ[ℂ] ℂ, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a ≠ y) :
    IsMeagre {u | UnitaryCusps.IsNeg (toF u) ∧ ∃ y, PtOf c i S (toF u) x₀ y ∧ ∃ σ : T →ₐ[ℂ] ℂ, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a = y} := by
  choose ch xx v hv hzz using fun σ₀ => H.uh F c i S T n a σ₀ ha hU'
  obtain ⟨C, hC, hU⟩ := UnitarySimilitudeShimura.UniformisationPurity.cov T (fun σ₀ => (ch σ₀).σ '' ball 0 ((ch σ₀).r / 2)) fun σ₀ => by
    obtain ⟨s, ε, hε, hn⟩ := (ch σ₀).nhd ((ch σ₀).r / 2) (half_pos (ch σ₀).pos)
    refine ⟨s, ε, hε, fun σ hσ => ?_⟩
    obtain ⟨z, hz, e⟩ := hn σ hσ
    exact ⟨z, ball_subset_ball (min_le_right _ _) hz, e⟩
  let G : (T →ₐ[ℂ] ℂ) → Set (Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F) := fun σ₀ =>
    {M | ∃ γ ∈ GUq F, M = γ.val ∧ ∃ a' ∈ i.K, x₀.1 = rationalToAdelicGL₂ γ * (xx σ₀).1 * (c.eG a').1}
  have hG : ∀ σ₀, (G σ₀).Countable := fun σ₀ => by
    have : Countable (Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F) := inferInstanceAs (Countable (UnitaryCusps.BlockIndex₅ → UnitaryCusps.BlockIndex₅ → F))
    exact Set.to_countable _
  refine (isMeagre_biUnion hC fun σ₀ _ => chart_meagre (ch σ₀).pos (v σ₀) (hv σ₀) (G σ₀) (hG σ₀)
    {u | UnitaryCusps.IsNeg (toF u)} ?_).mono ?_
  · refine h.imp id ?_
    rintro ⟨D, hD, h⟩
    refine ⟨D, hD, fun u hu M hM z hz g e => ?_⟩
    obtain ⟨hun, hav⟩ := h u hu
    obtain ⟨γ, hγ, rfl, a', ha', hx⟩ := hM
    obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hun x₀
    have e' : toF u = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val (v σ₀ z)) g := e
    have hg : UnitaryCusps.placeDetProduct g ≠ 0 := neg_det (e' ▸ hun)
    exact hav y hy _ ((SmoothnessAlongAction.same_iff H S (hzz σ₀ z hz).1 hun (hzz σ₀ z hz).2 hy).2
      ⟨a', ha', γ, hγ, ⟨g, hg, e'⟩, hx⟩)
  · rintro u ⟨hun, y, hy, σ, rfl⟩
    obtain ⟨σ₀, h0, z, hz', rfl⟩ := mem_iUnion₂.1 (hU ▸ mem_univ σ : σ ∈ ⋃ x ∈ C, _)
    have hzb : z ∈ ball 0 (ch σ₀).r := ball_subset_ball (half_le_self (ch σ₀).pos.le) hz'
    obtain ⟨a', ha', γ, hγ, ⟨g, -, e⟩, hx⟩ :=
      (SmoothnessAlongAction.same_iff H S (hzz σ₀ z hzb).1 hun (hzz σ₀ z hzb).2 hy).1 rfl
    exact mem_biUnion h0 ⟨hun, γ.val, ⟨γ, hγ, rfl, a', ha', hx⟩, z, hz', g, e⟩

end AffineSubvarietyMeagre
end IwahoriModel
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology
noncomputable section
namespace IwahoriModel
namespace ClosedSubvarietyMeagre
open _root_.IwahoriModel.SG _root_.IwahoriModel.LowRankChartMeagre _root_.IwahoriModel.AffineSubvarietyMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessHypotheses) {c : UnitaryPELSetting F} {i : Lev c.D}
  (S : Sh i c.sC) (x₀ : GUa F)
include H

theorem isMeagre_frames_smoothLocus (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] (d : ℕ)
    (h : d < Rank.r ^ 2 * Fintype.card (InfinitePlace F) ∨ ∃ D : Set (FrameNormedSpace F), {u | UnitaryCusps.IsNeg (toF u)} ⊆ closure D ∧
      ∀ u ∈ D, UnitaryCusps.IsNeg (toF u) ∧ ∀ y, PtOf c i S (toF u) x₀ y → UnitarySimilitudeShimura.UniformisationPurity.pt y ∉ UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d) :
    IsMeagre (FramesOverSubset S x₀ (UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d)) := by
  refine isMeagre_framesOverSubset_of_local S x₀ _ ?_
  rintro p ⟨U, hp, hU⟩
  obtain ⟨A, _, _, a, _, ⟨q, hq⟩, ha, hs⟩ := UnitarySimilitudeShimura.UniformisationPurity.std_rel (U.ι ≫ S.f) d ⟨p, hp⟩
  rw [← Category.assoc] at ha
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion (a ≫ U.ι) ha
  refine ⟨range (a ≫ U.ι), (a ≫ U.ι).isOpenEmbedding.isOpen_range, ⟨q, ?_⟩, ?_⟩
  · change U.ι (a q) = p
    rw [hq]; rfl
  · refine (aff_meagre H S x₀ hU' A d _ ha (h.imp id ?_)).mono ?_
    · rintro ⟨D, hD, h⟩
      refine ⟨D, hD, fun u hu => ⟨(h u hu).1, fun y hy σ e => (h u hu).2 y hy ?_⟩⟩
      rw [← e, UnitarySimilitudeShimura.UniformisationPurity.pt_comp]
      refine ⟨U, ?_, hU⟩
      have hm : (a ≫ U.ι) (UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom)) ∈ Set.range U.ι := ⟨a _, rfl⟩
      rwa [Scheme.Opens.range_ι] at hm
    · intro u hu
      obtain ⟨hun, y, hy, hyS⟩ := hu
      obtain ⟨σ, hσ⟩ := UnitarySimilitudeShimura.UniformisationPurity.factor (a ≫ U.ι) ha y hy.1 hyS.1
      exact ⟨hun, y, hy, σ, hσ⟩

theorem isMeagre_frames_of_dense_avoiding (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] (Sx : Set S.X) (hS : IsClosed Sx)
    (D : Set (FrameNormedSpace F)) (hD : {u | UnitaryCusps.IsNeg (toF u)} ⊆ closure D)
    (h : ∀ u ∈ D, UnitaryCusps.IsNeg (toF u) ∧ ∀ y, PtOf c i S (toF u) x₀ y → UnitarySimilitudeShimura.UniformisationPurity.pt y ∉ Sx) :
    IsMeagre (FramesOverSubset S x₀ Sx) := by
  refine isMeagre_framesOverSubset_of_local S x₀ _ fun p _ => ?_
  obtain ⟨A, _, _, a, _, hp, ha⟩ := UnitarySimilitudeShimura.UniformisationPurity.aff_ex S.f p
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion a ha
  refine ⟨range a, a.isOpenEmbedding.isOpen_range, hp, ?_⟩
  have hc : IsClosed (X := PrimeSpectrum A) (a ⁻¹' Sx) := hS.preimage a.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have key : ∀ σ : A →ₐ[ℂ] ℂ, UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a) ∈ Sx ↔ ∀ b ∈ I, σ b = 0 := fun σ => by
    rw [UnitarySimilitudeShimura.UniformisationPurity.pt_comp]
    refine Iff.trans (Set.ext_iff.1 hI (UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom))) ?_
    refine forall₂_congr fun b _ => ?_
    change σ b ∈ IsLocalRing.maximalIdeal ℂ ↔ _
    simp
  let M : Set (A →ₐ[ℂ] ℂ) → Prop := fun s => IsMeagre {u | UnitaryCusps.IsNeg (toF u) ∧
    ∃ y, PtOf c i S (toF u) x₀ y ∧ ∃ σ ∈ s, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ a = y}
  have := UnitarySimilitudeShimura.UniformisationPurity.strat A M (IsMeagre.empty.mono fun u hu => by
      obtain ⟨-, -, -, σ, hσ, -⟩ := hu
      exact hσ.elim)
    (fun s t hst ht => ht.mono fun u hu => by
      obtain ⟨h1, y, h2, σ, h3, h4⟩ := hu
      exact ⟨h1, y, h2, σ, hst h3, h4⟩)
    (fun s t hs ht => (hs.union ht).mono fun u hu => by
      obtain ⟨h1, y, h2, σ, h3, h4⟩ := hu
      exact h3.imp (fun h => ⟨h1, y, h2, σ, h, h4⟩) fun h => ⟨h1, y, h2, σ, h, h4⟩) I
    (fun T _ _ _ n _ φ hφ => by
      have e : ∀ σ : T →ₐ[ℂ] ℂ, EtaleCohomologyTheory.specMapOfRingHom₂ σ.toRingHom ≫ EtaleCohomologyTheory.specMapOfRingHom₂ φ.toRingHom ≫ a =
          EtaleCohomologyTheory.specMapOfRingHom₂ (σ.comp φ).toRingHom ≫ a := fun σ => by
        rw [← Category.assoc, ← Spec.map_comp]; rfl
      refine (aff_meagre H S x₀ hU' T n (EtaleCohomologyTheory.specMapOfRingHom₂ φ.toRingHom ≫ a) (by rw [Category.assoc, ha, UnitarySimilitudeShimura.UniformisationPurity.spm_algHom_comp_spm_algebraMap])
        (Or.inr ⟨D, hD, fun u hu => ⟨(h u hu).1, fun y hy σ hσ => (h u hu).2 y hy ?_⟩⟩)).mono ?_
      · rw [← hσ, e, key]
        intro b hb
        simp [hφ b hb]
      · intro u hu
        obtain ⟨h1, y, h2, _, ⟨σ, rfl⟩, h3⟩ := hu
        exact ⟨h1, y, h2, σ, (e σ).trans h3⟩) I le_rfl
  refine this.mono fun u hu => ?_
  obtain ⟨hw, y, hy, hyS⟩ := hu
  obtain ⟨σ, hσ⟩ := UnitarySimilitudeShimura.UniformisationPurity.factor a ha y hy.1 hyS.1
  refine ⟨hw, y, hy, σ, ?_, hσ⟩
  exact (key σ).1 (hσ ▸ hyS.2)

end ClosedSubvarietyMeagre
end IwahoriModel
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology Matrix
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
def OrbDense : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (Z₀ : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z₀ →
  {Z : UnitaryCusps.InfiniteFrame F | UnitaryCusps.IsNeg Z} ⊆ closure {Z | UnitaryCusps.IsNeg Z ∧ ∃ γ ∈ GUq F, ∃ g : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct g ≠ 0 ∧
    Z = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z₀) g}
namespace PositiveDefiniteOrbitOpen
open _root_.IwahoriModel.SG _root_.IwahoriModel.LowRankChartMeagre _root_.IwahoriModel.AffineSubvarietyMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem pos_of_re {M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hM : M.IsHermitian) (x : Fin Rank.r → ℂ)
    (h : 0 < (star x ⬝ᵥ M *ᵥ x).re) : 0 < star x ⬝ᵥ M *ᵥ x := by
  have := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h, by simpa using this.symm⟩

theorem isOpen_posDef_of_continuous_isHermitian {X : Type} [TopologicalSpace X] (f : X → Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hf : Continuous f)
    (hh : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  rw [isOpen_iff_eventually]
  intro A₀ hA
  have hc : Continuous fun p : X × (Fin Rank.r → ℂ) => (star p.2 ⬝ᵥ (f p.1) *ᵥ p.2).re :=
    Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd)
      ((hf.comp continuous_fst).matrix_mulVec continuous_snd))
  have hK : IsCompact (Metric.sphere (0 : Fin Rank.r → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun A x => 0 < (star x ⬝ᵥ (f A) *ᵥ x).re) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < (star x ⬝ᵥ (f A₀) *ᵥ x).re := (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx0)).1
    exact (hc.tendsto (A₀, x)).eventually (lt_mem_nhds h0)
  filter_upwards [h1] with A hA'
  refine PosDef.of_dotProduct_mulVec_pos (hh A) fun x hx => pos_of_re (hh A) x ?_
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 := hA' (((‖x‖ : ℂ)⁻¹) • x) (by
    simp [norm_smul, hr])
  have e : star (((‖x‖ : ℂ)⁻¹) • x) ⬝ᵥ (f A) *ᵥ (((‖x‖ : ℂ)⁻¹) • x) =
      (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (f A) *ᵥ x) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [smul_eq_mul, ← mul_assoc]
    left
    field_simp
  rw [e, Complex.re_ofReal_mul] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)

theorem hermitianFormMatrix_isHermitian : (UnitaryCusps.Sfm ℂ).IsHermitian := by
  simp [IsHermitian, UnitaryCusps.Sfm, fromBlocks_conjTranspose]

omit [IsCMField F] in
theorem neg_open : IsOpen {u : FrameNormedSpace F | UnitaryCusps.IsNeg (toF u)} := by
  have e : {u : FrameNormedSpace F | UnitaryCusps.IsNeg (toF u)} = ⋂ w, {u : FrameNormedSpace F | (-((toF u w)ᴴ * UnitaryCusps.Sfm ℂ * toF u w)).PosDef} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    rfl
  rw [e]
  refine isOpen_iInter_of_finite fun w => isOpen_posDef_of_continuous_isHermitian _ ?_ fun u => ?_
  · have h1 : Continuous fun u : FrameNormedSpace F => (toF u w : Matrix UnitaryCusps.BlockIndex₅ (Fin Rank.r) ℂ) := continuous_apply w
    exact ((h1.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h1).neg
  · exact (isHermitian_conjTranspose_mul_mul _ hermitianFormMatrix_isHermitian).neg

omit [IsCMField F] in
theorem neg_ex : ∃ Z : UnitaryCusps.InfiniteFrame F, UnitaryCusps.IsNeg Z := by
  let M : Matrix UnitaryCusps.BlockIndex₅ (Fin Rank.r) ℂ := fromRows (-1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)
  have e : -(Mᴴ * UnitaryCusps.Sfm ℂ * M) = (2 : ℂ) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, UnitaryCusps.Sfm, fromBlocks, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.one_apply, Matrix.neg_apply]
      norm_num
    · simp [M, Matrix.mul_apply, Fintype.sum_sum_type, UnitaryCusps.Sfm, fromBlocks, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.one_apply, Matrix.neg_apply, h]
  refine ⟨fun _ => M, fun w => ?_⟩
  show (-(Mᴴ * UnitaryCusps.Sfm ℂ * M)).PosDef
  rw [e]
  exact PosDef.one.smul (by norm_num)
variable (H : SmoothnessHypotheses) {c : UnitaryPELSetting F} {i : Lev c.D} (S : Sh i c.sC)
def rationalFrameOrbit (Z₀ : UnitaryCusps.InfiniteFrame F) : Set (FrameNormedSpace F) :=
  {u | UnitaryCusps.IsNeg (toF u) ∧ ∃ γ ∈ GUq F, ∃ g : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct g ≠ 0 ∧ toF u = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z₀) g}

include H in
theorem smoothAt_iff_of_mem_rationalFrameOrbit {Z₀ : UnitaryCusps.InfiniteFrame F} (hZ₀ : UnitaryCusps.IsNeg Z₀) {y₀ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h₀ : PtOf c i S Z₀ 1 y₀) {u : FrameNormedSpace F}
    (hu : u ∈ rationalFrameOrbit Z₀) {y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hy : PtOf c i S (toF u) 1 y) (d : ℕ) :
    _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₀ ↔ _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y := by
  obtain ⟨hun, γ, hγ, g, hg, e⟩ := hu
  refine SmoothnessAlongAction.smoothAt_iff_of_rational_translate H S hZ₀ hun h₀ hy (c.eG.symm (⟨rationalToAdelicGL₂ γ, AdelicSimilitudeCharacter.rat_mem ⟨γ, hγ⟩⟩ : GUa F)⁻¹) ⟨γ, hγ⟩ g hg e
    ?_ d
  rw [MulEquiv.apply_symm_apply]
  simp

end PositiveDefiniteOrbitOpen
end IwahoriModel
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology
noncomputable section
namespace IwahoriModel
namespace UniformizationDimLowerBound
open _root_.IwahoriModel.SG _root_.IwahoriModel.LowRankChartMeagre _root_.IwahoriModel.AffineSubvarietyMeagre _root_.IwahoriModel.PositiveDefiniteOrbitOpen
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessHypotheses) (hO : OrbDense) {c : UnitaryPELSetting F}
  {i : Lev c.D} (S : Sh i c.sC)

theorem dense_of (hO : OrbDense) {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : {u : FrameNormedSpace F | UnitaryCusps.IsNeg (toF u)} ⊆ closure (rationalFrameOrbit Z) :=
  hO F Z hZ

include H hO in
theorem smoothAt_of_smoothAt_negative_frame (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] {Z₀ : UnitaryCusps.InfiniteFrame F} (hZ₀ : UnitaryCusps.IsNeg Z₀)
    {y₀ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h₀ : PtOf c i S Z₀ 1 y₀) (d : ℕ) (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₀) {Z₁ : UnitaryCusps.InfiniteFrame F}
    (hZ₁ : UnitaryCusps.IsNeg Z₁) {y₁ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h₁ : PtOf c i S Z₁ 1 y₁) : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₁ := by
  by_contra hn
  have hA := ClosedSubvarietyMeagre.isMeagre_frames_smoothLocus H S 1 hU' d (Or.inr ⟨rationalFrameOrbit Z₁, dense_of hO hZ₁, fun u hu => ⟨hu.1, fun y hy hm =>
    hn ((smoothAt_iff_of_mem_rationalFrameOrbit H S hZ₁ h₁ hu hy d).2 ((UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d y).2 hm))⟩⟩)
  have hB := ClosedSubvarietyMeagre.isMeagre_frames_of_dense_avoiding H S 1 hU' _ (UnitarySimilitudeShimura.UniformisationPurity.isOpen_smoothLocus₂ d).isClosed_compl (rationalFrameOrbit Z₀) (dense_of hO hZ₀)
    fun u hu => ⟨hu.1, fun y hy hm => hm ((UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d y).1 ((smoothAt_iff_of_mem_rationalFrameOrbit H S hZ₀ h₀ hu hy d).1 hd))⟩
  refine not_isMeagre_of_isOpen neg_open ⟨toE Z₀, hZ₀⟩ ((hA.union hB).mono fun u hu => ?_)
  obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hu 1
  by_cases hm : UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d
  · exact Or.inl ⟨hu, y, hy, hm⟩
  · exact Or.inr ⟨hu, y, hy, hm⟩

include H in
theorem ge_dim (hU' : UnitaryLift.Unr F) [IsNoetherian S.X] [LocallyOfFiniteType S.f] (d : ℕ)
    (hall : ∀ Z y, UnitaryCusps.IsNeg Z → PtOf c i S Z 1 y → _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y) :
    Rank.r ^ 2 * Fintype.card (InfinitePlace F) ≤ d := by
  by_contra hlt
  obtain ⟨Z₀, hZ₀⟩ := neg_ex (F := F)
  refine not_isMeagre_of_isOpen neg_open ⟨toE Z₀, hZ₀⟩
    ((ClosedSubvarietyMeagre.isMeagre_frames_smoothLocus H S 1 hU' d (Or.inl (not_le.1 hlt))).mono fun u hu => ?_)
  obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hu 1
  exact ⟨hu, y, hy, (UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d y).1 (hall _ _ hu hy)⟩

end UniformizationDimLowerBound
end IwahoriModel
end
end
section
open NumberField Set Topology Matrix
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace FrameBlockCoordinateContinuity
open _root_.IwahoriModel.LowRankChartMeagre _root_.IwahoriModel.AffineSubvarietyMeagre
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def frameUpperBlock (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := toRows₁ (Z w)
def frameLowerBlock (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := toRows₂ (Z w)
def psi (Z : UnitaryCusps.InfiniteFrame F) : FrameChangeNormedSpace F := toH fun w => frameUpperBlock Z w * (frameLowerBlock Z w)⁻¹

theorem form_eq (M : Matrix UnitaryCusps.BlockIndex₅ (Fin Rank.r) ℂ) :
    Mᴴ * UnitaryCusps.Sfm ℂ * M = (toRows₁ M)ᴴ * toRows₂ M + (toRows₂ M)ᴴ * toRows₁ M := by
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type, UnitaryCusps.Sfm, fromBlocks, toRows₁, toRows₂, Matrix.one_apply]
  ring

omit [IsCMField F] in
theorem det_bot {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) : (frameLowerBlock Z w).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hB⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := (hZ w).dotProduct_mulVec_pos hx
  have hB' : toRows₂ (Z w) *ᵥ x = 0 := hB
  rw [form_eq, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    hB', Matrix.mulVec_zero, dotProduct_zero, zero_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, hB', star_zero, zero_dotProduct, neg_zero] at h1
  exact lt_irrefl _ h1

omit [IsCMField F] in
theorem psi_eq {Z Z' : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') (h : psi Z = psi Z') :
    ∃ g : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct g ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ Z g := by
  have key : Z' = UnitaryCusps.changeFrame₂ Z fun w => (frameLowerBlock Z w)⁻¹ * frameLowerBlock Z' w := by
    funext w
    have hw : frameUpperBlock Z w * (frameLowerBlock Z w)⁻¹ = frameUpperBlock Z' w * (frameLowerBlock Z' w)⁻¹ := congrFun h w
    have u : IsUnit (frameLowerBlock Z w).det := isUnit_iff_ne_zero.2 (det_bot hZ w)
    have u' : IsUnit (frameLowerBlock Z' w).det := isUnit_iff_ne_zero.2 (det_bot hZ' w)
    have e1 : frameUpperBlock Z w * ((frameLowerBlock Z w)⁻¹ * frameLowerBlock Z' w) = frameUpperBlock Z' w := by
      rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u', Matrix.mul_one]
    have e2 : frameLowerBlock Z w * ((frameLowerBlock Z w)⁻¹ * frameLowerBlock Z' w) = frameLowerBlock Z' w := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, Matrix.one_mul]
    show Z' w = Z w * ((frameLowerBlock Z w)⁻¹ * frameLowerBlock Z' w)
    rw [← fromRows_toRows (Z' w), ← fromRows_toRows (Z w), fromRows_mul]
    exact congrArg₂ fromRows e1.symm e2.symm
  exact ⟨_, neg_det (key ▸ hZ'), key⟩

omit [IsCMField F] in
set_option maxHeartbeats 1000000 in
theorem psi_cont {E : Type} [TopologicalSpace E] {v : E → UnitaryCusps.InfiniteFrame F} {s : Set E}
    (hv : ContinuousOn (fun z => toE (v z)) s) (hn : ∀ z ∈ s, UnitaryCusps.IsNeg (v z)) :
    ContinuousOn (fun z => psi (v z)) s := by
  refine continuousOn_pi.2 fun w => ?_
  have hc : ∀ a b, ContinuousOn (fun z => toE (v z) w a b) s := fun a b =>
    continuousOn_pi.1 (continuousOn_pi.1 (continuousOn_pi.1 hv w) a) b
  have hA : ContinuousOn (fun z => frameUpperBlock (v z) w) s :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => hc (Sum.inl a) b
  have hB : ContinuousOn (fun z => frameLowerBlock (v z) w) s :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => hc (Sum.inr a) b
  have hdet : ContinuousOn (fun z => (frameLowerBlock (v z) w).det) s :=
    (Continuous.matrix_det continuous_id).comp_continuousOn hB
  have hadj : ContinuousOn (fun z => (frameLowerBlock (v z) w).adjugate) s :=
    (Continuous.matrix_adjugate continuous_id).comp_continuousOn hB
  have hI : ContinuousOn (fun z => (frameLowerBlock (v z) w)⁻¹) s := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv₀ fun z hz => det_bot (hn z hz) w).smul hadj
  exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hI)

end FrameBlockCoordinateContinuity
end IwahoriModel
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Topology
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace RationalOrbitDensity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem dense_place (w : InfinitePlace F) : DenseRange w.embedding := by
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  rw [InfinitePlace.isComplex_iff] at hw
  have : ∃ x, (w.embedding x).im ≠ 0 := by
    by_contra h
    push Not at h
    refine hw (RingHom.ext fun x => ?_)
    exact Complex.conj_eq_iff_im.2 (h x)
  obtain ⟨x, hx⟩ := this
  exact UnitaryShimuraModels.UniformisationSurjectivity.dense_phi _ x hx

theorem dense_diag : DenseRange (fun (x : F) (w : InfinitePlace F) => w.embedding x) := by
  have h1 := InfinitePlace.denseRange_algebraMap_pi F
  have h2 : DenseRange (Pi.map fun (w : InfinitePlace F) => w.embedding.comp (WithAbs.equiv w.1).toRingHom) :=
    DenseRange.piMap fun w => by
      show Dense (Set.range (w.embedding ∘ (WithAbs.equiv w.1)))
      rw [(WithAbs.equiv w.1).surjective.range_comp]
      exact dense_place w
  exact h2.comp h1 (continuous_pi fun w => (InfinitePlace.isometry_embedding w).continuous.comp (continuous_apply w))

theorem dense_mat : DenseRange (fun (a : Matrix (Fin Rank.r) (Fin Rank.r) F) (w : InfinitePlace F) => a.map w.embedding) := by
  have h1 : DenseRange (Pi.map fun _ : Fin Rank.r => Pi.map fun _ : Fin Rank.r =>
      (fun (x : F) (w : InfinitePlace F) => w.embedding x)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => dense_diag
  let sw : (Fin Rank.r → Fin Rank.r → InfinitePlace F → ℂ) → UnitaryCusps.PlacewiseMatrix F := fun t w => Matrix.of fun i j => t i j w
  have hs : Function.Surjective sw := fun t => ⟨fun i j w => t w i j, rfl⟩
  have hc : Continuous sw := continuous_pi fun w => continuous_matrix fun i j =>
    (continuous_apply w).comp ((continuous_apply j).comp (continuous_apply i))
  exact hs.denseRange.comp h1 hc

open scoped MatrixOrder in
theorem exists_eq_conjTranspose_mul_of_posSemidef {P : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hP : P.PosSemidef) : ∃ C : Matrix (Fin Rank.r) (Fin Rank.r) ℂ, P = Cᴴ * C := by
  have h0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.2 hP
  refine ⟨CFC.sqrt P, ?_⟩
  have hs : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).isSelfAdjoint
  rw [hs, CFC.sqrt_mul_sqrt_self P h0]

theorem exists_congruent_of_posDef {P Q : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ A : Matrix (Fin Rank.r) (Fin Rank.r) ℂ, A.det ≠ 0 ∧ A * P * Aᴴ = Q := by
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul_of_posSemidef hP.posSemidef
  obtain ⟨D, rfl⟩ := exists_eq_conjTranspose_mul_of_posSemidef hQ.posSemidef
  have dne : ∀ X : Matrix (Fin Rank.r) (Fin Rank.r) ℂ, (Xᴴ * X).PosDef → X.det ≠ 0 := fun X hX h => by
    have := hX.det_pos.ne'
    simp [det_mul, h] at this
  have hC := dne C hP
  have hD := dne D hQ
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCh : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hCu.star
  refine ⟨Dᴴ * (Cᴴ)⁻¹, ?_, ?_⟩
  · rw [det_mul, det_nonsing_inv, det_conjTranspose]
    refine mul_ne_zero (by simpa using hD) ?_
    simpa [Ring.inverse_eq_inv'] using hC
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
    calc _ = Dᴴ * ((Cᴴ)⁻¹ * Cᴴ) * (C * C⁻¹) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ hCh, mul_nonsing_inv _ hCu]; simp

theorem key_act (A B D N₀ M₀ M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hD : D * Aᴴ = 1) (hM : IsUnit M₀.det) :
    fromBlocks A (B * D) 0 D * fromRows N₀ M₀ * (M₀⁻¹ * Aᴴ * M) =
      fromRows ((A * (N₀ * M₀⁻¹) * Aᴴ + B) * M) M := by
  rw [fromBlocks_mul_fromRows, fromRows_mul]
  congr 1
  · calc _ = A * (N₀ * M₀⁻¹) * Aᴴ * M + B * (D * (M₀ * M₀⁻¹) * Aᴴ) * M := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, hD, Matrix.mul_one, Matrix.add_mul]
  · calc _ = (D * (M₀ * M₀⁻¹) * Aᴴ) * M := by simp [Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, hD, Matrix.one_mul]

theorem exists_gamma (a b d : Matrix (Fin Rank.r) (Fin Rank.r) F) (hd : aᴴ * d = 1) (hb : bᴴ = -b) :
    ∃ γ ∈ GUq F, γ.val = fromBlocks a (b * d) 0 d := by
  have hd' : dᴴ * a = 1 := by
    have := congrArg conjTranspose hd
    simpa using this
  set G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F := fromBlocks a (b * d) 0 d with hG
  have e : Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G = UnitaryLift.EvenFormMatrix Rank.r F := by
    simp only [hG, UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul, hb]
    simp [hd, hd', Matrix.mul_assoc]
  have hS : UnitaryLift.EvenFormMatrix Rank.r F * UnitaryLift.EvenFormMatrix Rank.r F = 1 := by
    simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
  have hl : (UnitaryLift.EvenFormMatrix Rank.r F * Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F) * G = 1 := by
    rw [show UnitaryLift.EvenFormMatrix Rank.r F * Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G = UnitaryLift.EvenFormMatrix Rank.r F * (Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G) by simp only [Matrix.mul_assoc], e, hS]
  refine ⟨⟨G, _, mul_eq_one_comm.1 hl, hl⟩, ⟨1, one_pos, ?_⟩, rfl⟩
  simpa using e

theorem exists_AC {z₀ z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (h₀ : (-(z₀ + z₀ᴴ)).PosDef) (h : (-(z + zᴴ)).PosDef) :
    ∃ A C : Matrix (Fin Rank.r) (Fin Rank.r) ℂ, A.det ≠ 0 ∧ A * z₀ * Aᴴ + (C - Cᴴ) = z := by
  obtain ⟨A, hA, e⟩ := exists_congruent_of_posDef h₀ h
  refine ⟨A, (1 / 2 : ℂ) • (z - A * z₀ * Aᴴ), hA, ?_⟩
  have e' : z + zᴴ = A * z₀ * Aᴴ + (A * z₀ * Aᴴ)ᴴ := by
    have := congrArg Neg.neg e
    simp only [neg_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul] at this
    rw [← this]
    simp [Matrix.mul_assoc]
  have e2 : zᴴ - (A * z₀ * Aᴴ)ᴴ = -(z - A * z₀ * Aᴴ) := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, e', add_comm]
  rw [conjTranspose_smul, conjTranspose_sub, e2]
  ext i j
  simp
  ring

theorem frame_rows {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) :
    ((Z w).toRows₂).det ≠ 0 ∧ (-((Z w).toRows₁ * ((Z w).toRows₂)⁻¹ + ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹)ᴴ)).PosDef := by
  apply MatrixMoebiusCocycle.neg_rows
  rw [← MatrixMoebiusCocycle.form_rows, MatrixMoebiusCocycle.stackedBlockRows, fromRows_toRows]
  exact hZ w

def reachF (ζ₀ M : UnitaryCusps.PlacewiseMatrix F) (p : UnitaryCusps.PlacewiseMatrix F × UnitaryCusps.PlacewiseMatrix F) : UnitaryCusps.InfiniteFrame F := fun w =>
  fromRows ((p.1 w * ζ₀ w * (p.1 w)ᴴ + (p.2 w - (p.2 w)ᴴ)) * M w) (M w)

theorem reachF_cont (ζ₀ M : UnitaryCusps.PlacewiseMatrix F) : Continuous (reachF ζ₀ M) := by
  refine continuous_pi fun w => ?_
  have h1 : Continuous fun p : UnitaryCusps.PlacewiseMatrix F × UnitaryCusps.PlacewiseMatrix F => p.1 w := (continuous_apply w).comp continuous_fst
  have h2 : Continuous fun p : UnitaryCusps.PlacewiseMatrix F × UnitaryCusps.PlacewiseMatrix F => p.2 w := (continuous_apply w).comp continuous_snd
  have h3 : Continuous fun p : UnitaryCusps.PlacewiseMatrix F × UnitaryCusps.PlacewiseMatrix F =>
      (p.1 w * ζ₀ w * (p.1 w)ᴴ + (p.2 w - (p.2 w)ᴴ)) * M w :=
    (((h1.matrix_mul continuous_const).matrix_mul h1.matrix_conjTranspose).add
      (h2.sub h2.matrix_conjTranspose)).matrix_mul continuous_const
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · exact h3.matrix_elem i j
  · exact continuous_const

theorem orb_core (Z₀ Z : UnitaryCusps.InfiniteFrame F) (hZ₀ : UnitaryCusps.IsNeg Z₀) (hZ : UnitaryCusps.IsNeg Z) :
    Z ∈ closure {Z | UnitaryCusps.IsNeg Z ∧ ∃ γ ∈ GUq F, ∃ g : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct g ≠ 0 ∧
      Z = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z₀) g} := by
  let N₀ : UnitaryCusps.PlacewiseMatrix F := fun w => (Z₀ w).toRows₁
  let M₀ : UnitaryCusps.PlacewiseMatrix F := fun w => (Z₀ w).toRows₂
  let ζ₀ : UnitaryCusps.PlacewiseMatrix F := fun w => N₀ w * (M₀ w)⁻¹
  let M : UnitaryCusps.PlacewiseMatrix F := fun w => (Z w).toRows₂
  have hM₀ : ∀ w, (M₀ w).det ≠ 0 := fun w => (frame_rows hZ₀ w).1
  have hM : ∀ w, (M w).det ≠ 0 := fun w => (frame_rows hZ w).1
  choose A C hA hAC using fun w => exists_AC (frame_rows hZ₀ w).2 (frame_rows hZ w).2
  have h0 : reachF ζ₀ M (A, C) = Z := by
    funext w
    show fromRows ((A w * ζ₀ w * (A w)ᴴ + (C w - (C w)ᴴ)) * M w) (M w) = Z w
    rw [hAC w, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hM w)), Matrix.mul_one, fromRows_toRows]
  rw [mem_closure_iff]
  intro o ho hZo
  have hO : IsOpen (reachF ζ₀ M ⁻¹' o ∩ {p : UnitaryCusps.PlacewiseMatrix F × UnitaryCusps.PlacewiseMatrix F | ∀ w, (p.1 w).det ≠ 0}) := by
    refine (ho.preimage (reachF_cont ζ₀ M)).inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_ne_fun
      (((continuous_apply w).comp continuous_fst).matrix_det) continuous_const
  obtain ⟨⟨a, c⟩, ha1, ha2⟩ := (dense_mat.prodMap dense_mat).exists_mem_open hO
    ⟨(A, C), by rw [Set.mem_preimage, h0]; exact hZo, hA⟩
  have ha2' : ∀ w : InfinitePlace F, (a.map w.embedding).det ≠ 0 := ha2
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hdet : a.det ≠ 0 := fun h => ha2' w₀ (by
    have := w₀.embedding.map_det a
    rw [h, map_zero] at this
    exact this.symm)
  have hu : IsUnit aᴴ.det := by
    rw [det_conjTranspose]
    exact (isUnit_iff_ne_zero.2 hdet).star
  obtain ⟨γ, hγ, eγ⟩ := exists_gamma a (c - cᴴ) (aᴴ)⁻¹ (mul_nonsing_inv _ hu) (by simp [conjTranspose_sub])
  have hH : ∀ (w : InfinitePlace F) (x : Matrix (Fin Rank.r) (Fin Rank.r) F), (x.map w.embedding)ᴴ = xᴴ.map w.embedding :=
    fun w x => (conjTranspose_map _ fun u => HermitianDomainMoebiusAction.emb_star w.embedding u).symm
  let g : UnitaryCusps.PlacewiseMatrix F := fun w => (M₀ w)⁻¹ * (a.map w.embedding)ᴴ * M w
  have hg : ∀ w, (g w).det ≠ 0 := fun w => by
    simp only [g, det_mul, det_conjTranspose, det_nonsing_inv]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (hM w)
    · simpa [Ring.inverse_eq_inv'] using hM₀ w
    · simpa using ha2' w
  have eZ : reachF ζ₀ M (fun w => a.map w.embedding, fun w => c.map w.embedding) =
      UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z₀) g := by
    funext w
    have hD : ((aᴴ)⁻¹).map w.embedding * (a.map w.embedding)ᴴ = 1 := by
      rw [hH, ← Matrix.map_mul, nonsing_inv_mul _ hu]
      simp
    have e1 := key_act (a.map w.embedding) (c.map w.embedding - (c.map w.embedding)ᴴ) (((aᴴ)⁻¹).map w.embedding)
      (N₀ w) (M₀ w) (M w) hD (isUnit_iff_ne_zero.2 (hM₀ w))
    rw [show fromRows (N₀ w) (M₀ w) = Z₀ w from fromRows_toRows _] at e1
    simp only [UnitaryCusps.changeFrame₂, UnitaryCusps.actF, eγ]
    rw [show (fromBlocks a ((c - cᴴ) * (aᴴ)⁻¹) 0 (aᴴ)⁻¹).map w.embedding =
      fromBlocks (a.map w.embedding) ((c.map w.embedding - (c.map w.embedding)ᴴ) * ((aᴴ)⁻¹).map w.embedding) 0
        (((aᴴ)⁻¹).map w.embedding) by
      rw [fromBlocks_map, Matrix.map_mul, Matrix.map_sub _ (map_sub _), hH]
      simp]
    exact e1.symm
  refine ⟨_, ha1, ?_, γ, hγ, g, Finset.prod_ne_zero_iff.2 fun w _ => hg w, eZ⟩
  show UnitaryCusps.IsNeg (reachF ζ₀ M (fun w => a.map w.embedding, fun w => c.map w.embedding))
  rw [eZ]
  exact «un-hol».negAct hZ₀ hγ fun w => isUnit_iff_ne_zero.2 (hg w)

end RationalOrbitDensity
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
theorem orbDense : OrbDense := fun _ _ _ _ Z₀ hZ₀ _ hZ => RationalOrbitDensity.orb_core Z₀ _ hZ₀ hZ
end IwahoriModel
end
end
