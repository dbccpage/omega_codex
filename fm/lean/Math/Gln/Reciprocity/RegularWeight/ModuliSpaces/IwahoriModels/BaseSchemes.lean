import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
structure ModelSchemeHypotheses : Prop where
  kerPt : KerPt
  grpM : LocalGroupProperties
  levelModelExists : LevelModelsExist
  correspondenceModelExists : CorrespondenceModelsExist
  levelModelPoints : LevelModelGeometricPoints
  chainExists : IsogenyChainsExist
  dvrPoint : IntegralPointFromDVR
  modelBaseChangeExists₂ : ModelBaseChangeExists
  degreesExist : ChainDegreeSystemExists
  cellEx : CellEx
  cellSmooth : CellSmoothness
  zLoc : NonOrdinaryLocusSmoothDivisor
structure PointHypotheses₃ : Prop where
  ptEx : InfiniteLevelPointsExist
  ptW : InfiniteLevelSubspacesExist
  ptS : PtS
  cntG : GeometricCorrespondencePointCount
  cntM : IntegralCorrespondencePointCount
  stepTypesFromSubspaces₂ : StepTypesFromSubspaces
  degP : IwahoriLevelDegrees
  monoP : IwahoriLevelMonotonicity
  redP : InfiniteLevelPointReductions
  simP : SimP
  limP : OpenSetOfCell
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated EtaleHypercohomology done)
abbrev GroundFieldPoint {K : Type} [Field K] {X : SmallScheme₂} (f : X ⟶ Sp K) : Type := {x : Sp K ⟶ X // x ≫ f = 𝟙 _}
def IsFiberIndexing {K : Type} [Field K] {C X X' : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) (x : Sp K ⟶ X) {Ω : Type} (y : Ω → (Sp K ⟶ X')) : Prop :=
  ∃ e : {t : Sp K ⟶ C // t ≫ d₂ = x} ≃ Ω, ∀ t, t.1 ≫ d₁ = y (e t)
structure SelfCorrespondenceOver {K : Type} [Field K] {X : SmallScheme₂} (f : X ⟶ Sp K) : Type 1 where
  C : SmallScheme₂
  d₁ : C ⟶ X
  d₂ : C ⟶ X
  ov : d₁ ≫ f = d₂ ≫ f
  [fin : IsFinite d₂]
  [et : Etale d₂]
attribute [instance] SelfCorrespondenceOver.fin SelfCorrespondenceOver.et
structure IwahoriGenericFibreData {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0)
    {K : Type} [Field K] {XI X₀ : SmallScheme₂} (fI : XI ⟶ Sp K) (f₀ : X₀ ⟶ Sp K) (π : XI ⟶ X₀) (U : UOperatorIndex ι → SelfCorrespondenceOver fI)
    (T : ι → ℕ → SelfCorrespondenceOver f₀) : Type 2 where
  Q : Type 1
  act : Q → GG v → Q
  act_one : ∀ q, act q 1 = q
  act_mul : ∀ q g g', act q (g * g') = act (act q g) g'
  pt : Q → GroundFieldPoint fI
  surj : Function.Surjective pt
  surjOnBasePoints : ∀ x : GroundFieldPoint f₀, ∃ q, (pt q).1 ≫ π = x.1
  inv : ∀ q, ∀ k ∈ prL v l hl sAll, pt (act q k) = pt q
  inv₀ : ∀ q, ∀ k ∈ prL v l hl ∅, (pt (act q k)).1 ≫ π = (pt q).1 ≫ π
  cntU : ∀ g q, IsFiberIndexing (U g).d₁ (U g).d₂ (pt q).1
    fun x : MulAction.orbit (IwH (v g.1) l hl) (lam (v g.1) l hl g.2.val : LocalGL₃ (v g.1) ⧸ IwH (v g.1) l hl) =>
      (pt (act q (Pi.mulSingle g.1 x.1.out))).1
  cntT : ∀ a j q, 1 ≤ j → j ≤ 2 * Rank.r → IsFiberIndexing (T a j).d₁ (T a j).d₂ ((pt q).1 ≫ π)
    fun x : MulAction.orbit (MxH (v a) l hl) (lam (v a) l hl j : LocalGL₃ (v a) ⧸ MxH (v a) l hl) =>
      (pt (act q (Pi.mulSingle a x.1.out))).1 ≫ π
  cntP : ∀ q, IsFiberIndexing (𝟙 XI) π ((pt q).1 ≫ π)
    fun x : MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll) => (pt (act q x.1.out)).1
def EndAbs : Prop := ∀ (Λ : Type) [CommRing Λ] (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (K : Type) [Field K] [IsAlgClosed K] (XI X₀ : SmallScheme₂) [IsQuasiCompactSeparated XI] [IsQuasiCompactSeparated X₀] (fI : XI ⟶ Sp K)
  (f₀ : X₀ ⟶ Sp K) [LocallyOfFiniteType fI] [LocallyOfFiniteType f₀] (π : XI ⟶ X₀) [IsFinite π] [Etale π] (U : UOperatorIndex ι → SelfCorrespondenceOver fI)
  (T : ι → ℕ → SelfCorrespondenceOver f₀) (_ : IwahoriGenericFibreData v l hl fI f₀ π U T) (b : ℤ), NearbyCycles.GenEq Λ → (∀ a, DegOne (v a) l) → π ≫ f₀ = fI →
  IsUnit (l : Λ) → (∀ a, IsIso (T a (2 * Rank.r)).d₁ ∧ IsIso (T a (2 * Rank.r)).d₂) →
  ∃ ρI : MvPolynomial (UOperatorIndex ι) ℤ →+* Module.End Λ (EtaleHypercohomology (done Λ XI) b), (∀ g, MiddleDegreeVanishing.IsHecke Λ (U g).d₁ (U g).d₂ b (ρI (.X g))) ∧
    ∀ N : ℕ, 0 < N → (∀ ⦃P : EtaleCohomologyTheory.D Λ X₀⦄ (φ : EtaleCohomologyTheory.DerivedArrowOver π 0 (done Λ XI) P) (hφ : φ.IsPush) (τ : EtaleCohomologyTheory.DerivedArrowOver (𝟙 X₀) 0 (done Λ X₀) P),
      EtaleCohomologyTheory.IsTr φ τ → ∀ z, ∃ m : ℕ, ∀ r, EtaleCohomologyTheory.trL hφ τ b (ρI (r * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) z) = 0) →
    ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ X₀) b)) (t : ι → ℕ → R), (∀ a, t a 0 = 1) →
      (∀ a j, 1 ≤ j → j ≤ 2 * Rank.r → MiddleDegreeVanishing.IsHecke Λ (T a j).d₁ (T a j).d₂ b (ρ (t a j))) → ρ ((∏ a, genericHeckeElement₂ l (t a)) ^ N) = 0
def extP (ι : Type) : ι → Finset ℕ × Finset ℕ := fun _ => (Finset.range Rank.r, Finset.Ico Rank.r (2 * Rank.r))
structure ModuliLinkedSystem (c : AllPlacesAboveLSetting) (ν : NearbyCycles.TraitValuation c.𝒪) : Type 2 where
  G : GeometricHeckeSystem c.v c.L.l c.Ω ν c.dm
  X : FlagLevelScheme c (sJ fun _ => jA)
  b : G.X.M ⟶ X.C
  sq : IsPullback b G.X.f X.toXL₀.f (specMapOfRingHom₂ c.r)
  γ : ∀ g : UOperatorIndex c.ι, 1 ≤ g.2.val → HeckeCorrespondenceScheme₃ X X g.1 g.2.val (by have := g.2.2; omega) (c.lm g.1 g.2.val)
  hγ : ∀ g h, IsCorrespondenceBaseChange (γ g h).toXC₀ ⟨G.X, b, sq⟩ ⟨G.X, b, sq⟩ (G.U g)
  hU₀ : ∀ g : UOperatorIndex c.ι, g.2.val = 0 → IsIso (G.U g).d₂ ∧ (G.U g).d₁ = (G.U g).d₂
  V : X.C.Opens
  cell : IsCell (Jf := fun _ => jA) X (extP c.ι) V
  hV : G.Y (dMax c.ι) = b ⁻¹ᵁ V
  rot : c.ι → NearbyCycles.ModelCorrespondence G.X G.X
  cntR : ∀ a, G.L.Cnt (rot a) a (chainRotation (c.v a) c.L.l c.lne)
  rotI : ∀ a (z z' : (rot a).C.SpecialFibrePoints₂) (d : InnerVertexIndex c.ι → ℕ), d ∈ cells c.ι → (z.map (rot a).c₂ (rot a).o₂).pt ∈ G.Y d →
    z.map (rot a).c₂ (rot a).o₂ = z'.map (rot a).c₂ (rot a).o₂ → z.map (rot a).c₁ (rot a).o₁ = z'.map (rot a).c₁ (rot a).o₁ → z = z'
  rotL : ∀ a (z : (rot a).C.SpecialFibrePoints₂), ∃ y : (rot a).C.Pt, y.red = z
def ModelSystemExists : Prop := ∀ (c : AllPlacesAboveLSetting) (ν : NearbyCycles.TraitValuation c.𝒪), ν.v c.L.l = 1 → Nonempty (ModuliLinkedSystem c ν)
def genericCorrespondenceOfModel {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {A : NearbyCycles.IntegralModel₂ O K} (γ : NearbyCycles.ModelCorrespondence A A)
    (h : γ.d₁ ≫ A.fG = γ.d₂ ≫ A.fG) : SelfCorrespondenceOver A.fG := ⟨γ.C.G, γ.d₁, γ.d₂, h⟩
def genericCorrespondenceOfCorr {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {n : ℕ} {A : MiddleDegreeVanishing.SmoothAmbientOverTrait O K n} (γ : MiddleDegreeVanishing.GenericallyEtaleCorrespondence A)
    (h : γ.d₁ ≫ A.fe = γ.d₂ ≫ A.fe) : SelfCorrespondenceOver A.fe := ⟨γ.Ce, γ.d₁, γ.d₂, h⟩
def GenericFibrePointsExist : Prop := ∀ (c : AllPlacesAboveLSetting) (ν : NearbyCycles.TraitValuation c.𝒪) (W : ModuliLinkedSystem c ν) (T : c.ι → ℕ → MiddleDegreeVanishing.GenericallyEtaleCorrespondence c.A) (π : W.G.X.G ⟶ c.A.Xe),
  (∀ a j (h : j ≤ 2 * Rank.r), 1 ≤ j → IwahoriModel.IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := c.toCy) (c.J a j h) (T a j)) →
  π ≫ c.A.g ≫ c.a = W.G.X.g ≫ W.b ≫ W.X.π → π ≫ c.A.fe = W.G.X.fG →
  ∃ (hU : ∀ g, (W.G.U g).d₁ ≫ W.G.X.fG = (W.G.U g).d₂ ≫ W.G.X.fG) (hT : ∀ a j, (T a j).d₁ ≫ c.A.fe = (T a j).d₂ ≫ c.A.fe),
    Nonempty (IwahoriGenericFibreData c.v c.L.l c.lne W.G.X.fG c.A.fe π (fun g => genericCorrespondenceOfModel (W.G.U g) (hU g)) fun a j => genericCorrespondenceOfCorr (T a j) (hT a j)) ∧
    ∀ a, IsIso (T a (2 * Rank.r)).d₁ ∧ IsIso (T a (2 * Rank.r)).d₂
def RotationChainOfWords : Prop := ∀ (c : AllPlacesAboveLSetting) (ν : NearbyCycles.TraitValuation c.𝒪) (W : ModuliLinkedSystem c ν) (Φ : W.G.X.M.Opens → Prop),
  (∀ (γ : NearbyCycles.ModelCorrespondence W.G.X W.G.X) (Y' Y : W.G.X.M.Opens), (∀ y' y, γ.Rel y' y → (y'.red.pt ∈ Y' ↔ y.red.pt ∈ Y)) →
    (∀ x : W.G.X.SpecialFibrePoints₂, x.pt ∈ Y → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₂ γ.o₂ = x) →
    (∀ x' : W.G.X.SpecialFibrePoints₂, x'.pt ∈ Y' → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₁ γ.o₁ = x') → Φ Y' → Φ Y) →
  Φ (W.G.Y (dMax c.ι)) → Φ (W.G.Y (dMin c.ι))
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
namespace JumpCountPattern
open CellDegreeInequality
variable [Rank] {ι : Type} [Fintype ι] [DecidableEq ι]
def realIndicator (S : Finset Ixh) (b : Ixh) : ℝ := if b ∈ S then 1 else 0
theorem cnt_real (S : Finset Ixh) (k : ℕ) : ((S.filter fun b => b.val < k).card : ℝ) = sumBelow (realIndicator S) k := by
  rw [card_eq_sumBelow]; unfold sumBelow realIndicator; push_cast [Nat.cast_ite]; rfl
section tow
variable {E : Type} [Field E] [NumberField E] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} (T : Tow v l)
theorem sd_eq_indR_iff (p : T.P) (a : ι) (S : Finset Ixh) (b : Ixh) :
    T.sd p a b = realIndicator S b ↔ ((Jmp (T.W₁ p a) b ↔ tyW S b = 0) ∧ (Jmp (T.W₂ p a) b ↔ tyW S b ≠ 2)) := by
  have h1 := T.sd_one p a b
  have h0 := T.sd_zero p a b
  unfold realIndicator tyW
  by_cases hb : b ∈ S
  · simp only [hb, if_true, true_iff, ne_eq]
    simp
    constructor
    · intro h; exact ⟨h1.1 h, by by_contra hc; have := h0.2 hc; linarith⟩
    · intro h; exact h1.2 h.1
  · simp only [hb, if_false]
    simp
    constructor
    · intro h; exact ⟨fun hc => by have := h1.2 hc; linarith, h0.1 h⟩
    · intro h; exact h0.2 h.2
theorem dg_eq_sumBelow_forall (p : T.P) (a : ι) (S : Finset Ixh) (hS : S.card = Rank.r)
    (H : ∀ k, 1 ≤ k → k < 2 * Rank.r → T.dg p a k = sumBelow (realIndicator S) k) :
    ∀ k ≤ 2 * Rank.r, T.dg p a k = sumBelow (realIndicator S) k := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [degree_index_zero, sumBelow_zero]
  by_cases h2 : k = 2 * Rank.r
  · subst h2; rw [dg_two_mul_rank, ← cnt_real, Finset.filter_true_of_mem fun b _ => b.isLt, hS]
  exact H k h0 (by omega)
theorem degree_eq_sumBelow_iff_step_eq_indicator (p : T.P) (a : ι) (S : Finset Ixh) (hS : S.card = Rank.r) :
    (∀ k, 1 ≤ k → k < 2 * Rank.r → T.dg p a k = sumBelow (realIndicator S) k) ↔ ∀ b, T.sd p a b = realIndicator S b := by
  constructor
  · intro H b
    have e1 := dg_eq_sumBelow_forall T p a S hS H (b.val + 1) b.isLt
    have e0 := dg_eq_sumBelow_forall T p a S hS H b.val b.isLt.le
    rw [dg_succ_eq_add_sd T p a _ b.isLt, sumBelow_succ _ _ b.isLt, e0] at e1
    simpa using e1
  · intro H k _ _
    rw [dg_eq_sumBelow]; unfold sumBelow; exact Finset.sum_congr rfl fun b _ => H b
theorem per_place (p : T.P) (I : ι → Finset Ixh) :
    (∀ j : InnerVertexIndex ι, T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
      ∀ a, ∀ k, 1 ≤ k → k < 2 * Rank.r → T.dg p a k = sumBelow (realIndicator (I a)) k := by
  constructor
  · intro H a k h1 h2
    have := H (a, ⟨k - 1, by omega⟩)
    simp only [cellDegreeVector, cnt_real] at this
    rwa [Nat.sub_add_cancel h1] at this
  · intro H j
    rw [cellDegreeVector, cnt_real]; exact H j.1 _ (by omega) (by omega)
theorem degree_eq_cell_iff_pattern (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) :
    (∀ j : InnerVertexIndex ι, T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔ ∀ a, HasJumpPatternOn (fun _ => True) (tyW (I a)) (T.W₁ p a) (T.W₂ p a) := by
  rw [per_place]
  refine forall_congr' fun a => ?_
  rw [degree_eq_sumBelow_iff_step_eq_indicator T p a _ (hI a)]
  unfold HasJumpPatternOn
  simp only [true_implies]
  exact forall_congr' fun b => sd_eq_indR_iff T p a _ b
theorem eq_and_block_of_degree_eq_cell (hJ : JumpNormalFormRotation) (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) :
    (∀ j : InnerVertexIndex ι, T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) → ∀ a, T.W₁ p a = T.W₂ p a ∧ T.Blk p a := by
  intro H a
  have hp := (degree_eq_cell_iff_pattern T p I hI).1 H a
  have f1 : (Finset.univ.filter (Jmp (T.W₁ p a))) = I a := by
    ext b; have := (hp b trivial).1; simp [tyW] at this; simp [this]
  have f2 : (Finset.univ.filter (Jmp (T.W₂ p a))) = I a := by
    ext b; have := (hp b trivial).2; simp [tyW] at this; simp [this]
  have r1 := (hJ E (v a) l T.hl (T.one a)).1 (T.W₁ p a)
  have r2 := (hJ E (v a) l T.hl (T.one a)).1 (T.W₂ p a)
  rw [f1, hI] at r1
  rw [f2, hI] at r2
  refine ⟨?_, ⟨by omega, by omega⟩⟩
  rcases T.W_alt p a with h | h
  · exact h.1
  · omega
end tow
section tow
variable {E : Type} [Field E] [NumberField E] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} (T : Tow v l)
theorem delta (p : T.P) (a : ι) (S : Finset Ixh) (m : ℕ) (hm : m + 1 < 2 * Rank.r)
    (hoff : ∀ b : Ixh, b.val ≠ m → b.val ≠ m + 1 → T.sd p a b = realIndicator S b) :
    ∀ k ≤ 2 * Rank.r, T.dg p a k - sumBelow (realIndicator S) k =
      (if m < k then T.sd p a ⟨m, by omega⟩ - realIndicator S ⟨m, by omega⟩ else 0) +
      (if m + 1 < k then T.sd p a ⟨m + 1, hm⟩ - realIndicator S ⟨m + 1, hm⟩ else 0) := by
  intro k
  induction k with
  | zero => intro _; simp [degree_index_zero, sumBelow_zero]
  | succ k ih =>
    intro hk
    rw [dg_succ_eq_add_sd T p a k (by omega), sumBelow_succ _ k (by omega)]
    have ih' := ih (by omega)
    by_cases h1 : k = m
    · subst h1; split_ifs at ih' ⊢ <;> first | omega | linarith
    by_cases h2 : k = m + 1
    · subst h2; split_ifs at ih' ⊢ <;> first | omega | linarith
    have := hoff ⟨k, by omega⟩ h1 h2
    split_ifs at ih' ⊢ <;> first | omega | linarith
theorem block_iff (p : T.P) (a : ι) (S : Finset Ixh) (hS : S.card = Rank.r) (m : ℕ) (hm : m + 1 < 2 * Rank.r) :
    (∀ k, 1 ≤ k → k < 2 * Rank.r → k ≠ m + 1 → T.dg p a k = sumBelow (realIndicator S) k) ↔
      (∀ b : Ixh, b.val ≠ m → b.val ≠ m + 1 → T.sd p a b = realIndicator S b) := by
  constructor
  · intro H
    have H' : ∀ k ≤ 2 * Rank.r, k ≠ m + 1 → T.dg p a k = sumBelow (realIndicator S) k := by
      intro k hk hk'
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; rw [degree_index_zero, sumBelow_zero]
      by_cases h2 : k = 2 * Rank.r
      · subst h2; rw [dg_two_mul_rank, ← cnt_real, Finset.filter_true_of_mem fun b _ => b.isLt, hS]
      exact H k h0 (by omega) hk'
    intro b h1 h2
    have e1 := H' (b.val + 1) b.isLt (by omega)
    have e0 := H' b.val b.isLt.le (by omega)
    rw [dg_succ_eq_add_sd T p a _ b.isLt, sumBelow_succ _ _ b.isLt, e0] at e1
    simpa using e1
  · intro H k h1 h2 h3
    have d := delta T p a S m hm H
    have dt := d (2 * Rank.r) le_rfl
    rw [dg_two_mul_rank, ← cnt_real, Finset.filter_true_of_mem fun b _ => b.isLt, hS] at dt
    simp only [show m < 2 * Rank.r by omega, hm, if_true, sub_self] at dt
    have dk := d k h2.le
    by_cases hk : k ≤ m
    · simp only [show ¬ m < k by omega, show ¬ m + 1 < k by omega, if_false] at dk; linarith
    · simp only [show m < k by omega, show m + 1 < k by omega, if_true] at dk; linarith

theorem hyp_iff (p : T.P) (I : ι → Finset Ixh) (i : InnerVertexIndex ι) :
    (∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
      ∀ a, ∀ k, 1 ≤ k → k < 2 * Rank.r → (a ≠ i.1 ∨ k ≠ i.2.val + 1) → T.dg p a k = sumBelow (realIndicator (I a)) k := by
  constructor
  · intro H a k h1 h2 hne
    have := H (a, ⟨k - 1, by omega⟩) (by
      intro e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun x : InnerVertexIndex ι => x.2.val) e
      simp only at e1 e2
      rcases hne with hne | hne
      · exact hne e1
      · omega)
    simp only [cellDegreeVector, cnt_real] at this
    rwa [Nat.sub_add_cancel h1] at this
  · intro H j hj
    rw [cellDegreeVector, cnt_real]
    refine H j.1 _ (by omega) (by omega) ?_
    by_contra hc
    push Not at hc
    exact hj (Prod.ext hc.1 (Fin.ext (by omega)))
theorem jump_iff_jump_of_sd_eq_zero_or_one (p : T.P) (a : ι) (b : Ixh) (h : T.sd p a b = 0 ∨ T.sd p a b = 1) :
    Jmp (T.W₁ p a) b ↔ Jmp (T.W₂ p a) b := by
  have h1 := T.sd_one p a b
  have h0 := T.sd_zero p a b
  rcases h with h | h
  · exact ⟨fun hj => by have := h1.2 hj; linarith, fun hj => absurd hj (h0.1 h)⟩
  · exact ⟨fun _ => by by_contra hc; have := h0.2 hc; linarith, fun _ => h1.1 h⟩
theorem degree_pattern_off_block (hJ : JumpNormalFormRotation) (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) :
    ∀ i : InnerVertexIndex ι, AtB (tyW (I i.1)) (i.2.val + 1) 2 0 →
      ((∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
        (∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (T.W₁ p a) (T.W₂ p a)) ∧
        HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (I i.1)) (T.W₁ p i.1) (T.W₂ p i.1)) ∧
      ((∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) → T.Blk p i.1 ∧
        (T.W₁ p i.1 = T.W₂ p i.1 ↔ T.dg p i.1 (i.2.val + 1) = cellDegreeVector I i ∨ T.dg p i.1 (i.2.val + 1) = cellDegreeVector I i + 1) ∧
        (T.W₁ p i.1 ≠ T.W₂ p i.1 → HasJumpPatternOn (fun _ => True)
          (fun b => if IsOffBlock (i.2.val + 1) b then tyW (I i.1) b else 1) (T.W₁ p i.1) (T.W₂ p i.1))) := by
  intro i hat
  have hm : i.2.val + 1 < 2 * Rank.r := by have := i.2.isLt; omega
  set m := i.2.val with hmd
  set a0 := i.1 with ha0
  set mB : Ixh := ⟨m, by omega⟩
  set mB1 : Ixh := ⟨m + 1, hm⟩
  have hmS : mB ∉ I a0 := by
    have := (hat mB).1 rfl; unfold tyW at this; split_ifs at this with h; · exact absurd this (by decide)
    exact h
  have hm1S : mB1 ∈ I a0 := by
    have := (hat mB1).2 rfl; unfold tyW at this; split_ifs at this with h; · exact h
    exact absurd this (by decide)
  have offB : ∀ b : Ixh, IsOffBlock (m + 1) b ↔ (b.val ≠ m ∧ b.val ≠ m + 1) := fun b => by unfold IsOffBlock; omega
  have stepα : (∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
      (∀ a, a ≠ a0 → ∀ b, T.sd p a b = realIndicator (I a) b) ∧
      (∀ b : Ixh, b.val ≠ m → b.val ≠ m + 1 → T.sd p a0 b = realIndicator (I a0) b) := by
    rw [hyp_iff]
    constructor
    · intro H
      refine ⟨fun a ha => (degree_eq_sumBelow_iff_step_eq_indicator T p a _ (hI a)).1 fun k h1 h2 => H a k h1 h2 (Or.inl ha), ?_⟩
      exact (block_iff T p a0 _ (hI a0) m hm).1 fun k h1 h2 h3 => H a0 k h1 h2 (Or.inr h3)
    · rintro ⟨H1, H2⟩ a k h1 h2 hne
      by_cases ha : a = a0
      · subst ha
        refine (block_iff T p a0 _ (hI a0) m hm).2 H2 k h1 h2 ?_
        rcases hne with h | h
        · exact absurd rfl h
        · exact h
      · exact (degree_eq_sumBelow_iff_step_eq_indicator T p a _ (hI a)).2 (H1 a ha) k h1 h2
  refine ⟨?_, ?_⟩
  · rw [stepα]
    refine and_congr (forall_congr' fun a => forall_congr' fun _ => ?_) ?_
    · unfold HasJumpPatternOn; simp only [true_implies]; exact forall_congr' fun b => sd_eq_indR_iff T p a _ b
    · unfold HasJumpPatternOn
      refine forall_congr' fun b => ?_
      rw [offB b, and_imp]
      exact forall_congr' fun _ => forall_congr' fun _ => sd_eq_indR_iff T p a0 _ b
  intro H
  obtain ⟨_, Hoff⟩ := stepα.1 H
  have d := delta T p a0 (I a0) m hm Hoff
  have dt := d (2 * Rank.r) le_rfl
  rw [dg_two_mul_rank, ← cnt_real, Finset.filter_true_of_mem fun b _ => b.isLt, hI a0] at dt
  simp only [show m < 2 * Rank.r by omega, hm, if_true, sub_self] at dt
  have i0 : realIndicator (I a0) mB = 0 := by simp [realIndicator, hmS]
  have i1 : realIndicator (I a0) mB1 = 1 := by simp [realIndicator, hm1S]
  have hsum : T.sd p a0 mB + T.sd p a0 mB1 = 1 := by rw [i0, i1] at dt; linarith
  have dm := d m (by omega)
  simp only [lt_irrefl, if_false, show ¬ m + 1 < m by omega, add_zero] at dm
  have hdg : T.dg p a0 (m + 1) = sumBelow (realIndicator (I a0)) m + T.sd p a0 mB := by
    rw [dg_succ_eq_add_sd T p a0 m (by omega)]; linarith
  have hcell : (cellDegreeVector I i : ℝ) = sumBelow (realIndicator (I a0)) m := by
    rw [cellDegreeVector, cnt_real, sumBelow_succ _ m (by omega)]
    change sumBelow (realIndicator (I a0)) m + realIndicator (I a0) mB = _
    rw [i0, add_zero]
  have pat_off : ∀ b : Ixh, b.val ≠ m → b.val ≠ m + 1 →
      ((Jmp (T.W₁ p a0) b ↔ tyW (I a0) b = 0) ∧ (Jmp (T.W₂ p a0) b ↔ tyW (I a0) b ≠ 2)) :=
    fun b h1 h2 => (sd_eq_indR_iff T p a0 _ b).1 (Hoff b h1 h2)
  have r1 := (hJ E (v a0) l T.hl (T.one a0)).1 (T.W₁ p a0)
  have r2 := (hJ E (v a0) l T.hl (T.one a0)).1 (T.W₂ p a0)
  have key : T.W₁ p a0 = T.W₂ p a0 ↔ T.sd p a0 mB = 0 ∨ T.sd p a0 mB = 1 := by
    constructor
    · intro hw
      by_cases hj : Jmp (T.W₁ p a0) mB
      · exact Or.inr ((T.sd_one p a0 mB).2 hj)
      · rw [hw] at hj; exact Or.inl ((T.sd_zero p a0 mB).2 hj)
    · intro h01
      have all01 : ∀ b, T.sd p a0 b = 0 ∨ T.sd p a0 b = 1 := by
        intro b
        by_cases hb1 : b = mB
        · subst hb1; exact h01
        by_cases hb2 : b = mB1
        · subst hb2; rcases h01 with h | h
          · right; linarith
          · left; linarith
        have := Hoff b (fun e => hb1 (Fin.ext e)) (fun e => hb2 (Fin.ext e))
        rw [this]; unfold realIndicator; split_ifs <;> simp
      have feq : (Finset.univ.filter (Jmp (T.W₁ p a0))) = Finset.univ.filter (Jmp (T.W₂ p a0)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact jump_iff_jump_of_sd_eq_zero_or_one T p a0 b (all01 b)
      rcases T.W_alt p a0 with h | h
      · exact h.1
      · rw [feq] at r1; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have sub : (Finset.univ.filter (Jmp (T.W₂ p a0))) ⊆ insert mB (I a0) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      by_cases hb1 : b = mB
      · rw [hb1]; exact Finset.mem_insert_self _ _
      by_cases hb2 : b = mB1
      · rw [hb2]; exact Finset.mem_insert_of_mem hm1S
      have := (pat_off b (fun e => hb1 (Fin.ext e)) (fun e => hb2 (Fin.ext e))).2.1 hb
      unfold tyW at this; split_ifs at this with hh
      · exact Finset.mem_insert_of_mem hh
      · exact absurd rfl this
    have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [hI a0] at this; omega
  · have sub : (I a0).erase mB1 ⊆ Finset.univ.filter (Jmp (T.W₁ p a0)) := by
      intro b hb
      have hb1 : b ≠ mB := fun e => hmS (e ▸ Finset.mem_of_mem_erase hb)
      have hb2 := Finset.ne_of_mem_erase hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (pat_off b (fun e => hb1 (Fin.ext e)) (fun e => hb2 (Fin.ext e))).1.2 ?_
      simp [tyW, Finset.mem_of_mem_erase hb]
    have := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hm1S, hI a0] at this; omega
  · rw [key, hdg, hcell]
    constructor
    · rintro (h | h)
      · left; rw [h, add_zero]
      · right; rw [h]
    · rintro (h | h)
      · left; linarith
      · right; linarith
  · intro hne
    have n01 : ¬ (T.sd p a0 mB = 0 ∨ T.sd p a0 mB = 1) := fun h => hne (key.2 h)
    have blk : ∀ b : Ixh, (b = mB ∨ b = mB1) → ¬ Jmp (T.W₁ p a0) b ∧ Jmp (T.W₂ p a0) b := by
      intro b hb
      have hn : T.sd p a0 b ≠ 0 ∧ T.sd p a0 b ≠ 1 := by
        rcases hb with hb | hb <;> subst hb
        · exact ⟨fun h => n01 (Or.inl h), fun h => n01 (Or.inr h)⟩
        · exact ⟨fun h => n01 (Or.inr (by linarith)), fun h => n01 (Or.inl (by linarith))⟩
      exact ⟨fun hj => hn.2 ((T.sd_one p a0 b).2 hj), by by_contra hc; exact hn.1 ((T.sd_zero p a0 b).2 hc)⟩
    intro b _
    by_cases ho : IsOffBlock (m + 1) b
    · simp only [ho, if_true]
      exact pat_off b ((offB b).1 ho).1 ((offB b).1 ho).2
    · simp only [ho, if_false]
      have hb : b = mB ∨ b = mB1 := by
        rw [offB] at ho
        by_cases h : b.val = m
        · left; exact Fin.ext h
        · right; apply Fin.ext; show b.val = m + 1; omega
      have := blk b hb
      exact ⟨⟨fun h => absurd h this.1, fun h => absurd h (by decide)⟩, ⟨fun _ => by decide, fun _ => this.2⟩⟩
end tow
end JumpCountPattern
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace VertexCosetSum
open DoubleCosetHeckeAction₂

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {T : Tow v l} {σ : ι → Set ℕ} {A : IntegralModel₂ O K} (L : IntegralPointsOfModel T σ A)

theorem mv_mv (p : T.P) (a : ι) (x y : LocalGL₃ (v a)) : T.mv (T.mv p a x) a y = T.mv p a (x * y) := by
  unfold Tow.mv
  rw [← T.act_mul, ← Pi.mulSingle_mul]

theorem mv_swap (p : T.P) (a b : ι) (hab : a ≠ b) (x : LocalGL₃ (v a)) (y : LocalGL₃ (v b)) :
    T.mv (T.mv p b y) a x = T.mv (T.mv p a x) b y := by
  unfold Tow.mv
  rw [← T.act_mul, ← T.act_mul]
  exact congrArg _ (Pi.mulSingle_commute (f := fun c => LocalGL₃ (v c)) hab.symm y x).eq

theorem hecke_single_eq_finsum_orbit {γ : ModelCorrespondence A A} {a : ι} {g : LocalGL₃ (v a)} (hc : L.Cnt γ a g) (p : T.P) :
    γ.hk (Finsupp.single (L.pt p) 1) = ∑ᶠ c ∈ MulAction.orbit (T.lev a (σ a)) (g : LocalGL₃ (v a) ⧸ T.lev a (σ a)),
      Finsupp.single (L.pt (T.mv p a c.out)) (1 : ℤ) := by
  rw [hc.hk, doubleCosetOperator_apply_one_eq_finsum]

theorem hecke_hecke_single_two_places (h : LevelDoubleCosetDecomposition) {γ₁ γ₂ : ModelCorrespondence A A} {a₁ a₂ : ι} {g₁ : LocalGL₃ (v a₁)} {g₂ : LocalGL₃ (v a₂)}
    (h1 : L.Cnt γ₁ a₁ g₁) (h2 : L.Cnt γ₂ a₂ g₂) (p : T.P) :
    γ₁.hk (γ₂.hk (Finsupp.single (L.pt p) 1)) =
      ∑ᶠ c₂ ∈ MulAction.orbit (T.lev a₂ (σ a₂)) (g₂ : LocalGL₃ (v a₂) ⧸ T.lev a₂ (σ a₂)),
      ∑ᶠ c₁ ∈ MulAction.orbit (T.lev a₁ (σ a₁)) (g₁ : LocalGL₃ (v a₁) ⧸ T.lev a₁ (σ a₁)),
      Finsupp.single (L.pt (T.mv (T.mv p a₂ c₂.out) a₁ c₁.out)) (1 : ℤ) := by
  rw [hecke_single_eq_finsum_orbit L h2]
  have := AddMonoidHom.map_finsum_mem (fun c : LocalGL₃ (v a₂) ⧸ T.lev a₂ (σ a₂) =>
    Finsupp.single (L.pt (T.mv p a₂ c.out)) (1 : ℤ)) γ₁.hk.toAddMonoidHom (orb_fin h a₂ (σ a₂) (σ a₂) g₂)
  exact this.trans (finsum_mem_congr rfl fun c _ => hecke_single_eq_finsum_orbit L h1 _)

theorem rInv_single_pt_mv (a : ι) (p : T.P) :
    IsRightInvariantUnder (T.lev a (σ a)) (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) := by
  intro x k hk
  simp only
  rw [← mv_mv, L.inv _ a k hk]

theorem hecke_hecke_single_same_place (h : LevelDoubleCosetDecomposition) {γ₁ γ₂ : ModelCorrespondence A A} {a : ι} {g₁ g₂ : LocalGL₃ (v a)}
    (h1 : L.Cnt γ₁ a g₁) (h2 : L.Cnt γ₂ a g₂) (p : T.P) :
    γ₁.hk (γ₂.hk (Finsupp.single (L.pt p) 1)) = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g₂
      (doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g₁ (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ))) 1 := by
  rw [hecke_hecke_single_two_places L h h1 h2]
  simp only [doubleCosetOperator₄, one_mul, mv_mv]

theorem comm_lin (h : LevelDoubleCosetDecomposition) (hC : UOperatorsCommute)
    (hS : ∀ a, σ a = sAll ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ σ a = indicesExcept i) (γ₁ γ₂ : ModelCorrespondence A A) (a₁ a₂ : ι) (j₁ j₂ : ℕ)
    (hj₁ : j₁ ≤ 2 * Rank.r) (hj₂ : j₂ ≤ 2 * Rank.r) (h1 : L.Cnt γ₁ a₁ (T.lm a₁ j₁)) (h2 : L.Cnt γ₂ a₂ (T.lm a₂ j₂)) :
    γ₁.hk ∘ₗ γ₂.hk = γ₂.hk ∘ₗ γ₁.hk := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  obtain ⟨p, rfl⟩ := L.surj y
  obtain rfl | hne := eq_or_ne a₁ a₂
  · rw [hecke_hecke_single_same_place L h h1 h2, hecke_hecke_single_same_place L h h2 h1]
    exact (congrFun (hC E (v a₁) l T.hl (T.one a₁) (σ a₁) (hS a₁) (A.Pt →₀ ℤ)
      (fun x => Finsupp.single (L.pt (T.mv p a₁ x)) (1 : ℤ)) j₂ j₁ hj₂ hj₁ (rInv_single_pt_mv L a₁ p)).2 1)
  · rw [hecke_hecke_single_two_places L h h1 h2, hecke_hecke_single_two_places L h h2 h1]
    rw [finsum_mem_comm _ (orb_fin h a₂ (σ a₂) (σ a₂) _) (orb_fin h a₁ (σ a₁) (σ a₁) _)]
    exact finsum_mem_congr rfl fun c₁ _ => finsum_mem_congr rfl fun c₂ _ => by rw [mv_swap p a₁ a₂ hne]

theorem isLevelVertex_all₂ (j : ℕ) (hj : j ≤ 2 * Rank.r) : IsLevelVertex sAll j := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · exact Or.inl h0
  · rcases eq_or_lt_of_le hj with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨⟨h0, h1⟩, h1⟩)

theorem cos_sum (h : LevelDoubleCosetDecomposition) {S : Set ℕ} {B : Type} [AddCommGroup B] (a : ι) (f : LocalGL₃ (v a) → B) (j : ℕ)
    (hv : IsLevelVertex S j) (hr : IsRightInvariantUnder (T.lev a S) f) :
    doubleCosetOperator₄ (T.lev a S) (T.lev a S) (T.lm a j) f 1 = ∑ N : PairAcrossCut j → Fin l, f (upR (v a) l T.hl j N) := by
  rw [((h E (v a) l T.hl (T.one a) S).2.2 B f j hv hr 1).1]
  simp only [one_mul]

end VertexCosetSum

theorem hecke_correspondences_commute (h : LevelDoubleCosetDecomposition) (hc : UOperatorsCommute) : GeometricCommutation := by
  intro E _ _ ι _ _ v l O K _ _ _ _ ν n G
  have hS : ∀ i : InnerVertexIndex ι, ∀ a, levelForgettingVertex i a = sAll ∨ ∃ b, 1 ≤ b ∧ b < 2 * Rank.r ∧ levelForgettingVertex i a = indicesExcept b := by
    intro i a
    unfold levelForgettingVertex
    split_ifs
    · exact Or.inr ⟨i.2.val + 1, by omega, by omega, rfl⟩
    · exact Or.inl rfl
  refine ⟨fun g g' => VertexCosetSum.comm_lin G.L h hc (fun _ => Or.inl rfl) _ _ g.1 g'.1 g.2.val g'.2.val
    (by omega) (by omega) (G.cnt g) (G.cnt g'), fun i => ⟨?_, ?_⟩⟩
  · have hx : ∀ o : Option {g : UOperatorIndex ι // g ≠ stI i}, ∃ a j, j ≤ 2 * Rank.r ∧
        (G.ParahoricLevels i).LP.Cnt ((G.ParahoricLevels i).UP o) a (G.T.lm a j) := by
      intro o
      cases o with
      | none => exact ⟨i.1, i.2.val + 1, by omega, (G.ParahoricLevels i).cntT⟩
      | some g => exact ⟨g.1.1, g.1.2.val, by omega, (G.ParahoricLevels i).cntU g⟩
    intro g g'
    obtain ⟨a, j, hj, h1⟩ := hx g
    obtain ⟨a', j', hj', h2⟩ := hx g'
    exact VertexCosetSum.comm_lin (G.ParahoricLevels i).LP h hc (hS i) _ _ a a' j j' hj hj' h1 h2
  · intro g y
    obtain ⟨q, rfl⟩ := G.L.surj y
    have hv : IsLevelVertex (levelForgettingVertex i g.1.1) g.1.2.val := by
      unfold levelForgettingVertex
      split_ifs with ha
      · rcases VertexCosetSum.isLevelVertex_all₂ g.1.2.val (by omega) with h0 | h0 | ⟨⟨h1, h2⟩, h3⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr ⟨⟨h1, h2, fun he => g.2 (Prod.ext ha (Fin.ext he))⟩, h3⟩)
      · exact VertexCosetSum.isLevelVertex_all₂ _ (by omega)
    rw [← (G.ParahoricLevels i).pt_p q, (G.cnt g.1).hk q, ((G.ParahoricLevels i).cntU g).hk q,
      VertexCosetSum.cos_sum h _ _ _ (VertexCosetSum.isLevelVertex_all₂ _ (by omega)) (VertexCosetSum.rInv_single_pt_mv G.L _ q),
      VertexCosetSum.cos_sum h _ _ _ hv (VertexCosetSum.rInv_single_pt_mv (G.ParahoricLevels i).LP _ q), Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Finsupp.mapDomain_single, (G.ParahoricLevels i).pt_p]

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace ExtremalWordCells
open DoubleCosetHeckeAction₂ VertexCosetSum

theorem orbit_single {G : Type} [Group G] (H : Subgroup G) (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) :
    MulAction.orbit H (g : G ⧸ H) = {(g : G ⧸ H)} := by
  ext c
  constructor
  · rintro ⟨h, rfl⟩
    show ((h : G) * g : G ⧸ H) = g
    rw [QuotientGroup.eq]
    have := hg _ (H.inv_mem h.2)
    simpa [mul_inv_rev, mul_assoc] using this
  · intro hc
    rw [Set.mem_singleton_iff.mp hc]
    exact MulAction.mem_orbit_self _

theorem doubleCosetOperator_one_of_normalizes {G B : Type} [Group G] [AddCommGroup B] (H : Subgroup G) (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H)
    (f : G → B) (hf : ∀ k ∈ H, f (g * k) = f g) : doubleCosetOperator₄ H H g f 1 = f g := by
  rw [doubleCosetOperator_apply_one_eq_finsum, orbit_single H g hg, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [hk]
  exact hf k k.2

theorem finRotate_pow_val (n k : ℕ) (b : Fin n) : (((finRotate n) ^ k) b).val = (b.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt b.2]
  | succ k ih =>
    have := b.neZero
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
    exact (Nat.add_mod _ _ _).symm

theorem rot_val (b : Ixh) : (halfRotation b).val = if b.val < Rank.r then b.val + Rank.r else b.val - Rank.r := by
  have hb := b.2
  rw [halfRotation, finRotate_pow_val]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

def wA : Finset Ixh := Finset.univ.filter fun b => b.val < Rank.r
def wB : Finset Ixh := Finset.univ.filter fun b => Rank.r ≤ b.val

theorem wordType_eq_halfRotation (b : Ixh) : tyW wA b = tyW wB (halfRotation b) := by
  have hb := b.2
  unfold tyW wA wB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rot_val]
  split_ifs <;> first | rfl | omega

theorem card_fin (n : ℕ) (P : ℕ → Prop) :
    (Finset.univ.filter fun b : Fin n => P b.val).card = ((Finset.range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩

theorem card_maxWord : wA.card = Rank.r := by
  rw [show wA.card = ((Finset.range (2 * Rank.r)).filter (fun x => x < Rank.r)).card by
    unfold wA; convert card_fin (2 * Rank.r) (fun x => x < Rank.r)]
  have : (Finset.range (2 * Rank.r)).filter (fun x => x < Rank.r) = Finset.range Rank.r := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem card_minWord : wB.card = Rank.r := by
  rw [show wB.card = ((Finset.range (2 * Rank.r)).filter (fun x => Rank.r ≤ x)).card by
    unfold wB; convert card_fin (2 * Rank.r) (fun x => Rank.r ≤ x)]
  have : (Finset.range (2 * Rank.r)).filter (fun x => Rank.r ≤ x) = Finset.Ico Rank.r (2 * Rank.r) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem cellDegree_maxWord {ι : Type} [Fintype ι] [DecidableEq ι] : cellDegreeVector (fun _ : ι => wA) = dMax ι := by
  funext j
  have hj := j.2.2
  unfold cellDegreeVector dMax wA
  rw [Finset.filter_filter]
  refine Eq.trans (by convert card_fin (2 * Rank.r) (fun x => x < Rank.r ∧ x < j.2.val + 1)) ?_
  have : (Finset.range (2 * Rank.r)).filter (fun x => x < Rank.r ∧ x < j.2.val + 1) =
      Finset.range (min (j.2.val + 1) Rank.r) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 := congrArg Finset.card this
  rw [Finset.card_range] at h2
  convert h2 using 2; ext; simp

theorem cellDegree_minWord {ι : Type} [Fintype ι] [DecidableEq ι] : cellDegreeVector (fun _ : ι => wB) = dMin ι := by
  funext j
  have hj := j.2.2
  unfold cellDegreeVector dMin wB
  rw [Finset.filter_filter]
  refine Eq.trans (by convert card_fin (2 * Rank.r) (fun x => Rank.r ≤ x ∧ x < j.2.val + 1)) ?_
  have : (Finset.range (2 * Rank.r)).filter (fun x => Rank.r ≤ x ∧ x < j.2.val + 1) =
      Finset.Ico Rank.r (j.2.val + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have h2 := congrArg Finset.card this
  rw [Nat.card_Ico] at h2
  convert h2 using 2; ext; simp

end ExtremalWordCells
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace IwahoriNormalizerReduction
open DoubleCosetHeckeAction₂ VertexCosetSum ExtremalWordCells

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {T : Tow v l} {A : IntegralModel₂ O K} (L : IntegralPointsOfModel T (fun _ => sAll) A)

def Nrm (T : Tow v l) (a : ι) (g : LocalGL₃ (v a)) : Prop := ∀ h ∈ T.lev a sAll, g⁻¹ * h * g ∈ T.lev a sAll

theorem nrm_rot (hJ : JumpNormalFormRotation) (T : Tow v l) (a : ι) : Nrm T a (chainRotation (v a) l T.hl) := fun h hh =>
  ((hJ E (v a) l T.hl (T.one a)).2.2.2.2.2.2.2.2.2.2 h).1 hh

theorem nrm_rot_inv (hJ : JumpNormalFormRotation) (T : Tow v l) (a : ι) : Nrm T a (chainRotation (v a) l T.hl)⁻¹ := by
  intro h hh
  apply ((hJ E (v a) l T.hl (T.one a)).2.2.2.2.2.2.2.2.2.2 _).2
  have : (chainRotation (v a) l T.hl)⁻¹ * ((chainRotation (v a) l T.hl)⁻¹⁻¹ * h * (chainRotation (v a) l T.hl)⁻¹) * chainRotation (v a) l T.hl = h := by
    group
  rw [this]; exact hh

include L in
theorem pt_mul {a : ι} {g : LocalGL₃ (v a)} (p : T.P) {k : LocalGL₃ (v a)} (hk : k ∈ T.lev a sAll) :
    L.pt (T.mv p a (g * k)) = L.pt (T.mv p a g) := by
  rw [← mv_mv]; exact L.inv _ a _ hk

theorem pt_nrm {a : ι} {g : LocalGL₃ (v a)} (hg : Nrm T a g) (p : T.P) {k : LocalGL₃ (v a)} (hk : k ∈ T.lev a sAll) :
    L.pt (T.mv p a (k * g)) = L.pt (T.mv p a g) := by
  have : k * g = g * (g⁻¹ * k * g) := by group
  rw [this]
  exact pt_mul L p (hg k hk)

theorem hecke_single_of_normalizes {γ : ModelCorrespondence A A} {a : ι} {g : LocalGL₃ (v a)} (hc : L.Cnt γ a g) (hg : Nrm T a g) (p : T.P) :
    γ.hk (Finsupp.single (L.pt p) 1) = Finsupp.single (L.pt (T.mv p a g)) 1 := by
  rw [hc.hk]
  exact doubleCosetOperator_one_of_normalizes _ g hg _ fun k hk => by rw [pt_mul L p hk]

theorem kh_single_pt_of_nrm {γ : ModelCorrespondence A A} {a : ι} {g : LocalGL₃ (v a)} (hc : L.Cnt γ a g) (hg : Nrm T a g⁻¹) (p : T.P) :
    γ.kh (Finsupp.single (L.pt p) 1) = Finsupp.single (L.pt (T.mv p a g⁻¹)) 1 := by
  rw [hc.kh]
  exact doubleCosetOperator_one_of_normalizes _ g⁻¹ hg _ fun k hk => by rw [pt_mul L p hk]

theorem ex_two {γ : ModelCorrespondence A A} {a : ι} {g : LocalGL₃ (v a)} (hc : L.Cnt γ a g) (hg : Nrm T a g) (p : T.P) :
    ∃ z : γ.C.Pt, z.map γ.c₂ γ.o₂ = L.pt p := by
  by_contra hne
  simp only [not_exists] at hne
  have h1 := hecke_single_of_normalizes L hc hg p
  have : IsEmpty {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = L.pt p} := ⟨fun z => hne z.1 z.2⟩
  have h0 : γ.hk (Finsupp.single (L.pt p) 1) = 0 := by
    simp only [ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
    exact finsum_of_isEmpty _
  rw [h1] at h0
  exact one_ne_zero (Finsupp.single_eq_zero.mp h0)

theorem ex_one {γ : ModelCorrespondence A A} {a : ι} {g : LocalGL₃ (v a)} (hc : L.Cnt γ a g) (hg : Nrm T a g⁻¹) (p : T.P) :
    ∃ z : γ.C.Pt, z.map γ.c₁ γ.o₁ = L.pt p := by
  by_contra hne
  simp only [not_exists] at hne
  have h1 := kh_single_pt_of_nrm L hc hg p
  have : IsEmpty {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = L.pt p} := ⟨fun z => hne z.1 z.2⟩
  have h0 : γ.kh (Finsupp.single (L.pt p) 1) = 0 := by
    simp only [ModelCorrespondence.kh, Finsupp.linearCombination_single, one_smul]
    exact finsum_of_isEmpty _
  rw [h1] at h0
  exact one_ne_zero (Finsupp.single_eq_zero.mp h0)

theorem rel_nrm {γ : ModelCorrespondence A A} {a : ι} {g : LocalGL₃ (v a)} (hc : L.Cnt γ a g) (hg : Nrm T a g) {p : T.P} {y' : A.Pt}
    (h : γ.Rel y' (L.pt p)) : y' = L.pt (T.mv p a g) := by
  obtain ⟨k, hk, rfl⟩ := hc.rel p y' h
  exact pt_nrm L hg p hk

theorem red_map {B : IntegralModel₂ O K} (z : A.Pt) (c : A.M ⟶ B.M) (h : c ≫ B.f = A.f) : (z.map c h).red = z.red.map c h :=
  Subtype.ext (by simp only [IntegralModel₂.Pt.red, IntegralModel₂.Pt.map, IntegralModel₂.SpecialFibrePoints₂.map, Category.assoc])

theorem red_nrm {a : ι} (hd : L.ReductionInvariance a) {g : LocalGL₃ (v a)} (hg : Nrm T a g) (p p' : T.P) (hb : T.Blk p a) (hb' : T.Blk p' a)
    (h : (L.pt p).red = (L.pt p').red) : (L.pt (T.mv p a g)).red = (L.pt (T.mv p' a g)).red := by
  obtain ⟨k, hk, hs⟩ := hd.s₂ p p' hb h
  have hB : T.Blk (T.mv p a k) a := by
    obtain ⟨h1, h2⟩ := T.Sim_W a _ _ hs
    unfold Tow.Blk; rw [h1, h2]; exact hb'
  have := hd.s₁ (T.mv p a k) p' g g hs hB (fun b _ => sameInv_self _ _ _)
  rwa [mv_mv, pt_nrm L hg p hk] at this

end IwahoriNormalizerReduction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace SubspaceTranslationBlocks
open DoubleCosetHeckeAction₂ VertexCosetSum ExtremalWordCells IwahoriNormalizerReduction

theorem subspace_translate_one {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} (W : Subs u) : mvW (1 : LocalGL₃ u) W = W := by
  ext y; simp [mvW]

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]

theorem mv_one (T : Tow v l) (p : T.P) (a : ι) : T.mv p a 1 = p := by
  unfold Tow.mv; rw [Pi.mulSingle_one, T.act_one]

def wS (s : Finset ι) : ι → Finset Ixh := fun a => if a ∈ s then wB else wA

theorem card_mixedWord (s : Finset ι) (a : ι) : (wS s a).card = Rank.r := by
  unfold wS; split_ifs
  · exact card_minWord
  · exact card_maxWord

theorem cells_of (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) : cellDegreeVector I ∈ cells ι :=
  Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩

theorem hasJumpPatternOn_chainRotation_iff (hJ : JumpNormalFormRotation) (T : Tow v l) (a : ι) (W₁ W₂ : Subs (v a)) :
    HasJumpPatternOn (fun _ => True) (tyW wA) (mvW (chainRotation (v a) l T.hl) W₁) (mvW (chainRotation (v a) l T.hl) W₂) ↔
      HasJumpPatternOn (fun _ => True) (tyW wB) W₁ W₂ := by
  have hr := (hJ E (v a) l T.hl (T.one a)).2.2.2.2.2.2.2.2.1
  unfold HasJumpPatternOn
  refine Iff.trans ?_ (Equiv.forall_congr_right (e := halfRotation))
  refine forall_congr' fun b => ?_
  simp only [hr, wordType_eq_halfRotation]

theorem hasJumpPatternOn_move_iff_insert (hJ : JumpNormalFormRotation) (T : Tow v l) (p : T.P) (s : Finset ι) (a : ι) (ha : a ∉ s) :
    (∀ a', HasJumpPatternOn (fun _ => True) (tyW (wS s a')) (T.W₁ (T.mv p a (chainRotation (v a) l T.hl)) a')
      (T.W₂ (T.mv p a (chainRotation (v a) l T.hl)) a')) ↔
    ∀ a', HasJumpPatternOn (fun _ => True) (tyW (wS (insert a s) a')) (T.W₁ p a') (T.W₂ p a') := by
  refine forall_congr' fun a' => ?_
  by_cases h : a' = a
  · subst h
    simp only [wS, if_neg ha, Finset.mem_insert_self, if_true, Tow.mv, T.W₁_act, T.W₂_act, Pi.mulSingle_eq_same]
    exact hasJumpPatternOn_chainRotation_iff hJ T a' _ _
  · have e : wS s a' = wS (insert a s) a' := by simp [wS, h]
    rw [e]
    simp only [Tow.mv, T.W₁_act, T.W₂_act, Pi.mulSingle_eq_of_ne h, subspace_translate_one]

variable {ν : NearbyCycles.TraitValuation O} {n : ℕ}

theorem mem_cell_iff_hasJumpPatternOn (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (p : G.T.P) :
    (G.L.pt p).red.pt ∈ G.Y (cellDegreeVector I) ↔ ∀ a, HasJumpPatternOn (fun _ => True) (tyW (I a)) (G.T.W₁ p a) (G.T.W₂ p a) := by
  rw [(G.lim _ (cells_of I hI)).mem]
  simp only [G.deg_eq]
  exact ((hw E ι v l G.T).2.2.2.2.2.2.2.2.2.2 p I hI).1

theorem block_of_mem_cell (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (p : G.T.P)
    (h : (G.L.pt p).red.pt ∈ G.Y (cellDegreeVector I)) (a : ι) : G.T.Blk p a := by
  rw [(G.lim _ (cells_of I hI)).mem] at h
  simp only [G.deg_eq] at h
  exact (((hw E ι v l G.T).2.2.2.2.2.2.2.2.2.2 p I hI).2.1 h a).2

end SubspaceTranslationBlocks
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace WordCellConditions
open DoubleCosetHeckeAction₂ VertexCosetSum ExtremalWordCells IwahoriNormalizerReduction SubspaceTranslationBlocks

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}

theorem rel_mem_cell_iff_mem_cell_insert (hJ : JumpNormalFormRotation) (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) {γ : ModelCorrespondence G.X G.X} {a : ι}
    (hc : G.L.Cnt γ a (chainRotation (v a) l G.T.hl)) (s : Finset ι) (ha : a ∉ s) :
    ∀ y' y, γ.Rel y' y → (y'.red.pt ∈ G.Y (cellDegreeVector (wS s)) ↔ y.red.pt ∈ G.Y (cellDegreeVector (wS (insert a s)))) := by
  intro y' y hr
  obtain ⟨p, rfl⟩ := G.L.surj y
  rw [rel_nrm G.L hc (nrm_rot hJ G.T a) hr, mem_cell_iff_hasJumpPatternOn hw G _ (card_mixedWord s), mem_cell_iff_hasJumpPatternOn hw G _ (card_mixedWord _)]
  exact hasJumpPatternOn_move_iff_insert hJ G.T p s a ha

theorem cond2 (hJ : JumpNormalFormRotation) (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) {γ : ModelCorrespondence G.X G.X} {a : ι}
    (hc : G.L.Cnt γ a (chainRotation (v a) l G.T.hl)) (s : Finset ι)
    (hI : ∀ (z z' : γ.C.SpecialFibrePoints₂) (d : InnerVertexIndex ι → ℕ), d ∈ cells ι → (z.map γ.c₂ γ.o₂).pt ∈ G.Y d →
      z.map γ.c₂ γ.o₂ = z'.map γ.c₂ γ.o₂ → z.map γ.c₁ γ.o₁ = z'.map γ.c₁ γ.o₁ → z = z')
    (hL : ∀ z : γ.C.SpecialFibrePoints₂, ∃ y : γ.C.Pt, y.red = z) :
    ∀ x : G.X.SpecialFibrePoints₂, x.pt ∈ G.Y (cellDegreeVector (wS (insert a s))) → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₂ γ.o₂ = x := by
  intro x hx
  obtain ⟨y, rfl⟩ := G.L.lift x
  obtain ⟨p, rfl⟩ := G.L.surj y
  have hR := nrm_rot hJ G.T a
  obtain ⟨w, hw2⟩ := ex_two G.L hc hR p
  refine ⟨w.red, by beta_reduce; rw [← red_map, hw2], ?_⟩
  intro z hz
  obtain ⟨w', rfl⟩ := hL z
  obtain ⟨p', hp'⟩ := G.L.surj (w'.map γ.c₂ γ.o₂)
  have hred : (G.L.pt p').red = (G.L.pt p).red := by rw [hp', red_map]; exact hz
  have hx' : (G.L.pt p').red.pt ∈ G.Y (cellDegreeVector (wS (insert a s))) := by rw [hred]; exact hx
  refine hI w'.red w.red _ (cells_of _ (card_mixedWord _)) (by rw [hz]; exact hx) (by rw [hz, ← red_map, hw2]) ?_
  rw [← red_map, ← red_map, rel_nrm G.L hc hR (y' := w'.map γ.c₁ γ.o₁) ⟨w', rfl, hp'.symm⟩,
    rel_nrm G.L hc hR (y' := w.map γ.c₁ γ.o₁) ⟨w, rfl, hw2⟩]
  exact red_nrm G.L (G.rd a) hR p' p (block_of_mem_cell hw G _ (card_mixedWord _) p' hx' a) (block_of_mem_cell hw G _ (card_mixedWord _) p hx a) hred

theorem existsUnique_preimage_of_mem_cell (hJ : JumpNormalFormRotation) (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) {γ : ModelCorrespondence G.X G.X} {a : ι}
    (hc : G.L.Cnt γ a (chainRotation (v a) l G.T.hl)) (s : Finset ι) (ha : a ∉ s)
    (hI : ∀ (z z' : γ.C.SpecialFibrePoints₂) (d : InnerVertexIndex ι → ℕ), d ∈ cells ι → (z.map γ.c₂ γ.o₂).pt ∈ G.Y d →
      z.map γ.c₂ γ.o₂ = z'.map γ.c₂ γ.o₂ → z.map γ.c₁ γ.o₁ = z'.map γ.c₁ γ.o₁ → z = z')
    (hL : ∀ z : γ.C.SpecialFibrePoints₂, ∃ y : γ.C.Pt, y.red = z) :
    ∀ x : G.X.SpecialFibrePoints₂, x.pt ∈ G.Y (cellDegreeVector (wS s)) → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₁ γ.o₁ = x := by
  intro x hx
  obtain ⟨y, rfl⟩ := G.L.lift x
  obtain ⟨q, rfl⟩ := G.L.surj y
  have hR := nrm_rot hJ G.T a
  obtain ⟨w, hw1⟩ := ex_one G.L hc (nrm_rot_inv hJ G.T a) q
  refine ⟨w.red, by beta_reduce; rw [← red_map, hw1], ?_⟩
  intro z hz
  obtain ⟨w', rfl⟩ := hL z
  obtain ⟨p, hp⟩ := G.L.surj (w.map γ.c₂ γ.o₂)
  obtain ⟨p', hp'⟩ := G.L.surj (w'.map γ.c₂ γ.o₂)
  have e1 := rel_nrm G.L hc hR (y' := w.map γ.c₁ γ.o₁) ⟨w, rfl, hp.symm⟩
  have e2 := rel_nrm G.L hc hR (y' := w'.map γ.c₁ γ.o₁) ⟨w', rfl, hp'.symm⟩
  have h1 : (G.L.pt (G.T.mv p a (chainRotation (v a) l G.T.hl))).red = (G.L.pt q).red := by rw [← e1, hw1]
  have h2 : (G.L.pt (G.T.mv p' a (chainRotation (v a) l G.T.hl))).red = (G.L.pt q).red := by
    rw [← e2, red_map]; exact hz
  have hm1 : (G.L.pt (G.T.mv p a (chainRotation (v a) l G.T.hl))).red.pt ∈ G.Y (cellDegreeVector (wS s)) := by rw [h1]; exact hx
  have hm2 : (G.L.pt (G.T.mv p' a (chainRotation (v a) l G.T.hl))).red.pt ∈ G.Y (cellDegreeVector (wS s)) := by rw [h2]; exact hx
  have hsrc : (w.red.map γ.c₂ γ.o₂).pt ∈ G.Y (cellDegreeVector (wS (insert a s))) := by
    rw [← red_map]
    exact (rel_mem_cell_iff_mem_cell_insert hJ hw G hc s ha _ _ ⟨w, rfl, rfl⟩).mp (by rw [hw1]; exact hx)
  refine (hI w.red w'.red _ (cells_of _ (card_mixedWord _)) hsrc ?_ ?_).symm
  · rw [← red_map, ← red_map, ← hp, ← hp']
    have := red_nrm G.L (G.rd a) (nrm_rot_inv hJ G.T a) _ _ (block_of_mem_cell hw G _ (card_mixedWord s) _ hm1 a)
      (block_of_mem_cell hw G _ (card_mixedWord s) _ hm2 a) (h1.trans h2.symm)
    rwa [mv_mv, mv_mv, mul_inv_cancel, mv_one, mv_one] at this
  · rw [← red_map, hw1]; exact hz.symm

end WordCellConditions

open ExtremalWordCells SubspaceTranslationBlocks WordCellConditions in
theorem rotationChainOfWords_of (h : LocalHeckeResults) (hw : WordsAndTubes) : RotationChainOfWords := by
  intro c ν W Φ hΦ h0
  have key : ∀ s : Finset c.ι, Φ (W.G.Y (cellDegreeVector (wS s))) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have e : wS (∅ : Finset c.ι) = fun _ => wA := by funext a; simp [wS]
      rw [e, cellDegree_maxWord]; exact h0
    · intro a s ha ih
      exact hΦ (W.rot a) _ _ (rel_mem_cell_iff_mem_cell_insert h.jumpNormalForm hw W.G (W.cntR a) s ha)
        (cond2 h.jumpNormalForm hw W.G (W.cntR a) s (W.rotI a) (W.rotL a))
        (existsUnique_preimage_of_mem_cell h.jumpNormalForm hw W.G (W.cntR a) s ha (W.rotI a) (W.rotL a)) ih
  have e : wS (Finset.univ : Finset c.ι) = fun _ => wB := by funext a; simp [wS]
  have := key Finset.univ
  rwa [e, cellDegree_minWord] at this

end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt IsRed IsPrimaryPointsMarking HasBoundedDenominators SameInv DegOne)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TypeFromKernelComparison
variable {c : AllPlacesAboveLSetting}

def sysAt (R : GoodReductionInfiniteLevelPoints c) (a : c.ι) : IwahoriModel.ReductionSystem c.κ c.D.g c.L (c.w a) (c.v a) c.i.t where
  P := R.P
  act p g := R.mv p a g
  act_one p := by show R.act p (Pi.mulSingle a 1) = p; rw [Pi.mulSingle_one, R.act_one]
  act_mul p x y := by simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← Pi.mulSingle_mul]
  ob p := toAbelianSchemeWithAction (R.u p)
  c p := pcl (R.u p)
  pol := R.pol
  rk := R.rk
  s₁ p := (R.sp p).comp (c.lw a).ι₁
  s₂ p := (R.sp p).comp (c.lw a).ι₂
  sp₁ p := R.sp₁ p a
  sp₂ p := R.sp₂ p a
  isog p δ r h := (R.isog p a δ r h).imp fun _ h => h.red

theorem l_zero (c : Cy) : (c.L.l : c.κ) = 0 := by
  have h : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : ¬ IsUnit (c.r (c.L.l : c.O₀)) := fun hu => (mem_maximalIdeal _).1 h (isUnit_of_map_unit c.r _ hu)
  have := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 h2)
  simpa using this

theorem sysAt_W₂ (R : GoodReductionInfiniteLevelPoints c) (a : c.ι) (p : R.P) : (sysAt R a).W₂ p = R.W₂ p a := rfl
theorem sysAt_W₁ (R : GoodReductionInfiniteLevelPoints c) (a : c.ι) (p : R.P) : (sysAt R a).W₁ p = R.W₁ p a := rfl

theorem v_l_le (a : c.ι) : Valued.v (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≤ 1 := by
  rw [(c.lw a).deg.2]; exact le_of_lt JumpCoordinateCovering.exp_lt

theorem vertex_matrix_bounded (a : c.ι) (b : ℕ) : HasBoundedDenominators c.L.l 1 (c.dl a b) := by
  have hl : (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := JumpCoordinateCovering.l_ne' (c.lw a).deg
  constructor
  · intro i j
    simp only [AllPlacesAboveLSetting.dl, dlt, diagonalPrimePowers, pow_one]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq]
      split_ifs
      · simp [v_l_le]
      · rw [zpow_one, map_mul]
        exact mul_le_one' (v_l_le a) (v_l_le a)
    · rw [Matrix.diagonal_apply_ne _ h]; simp
  · intro i j
    simp only [AllPlacesAboveLSetting.dl, dlt, diagonalPrimePowers, pow_one]
    by_cases h : i = j
    · subst h
      show Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) * (Matrix.diagonal fun i : Fin (2 * Rank.r) =>
        (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (-(if i.val < b then (0 : ℤ) else 1))) i i) ≤ 1
      rw [Matrix.diagonal_apply_eq]
      split_ifs
      · simp [v_l_le]
      · rw [zpow_neg_one, mul_inv_cancel₀ hl, map_one]
    · show Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) * (Matrix.diagonal fun i : Fin (2 * Rank.r) =>
        (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (-(if i.val < b then (0 : ℤ) else 1))) i j) ≤ 1
      rw [Matrix.diagonal_apply_ne _ h]; simp


theorem img_sub {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} (W : Subs u) (A B : Set (VLf u)) :
    W.mkQ '' A ⊆ W.mkQ '' B ↔ ∀ y ∈ A, ∃ z ∈ W, y - z ∈ B := by
  constructor
  · intro h y hy
    obtain ⟨y', hy', he⟩ := h ⟨y, hy, rfl⟩
    refine ⟨y - y', ?_, by simpa using hy'⟩
    have := (Submodule.Quotient.eq W).1 he.symm
    simpa using this
  · rintro h _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hb⟩ := h y hy
    refine ⟨y - z, hb, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    simpa using hz

theorem lat_mono (a : c.ι) (b : ℕ) :
    UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (c.dl a b) ⊆ UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (c.dl a (b + 1)) := by
  intro x hx
  rw [JumpCoordinateCovering.mem_lat (c.lw a).deg] at hx ⊢
  exact fun i => ⟨(hx i).1, fun h => (hx i).2 (by omega)⟩

def KerCmp : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
  (pt : R.P → M.A.Pt), OkJ Jf → R.IsPtM M pt → ∀ (p : R.P) (K : IsogenyChainsAtPoint X c.sκ (M.uq (pt p).red)) (a : c.ι) (b b' : ℕ),
  b ∈ Jf a → b' ∈ Jf a → ∀ φ φ', R.Red p a 1 (c.dl a b) φ → R.Red p a 1 (c.dl a b') φ' →
  ((K.C a).StE c.κ b b' ↔ ∃ x : (toAbelianSchemeWithAction (R.u p)).X.P c.κ, c.L.IsPrimaryPoint (toAbelianSchemeWithAction (R.u p)) (c.w a) x ∧ Hom.app φ' _ x = 0 ∧
    Hom.app φ _ x ≠ 0) ∧
  ((K.C a).StM c.κ b b' ↔ ∃ x : (toAbelianSchemeWithAction (R.u p)).X.P c.κ, c.L.IsPrimaryPoint (toAbelianSchemeWithAction (R.u p)) (c.L.c (c.w a)) x ∧ Hom.app φ _ x = 0 ∧
    Hom.app φ' _ x ≠ 0)

theorem typP_of_kerCmp (hd : DK) (hh : LocalHeckeResults) (hk : KerCmp) : StepTypesFromSubspaces := by
  intro c R Jf X M pt hJ hM p K a b hb hb1
  obtain ⟨φ, hφ⟩ := R.isog p a (c.dl a b) 1 (TypeFromKernelComparison.vertex_matrix_bounded a b)
  obtain ⟨φ', hφ'⟩ := R.isog p a (c.dl a (b.val + 1)) 1 (TypeFromKernelComparison.vertex_matrix_bounded a _)
  have k := hk c R Jf X M pt hJ hM p K a b (b.val + 1) hb hb1 φ φ' hφ hφ'
  have q := (hd.rsysQ _ _ c.L _ c.κ _ (c.v a) (c.w a) _ (TypeFromKernelComparison.sysAt R a) (TypeFromKernelComparison.l_zero c.toCy) (c.lw a).deg c.ht p).2.2
    (c.dl a b) (c.dl a (b.val + 1)) 1 φ φ' (TypeFromKernelComparison.vertex_matrix_bounded a b) (TypeFromKernelComparison.vertex_matrix_bounded a _) hφ.red hφ'.red
  have jf := (hh.jumpNormalForm c.E (c.v a) c.L.l c.lne (c.lw a).deg).2.1
  constructor
  · rw [k.1, (jf (R.W₂ p a) b).2, ← TypeFromKernelComparison.img_sub]
    erw [← q.1]
    constructor
    · rintro ⟨x, hx, h1, h2⟩ h; exact h2 (h x hx h1)
    · intro h; by_contra h'; exact h fun x hx h1 => by_contra fun h2 => h' ⟨x, hx, h1, h2⟩
  · rw [k.2, (jf (R.W₁ p a) b).1]
    have hq := q.2.1
    constructor
    · rintro ⟨x, hx, h1, h2⟩ he
      exact h2 (hq.2 he.le x hx h1)
    · intro hne
      by_contra h'
      apply hne
      exact subset_antisymm (hq.1 fun x hx h1 => by_contra fun h2 => h' ⟨x, hx, h1, h2⟩)
        (Set.inter_subset_inter_left _ (TypeFromKernelComparison.lat_mono a b))
end TypeFromKernelComparison
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
def VertexIsogeniesAreReductions : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
  (pt : R.P → M.A.Pt), OkJ Jf → R.IsPtM M pt → ∀ (p : R.P) (K : IsogenyChainsAtPoint X c.sκ (M.uq (pt p).red)),
  ∃ (θ : Hom (R.u p).X K.u.X) (θi : Hom K.u.X (R.u p).X), Hom.comp θi θ = Hom.id _ ∧ Hom.comp θ θi = Hom.id _ ∧
    IsIso (Hom.m θ) ∧ IsIso (Hom.m θi) ∧ IsOrderLinearHom (R.u p).ι K.u.ι θ ∧ IsOrderLinearHom K.u.ι (R.u p).ι θi ∧
    IwahoriModel.Mult (pcl (R.u p)) (pcl K.u) θ 1 ∧ IwahoriModel.Mult (pcl K.u) (pcl (R.u p)) θi 1 ∧ Lvl 1 (R.u p) K.u θ ∧ Lvl 1 K.u (R.u p) θi ∧
    ∀ a, ∀ b ∈ Jf a, ∃ φ, R.Red p a 1 (c.dl a b) φ ∧
      c.L.Eqv (c.w a) (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := ((K.C a).y b).Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp ((K.C a).y b).f θ) φ ∧
      c.L.Eqv (c.L.c (c.w a)) (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := ((K.C a).y b).Y) (Y₂ := toAbelianSchemeWithAction (R.u _))
        (Hom.comp ((K.C a).y b).f θ) φ
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace TowerDegreeFunction
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) {X : FlagLevelScheme c (sJ fun _ => jA)} {M : ModelBaseChange₃ c.toCy X.toXL₀.f} (pt : R.P → M.A.Pt)
  {ν : NearbyCycles.TraitValuation c.𝒪} (Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι))

def DegF : Prop := ∀ (p : R.P) (a : c.ι) (b : Ixh),
  dgx Δ (pt p) a b ≤ dgx Δ (pt p) a (b + 1) ∧ dgx Δ (pt p) a (b + 1) ≤ dgx Δ (pt p) a b + 1 ∧
  (dgx Δ (pt p) a (b + 1) = dgx Δ (pt p) a b ↔ ¬ Jmp (R.W₂ p a) b) ∧
  (dgx Δ (pt p) a (b + 1) = dgx Δ (pt p) a b + 1 ↔ Jmp (R.W₁ p a) b)

theorem extendedDegree_zero (y : M.A.Pt) (a : c.ι) : dgx Δ y a 0 = 0 := by
  simp [dgx]

theorem extendedDegree_top (y : M.A.Pt) (a : c.ι) : dgx Δ y a (2 * Rank.r) = Rank.r := by
  have := Rank.pos (self := inferInstance)
  unfold dgx
  rw [dif_neg (by omega), if_neg (by omega)]

theorem sum_diff (f : ℕ → ℝ) (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    ∑ b : Ixh with b.val < j, (f (b.val + 1) - f b.val) = f j - f 0 := by
  rw [← Finset.sum_range_sub (fun b => f b) j]
  refine Finset.sum_bij (fun b _ => b.val) (fun b hb => by simpa using hb) (fun b _ b' _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, by simp at hb; omega⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)

def tow (hW : R.HasCompatibleSubspaces) (hd : DegF R pt Δ) : Tow c.v c.L.l where
  hl := c.lne
  one a := (c.lw a).deg
  P := R.P
  act := R.act
  act_one := R.act_one
  act_mul := R.act_mul
  W₁ := R.W₁
  W₂ := R.W₂
  W₁_act := hW.W₁_act
  W₂_act := hW.W₂_act
  W_alt p a := by
    by_cases h : c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction (R.u p))
    · exact Or.inl (hW.ord p a h)
    · exact Or.inr (hW.non p a h)
  sd p a b := dgx Δ (pt p) a (b.val + 1) - dgx Δ (pt p) a b
  sd_ge p a b := by have := (hd p a b).1; linarith
  sd_le p a b := by have := (hd p a b).2.1; linarith
  sd_zero p a b := by rw [sub_eq_zero]; exact (hd p a b).2.2.1
  sd_one p a b := by rw [sub_eq_iff_eq_add']; exact (hd p a b).2.2.2
  sd_sum p a := by
    have h := sum_diff (fun j => dgx Δ (pt p) a j) (2 * Rank.r) le_rfl
    rw [Finset.filter_true_of_mem (fun b _ => b.is_lt)] at h
    rw [h, extendedDegree_top, extendedDegree_zero, sub_zero]
  Sim := R.Sim
  Sim_refl a p := hW.refl a p
  Sim_W := hW.sim

theorem tower_degree_eq_extendedDegree (hW : R.HasCompatibleSubspaces) (hd : DegF R pt Δ) (p : R.P) (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    (tow R pt Δ hW hd).dg p a j = dgx Δ (pt p) a j := by
  have h := sum_diff (fun j => dgx Δ (pt p) a j) j hj
  show ∑ b : Ixh with b.val < j, (dgx Δ (pt p) a (b.val + 1) - dgx Δ (pt p) a b) = _
  rw [h, extendedDegree_zero, sub_zero]

theorem tow_deg (hW : R.HasCompatibleSubspaces) (hd : DegF R pt Δ) (p : R.P) (j : InnerVertexIndex c.ι) :
    Δ.deg j (pt p) = (tow R pt Δ hW hd).dg p j.1 (j.2.val + 1) := by
  rw [tower_degree_eq_extendedDegree _ _ _ _ _ _ _ _ (by omega)]
  unfold dgx
  rw [dif_pos (by omega)]
  rfl

end TowerDegreeFunction
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace LevelPointCount
open TowerDegreeFunction
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) {X : FlagLevelScheme c (sJ fun _ => jA)} {M : ModelBaseChange₃ c.toCy X.toXL₀.f} (pt : R.P → M.A.Pt)
  {ν : NearbyCycles.TraitValuation c.𝒪} (Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)) (hW : R.HasCompatibleSubspaces) (hd : DegF R pt Δ)

theorem lev_eq {Jf : c.ι → Finset ℕ} {σ : c.ι → Set ℕ} (hσ : ∀ a, {b | (a, b) ∈ sJ Jf} = σ a) (a : c.ι) :
    c.lv (sJ Jf) a = (tow R pt Δ hW hd).lev a (σ a) := by
  show ParahoricSubgroup _ _ _ {b | (a, b) ∈ sJ Jf} = ParahoricSubgroup _ _ _ (σ a)
  rw [hσ a]

theorem setOf_mem_sJ_eq_sAll (a : c.ι) : {b | (a, b) ∈ sJ (fun _ : c.ι => jA)} = sAll := by
  ext b; simp only [sJ, sAll, Set.mem_ofPred_eq, Finset.mem_range]; omega

theorem setOf_mem_sJ_eq_sigP (i : InnerVertexIndex c.ι) (a : c.ι) :
    {b | (a, b) ∈ sJ (fun a' : c.ι => if a' = i.1 then jP (i.2.val + 1) else jA)} = levelForgettingVertex i a := by
  ext b; simp only [sJ, levelForgettingVertex, Set.mem_ofPred_eq]
  split_ifs <;> simp [indicesExcept, sAll, Finset.mem_erase, Finset.mem_range] <;> omega

def lay {Jf : c.ι → Finset ℕ} {X' : FlagLevelScheme c (sJ Jf)} {M' : ModelBaseChange₃ c.toCy X'.toXL₀.f} {σ : c.ι → Set ℕ}
    (hσ : ∀ a, {b | (a, b) ∈ sJ Jf} = σ a) (pt' : R.P → M'.A.Pt) (hs : Function.Surjective pt')
    (hi : ∀ p a, ∀ k ∈ c.lv (sJ Jf) a, pt' (R.mv p a k) = pt' p) (hl : ∀ x : M'.A.SpecialFibrePoints₂, ∃ y : M'.A.Pt, y.red = x) :
    IntegralPointsOfModel (tow R pt Δ hW hd) σ M'.A where
  pt := pt'
  surj := hs
  inv p a k hk := hi p a k (by rw [lev_eq R pt Δ hW hd hσ]; exact hk)
  lift := hl

theorem rd_lay {Jf : c.ι → Finset ℕ} {X' : FlagLevelScheme c (sJ Jf)} {M' : ModelBaseChange₃ c.toCy X'.toXL₀.f} {σ : c.ι → Set ℕ}
    (hσ : ∀ a, {b | (a, b) ∈ sJ Jf} = σ a) (pt' : R.P → M'.A.Pt) (hs : Function.Surjective pt')
    (hi : ∀ p a, ∀ k ∈ c.lv (sJ Jf) a, pt' (R.mv p a k) = pt' p) (hl : ∀ x : M'.A.SpecialFibrePoints₂, ∃ y : M'.A.Pt, y.red = x)
    (hp : PointHypotheses₃) (hJ : OkJ Jf) (hM : R.IsPtM M' pt') (a : c.ι) (h₁ : ∀ a', a' ≠ a → Jf a' = jA)
    (h₂ : Jf a = jA ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ Jf a = jP i) :
    (lay R pt Δ hW hd hσ pt' hs hi hl).ReductionInvariance a where
  s₁ p p' g g' hS hB hI := hp.redP c R Jf X' M' pt' a hJ hM p p' g g' hS hB fun b hb =>
    hI b (hb.imp_right fun h => by rw [← hσ a]; exact h)
  s₂ p p' hB he := by
    obtain ⟨k, hk, h⟩ := hp.simP c R Jf X' M' pt' a h₁ h₂ hM p p' he
    exact ⟨k, by rw [← lev_eq R pt Δ hW hd hσ]; exact hk, h⟩

theorem cnt_lay_of_correspondenceBaseChange {Jf : c.ι → Finset ℕ} {X' : FlagLevelScheme c (sJ Jf)} {M' : ModelBaseChange₃ c.toCy X'.toXL₀.f} {σ : c.ι → Set ℕ}
    (hσ : ∀ a, {b | (a, b) ∈ sJ Jf} = σ a) (pt' : R.P → M'.A.Pt) (hs : Function.Surjective pt')
    (hi : ∀ p a, ∀ k ∈ c.lv (sJ Jf) a, pt' (R.mv p a k) = pt' p) (hl : ∀ x : M'.A.SpecialFibrePoints₂, ∃ y : M'.A.Pt, y.red = x)
    (hp : PointHypotheses₃) (hS : sJ Jf ⊆ SIw c.ι) (hM : R.IsPtM M' pt') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) (g : LocalGL₃ (c.v a))
    (γ : HeckeCorrespondenceScheme₃ X' X' a j hj g) (Γ : NearbyCycles.ModelCorrespondence M'.A M'.A) (h1 : 1 ≤ j) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j)
    (hB : IsCorrespondenceBaseChange γ.toXC₀ M' M' Γ) :
    (lay R pt Δ hW hd hσ pt' hs hi hl).Cnt Γ a g where
  hk p := by
    have := (hp.cntM c R _ X' a j hj g γ M' Γ pt' hS h1 hg hB hM p).1
    rw [lev_eq R pt Δ hW hd hσ] at this; exact this
  kh p := by
    have := (hp.cntM c R _ X' a j hj g γ M' Γ pt' hS h1 hg hB hM p).2.1
    rw [lev_eq R pt Δ hW hd hσ] at this; exact this
  rel p y' hy := by
    obtain ⟨k, hk, h⟩ := ((hp.cntM c R _ X' a j hj g γ M' Γ pt' hS h1 hg hB hM p).2.2 y').1 hy
    exact ⟨k, by rw [← lev_eq R pt Δ hW hd hσ]; exact hk, h⟩

end LevelPointCount
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace DoubleCosetCorrespondence
open TowerDegreeFunction LevelPointCount

theorem lam_zero {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) : lam u l hl 0 = 1 := by
  ext i j
  simp [lam, diagonalPrimePowers, Matrix.one_apply]

theorem dcOp_one_apply_one {G A : Type} [Group G] [AddCommGroup A] (H : Subgroup G) (f : G → A) (hf : ∀ k ∈ H, f k = f 1) :
    doubleCosetOperator₄ H H 1 f 1 = f 1 := by
  have ho : MulAction.orbit H ((1 : G) : G ⧸ H) = {((1 : G) : G ⧸ H)} := by
    ext q
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, rfl⟩
      change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [QuotientGroup.eq]
      simpa using H.inv_mem h.2
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  unfold doubleCosetOperator₄
  rw [ho, finsum_mem_singleton, one_mul]
  apply hf
  have h2 : (((1 : G) : G ⧸ H).out : G ⧸ H) = ((1 : G) : G ⧸ H) := QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at h2
  simpa using h2

theorem allVertices_subset_iwahori (c : AllPlacesAboveLSetting) : sJ (fun _ : c.ι => jA) ⊆ SIw c.ι := fun x hx => ⟨hx.1, hx.2.1⟩

variable {c : AllPlacesAboveLSetting} (hm : ModelSchemeHypotheses) {X : FlagLevelScheme c (sJ fun _ => jA)} (M : ModelBaseChange₃ c.toCy X.toXL₀.f)

def xcU (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) (h1 : 1 ≤ j) : HeckeCorrespondenceScheme₃ X X a j hj (c.lm a j) :=
  Classical.choice (hm.correspondenceModelExists c _ _ X X a j hj (allVertices_subset_iwahori c) (allVertices_subset_iwahori c) h1 _ ((hm.grpM c).1 a j hj).2)

def modelCorrespondenceOperator (g : UOperatorIndex c.ι) : NearbyCycles.ModelCorrespondence M.A M.A :=
  if h : g.2.val = 0 then ((hm.modelBaseChangeExists₂ c).2.2.2.2.2 M.A).choose
  else ((hm.modelBaseChangeExists₂ c).2.2.1 _ _ X X g.1 g.2.val (by have := g.2.2; omega) _
    (xcU hm g.1 g.2.val (by have := g.2.2; omega) (by omega)) M M).choose

theorem uCr_zero (g : UOperatorIndex c.ι) (h : g.2.val = 0) :
    (modelCorrespondenceOperator hm M g).hk = LinearMap.id ∧ (modelCorrespondenceOperator hm M g).kh = LinearMap.id ∧ (∀ y' y, (modelCorrespondenceOperator hm M g).Rel y' y ↔ y' = y) ∧
      IsIso (modelCorrespondenceOperator hm M g).d₂ ∧ (modelCorrespondenceOperator hm M g).d₁ = (modelCorrespondenceOperator hm M g).d₂ := by
  have e : modelCorrespondenceOperator hm M g = ((hm.modelBaseChangeExists₂ c).2.2.2.2.2 M.A).choose := dif_pos h
  rw [e]
  exact ((hm.modelBaseChangeExists₂ c).2.2.2.2.2 M.A).choose_spec

theorem uCr_pos (g : UOperatorIndex c.ι) (h : 1 ≤ g.2.val) :
    IsCorrespondenceBaseChange (xcU hm g.1 g.2.val (by have := g.2.2; omega) h).toXC₀ M M (modelCorrespondenceOperator hm M g) := by
  have h' : ¬ g.2.val = 0 := by omega
  have e : modelCorrespondenceOperator hm M g = ((hm.modelBaseChangeExists₂ c).2.2.1 _ _ X X g.1 g.2.val (by have := g.2.2; omega) _
    (xcU hm g.1 g.2.val (by have := g.2.2; omega) h) M M).choose := dif_neg h'
  rw [e]
  exact ((hm.modelBaseChangeExists₂ c).2.2.1 _ _ X X g.1 g.2.val _ _ (xcU hm g.1 g.2.val _ _) M M).choose_spec

end DoubleCosetCorrespondence
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace IwahoriTowerCount
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence

variable {c : AllPlacesAboveLSetting} (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (R : GoodReductionInfiniteLevelPoints c) (hW : R.HasCompatibleSubspaces) {X : FlagLevelScheme c (sJ fun _ => jA)} (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
  (pt : R.P → M.A.Pt) (hM : R.IsPtM M pt) (hs : Function.Surjective pt)
  (hi : ∀ p a, ∀ k ∈ c.lv (sJ fun _ => jA) a, pt (R.mv p a k) = pt p) (hl : ∀ x : M.A.SpecialFibrePoints₂, ∃ y : M.A.Pt, y.red = x)
  {ν : NearbyCycles.TraitValuation c.𝒪} (hν : ν.v c.L.l = 1) (Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)) (hΔ : IsChainDegreeSystem M indexVertex Δ)

include hp hM hν hΔ in
theorem degree_formula_holds : DegF R pt Δ := fun p a b => hp.degP c R X M pt ν Δ hν hM hΔ p a b

abbrev iwahoriTower : Tow c.v c.L.l := tow R pt Δ hW (degree_formula_holds hp R M pt hM hν Δ hΔ)

abbrev iwahoriLevelPoints : IntegralPointsOfModel (iwahoriTower hp R hW M pt hM hν Δ hΔ) (fun _ => sAll) M.A :=
  lay R pt Δ hW (degree_formula_holds hp R M pt hM hν Δ hΔ) (σ := fun _ => sAll) setOf_mem_sJ_eq_sAll pt hs hi hl

theorem mv_one (p : R.P) (a : c.ι) : R.mv p a 1 = p := by
  simp [GoodReductionInfiniteLevelPoints.mv, Pi.mulSingle_one, R.act_one]

theorem mv_mul (p : R.P) (a : c.ι) (k g : LocalGL₃ (c.v a)) : R.mv p a (k * g) = R.mv (R.mv p a k) a g := by
  simp only [GoodReductionInfiniteLevelPoints.mv]; rw [Pi.mulSingle_mul, R.act_mul]

theorem iwahori_count_modelCorrespondenceOperator (g : UOperatorIndex c.ι) :
    (iwahoriLevelPoints hp R hW M pt hM hs hi hl hν Δ hΔ).Cnt (modelCorrespondenceOperator hm M g) g.1 ((iwahoriTower hp R hW M pt hM hν Δ hΔ).lm g.1 g.2.val) := by
  by_cases h : g.2.val = 0
  · have e : (iwahoriTower hp R hW M pt hM hν Δ hΔ).lm g.1 g.2.val = 1 := by
      show lam _ _ _ g.2.val = 1
      rw [h]; exact lam_zero _ _ _
    have hu := uCr_zero hm M g h
    have hf : ∀ p, ∀ k ∈ (iwahoriTower hp R hW M pt hM hν Δ hΔ).lev g.1 sAll,
        Finsupp.single (pt (R.mv p g.1 k)) (1 : ℤ) = Finsupp.single (pt (R.mv p g.1 1)) 1 := by
      intro p k hk
      rw [mv_one, hi p g.1 k (by rw [lev_eq R pt Δ hW _ setOf_mem_sJ_eq_sAll]; exact hk)]
    refine ⟨fun p => ?_, fun p => ?_, fun p y' hy => ?_⟩
    · rw [hu.1, LinearMap.id_apply, e]
      refine (dcOp_one_apply_one _ (fun x => Finsupp.single (pt (R.mv p g.1 x)) (1 : ℤ)) (hf p)).trans ?_ |>.symm
      exact congrArg (fun q => Finsupp.single (pt q) (1 : ℤ)) (mv_one R (p : R.P) g.1)
    · rw [hu.2.1, LinearMap.id_apply, e, inv_one]
      refine (dcOp_one_apply_one _ (fun x => Finsupp.single (pt (R.mv p g.1 x)) (1 : ℤ)) (hf p)).trans ?_ |>.symm
      exact congrArg (fun q => Finsupp.single (pt q) (1 : ℤ)) (mv_one R (p : R.P) g.1)
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [(hu.2.2.1 _ _).1 hy, e, one_mul]
      exact (congrArg pt (mv_one R p g.1)).symm
  · have h1 : 1 ≤ g.2.val := by omega
    have hj : g.2.val ≤ 2 * Rank.r := by have := g.2.2; omega
    exact cnt_lay_of_correspondenceBaseChange R pt Δ hW _ setOf_mem_sJ_eq_sAll pt hs hi hl hp (allVertices_subset_iwahori c) hM g.1 g.2.val hj _ (xcU hm g.1 g.2.val hj h1) _ h1
      ((hm.grpM c).1 g.1 g.2.val hj).2 (uCr_pos hm M g h1)

end IwahoriTowerCount
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace IwahoriDegreeMonotone
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount

theorem admissible_allVertices (ι : Type) : OkJ (fun _ : ι => jA) := fun _ =>
  ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega), le_rfl⟩

theorem deg_eq_extendedDegree_succ {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {A : NearbyCycles.IntegralModel₂ O K}
    {ι : Type} (Δ : NearbyCycles.DegreeFunctions ν A (InnerVertexIndex ι)) (y : A.Pt) (j : InnerVertexIndex ι) : Δ.deg j y = dgx Δ y j.1 (j.2.val + 1) := by
  unfold dgx
  rw [dif_pos (by omega)]
  rfl

variable {c : AllPlacesAboveLSetting} (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (R : GoodReductionInfiniteLevelPoints c) (hW : R.HasCompatibleSubspaces) {X : FlagLevelScheme c (sJ fun _ => jA)} (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
  (pt : R.P → M.A.Pt) (hM : R.IsPtM M pt) (hs : Function.Surjective pt)
  (hi : ∀ p a, ∀ k ∈ c.lv (sJ fun _ => jA) a, pt (R.mv p a k) = pt p) (hl : ∀ x : M.A.SpecialFibrePoints₂, ∃ y : M.A.Pt, y.red = x)
  {ν : NearbyCycles.TraitValuation c.𝒪} (hν : ν.v c.L.l = 1) (Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)) (hΔ : IsChainDegreeSystem M indexVertex Δ)

theorem rdI (a : c.ι) : (iwahoriLevelPoints hp R hW M pt hM hs hi hl hν Δ hΔ).ReductionInvariance a :=
  rd_lay R pt Δ hW _ setOf_mem_sJ_eq_sAll pt hs hi hl hp (admissible_allVertices c.ι) hM a (fun _ _ => rfl) (Or.inl rfl)

include hm hp hW hM hs hi hl hν hΔ in
theorem exists_move_of_rel (g : UOperatorIndex c.ι) (p : R.P) (y' : M.A.Pt) (h : (modelCorrespondenceOperator hm M g).Rel y' (pt p)) :
    ∃ p', pt p' = pt p ∧ y' = pt (R.mv p' g.1 (c.lm g.1 g.2.val)) := by
  obtain ⟨k, hk, e⟩ := (iwahori_count_modelCorrespondenceOperator hm hp R hW M pt hM hs hi hl hν Δ hΔ g).rel p y' h
  refine ⟨R.mv p g.1 k, (iwahoriLevelPoints hp R hW M pt hM hs hi hl hν Δ hΔ).inv p g.1 k hk, ?_⟩
  rw [← mv_mul]; exact e

include hm hp hW hM hs hi hl hν hΔ in
theorem deg_le_deg_of_rel (g : UOperatorIndex c.ι) (j : InnerVertexIndex c.ι) (y' y : M.A.Pt) (h : (modelCorrespondenceOperator hm M g).Rel y' y) : Δ.deg j y ≤ Δ.deg j y' := by
  by_cases h0 : g.2.val = 0
  · rw [((uCr_zero hm M g h0).2.2.1 y' y).1 h]
  obtain ⟨p, rfl⟩ := hs y
  obtain ⟨p', hp', rfl⟩ := exists_move_of_rel hm hp R hW M pt hM hs hi hl hν Δ hΔ g p y' h
  rw [deg_eq_extendedDegree_succ, deg_eq_extendedDegree_succ, ← hp']
  have hj : g.2.val ≤ 2 * Rank.r := by have := g.2.2; omega
  have hmo := hp.monoP c R X M pt ν Δ hν hM hΔ p' g.1
  by_cases ha : j.1 = g.1
  · rw [ha]; exact ((hmo.1 g.2.val hj).1 _)
  · exact le_of_eq ((hmo.2 g.2.val (by omega) hj _ ((hm.grpM c).1 g.1 g.2.val hj).2 j.1 ha _).symm)

include hm hp hW hM hs hi hl hν hΔ in
theorem strictI (j : InnerVertexIndex c.ι) (y' y : M.A.Pt) (h : (modelCorrespondenceOperator hm M (stI j)).Rel y' y) (he : Δ.deg j y' = Δ.deg j y) :
    ∃ m : ℕ, Δ.deg j y = m := by
  obtain ⟨p, rfl⟩ := hs y
  obtain ⟨p', hp', rfl⟩ := exists_move_of_rel hm hp R hW M pt hM hs hi hl hν Δ hΔ (stI j) p y' h
  rw [deg_eq_extendedDegree_succ, ← hp'] at he ⊢
  rw [deg_eq_extendedDegree_succ] at he
  have hmo := hp.monoP c R X M pt ν Δ hν hM hΔ p' j.1
  exact (hmo.1 (j.2.val + 1) (by omega)).2 he

end IwahoriDegreeMonotone
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace IwahoriBaseDatum
open TowerDegreeFunction LevelPointCount DoubleCosetCorrespondence IwahoriTowerCount IwahoriDegreeMonotone

structure Base (c : AllPlacesAboveLSetting) (ν : NearbyCycles.TraitValuation c.𝒪) : Type 2 where
  R : GoodReductionInfiniteLevelPoints c
  hW : R.HasCompatibleSubspaces
  X : FlagLevelScheme c (sJ fun _ => jA)
  M : ModelBaseChange₃ c.toCy X.toXL₀.f
  qp : M.A.QP
  pt : R.P → M.A.Pt
  hM : R.IsPtM M pt
  hs : Function.Surjective pt
  hi : ∀ p a, ∀ k ∈ c.lv (sJ fun _ => jA) a, pt (R.mv p a k) = pt p
  hl : ∀ x : M.A.SpecialFibrePoints₂, ∃ y : M.A.Pt, y.red = x
  hν : ν.v c.L.l = 1
  Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)
  hΔ : IsChainDegreeSystem M indexVertex Δ
  hF : LocalFunctionsComeFromModel M Δ

theorem vtx_mem_sJ_const (c : AllPlacesAboveLSetting) (i : InnerVertexIndex c.ι) : indexVertex i ∈ sJ (fun _ : c.ι => jA) := by
  have := i.2.2
  refine ⟨by simp [indexVertex], by simp [indexVertex]; omega, Finset.mem_range.2 (by simp [indexVertex]; omega)⟩

theorem base_ex (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (c : AllPlacesAboveLSetting) (ν : NearbyCycles.TraitValuation c.𝒪) (hν : ν.v c.L.l = 1) : Nonempty (Base c ν) := by
  obtain ⟨R⟩ := hp.ptEx c
  obtain ⟨X⟩ := hm.levelModelExists c (sJ fun _ => jA) (allVertices_subset_iwahori c)
  obtain ⟨M, qp⟩ := (hm.modelBaseChangeExists₂ c).2.1 _ X
  obtain ⟨pt, hM, hs, hi, hl⟩ := hp.ptS c R _ X M (allVertices_subset_iwahori c)
  obtain ⟨Δ, hΔ, hF⟩ := hm.degreesExist c (fun _ => jA) X M ν (InnerVertexIndex c.ι) indexVertex (vtx_mem_sJ_const c)
  exact ⟨⟨R, hp.ptW c R, X, M, qp, pt, hM, hs, hi, hl, hν, Δ, hΔ, hF⟩⟩

variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (B : Base c ν)

abbrev Base.T : Tow c.v c.L.l := iwahoriTower hp B.R B.hW B.M B.pt B.hM B.hν B.Δ B.hΔ
abbrev Base.L : IntegralPointsOfModel (B.T hp) (fun _ => sAll) B.M.A := iwahoriLevelPoints hp B.R B.hW B.M B.pt B.hM B.hs B.hi B.hl B.hν B.Δ B.hΔ
abbrev Base.U : UOperatorIndex c.ι → NearbyCycles.ModelCorrespondence B.M.A B.M.A := modelCorrespondenceOperator hm B.M

end IwahoriBaseDatum
end UnitaryVanishing
end
end
