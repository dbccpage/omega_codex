import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.HolomorphicUniformisation
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.EisensteinExtension
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.Osgood
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.HolomorphicSections
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.PolynomialDivisibility
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.AxisLineCharts
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GoodFormProducts
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

structure Gd (Γ : Subgroup (GL BlockIndex₅ F)) (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (k : ℕ) (f : InfiniteFrame F → ℂ) : Prop where
  mf : IsUnitaryModularForm Γ k f
  mod : HasLatticeModerateGrowth Λ k f
  bv : HasBoundaryValues f

theorem peterssonFactor_nonneg {Z : InfiniteFrame F} (h : IsNeg Z) : 0 ≤ petF Z :=
  Finset.prod_nonneg fun w _ => (Complex.pos_iff.1 (h w).det_pos).1.le

theorem dif_mul {f g : InfiniteFrame F → ℂ} {s : Set (InfiniteFrame F)} {x : InfiniteFrame F} (hf : DifferentiableWithinAt ℂ f s x)
    (hg : DifferentiableWithinAt ℂ g s x) : DifferentiableWithinAt ℂ (fun Z => f Z * g Z) s x := by
  letI : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
  exact DifferentiableWithinAt.mul hf hg

theorem differentiableOn_mul_boundary {c : Fin IwahoriModel.Rank.r} {f g : BoundaryCoordinates F c → ℂ} {s : Set (BoundaryCoordinates F c)} (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) : DifferentiableOn ℂ (fun z => f z * g z) s := by
  letI : NormedAddCommGroup (Matrix (BIx c) (BIx c) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (Matrix (BIx c) (BIx c) ℂ) := Matrix.normedSpace
  exact DifferentiableOn.mul hf hg

variable {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)}

theorem goodForm_const (c : ℂ) (k : ℕ) (hc : k = 0 ∨ c = 0) : Gd Γ Λ k fun _ => c := by
  refine ⟨⟨differentiableOn_const _, fun Z h _ _ => ?_, fun _ _ _ _ => rfl⟩,
    ⟨‖c‖ ^ 2, 0, fun Z _ H _ _ => ?_⟩, fun _ _ => ⟨fun _ => c, fun _ => differentiableOn_const _, fun _ _ _ => tendsto_const_nhds⟩⟩
  · rcases hc with rfl | rfl <;> simp
  · rcases hc with rfl | rfl <;> simp

theorem goodForm_mul {k k' : ℕ} {f g : InfiniteFrame F → ℂ} (hf : Gd Γ Λ k f) (hg : Gd Γ Λ k' g) :
    Gd Γ Λ (k + k') fun Z => f Z * g Z := by
  obtain ⟨C, c, h⟩ := hf.mod
  obtain ⟨C', c', h'⟩ := hg.mod
  refine ⟨⟨fun Z hZ => dif_mul (hf.mf.hol Z hZ) (hg.mf.hol Z hZ), fun Z e hZ he => ?_, fun γ hγ Z hZ => ?_⟩,
    ⟨C * C', c + c', fun Z hZ H hH hv => ?_⟩, fun γ hγ => ?_⟩
  · rw [← hf.mf.hom Z e hZ he, ← hg.mf.hom Z e hZ he]
    ring
  · rw [hf.mf.inv γ hγ Z hZ, hg.mf.inv γ hγ Z hZ]
  · have hp := peterssonFactor_nonneg hZ
    have h1 := h Z hZ H hH hv
    have h2 := h' Z hZ H hH hv
    have e : ‖f Z * g Z‖ ^ 2 * petF Z ^ (k + k') = (‖f Z‖ ^ 2 * petF Z ^ k) * (‖g Z‖ ^ 2 * petF Z ^ k') := by
      rw [norm_mul]; ring
    have hH0 : 0 < H := by linarith
    rw [e, Real.rpow_add hH0]
    have := mul_le_mul h1 h2 (by positivity) ((by positivity : 0 ≤ ‖f Z‖ ^ 2 * petF Z ^ k).trans h1)
    linarith
  · obtain ⟨v, hv, hl⟩ := hf.bv γ hγ
    obtain ⟨v', hv', hl'⟩ := hg.bv γ hγ
    exact ⟨fun δ => v δ * v' δ, fun c => differentiableOn_mul_boundary (hv c) (hv' c), fun ζ δ hs => (hl ζ δ hs).mul (hl' ζ δ hs)⟩

theorem goodForm_pow {k : ℕ} {f : InfiniteFrame F → ℂ} (hf : Gd Γ Λ k f) (e : ℕ) : Gd Γ Λ (e * k) fun Z => f Z ^ e := by
  induction e with
  | zero => simpa using goodForm_const (Γ := Γ) (Λ := Λ) 1 0 (Or.inl rfl)
  | succ e ih =>
    have := goodForm_mul ih hf
    simpa [pow_succ, Nat.succ_mul] using this

structure IsNonvanishingFamily (k : ℕ) {ι : Type} (f : ι → InfiniteFrame F → ℂ) : Prop where
  int : ∀ Z, IsNeg Z → ∃ i, f i Z ≠ 0
  boundary₂ : ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
  low : ∃ c : ℝ, 0 < c ∧ ∀ Z, IsNeg Z → ∃ i, c ≤ ‖f i Z‖ ^ 2 * petF Z ^ k

theorem tendsto_of_pow {x : ℕ → ℂ} {p : ℕ} (h : Tendsto (fun m => x m ^ p) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ p) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have := hN m hm
  simp only [dist_zero_right, norm_pow] at this ⊢
  exact lt_of_pow_lt_pow_left₀ p hε.le this

theorem isNonvanishingFamily_pow {k p : ℕ} {ι : Type} {f : ι → InfiniteFrame F → ℂ} (h : IsNonvanishingFamily k f) (hp : p ≠ 0) :
    IsNonvanishingFamily (p * k) fun i Z => f i Z ^ p := by
  obtain ⟨c, hc, hl⟩ := h.low
  refine ⟨fun Z hZ => ?_, fun g hg ζ δ hs => ?_, c ^ p, by positivity, fun Z hZ => ?_⟩
  · obtain ⟨i, hi⟩ := h.int Z hZ
    exact ⟨i, pow_ne_zero _ hi⟩
  · obtain ⟨i, hi⟩ := h.boundary₂ g hg ζ δ hs
    exact ⟨i, fun h' => hi (tendsto_of_pow h')⟩
  · obtain ⟨i, hi⟩ := hl Z hZ
    refine ⟨i, ?_⟩
    have := pow_le_pow_left₀ hc.le hi p
    calc c ^ p ≤ _ := this
      _ = _ := by rw [norm_pow]; ring

theorem isNonvanishingFamily_of_contains {k : ℕ} {ι κ : Type} {f : ι → InfiniteFrame F → ℂ} {g : κ → InfiniteFrame F → ℂ} (h : IsNonvanishingFamily k f)
    (e : ∀ i, ∃ i', g i' = f i) : IsNonvanishingFamily k g := by
  choose r hr using e
  obtain ⟨c, hc, hl⟩ := h.low
  refine ⟨fun Z hZ => ?_, fun γ hγ ζ δ hs => ?_, c, hc, fun Z hZ => ?_⟩
  · obtain ⟨i, hi⟩ := h.int Z hZ
    exact ⟨r i, by rwa [hr]⟩
  · obtain ⟨i, hi⟩ := h.boundary₂ γ hγ ζ δ hs
    exact ⟨r i, by rwa [hr]⟩
  · obtain ⟨i, hi⟩ := hl Z hZ
    exact ⟨r i, by rwa [hr]⟩

theorem family_of_isNonvanishingFamily {k M n : ℕ} {f : Fin M → InfiniteFrame F → ℂ} (hA : Arith Γ Λ n) (hg : ∀ i, Gd Γ Λ k (f i)) (h : IsNonvanishingFamily k f) :
    FormFamilyWithoutCommonZero Γ k f :=
  ⟨fun i => (hg i).mf, ⟨Λ, hA.fg, hA.span, fun i => (hg i).mod⟩, fun i => (hg i).bv, h.int, h.boundary₂, h.low⟩
end GoodFormProducts
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In PullbackCoverOpen ev evB wt)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (LocalSectionFamily₂)
namespace GoodFormProducts
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)

structure IsSectionWithGoodForms (m : ℕ) (s : LocalSectionFamily₂ ω a) (φ : u.J → InfiniteFrame F → ℂ) : Prop where
  sec : ω.Sec a m s
  rep : u.Rep m s φ
  gd : ∀ j, Gd (u.Γ j) (u.Λ j) (2 * m) (φ j)

variable {u}
theorem isSectionWithGoodForms_mul {m m' : ℕ} {s s' : LocalSectionFamily₂ ω a} {φ φ' : u.J → InfiniteFrame F → ℂ} (h : IsSectionWithGoodForms u m s φ) (h' : IsSectionWithGoodForms u m' s' φ') :
    IsSectionWithGoodForms u (m + m') (s * s') fun j Z => φ j Z * φ' j Z := by
  refine ⟨UnitarySimilitudeShimura.AutomorphicAmpleness.sc_mul m m' s s' h.sec h'.sec, fun i j Z hh hZ => ?_, fun j => ?_⟩
  · rw [Pi.mul_apply, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, h.rep i j Z hh hZ, h'.rep i j Z hh hZ, pow_add]
    ring
  · rw [mul_add]
    exact goodForm_mul (h.gd j) (h'.gd j)

theorem isSectionWithGoodForms_pow {m : ℕ} {s : LocalSectionFamily₂ ω a} {φ : u.J → InfiniteFrame F → ℂ} (h : IsSectionWithGoodForms u m s φ) (e : ℕ) :
    IsSectionWithGoodForms u ((e + 1) * m) (s ^ (e + 1)) fun j Z => φ j Z ^ (e + 1) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have := isSectionWithGoodForms_mul ih h
    rw [← Nat.succ_mul, ← pow_succ] at this
    simpa only [← pow_succ] using this

variable (u) in
def GoodFormSections (m₀ m : ℕ) : Set (LocalSectionFamily₂ ω a) := {s | ∃ φ, IsSectionWithGoodForms u (m * m₀) s φ}

theorem stab [IsAffineHom a] {n : ℕ} (hs : SmoothOfRelativeDimension n f) (m₀ : ℕ) :
    ∃ (e : ℕ) (T : Set (LocalSectionFamily₂ ω a)) (p : T → u.J → InfiniteFrame F → ℂ), T.Finite ∧ (∀ t : T, IsSectionWithGoodForms u (wt e * m₀) t.1 (p t)) ∧
      ∀ j j' Z Z', IsNeg Z → IsNeg Z' → (∀ t t' : T, p t j Z * p t' j' Z' = p t' j Z * p t j' Z') →
        ∀ e' ≥ e, ∀ s s' φ φ', IsSectionWithGoodForms u (wt e' * m₀) s φ → IsSectionWithGoodForms u (wt e' * m₀) s' φ' →
          φ j Z * φ' j' Z' = φ' j Z * φ j' Z' := by
  have hsm := hs.smooth
  let _ : ∀ i, Algebra ℂ Γ(Y, PullbackCoverOpen ω a i) := fun i => UnitarySimilitudeShimura.AutomorphicAmpleness.algOn f _
  have hA : ∀ i, algebraMap ℂ Γ(Y, PullbackCoverOpen ω a i) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f (PullbackCoverOpen ω a i) := fun i => rfl
  have _ : ∀ i, Algebra.FiniteType ℂ Γ(Y, PullbackCoverOpen ω a i) := fun i => by
    have sm : Algebra.Smooth ℂ Γ(Y, PullbackCoverOpen ω a i) := UnitarySimilitudeShimura.AutomorphicAmpleness.rho_smooth hsm ((ω.aff i).preimage a)
    infer_instance
  obtain ⟨e, T, hfin, hT, -, hB⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.stab_fin (A := fun i => Γ(Y, PullbackCoverOpen ω a i)) (GoodFormSections u m₀)
    (fun m m' s s' ⟨φ, h⟩ ⟨φ', h'⟩ => ⟨_, by rw [add_mul]; exact isSectionWithGoodForms_mul h h'⟩)
  choose p hp using fun t : T => hT t.2
  refine ⟨e, T, p, hfin, hp, fun j j' Z Z' hZ hZ' hrel e' he' s s' φ φ' hs₁ hs₂ => ?_⟩
  let y : ComplexPointsOver f := ⟨u.π j Z, u.ovr j Z hZ⟩
  let y' : ComplexPointsOver f := ⟨u.π j' Z', u.ovr j' Z' hZ'⟩
  obtain ⟨i, hy⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_mem_pullbackCoverOpen ω a y
  obtain ⟨i', hy'⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_mem_pullbackCoverOpen ω a y'
  have v₁ : ∀ m (t : LocalSectionFamily₂ ω a) ψ, u.Rep m t ψ → evB (hA i) y hy (t i) = ψ j Z * u.φ i j Z ^ m := fun m t ψ h => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ hy]
    exact h i j Z hy hZ
  have v₂ : ∀ m (t : LocalSectionFamily₂ ω a) ψ, u.Rep m t ψ → evB (hA i') y' hy' (t i') = ψ j' Z' * u.φ i' j' Z' ^ m := fun m t ψ h => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ hy']
    exact h i' j' Z' hy' hZ'
  have n₁ : u.φ i j Z ≠ 0 := u.φ_ne i j Z hZ (by rw [Scheme.Hom.comp_preimage]; exact hy)
  have n₂ : u.φ i' j' Z' ≠ 0 := u.φ_ne i' j' Z' hZ' (by rw [Scheme.Hom.comp_preimage]; exact hy')
  have h1 := hB i i' (evB (hA i) y hy) (evB (hA i') y' hy') (fun t ht t' ht' => by
    have := hrel ⟨t, ht⟩ ⟨t', ht'⟩
    rw [v₁ _ _ _ (hp ⟨t, ht⟩).rep, v₂ _ _ _ (hp ⟨t', ht'⟩).rep, v₁ _ _ _ (hp ⟨t', ht'⟩).rep,
      v₂ _ _ _ (hp ⟨t, ht⟩).rep]
    linear_combination (u.φ i j Z ^ (wt e * m₀) * u.φ i' j' Z' ^ (wt e * m₀)) * this)
    e' he' s ⟨φ, hs₁⟩ s' ⟨φ', hs₂⟩
  rw [v₁ _ _ _ hs₁.rep, v₂ _ _ _ hs₂.rep, v₁ _ _ _ hs₂.rep, v₂ _ _ _ hs₁.rep] at h1
  have hc : u.φ i j Z ^ (wt e' * m₀) * u.φ i' j' Z' ^ (wt e' * m₀) ≠ 0 := mul_ne_zero (pow_ne_zero _ n₁) (pow_ne_zero _ n₂)
  exact mul_left_cancel₀ hc (by linear_combination h1)

section
variable [IsQuasiCompactSeparated Y] [SmoothOfRelativeDimension (unitaryDomainDim F) f] [IsAffineHom a]

theorem exists_isSectionWithGoodForms_eisenstein (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hS : SiegAll F) (j : u.J) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (m : ℕ)
    (hL : IsSemi L) (hk : IsWt (2 * m)) : ∃ s φ, IsSectionWithGoodForms u m s φ ∧ φ j = poincareEisensteinSeries (u.Γ j) L (2 * m) ∧ ∀ j', j' ≠ j → φ j' = 0 := by
  obtain ⟨s, h1, h2⟩ := he F X Y f ω a u hS j L m hL hk
  refine ⟨s, _, ⟨h1, h2, fun j' => ?_⟩, ?_, fun j' e => ?_⟩
  · by_cases e : j' = j
    · subst e
      have := hae F hS (u.Γ j') (u.Λ j') u.n L (2 * m) (u.ari j') hL hk
      simpa using (⟨this.1, this.2.1, this.2.2.1⟩ : Gd (u.Γ j') (u.Λ j') (2 * m) (poincareEisensteinSeries (u.Γ j') L (2 * m)))
    · simpa [e] using goodForm_const (Γ := u.Γ j') (Λ := u.Λ j') 0 (2 * m) (Or.inr rfl)
  · funext Z
    simp
  · funext Z
    simp [e]

theorem comp (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hf : SeriesFamilyNoCommonZero) (hS : SiegAll F) (j : u.J) :
    ∃ (m M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (φ : Fin M → u.J → InfiniteFrame F → ℂ), 0 < m ∧ (∀ i, IsSectionWithGoodForms u m (s i) (φ i)) ∧
      IsNonvanishingFamily (2 * m) fun i => φ i j := by
  obtain ⟨M, K, L, k, hK, ⟨m, rfl⟩, hk, hfam⟩ := hf F hS (u.Γ j) (u.Λ j) u.n (u.ari j) 2 two_pos
  have key : ∀ i, ∃ s φ, IsSectionWithGoodForms u m s φ ∧ φ j = fun Z => poincareEisensteinSeries (u.Γ j) (L i) (k i) Z ^ (2 * m / k i) := fun i => by
    obtain ⟨hL, ⟨⟨r, hr⟩, hlt⟩, ⟨p, hp⟩⟩ := hk i
    have e2 : k i = 2 * r := by omega
    obtain ⟨s₀, φ₀, h, h₁, -⟩ := exists_isSectionWithGoodForms_eisenstein (u := u) he hae hS j (L i) r hL (e2 ▸ ⟨⟨r, hr⟩, hlt⟩)
    rw [e2] at hp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by
      have : p ≠ 0 := by rintro rfl; omega
      omega⟩
    have hm : (p' + 1) * r = m := by
      have : 2 * ((p' + 1) * r) = 2 * m := by rw [hp]; ring
      omega
    refine ⟨_, _, hm ▸ isSectionWithGoodForms_pow h p', ?_⟩
    funext Z
    have hd : 2 * m / k i = p' + 1 := by
      rw [e2, hp]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [hd, h₁, e2]
  choose s φ hs hφ using key
  refine ⟨m, M, s, φ, by omega, hs, ?_⟩
  have : (fun i => φ i j) = fun i Z => poincareEisensteinSeries (u.Γ j) (L i) (k i) Z ^ (2 * m / k i) := funext hφ
  rw [this]
  exact ⟨hfam.int, hfam.boundary₂, hfam.low⟩

theorem sep (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hs : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], InteriorNonvanishingSeparation F)
    (hS : SiegAll F) {m₀ : ℕ} (e : ℕ) (hm : 0 < m₀) (j j' : u.J) (Z Z' : InfiniteFrame F) (hZ : IsNeg Z) (hZ' : IsNeg Z')
    (h : ∀ e' ≥ e, ∀ s s' φ φ', IsSectionWithGoodForms u (wt e' * m₀) s φ → IsSectionWithGoodForms u (wt e' * m₀) s' φ' →
      φ j Z * φ' j' Z' = φ' j Z * φ j' Z') : u.π j Z = u.π j' Z' := by
  by_contra hne
  have key : ∀ k₀ : ℕ, ∃ e' ≥ e, k₀ ≤ 2 * (wt e' * m₀) ∧ IsWt (2 * (wt e' * m₀)) := fun k₀ => by
    have h1 : e + k₀ + 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1 ≤ wt (e + k₀ + 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r) := Nat.self_le_factorial _
    have h2 : wt (e + k₀ + 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r) ≤ wt (e + k₀ + 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r) * m₀ := Nat.le_mul_of_pos_right _ hm
    exact ⟨e + k₀ + 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r, by omega, by omega, ⟨_, two_mul _⟩, by omega⟩
  by_cases hj : j = j'
  · subst hj
    have hno : ¬ ∃ γ ∈ u.Γ j, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ.val Z) h := fun hx =>
      hne ((u.eq_iff j j Z Z' hZ hZ').2 ⟨rfl, hx⟩)
    obtain ⟨L, L', hL, hL', k₀, hk⟩ := (hs F (u.Γ j) (u.Λ j) u.n (u.ari j) Z hZ).2 Z' hZ' hno
    obtain ⟨e', he', h1, h2⟩ := key k₀
    obtain ⟨s, φ, hs₁, a₁, -⟩ := exists_isSectionWithGoodForms_eisenstein (u := u) he hae hS j L _ hL h2
    obtain ⟨s', φ', hs₂, a₂, -⟩ := exists_isSectionWithGoodForms_eisenstein (u := u) he hae hS j L' _ hL' h2
    have := h e' he' s s' φ φ' hs₁ hs₂
    rw [a₁, a₂] at this
    exact hk _ h1 h2 (by linear_combination this)
  · obtain ⟨L, hL, k₁, hk₁⟩ := (hs F (u.Γ j) (u.Λ j) u.n (u.ari j) Z hZ).1
    obtain ⟨L', hL', k₂, hk₂⟩ := (hs F (u.Γ j') (u.Λ j') u.n (u.ari j') Z' hZ').1
    obtain ⟨e', he', h1, h2⟩ := key (k₁ + k₂)
    obtain ⟨s, φ, hs₁, a₁, -⟩ := exists_isSectionWithGoodForms_eisenstein (u := u) he hae hS j L _ hL h2
    obtain ⟨s', φ', hs₂, a₂, b₂⟩ := exists_isSectionWithGoodForms_eisenstein (u := u) he hae hS j' L' _ hL' h2
    have := h e' he' s s' φ φ' hs₁ hs₂
    rw [a₁, a₂, b₂ j hj] at this
    simp only [Pi.zero_apply, zero_mul] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hk₁ _ (by omega) h2 h0
    · exact hk₂ _ (by omega) h2 h0
end
end GoodFormProducts
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (wt)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (LocalSectionFamily₂)
namespace GoodFormProducts
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {u : Unif F f ω a}

theorem assemble {I : Type} [Fintype I] {k : ℕ} (hk : 0 < k) (S : I → LocalSectionFamily₂ ω a) (Φ : I → u.J → InfiniteFrame F → ℂ)
    (hSF : ∀ i, IsSectionWithGoodForms u k (S i) (Φ i)) (hFC : ∀ j, IsNonvanishingFamily (2 * k) fun i => Φ i j)
    (hsp : ∀ j j' Z Z', IsNeg Z → IsNeg Z' → (∀ i i', Φ i j Z * Φ i' j' Z' = Φ i' j Z * Φ i j' Z') →
      u.π j Z = u.π j' Z') : ∃ k M s φ, u.Fam k M s φ := by
  let E := Fintype.equivFin I
  refine ⟨k, Fintype.card I, fun i => S (E.symm i), fun i => Φ (E.symm i), hk, fun i => (hSF _).sec,
    fun i => (hSF _).rep, fun j => family_of_isNonvanishingFamily (u.ari j) (fun i => (hSF _).gd j) (isNonvanishingFamily_of_contains (hFC j) fun i => ⟨E i, by simp⟩),
    fun t => Set.Subsingleton.finite ?_⟩
  rintro y ⟨j, Z, c, hZ, rfl, h⟩ y' ⟨j', Z', c', hZ', rfl, h'⟩
  refine hsp j j' Z Z' hZ hZ' fun i i' => ?_
  have a₁ := h (E i)
  have a₂ := h (E i')
  have b₁ := h' (E i)
  have b₂ := h' (E i')
  simp only [Equiv.symm_apply_apply] at a₁ a₂ b₁ b₂
  rw [a₁, a₂, b₁, b₂]
  ring
end GoodFormProducts
open GoodFormProducts in
theorem existsSectionFamily_of_series (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hf : SeriesFamilyNoCommonZero)
    (hs : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], InteriorNonvanishingSeparation F) : ExistsSectionFamily := by
  intro F _ _ _ X Y _ f _ ω a _ u hS
  have hsm : SmoothOfRelativeDimension (unitaryDomainDim F) f := inferInstance
  choose m M s φ hm hsf hfc using comp (u := u) he hae hf hS
  have hm₀ : 0 < ∏ j, m j := Finset.prod_pos fun j _ => hm j
  generalize hd : ∏ j, m j = m₀ at hm₀
  have hq : ∀ j, m₀ / m j * m j = m₀ := fun j =>
    Nat.div_mul_cancel (hd ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ j))
  obtain ⟨e, T, p, hfin, hp, hsep⟩ := stab (u := u) hsm m₀
  have hW : 0 < wt e := Nat.factorial_pos _
  have hr : ∀ j, ∃ r, r + 1 = wt e * (m₀ / m j) := fun j => by
    have h1 : 0 < m₀ / m j := Nat.pos_of_ne_zero fun h0 => by
      have := hq j
      rw [h0, zero_mul] at this
      omega
    exact ⟨wt e * (m₀ / m j) - 1, Nat.sub_add_cancel (Nat.mul_pos hW h1)⟩
  choose r hr using hr
  have hw : ∀ j, (r j + 1) * m j = wt e * m₀ := fun j => by rw [hr, mul_assoc, hq]
  have _ : Fintype T := hfin.fintype
  refine assemble (u := u) (I := (Σ j, Fin (M j)) ⊕ T) (k := wt e * m₀) (Nat.mul_pos hW hm₀)
    (Sum.elim (fun x => s x.1 x.2 ^ (r x.1 + 1)) fun t => t.1)
    (Sum.elim (fun x j Z => φ x.1 x.2 j Z ^ (r x.1 + 1)) p) ?_ (fun j => ?_) fun j j' Z Z' hZ hZ' h => ?_
  · rintro (⟨j, i⟩ | t)
    · have := isSectionWithGoodForms_pow (hsf j i) (r j)
      rw [hw j] at this
      exact this
    · exact hp t
  · have := isNonvanishingFamily_pow (hfc j) (Nat.succ_ne_zero (r j))
    rw [show (r j).succ * (2 * m j) = 2 * (wt e * m₀) by rw [← hw j, Nat.succ_eq_add_one]; ring] at this
    exact isNonvanishingFamily_of_contains this fun i => ⟨Sum.inl ⟨j, i⟩, rfl⟩
  · exact sep (u := u) he hae hs hS e hm₀ j j' Z Z' hZ hZ'
      (hsep j j' Z Z' hZ hZ' fun t t' => h (Sum.inr t) (Sum.inr t'))
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (osgood)
open UniformisedCompactification.EisensteinAlgebraicity (ext)
namespace SeriesExtension

theorem growAll_of (hGr : PeterssonGrowth.GrowthWithIndependentExponents) (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DiscMajorantPolynomialGrowth F)
    (hBr : BranchLiftsWithMonodromy) (hPi : PiHol) : GrowAll := by
  intro F _ _ _ X Y _ f _ ω a _ u hSieg j L m hL hW i W hWa hle _ hA hd hic n P hinj hfin
  exact hGr hAN hTD hBr hPi F X Y f ω a u hSieg j L m i hL hW W hWa hle hA hd hic n P hinj hfin

theorem eisenstein_seriesAreSections_of_growth (hGr : PeterssonGrowth.GrowthWithIndependentExponents) (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DiscMajorantPolynomialGrowth F)
    (hBr : BranchLiftsWithMonodromy) (hPi : PiHol) : EisensteinSeriesAreSections :=
  eisenstein_seriesAreSections_of_growth_extension hAN (growAll_of hGr hAN hTD hBr hPi) ext

theorem eisenstein_seriesAreSections_of_growth_osgood (hGr : PeterssonGrowth.GrowthWithIndependentExponents) (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DiscMajorantPolynomialGrowth F)
    (hBr : BranchLiftsWithMonodromy) : EisensteinSeriesAreSections :=
  eisenstein_seriesAreSections_of_growth hGr hAN hTD hBr (piHol osgood)

end SeriesExtension
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev algOn jpA evA rho)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.CentredSheetCoordinates
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
open FrameCoordinateChange
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

def centredCoord {n : ℕ} {W : Y.Opens} (t : Fin n → Γ(Y, W)) (y₀ p : ComplexPointsOver f) : Fin n → ℂ := fun k => ev W (t k) p - ev W (t k) y₀

theorem centredCoord_self {n : ℕ} {W : Y.Opens} (t : Fin n → Γ(Y, W)) (y₀ : ComplexPointsOver f) : centredCoord t y₀ y₀ = 0 := by
  funext k; simp [centredCoord]

theorem secAt [hs : SmoothOfRelativeDimension (unitaryDomainDim F) f] (u : Unif F f ω a) (j : u.J) (Z₀ : InfiniteFrame F) (hZ₀ : IsNeg Z₀) :
    ∃ (W : Y.Opens) (t : Fin (unitaryDomainDim F) → Γ(Y, W)) (v : (Fin (unitaryDomainDim F) → ℂ) → InfiniteFrame F) (r : ℝ) (γ : GL BlockIndex₅ F)
      (h₀ : PlacewiseMatrix F), 0 < r ∧ In (ptOf u j Z₀ hZ₀) W ∧ DifferentiableOn ℂ v (ball 0 r) ∧
      (∀ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) r, IsNeg (v z)) ∧ γ ∈ u.Γ j ∧ placeDetProduct h₀ ≠ 0 ∧
      v 0 = changeFrame₂ (actF γ.val Z₀) h₀ ∧ ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), In p W ∧ centredCoord t (ptOf u j Z₀ hZ₀) p ∈ ball 0 r ∧
        u.π j (v (centredCoord t (ptOf u j Z₀ hZ₀) p)) = p.1 := by
  obtain ⟨i, hi⟩ := exists_chart u j Z₀ hZ₀
  obtain ⟨W, hW, hy, hle, hst⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_std hs hi
  let := algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension (unitaryDomainDim F) ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) (unitaryDomainDim F)
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = specMapOfRingHom₂ (algebraMap ℂ Γ(Y, W)) := UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j', v, hv, -, hz⟩ := u.hol i Γ(Y, W) (unitaryDomainDim F) hW.fromSpec (evA (ptOf u j Z₀ hZ₀) W hy) hf hU
  have hA : algebraMap ℂ Γ(Y, W) = rho f W := rfl
  obtain ⟨q, hq⟩ : ∃ q : (Fin (unitaryDomainDim F) → ℂ) → ComplexPointsOver f, q = fun z => jpA hW hA (c.σ z) := ⟨_, rfl⟩
  have hq1 : ∀ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) c.r, (q z).1 = u.π j' (v z) := fun z hz' => by
    rw [(hz z hz').2, hq]; rfl
  have hqW : ∀ z, In (q z) W := fun z => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA _
  have hev : ∀ z b, ev W b (q z) = c.σ z b := fun z b => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom hW hA _ b
  have hq0 : q 0 = ptOf u j Z₀ hZ₀ := by
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW 0) hy fun b => ?_
    rw [hev, c.ctr, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]
  have h00 : (0 : Fin (unitaryDomainDim F) → ℂ) ∈ ball 0 c.r := mem_ball_self c.pos
  have e0 : u.π j Z₀ = u.π j' (v 0) := by rw [← hq1 0 h00, hq0]; rfl
  obtain ⟨rfl, γ, hγ, h₀, hh₀, e₀⟩ := (u.eq_iff j j' Z₀ (v 0) hZ₀ (hz 0 h00).1).1 e0
  obtain ⟨t, ht⟩ := c.crd
  refine ⟨W, t, v, c.r, γ, h₀, c.pos, hy, hv, fun z hz' => (hz z hz').1, hγ, hh₀, e₀, ?_⟩
  obtain ⟨S, ε', hε', hS⟩ := c.nhd 1 one_pos
  have e1 : ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), ∀ s ∈ S, ‖ev W s p - ev W s (ptOf u j Z₀ hZ₀)‖ < ε' := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε' hε'
  filter_upwards [e1, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in hy] with p h1 h2
  obtain ⟨z, hz', e⟩ := hS (evA p W h2) fun s hs' => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]; exact h1 s hs'
  have hzb : z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) c.r := ball_subset_ball (min_le_left _ _) hz'
  have hqp : q z = p := UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW z) h2 fun b => by rw [hev, e, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]
  have hzc : centredCoord t (ptOf u j Z₀ hZ₀) p = z := by
    funext k
    simp only [centredCoord]
    rw [← hqp, hev, ht z hzb k, ← UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply _ W hy]
    ring
  rw [hzc]
  exact ⟨h2, hzb, by rw [← hq1 z hzb, hqp]⟩

theorem cov_of_sheets {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : Continuous p)
    (H : ∀ x : B, ∃ (V : Set B) (ι : Type) (s : ι → V → E), Nonempty ι ∧ IsOpen V ∧ x ∈ V ∧ (∀ i, Continuous (s i)) ∧
      (∀ i y, p (s i y) = y) ∧ (∀ e, p e ∈ V → ∃ i y, s i y = e) ∧ (∀ i i' y y', s i y = s i' y' → i = i') ∧
      ∀ i, IsOpen (Set.range (s i))) : IsCoveringMap p := by
  have key : ∀ x : B, ∃ (ι : Type) (_ : TopologicalSpace ι) (_ : DiscreteTopology ι) (t : Bundle.Trivialization ι p),
      x ∈ t.baseSet := by
    intro x
    obtain ⟨V, ι, s, hι, hVo, hxV, hsc, hps, hex, hdis, hop⟩ := H x
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    have : Nonempty (B → E) := ⟨fun _ => s hι.some ⟨x, hxV⟩⟩
    refine ⟨ι, inferInstance, inferInstance, hVo.trivializationDiscrete (fun i => Set.range (s i)) V
      (fun i W hW => ⟨fun h => (h.preimage hp).inter (hop i), fun h => ?_⟩) (fun i => ?_) (fun i => ?_) ?_ ?_, hxV⟩
    · have h1 : IsOpen ((s i) ⁻¹' (p ⁻¹' W ∩ Set.range (s i))) := h.preimage (hsc i)
      have h2 := hVo.isOpenMap_subtype_val _ h1
      convert h2 using 1
      ext b
      constructor
      · intro hb
        refine ⟨⟨b, hW hb⟩, ⟨?_, ⟨_, rfl⟩⟩, rfl⟩
        show p _ ∈ W
        rw [hps]
        exact hb
      · rintro ⟨y, ⟨hy, -⟩, rfl⟩
        have : p (s i y) ∈ W := hy
        rwa [hps] at this
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ e
      rw [hps, hps] at e
      rw [Subtype.ext e]
    · intro b hb
      exact ⟨s i ⟨b, hb⟩, ⟨_, rfl⟩, hps _ _⟩
    · intro i i' hne
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨y', e⟩
      exact hne (hdis _ _ _ _ e.symm)
    · intro e he
      obtain ⟨i, y, rfl⟩ := hex e he
      exact Set.mem_iUnion.2 ⟨i, _, rfl⟩
  choose ι i1 i2 t ht using key
  exact IsCoveringMap.mk p ι t ht
end UnitaryCusps.CentredSheetCoordinates
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.CentredSheetCoordinates
variable [IwahoriModel.Rank]
open UniformisedCompactification (osgood)
open FrameCoordinateChange
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

abbrev TauDomain (F : Type) [Field F] [NumberField F] [IsCMField F] : Type := {ζ : PlacewiseMatrix F // InDom ζ}

def frameTauCoord (Z : InfiniteFrame F) : PlacewiseMatrix F := fun w => matrixTauCoord (Z w)

theorem frameTauCoord_stdFrame (ζ : PlacewiseMatrix F) : frameTauCoord (standardFrame ζ) = ζ := by
  funext w
  simp [frameTauCoord, matrixTauCoord, standardFrame]

theorem frameTauCoord_frameChange (Z : InfiniteFrame F) {h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0) : frameTauCoord (changeFrame₂ Z h) = frameTauCoord Z := by
  funext w
  exact matrixTauCoord_mul _ _ (det_ne_zero_of_detProd_ne_zero h hh w)

theorem exists_stdFrame_frameTauCoord_eq {Z : InfiniteFrame F} (hb : IsBottomBlockInvertible Z) : ∃ h : PlacewiseMatrix F, placeDetProduct h ≠ 0 ∧ standardFrame (frameTauCoord Z) = changeFrame₂ Z h := by
  refine ⟨fun w => (Z w).toRows₂⁻¹, Finset.prod_ne_zero_iff.2 fun w _ => ?_, ?_⟩
  · rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hb w)
  · funext w
    have e : ∀ (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ),
        z * h = fromRows (z.toRows₁ * h) (z.toRows₂ * h) := by
      intro z h
      conv_lhs => rw [← fromRows_toRows z]
      rw [fromRows_mul]
    simp only [standardFrame, changeFrame₂, frameTauCoord, matrixTauCoord]
    rw [e, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hb w))]

theorem neg_kap {Z : InfiniteFrame F} (hZ : IsNeg Z) : InDom (frameTauCoord Z) ∧ ∃ h : PlacewiseMatrix F, placeDetProduct h ≠ 0 ∧ standardFrame (frameTauCoord Z) = changeFrame₂ Z h := by
  obtain ⟨h, hh, e⟩ := exists_stdFrame_frameTauCoord_eq (isBottomBlockInvertible_of_neg hZ)
  exact ⟨(neg_std_iff _).1 (e ▸ isNeg_frameChange hZ (det_ne_zero_of_detProd_ne_zero h hh)), h, hh, e⟩

def mvMat (γ : GL BlockIndex₅ F) (ζ : PlacewiseMatrix F) : PlacewiseMatrix F := frameTauCoord (actF γ.val (standardFrame ζ))

theorem mv_spec {γ : GL BlockIndex₅ F} (hγ : IsUni γ) {ζ : PlacewiseMatrix F} (hζ : InDom ζ) :
    InDom (mvMat γ ζ) ∧ ∃ h : PlacewiseMatrix F, placeDetProduct h ≠ 0 ∧ standardFrame (mvMat γ ζ) = changeFrame₂ (actF γ.val (standardFrame ζ)) h :=
  neg_kap (isNeg_act_unitary hγ ((neg_std_iff ζ).2 hζ))

theorem mv_mul (g : GL BlockIndex₅ F) {g' : GL BlockIndex₅ F} (hg' : IsUni g') {ζ : PlacewiseMatrix F} (hζ : InDom ζ) :
    mvMat (g * g') ζ = mvMat g (mvMat g' ζ) := by
  obtain ⟨-, h, hh, e⟩ := mv_spec hg' hζ
  show frameTauCoord (actF (g * g').val _) = frameTauCoord (actF g.val (standardFrame (mvMat g' ζ)))
  rw [e, BranchSections.frame_action_change_of_frame_comm, frameTauCoord_frameChange _ hh, Units.val_mul, BranchSections.frame_action_mul]

theorem mv_one (ζ : PlacewiseMatrix F) : mvMat 1 ζ = ζ := by
  simp only [mvMat]
  rw [FrameCoordinateChange.frameAction_one, frameTauCoord_stdFrame]

theorem mv_inv {γ : GL BlockIndex₅ F} (hγ : IsUni γ) {ζ : PlacewiseMatrix F} (hζ : InDom ζ) : mvMat γ⁻¹ (mvMat γ ζ) = ζ := by
  rw [← mv_mul _ hγ hζ, inv_mul_cancel, mv_one]

theorem differentiableAt_frameTauCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → InfiniteFrame F) (x : E)
    (hV : DifferentiableAt ℂ V x) (hb : IsBottomBlockInvertible (V x)) : DifferentiableAt ℂ (fun p => frameTauCoord (V p)) x := by
  have : DifferentiableAt ℂ (fun p => (fun w a b => frameTauCoord (V p) w a b : InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ)) x :=
    differentiableAt_pi.2 fun w => differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b =>
      differentiableAt_matrixTauCoord (fun p => V p w) x (fun i j => (infiniteFrameEntryCLM w i j).differentiableAt.comp x hV) (hb w) a b
  exact this

theorem std_diff (ζ : PlacewiseMatrix F) : DifferentiableAt ℂ (fun ζ' : PlacewiseMatrix F => standardFrame ζ') ζ := by
  simpa only [BranchSections.frame_action_one] using actStd_diff (1 : Matrix BlockIndex₅ BlockIndex₅ F) ζ

theorem std_cont : Continuous (fun ζ : PlacewiseMatrix F => standardFrame ζ) :=
  continuous_iff_continuousAt.2 fun ζ => (std_diff ζ).continuousAt

def mvDom (γ : GL BlockIndex₅ F) (hγ : IsUni γ) (ζ : TauDomain F) : TauDomain F := ⟨mvMat γ ζ.1, (mv_spec hγ ζ.2).1⟩

theorem continuous_domain_action (γ : GL BlockIndex₅ F) (hγ : IsUni γ) : Continuous (mvDom γ hγ) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun ζ => ?_) _
  have hneg := isNeg_act_unitary hγ ((neg_std_iff ζ.1).2 ζ.2)
  have h1 : ContinuousAt (mvMat γ) ζ.1 :=
    (differentiableAt_frameTauCoord (fun ζ' => actF γ.val (standardFrame ζ')) ζ.1 (actStd_diff γ.val ζ.1) (isBottomBlockInvertible_of_neg hneg)).continuousAt
  exact ContinuousAt.comp (f := Subtype.val) h1 continuous_subtype_val.continuousAt

theorem pi_kap (u : Unif F f ω a) (j : u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) : u.π j (standardFrame (frameTauCoord Z)) = u.π j Z := by
  obtain ⟨hd, h, hh, e⟩ := neg_kap hZ
  exact ((u.eq_iff j j Z _ hZ ((neg_std_iff _).2 hd)).2
    ⟨rfl, 1, one_mem _, h, hh, by rw [FrameCoordinateChange.frameAction_one]; exact e⟩).symm

theorem pi_mv (u : Unif F f ω a) (j : u.J) {γ : GL BlockIndex₅ F} (hγ : γ ∈ u.Γ j) {ζ : PlacewiseMatrix F} (hζ : InDom ζ) :
    u.π j (standardFrame (mvMat γ ζ)) = u.π j (standardFrame ζ) := by
  obtain ⟨hd, h, hh, e⟩ := mv_spec ((u.ari j).uni γ hγ) hζ
  exact ((u.eq_iff j j _ _ ((neg_std_iff _).2 hζ) ((neg_std_iff _).2 hd)).2 ⟨rfl, γ, hγ, h, hh, e⟩).symm

theorem mv_of_eq (u : Unif F f ω a) {j j' : u.J} {ζ ζ' : PlacewiseMatrix F} (hζ : InDom ζ) (hζ' : InDom ζ')
    (e : u.π j (standardFrame ζ) = u.π j' (standardFrame ζ')) : j = j' ∧ ∃ γ ∈ u.Γ j, ζ' = mvMat γ ζ := by
  obtain ⟨rfl, γ, hγ, h, hh, e'⟩ := (u.eq_iff j j' _ _ ((neg_std_iff _).2 hζ) ((neg_std_iff _).2 hζ')).1 e
  refine ⟨rfl, γ, hγ, ?_⟩
  calc ζ' = frameTauCoord (standardFrame ζ') := (frameTauCoord_stdFrame ζ').symm
    _ = mvMat γ ζ := by rw [e', frameTauCoord_frameChange _ hh]; rfl

@[instance_reducible] def jTop (u : Unif F f ω a) : TopologicalSpace u.J := ⊥
attribute [local instance] jTop
theorem jDisc (u : Unif F f ω a) : DiscreteTopology u.J := ⟨rfl⟩
attribute [local instance] jDisc

def domainToPoints (u : Unif F f ω a) (e : u.J × TauDomain F) : ComplexPointsOver f := ptOf u e.1 (standardFrame e.2.1) ((neg_std_iff _).2 e.2.2)

theorem continuous_domainToPoints [SmoothOfRelativeDimension (unitaryDomainDim F) f] (u : Unif F f ω a) : Continuous (domainToPoints u) := by
  refine continuous_prod_of_discrete_left.2 fun j => ?_
  have h1 : FirstCountableTopology (Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ))
  have h2 : FirstCountableTopology (PlacewiseMatrix F) := inferInstance
  have h3 : FirstCountableTopology (TauDomain F) := Topology.IsInducing.subtypeVal.firstCountableTopology
  refine continuous_iff_seqContinuous.2 fun {x p} hx => ?_
  exact tendsto_pt osgood u j _ _ (fun m => (neg_std_iff _).2 (x m).2) ((neg_std_iff _).2 p.2) ((std_cont.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hx))
end UnitaryCusps.CentredSheetCoordinates
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.CentredSheetCoordinates
variable [IwahoriModel.Rank]
open FrameCoordinateChange
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

attribute [local instance] jTop jDisc

theorem domainToPoints_val (u : Unif F f ω a) (e : u.J × TauDomain F) : (domainToPoints u e).1 = u.π e.1 (standardFrame e.2.1) := rfl

theorem sheets [SmoothOfRelativeDimension (unitaryDomainDim F) f] (hf : FreeProperlyDiscontinuousAction F) (u : Unif F f ω a) (x : ComplexPointsOver f) :
    ∃ (V : Set (ComplexPointsOver f)) (ι : Type) (s : ι → V → u.J × TauDomain F), Nonempty ι ∧ IsOpen V ∧ x ∈ V ∧
      (∀ i, Continuous (s i)) ∧ (∀ i y, domainToPoints u (s i y) = y) ∧ (∀ e, domainToPoints u e ∈ V → ∃ i y, s i y = e) ∧
      (∀ i i' y y', s i y = s i' y' → i = i') ∧ ∀ i, IsOpen (Set.range (s i)) := by
  obtain ⟨j, Z₀, hZ₀, hx⟩ := u.surj x.1 x.2
  have hxe : x = ptOf u j Z₀ hZ₀ := Subtype.ext hx.symm
  obtain ⟨W, t, v, r, γ₀, h₀, hr, hW, hv, hneg, -, -, -, hev⟩ := secAt u j Z₀ hZ₀
  rw [← hxe] at hW hev
  have h00 : (0 : Fin (unitaryDomainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  have huni : ∀ γ : u.Γ j, IsUni γ.1 := fun γ => (u.ari j).uni _ γ.2
  obtain ⟨S, hS⟩ : ∃ S : ComplexPointsOver f → InfiniteFrame F, S = fun p => v (centredCoord t x p) := ⟨_, rfl⟩
  have hS0 : S x = v 0 := by rw [hS]; simp only; rw [centredCoord_self]
  have hScont : ∀ p, In p W → centredCoord t x p ∈ ball 0 r → ContinuousAt S p := by
    intro p hp hz
    have h1 : ContinuousAt (centredCoord t x) p := continuousAt_pi.2 fun k =>
      (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont (t k) hp).sub continuousAt_const
    rw [hS]
    exact ContinuousAt.comp (f := centredCoord t x) (hv.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt h1
  have hkc : ∀ p, In p W → centredCoord t x p ∈ ball 0 r → ContinuousAt (fun p => frameTauCoord (S p)) p := by
    intro p hp hz
    have hb : IsBottomBlockInvertible (S p) := isBottomBlockInvertible_of_neg (by rw [hS]; exact hneg _ hz)
    exact ContinuousAt.comp (f := S) (g := frameTauCoord)
      (differentiableAt_frameTauCoord (fun Z => Z) (S p) differentiableAt_id hb).continuousAt (hScont p hp hz)
  have hd0 := (neg_kap (hneg 0 h00)).1
  obtain ⟨U, hU, hUp⟩ := (hf (u.Γ j) (u.Λ j) u.n (u.ari j)).2 (standardFrame (frameTauCoord (v 0))) ((neg_std_iff _).2 hd0)
  have ff : ∀ g ∈ u.Γ j, ∀ ζ ζ' : TauDomain F, standardFrame ζ.1 ∈ U → standardFrame ζ'.1 ∈ U → mvMat g ζ.1 = ζ'.1 → g = 1 := by
    intro g hg ζ ζ' h1 h2 e
    obtain ⟨-, h, hh, e'⟩ := mv_spec ((u.ari j).uni g hg) ζ.2
    refine hUp g hg _ h1 ((neg_std_iff _).2 ζ.2) _ h2 h⁻¹ ?_
    rw [← e, e', BranchSections.change_of_frame_inv_cancel hh]
  obtain ⟨V, hVdef⟩ : ∃ V : Set (ComplexPointsOver f), V = interior {p | In p W ∧ centredCoord t x p ∈ ball 0 r ∧ u.π j (S p) = p.1 ∧
      standardFrame (frameTauCoord (S p)) ∈ interior U} := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ isOpen_interior
  have hVs : ∀ p ∈ V, In p W ∧ centredCoord t x p ∈ ball 0 r ∧ u.π j (S p) = p.1 ∧ standardFrame (frameTauCoord (S p)) ∈ interior U := by
    intro p hp
    rw [hVdef] at hp
    have h := interior_subset hp
    exact h
  have hxV : x ∈ V := by
    rw [hVdef, mem_interior_iff_mem_nhds]
    have hxW : In x W := hW
    have hz0 : centredCoord t x x ∈ ball 0 r := by rw [centredCoord_self]; exact h00
    have hc : ContinuousAt (fun p => standardFrame (frameTauCoord (S p))) x := (std_cont.continuousAt).comp (hkc x hxW hz0)
    have h3 : ∀ᶠ p in 𝓝 x, standardFrame (frameTauCoord (S p)) ∈ interior U := by
      refine hc.eventually_mem (isOpen_interior.mem_nhds ?_)
      rw [hS0]
      exact mem_interior_iff_mem_nhds.2 hU
    filter_upwards [hev, h3] with p h1 h2
    refine ⟨h1.1, h1.2.1, ?_, h2⟩
    rw [hS]
    exact h1.2.2
  have hSneg : ∀ p ∈ V, IsNeg (S p) := fun p hp => by
    rw [hS]
    exact hneg _ (hVs p hp).2.1
  let c : V → TauDomain F := fun p => ⟨frameTauCoord (S p.1), (neg_kap (hSneg p.1 p.2)).1⟩
  have hcc : Continuous c := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (f := Subtype.val) (hkc p.1 (hVs _ p.2).1 (hVs _ p.2).2.1)
      continuous_subtype_val.continuousAt) _
  have hpc : ∀ p : V, u.π j (standardFrame (c p).1) = p.1.1 := fun p =>
    (pi_kap u j (hSneg _ p.2)).trans (hVs _ p.2).2.2.1
  have hcN : ∀ p : V, standardFrame (c p).1 ∈ interior U := fun p => (hVs _ p.2).2.2.2
  have hCo : IsOpen (Set.range c) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p₁, rfl⟩
    have hcont : Continuous (fun ζ : TauDomain F => domainToPoints u (j, ζ)) :=
      (continuous_domainToPoints u).comp (continuous_const.prodMk continuous_id)
    have o1 : IsOpen {ζ : TauDomain F | standardFrame ζ.1 ∈ interior U ∧ domainToPoints u (j, ζ) ∈ V} :=
      (isOpen_interior.preimage (std_cont.comp continuous_subtype_val)).inter (hVo.preimage hcont)
    have hp₁ : domainToPoints u (j, c p₁) = p₁.1 := Subtype.ext (hpc p₁)
    refine Filter.mem_of_superset (o1.mem_nhds ⟨hcN p₁, by rw [hp₁]; exact p₁.2⟩) ?_
    rintro ζ ⟨h1, h2⟩
    let p : V := ⟨domainToPoints u (j, ζ), h2⟩
    obtain ⟨-, g, hg, e⟩ := mv_of_eq u ζ.2 (c p).2 ((show u.π j (standardFrame ζ.1) = p.1.1 from rfl).trans (hpc p).symm)
    have hg1 : g = 1 := ff g hg ζ (c p) (interior_subset h1) (interior_subset (hcN p)) e.symm
    subst hg1
    rw [mv_one] at e
    exact ⟨p, Subtype.ext e⟩
  refine ⟨V, u.Γ j, fun γ p => (j, mvDom γ.1 (huni γ) (c p)), ⟨1⟩, hVo, hxV, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun γ => continuous_const.prodMk ((continuous_domain_action _ _).comp hcc)
  · exact fun γ p => Subtype.ext ((pi_mv u j γ.2 (c p).2).trans (hpc p))
  · rintro ⟨j', ζ⟩ he
    let p : V := ⟨_, he⟩
    obtain ⟨hj, γ, hγ, e⟩ := mv_of_eq u (c p).2 ζ.2 (hpc p)
    subst hj
    exact ⟨⟨γ, hγ⟩, p, Prod.ext rfl (Subtype.ext e.symm)⟩
  · intro γ γ' p p' e
    have e2 : mvMat γ.1 (c p).1 = mvMat γ'.1 (c p').1 := congrArg (fun e : u.J × TauDomain F => (e.2).1) e
    have e3 : mvMat (γ'.1⁻¹ * γ.1) (c p).1 = (c p').1 := by
      rw [mv_mul _ (huni γ) (c p).2, e2, mv_inv (huni γ') (c p').2]
    have h1 := ff _ (mul_mem (inv_mem γ'.2) γ.2) (c p) (c p') (interior_subset (hcN p)) (interior_subset (hcN p')) e3
    exact Subtype.ext (inv_mul_eq_one.1 h1).symm
  · intro γ
    have hinv : IsUni γ.1⁻¹ := (u.ari j).uni _ (inv_mem γ.2)
    have hR : Set.range (fun p => ((j, mvDom γ.1 (huni γ) (c p)) : u.J × TauDomain F)) =
        Prod.fst ⁻¹' {j} ∩ Prod.snd ⁻¹' ((mvDom γ.1⁻¹ hinv) ⁻¹' Set.range c) := by
      ext ⟨j', ζ⟩
      constructor
      · rintro ⟨p, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨rfl, p, Subtype.ext (mv_inv (huni γ) (c p).2).symm⟩
      · rintro ⟨hj, p, e⟩
        have e1 : (c p).1 = mvMat γ.1⁻¹ ζ.1 := congrArg Subtype.val e
        have e2 : mvMat γ.1 (c p).1 = ζ.1 := by
          rw [e1]
          have := mv_inv hinv ζ.2
          rwa [inv_inv] at this
        exact ⟨p, Prod.ext (Set.mem_singleton_iff.1 hj).symm (Subtype.ext e2)⟩
    rw [hR]
    exact ((isOpen_discrete {j}).preimage continuous_fst).inter
      ((hCo.preimage (continuous_domain_action _ _)).preimage continuous_snd)

theorem isCoveringMap_domainToPoints [SmoothOfRelativeDimension (unitaryDomainDim F) f] (hf : FreeProperlyDiscontinuousAction F) (u : Unif F f ω a) : IsCoveringMap (domainToPoints u) :=
  cov_of_sheets (continuous_domainToPoints u) (sheets hf u)
end UnitaryCusps.CentredSheetCoordinates
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.CentredSheetCoordinates
variable [IwahoriModel.Rank]
open UniformisedCompactification.ComplexPointSections (UpperHalfPlaneSet₂ complexPointOfAlgHom differentiableAt_ev_complexPointOfAlgHom continuousAt_complexPointOfAlgHom hp_open)
open FrameCoordinateChange
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

attribute [local instance] jTop jDisc
open UpperHalfPlane in
theorem lift_cont [SmoothOfRelativeDimension (unitaryDomainDim F) f] (hf : FreeProperlyDiscontinuousAction F) (u : Unif F f ω a) {T : Type} [CommRing T]
    [Algebra ℂ T] (y : Sp T ⟶ Y) (s : ℂ → (T →ₐ[ℂ] ℂ)) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T))
    (hs : ∀ t : T, DifferentiableOn ℂ (fun v => s v t) UpperHalfPlaneSet₂) :
    ∃ (j : u.J) (ζ : ℂ → PlacewiseMatrix F), ContinuousOn ζ UpperHalfPlaneSet₂ ∧ ∀ v ∈ UpperHalfPlaneSet₂, InDom (ζ v) ∧ u.π j (standardFrame (ζ v)) = (complexPointOfAlgHom y hy (s v)).1 := by
  let cu : ℍ → ComplexPointsOver f := fun τ => complexPointOfAlgHom y hy (s (τ : ℂ))
  have hcu : Continuous cu := continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (f := fun τ : ℍ => (τ : ℂ)) (g := fun v => complexPointOfAlgHom y hy (s v))
      (continuousAt_complexPointOfAlgHom y hy s hs τ.im_pos) UpperHalfPlane.continuous_coe.continuousAt
  obtain ⟨j₀, Z₀, hZ₀, e⟩ := u.surj (cu I).1 (cu I).2
  obtain ⟨hd₀, -⟩ := neg_kap hZ₀
  have he : domainToPoints u (j₀, ⟨frameTauCoord Z₀, hd₀⟩) = cu I := Subtype.ext ((pi_kap u j₀ hZ₀).trans e)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := (isCoveringMap_domainToPoints hf u).existsUnique_continuousMap_lifts ⟨cu, hcu⟩ I _ he
  have hGp : ∀ τ, domainToPoints u (G τ) = cu τ := fun τ => congrFun hG τ
  have hj : ∀ τ, (G τ).1 = (G I).1 := fun τ =>
    PreconnectedSpace.constant inferInstance (f := fun τ => (G τ).1) (continuous_fst.comp G.continuous)
  refine ⟨(G I).1, fun v => (G (ofComplex v)).2.1, ?_, fun v hv => ?_⟩
  · intro v hv
    have hτ : ((ofComplex v : ℍ) : ℂ) = v := by rw [ofComplex_apply_of_im_pos hv]
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hτ, ← UpperHalfPlane.isOpenEmbedding_coe.continuousAt_iff]
    have : (fun v => (G (ofComplex v)).2.1) ∘ (fun τ : ℍ => (τ : ℂ)) = fun τ => (G τ).2.1 := by
      funext τ
      simp only [Function.comp, ofComplex_apply]
    rw [show ((fun v => (G (ofComplex v)).2.1) ∘ ((↑) : ℍ → ℂ)) = _ from this]
    exact (continuous_subtype_val.comp (continuous_snd.comp G.continuous)).continuousAt
  · have hτ : ((ofComplex v : ℍ) : ℂ) = v := by rw [ofComplex_apply_of_im_pos hv]
    refine ⟨(G (ofComplex v)).2.2, ?_⟩
    have h1 := congrArg Subtype.val (hGp (ofComplex v))
    rw [domainToPoints_val, hj] at h1
    rw [h1]
    show (complexPointOfAlgHom y hy (s ((ofComplex v : ℍ) : ℂ))).1 = _
    rw [hτ]

theorem lift_hol [SmoothOfRelativeDimension (unitaryDomainDim F) f] (hf : FreeProperlyDiscontinuousAction F) (u : Unif F f ω a) {T : Type} [CommRing T]
    [Algebra ℂ T] (y : Sp T ⟶ Y) (s : ℂ → (T →ₐ[ℂ] ℂ)) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T))
    (hs : ∀ t : T, DifferentiableOn ℂ (fun v => s v t) UpperHalfPlaneSet₂) (j : u.J) (ζ : ℂ → PlacewiseMatrix F) (hc : ContinuousOn ζ UpperHalfPlaneSet₂)
    (hL : ∀ v ∈ UpperHalfPlaneSet₂, InDom (ζ v) ∧ u.π j (standardFrame (ζ v)) = (complexPointOfAlgHom y hy (s v)).1) {v₀ : ℂ} (hv₀ : v₀ ∈ UpperHalfPlaneSet₂) :
    DifferentiableAt ℂ (fun w => standardFrame (ζ w)) v₀ := by
  obtain ⟨hd₀, hp₀⟩ := hL v₀ hv₀
  have hZ₀ : IsNeg (standardFrame (ζ v₀)) := (neg_std_iff _).2 hd₀
  have hy0 : ptOf u j _ hZ₀ = complexPointOfAlgHom y hy (s v₀) := Subtype.ext hp₀
  obtain ⟨W, t, v, r, γ, h₀, hr, hW, hv, hneg, hγ, hh₀, he₀, hev⟩ := secAt u j _ hZ₀
  rw [hy0] at hW hev
  have h00 : (0 : Fin (unitaryDomainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℂ → InfiniteFrame F, Zs = fun w => v (centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w))) := ⟨_, rfl⟩
  have hzd : ∀ w ∈ UpperHalfPlaneSet₂, In (complexPointOfAlgHom y hy (s w)) W →
      DifferentiableAt ℂ (fun w => centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w))) w := fun w hw hin =>
    differentiableAt_pi.2 fun k => (differentiableAt_ev_complexPointOfAlgHom y hy s hs hw W (t k) hin).2.sub_const _
  have hZd : ∀ w ∈ UpperHalfPlaneSet₂, In (complexPointOfAlgHom y hy (s w)) W → centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w)) ∈ ball 0 r →
      DifferentiableAt ℂ Zs w := fun w hw hin hz => by
    rw [hZs]
    exact DifferentiableAt.comp w (hv.differentiableAt (isOpen_ball.mem_nhds hz)) (hzd w hw hin)
  obtain ⟨Ω, hΩd⟩ : ∃ Ω : Set ℂ, Ω = interior {w | w ∈ UpperHalfPlaneSet₂ ∧ In (complexPointOfAlgHom y hy (s w)) W ∧
      centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w)) ∈ ball 0 r ∧ u.π j (Zs w) = (complexPointOfAlgHom y hy (s w)).1} := ⟨_, rfl⟩
  have hΩo : IsOpen Ω := hΩd ▸ isOpen_interior
  have hΩs : ∀ w ∈ Ω, w ∈ UpperHalfPlaneSet₂ ∧ In (complexPointOfAlgHom y hy (s w)) W ∧
      centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w)) ∈ ball 0 r ∧ u.π j (Zs w) = (complexPointOfAlgHom y hy (s w)).1 := fun w hw => by
    rw [hΩd] at hw
    have h := interior_subset hw
    exact h
  have hv₀Ω : v₀ ∈ Ω := by
    rw [hΩd, mem_interior_iff_mem_nhds]
    filter_upwards [hp_open.mem_nhds hv₀, (continuousAt_complexPointOfAlgHom y hy s hs hv₀).tendsto.eventually hev] with w h1 h2
    refine ⟨h1, h2.1, h2.2.1, ?_⟩
    rw [hZs]
    exact h2.2.2
  have hZs0 : Zs v₀ = v 0 := by
    rw [hZs]
    simp only
    rw [centredCoord_self]
  have hZsn : ∀ w ∈ Ω, IsNeg (Zs w) := fun w hw => by
    rw [hZs]
    exact hneg _ (hΩs w hw).2.2.1
  have hneg' : ∀ w ∈ Ω, IsNeg (standardFrame (ζ w)) := fun w hw => (neg_std_iff _).2 (hL w (hΩs w hw).1).1
  have L := BranchSections.loc (hf (u.Γ j) (u.Λ j) u.n (u.ari j)).2 (Z := fun w => standardFrame (ζ w)) (Z' := Zs) hΩo
    (std_cont.comp_continuousOn (hc.mono fun w hw => (hΩs w hw).1))
    (fun w hw => (hZd w (hΩs w hw).1 (hΩs w hw).2.1 (hΩs w hw).2.2.1).continuousAt.continuousWithinAt)
    hneg' hv₀Ω hγ hh₀ (hZs0.trans he₀)
  have ev : (fun w => standardFrame (ζ w)) =ᶠ[𝓝 v₀] fun w => standardFrame (frameTauCoord (actF γ⁻¹.val (Zs w))) := by
    filter_upwards [L] with w hw
    obtain ⟨h1, -, -, h4⟩ := hΩs w hw.1
    have epi : u.π j (standardFrame (ζ w)) = u.π j (Zs w) := (hL w h1).2.trans h4.symm
    obtain ⟨-, g, hg, h, hh, e⟩ := (u.eq_iff j j _ _ (hneg' w hw.1) (hZsn w hw.1)).1 epi
    have hgγ : g = γ := hw.2 g hg h hh e
    subst hgγ
    rw [e, BranchSections.frame_action_change_of_frame_comm, frameTauCoord_frameChange _ hh, BranchSections.frame_action_inv_cancel, frameTauCoord_stdFrame]
  have hs₀ := hΩs v₀ hv₀Ω
  have d0 := hZd v₀ hs₀.1 hs₀.2.1 hs₀.2.2.1
  have hb : IsBottomBlockInvertible (actF γ⁻¹.val (Zs v₀)) :=
    isBottomBlockInvertible_of_neg (isNeg_act_unitary ((u.ari j).uni _ (inv_mem hγ)) (hZsn v₀ hv₀Ω))
  have d1 : DifferentiableAt ℂ (fun w => actF γ⁻¹.val (Zs w)) v₀ := DifferentiableAt.comp (g := fun Z => actF γ⁻¹.val Z) v₀ (act_diff _ _) d0
  have d2 := differentiableAt_frameTauCoord _ v₀ d1 hb
  have d3 : DifferentiableAt ℂ (fun w => standardFrame (frameTauCoord (actF γ⁻¹.val (Zs w)))) v₀ :=
    DifferentiableAt.comp (g := fun ζ' : PlacewiseMatrix F => standardFrame ζ') v₀ (std_diff _) d2
  exact d3.congr_of_eventuallyEq ev
end UnitaryCusps.CentredSheetCoordinates

namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.ComplexPointSections (UpperHalfPlaneSet₂ complexPointOfAlgHom differentiableAt_ev_complexPointOfAlgHom continuousAt_complexPointOfAlgHom hp_open)
theorem holomorphicCurveLift_holds : BranchSections.HolomorphicCurveLift := by
  intro F _ _ _ X Y _ f _ ω a _ u T _ _ y s hy hs
  obtain ⟨j, ζ, hc, hL⟩ := CentredSheetCoordinates.lift_cont (free_and_properly_discontinuous F) u y s hy hs
  exact ⟨j, fun v => standardFrame (ζ v),
    fun v hv => (CentredSheetCoordinates.lift_hol (free_and_properly_discontinuous F) u y s hy hs j ζ hc hL hv).differentiableWithinAt,
    fun v hv => ⟨(FrameCoordinateChange.neg_std_iff _).2 (hL v hv).1, (hL v hv).2⟩⟩

theorem holomorphicCurveLift_of_continuousOpen (_hp : PiHol) (_ht : UniformisationContinuousOpen) : BranchSections.HolomorphicCurveLift := holomorphicCurveLift_holds
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (brLocV)
theorem branchLiftsWithMonodromy_of_uniformisation (hp : UnitaryCusps.PiHol) (ht : UnitaryCusps.UniformisationContinuousOpen)
    (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryCusps.FreeProperlyDiscontinuousAction F) : UnitaryCusps.BranchLiftsWithMonodromy :=
  BranchSections.branchLifts_of_local_lift brLocV (holomorphicCurveLift_of_continuousOpen hp ht) hf
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace PeterssonGrowth
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem peterssonFactor_pos₂ {Z : InfiniteFrame F} (hZ : IsNeg Z) : 0 < petF Z :=
  Finset.prod_pos fun w _ => (Complex.pos_iff.mp (hZ w).det_pos).1

theorem one_add_norm_le {n : ℕ} (y c : Fin n → ℂ) (k : Fin n) (h : ∀ l, l ≠ k → y l = c l) :
    1 + ‖y‖ ≤ (1 + ‖c‖) * (1 + ‖y k‖) := by
  have : ‖y‖ ≤ ‖c‖ + ‖y k‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    by_cases hl : l = k
    · subst hl; linarith [norm_nonneg c]
    · rw [h l hl]; linarith [norm_le_pi_norm c l, norm_nonneg (y k)]
  nlinarith [norm_nonneg c, norm_nonneg (y k)]

theorem chain {e ph pt p q im t X C0 Cd A c0 : ℝ} {K K' m c R : ℕ} (he : 0 ≤ e) (hph : 0 ≤ ph) (hpt : 0 ≤ pt)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (him : 0 ≤ im) (ht : 1 ≤ t) (hc0 : 0 ≤ c0) (hCd : 0 ≤ Cd)
    (h1 : ph * p ^ K ≤ C0 * X ^ K' * pt) (hX0 : 0 ≤ X) (hX : X ≤ (1 + c0) * t) (h2 : e * pt ^ m ≤ Cd * im ^ c)
    (h3 : im * q ≤ A * t ^ R) :
    e * ph ^ m * (p ^ (K * m) * q ^ c) ≤ max C0 0 ^ m * (1 + c0) ^ (K' * m) * (Cd * max A 0 ^ c) *
      t ^ (K' * m + R * c) := by
  have h1' : ph * p ^ K ≤ max C0 0 * ((1 + c0) * t) ^ K' * pt := by
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hX0 hX K')
      (by positivity) (le_max_right _ _)) hpt)
  have hA : im * q ≤ max A 0 * t ^ R := h3.trans (by gcongr; exact le_max_left _ _)
  calc e * ph ^ m * (p ^ (K * m) * q ^ c) = e * (ph * p ^ K) ^ m * q ^ c := by ring
    _ ≤ e * (max C0 0 * ((1 + c0) * t) ^ K' * pt) ^ m * q ^ c := by gcongr
    _ = max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * (e * pt ^ m) * q ^ c := by ring
    _ ≤ max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * (Cd * im ^ c) * q ^ c := by gcongr
    _ = max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * Cd * (im * q) ^ c := by ring
    _ ≤ max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * Cd * (max A 0 * t ^ R) ^ c := by gcongr
    _ = _ := by rw [mul_pow (1 + c0) t, mul_pow (max A 0), ← pow_mul, pow_add]; ring

theorem growth_of_hodgeBound_of_covering (hHb : HodgeBoundNoetherCoords) (hCov : GrowCov) : GrowthWithIndependentExponents := by
  intro hE hT hbr _ F _ _ _ X Y _ f _ ω a _ u hS j L m i hL hk W hW hWi _ hA hdom _ n P hinj hfin
  obtain ⟨a₀, K, K', C0, ha₀, hhb⟩ := hHb F X Y f ω a u i W hW hWi hA hdom n P hinj hfin
  obtain ⟨δ, R, hδ, hcov⟩ := hCov hbr F X Y f ω a u W hW hA hdom n P hinj hfin
  have hEj := hE F hS (u.Γ j) (u.Λ j) u.n L (2 * m) (u.ari j) hL hk
  obtain ⟨c, hc1, hdisc⟩ := disc_half (u.ari j).fg (hT F) hEj.2.1
  refine ⟨a₀ ^ (K * m) * δ ^ c, 1, K' * m + R * c, mul_ne_zero (pow_ne_zero _ ha₀) (pow_ne_zero _ hδ),
    fun k cc => ?_⟩
  obtain ⟨B, hB, jb, Zb, A, hZb, hcv⟩ := hcov k cc
  have : Fintype B := Fintype.ofFinite B
  choose Cb hCb0 hCb using fun β => hdisc (Zb β) (hZb β).1 (hZb β).2
  refine ⟨max C0 0 ^ m * (1 + ‖cc‖) ^ (K' * m) * ((∑ β, Cb β) * max A 0 ^ c), fun σ hline hη => ?_⟩
  have hCd : 0 ≤ ∑ β, Cb β := Finset.sum_nonneg fun β _ => hCb0 β
  have hδy : eval (pointCoordinates₂ P σ) δ ≠ 0 := by
    intro h
    apply hη
    rw [eval_mul, eval_pow, eval_pow, h, zero_pow (by omega), mul_zero]
  obtain ⟨β, v, hv1, hre, hvA, hπ⟩ := hcv σ hline hδy
  have hZ : IsNeg (Zb β v) := (hZb β).2 v (by linarith)
  have hRHS : 0 ≤ max C0 0 ^ m * (1 + ‖cc‖) ^ (K' * m) * ((∑ β, Cb β) * max A 0 ^ c) *
      (1 + ‖pointCoordinates₂ P σ k‖) ^ (K' * m + R * c) := by positivity
  by_cases hjb : jb β = j
  · subst hjb
    rw [SeriesExtension.eisensteinChartFunction_eq u hEj.1 i hZ (jpA hW hA σ) hπ, eval_mul, eval_pow, eval_pow, pow_one, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow]
    have h1 := hhb σ (jb β) (Zb β v) hZ hπ
    have h2 : ‖poincareEisensteinSeries (u.Γ (jb β)) L (2 * m) (Zb β v)‖ * petF (Zb β v) ^ m ≤ (∑ β, Cb β) * v.im ^ c :=
      (hCb β v hv1 hre).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun β _ => hCb0 β) (Finset.mem_univ β)) (by positivity))
    exact chain (norm_nonneg _) (norm_nonneg _) (peterssonFactor_pos₂ hZ).le (norm_nonneg _) (norm_nonneg _) (by linarith)
      (by linarith [norm_nonneg (pointCoordinates₂ P σ k)]) (norm_nonneg cc) hCd h1 (by positivity)
      (one_add_norm_le _ cc k hline) h2 hvA
  · rw [SeriesExtension.eisensteinChartFunction_eq_zero_of_ne u i hjb hZ _ hπ, norm_zero, zero_mul]
    exact hRHS

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace PeterssonGrowth

theorem growth_P {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (hinj : Function.Injective P) (hfin : P.toRingHom.Finite) (b : B) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ σ : B →ₐ[ℂ] ℂ, ‖σ b‖ ≤ C * (1 + ‖pointCoordinates₂ P σ‖) ^ D := by
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := P.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun x => (P.commutes x).symm
  haveI : FaithfulSMul (MvPolynomial (Fin n) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : Module.Finite (MvPolynomial (Fin n) ℂ) B := hfin
  obtain ⟨C, D, hC, h⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.growth (m := n) (B := B) b
  exact ⟨C, D, hC, fun σ => h σ⟩

theorem sig_P {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B)
    (σ : B →ₐ[ℂ] ℂ) (e : MvPolynomial (Fin n) ℂ) : σ (P e) = eval (pointCoordinates₂ P σ) e := by
  have h : σ.comp P = aeval (pointCoordinates₂ P σ) := by ext i; simp [pointCoordinates₂]
  have := DFunLike.congr_fun h e
  rw [AlgHom.comp_apply] at this
  rw [this]
  exact congrArg (fun g : MvPolynomial (Fin n) ℂ →+* ℂ => g e) (coe_aeval_eq_eval (pointCoordinates₂ P σ))

theorem evalAt_congr {Y : SmallScheme₂} {x x' : Sp ℂ ⟶ Y} (e : x = x') (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ x' ⁻¹ᵁ U) (φ : Γ(Y, U)) : evalAt x U h φ = evalAt x' U h' φ := by
  subst e; rfl

theorem growHb : HodgeBoundNoetherCoords := by
  intro F _ _ _ X Y _ f _ ω a _ u i W hW hWi _ hA hdom n P hinj hfin
  obtain ⟨c₀, S, N, C, hc₀, hb⟩ := u.hb i
  set res : Γ(Y, a ⁻¹ᵁ ω.U i) → Γ(Y, W) := fun x => Y.presheaf.map (homOfLE hWi).op x with hres
  have hc : res c₀ ≠ 0 := UniformisedCompactification.NonZeroDivisorRestriction.nonZeroDivisorRestrictsNonzero_holds Y f (unitaryDomainDim F) (PullbackCoverOpen ω a i) W hWi c₀ hc₀ hW hdom
  letI : Algebra (MvPolynomial (Fin n) ℂ) Γ(Y, W) := P.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin n) ℂ) Γ(Y, W) := hfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) ℂ) Γ(Y, W) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨e, h, he, hh⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.exists_mul_eq (A := MvPolynomial (Fin n) ℂ) hc
  have hh' : h * res c₀ = P e := hh
  obtain ⟨Ch, Dh, hCh, hgh⟩ := growth_P P hinj hfin h
  choose Cs Ds hCs hgs using fun x : Γ(Y, a ⁻¹ᵁ ω.U i) => growth_P P hinj hfin (res x)
  set Dt := ∑ s ∈ S, Ds s with hDt
  set Ct := 1 + ∑ s ∈ S, Cs s with hCt
  refine ⟨e, N, N * (Dt + Dh), max C 0 * Ct ^ N * Ch ^ N, he, fun σ j Z hZ hπ => ?_⟩
  set t := 1 + ‖pointCoordinates₂ P σ‖ with htd
  have ht : 1 ≤ t := by linarith [norm_nonneg (pointCoordinates₂ P σ)]
  have hin : In (jpA hW hA σ) (PullbackCoverOpen ω a i) := (UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA σ).mono hWi
  have h' : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) := by rw [hπ]; exact hin
  have hev : ∀ x : Γ(Y, a ⁻¹ᵁ ω.U i), evalAt (u.π j Z) _ h' x = σ (res x) := by
    intro x
    rw [evalAt_congr hπ _ h' hin x, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of x hin, hres, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res hWi x (UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA σ),
      UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom hW hA σ]
  have hb1 := hb j Z h' hZ
  rw [hev c₀, Finset.sum_congr rfl fun s _ => by rw [hev s]] at hb1
  have hsum : 1 + ∑ s ∈ S, ‖σ (res s)‖ ≤ Ct * t ^ Dt := by
    have hs : ∀ s ∈ S, ‖σ (res s)‖ ≤ Cs s * t ^ Dt := fun s hs =>
      (hgs s σ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
        (Finset.single_le_sum (f := Ds) (fun _ _ => Nat.zero_le _) hs)) (hCs s))
    calc 1 + ∑ s ∈ S, ‖σ (res s)‖ ≤ t ^ Dt + ∑ s ∈ S, Cs s * t ^ Dt :=
          add_le_add (one_le_pow₀ ht) (Finset.sum_le_sum hs)
      _ = Ct * t ^ Dt := by rw [← Finset.sum_mul, hCt]; ring
  have hpet := (peterssonFactor_pos₂ hZ).le
  have he' : eval (pointCoordinates₂ P σ) e = σ h * σ (res c₀) := by rw [← sig_P, ← hh', map_mul]
  rw [he', norm_mul, mul_pow]
  have hh1 : ‖σ h‖ ^ N ≤ (Ch * t ^ Dh) ^ N := pow_le_pow_left₀ (norm_nonneg _) (hgh σ) N
  have hX0 : 0 ≤ 1 + ∑ s ∈ S, ‖σ (res s)‖ := by positivity
  have hL0 : 0 ≤ ‖u.φ i j Z‖ * ‖σ (res c₀)‖ ^ N := by positivity
  calc ‖u.φ i j Z‖ * (‖σ h‖ ^ N * ‖σ (res c₀)‖ ^ N) = (‖u.φ i j Z‖ * ‖σ (res c₀)‖ ^ N) * ‖σ h‖ ^ N := by ring
    _ ≤ (C * (1 + ∑ s ∈ S, ‖σ (res s)‖) ^ N * petF Z) * (Ch * t ^ Dh) ^ N :=
        mul_le_mul hb1 hh1 (by positivity) (hL0.trans hb1)
    _ ≤ (max C 0 * (Ct * t ^ Dt) ^ N * petF Z) * (Ch * t ^ Dh) ^ N := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ hX0 hsum N) (by positivity) (le_max_right _ _)) hpet) (by positivity)
    _ = max C 0 * Ct ^ N * Ch ^ N * t ^ (N * (Dt + Dh)) * petF Z := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add, mul_comm Dt N, mul_comm Dh N]; ring

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace PeterssonGrowth

theorem growth_of_local_growth (hL : GrowLoc) : GrowthWithIndependentExponents := growth_of_hodgeBound_of_covering growHb (growCov_of hL)

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IntegralOfBoundedOnLines algebraicity_integral)
theorem algebraic_section_properties (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DiscMajorantPolynomialGrowth F)
    (hTF : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuousAction F) (hfam : SeriesFamilyNoCommonZero)
    (hNz : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], InteriorNonvanishingSeparation F) :
    EisensteinSeriesAreSections ∧ SectionsAreForms ∧ ExistsSectionFamily ∧ UniformisationContinuousOpen ∧ BranchLiftsWithMonodromy ∧ IntegralOfBoundedOnLines := by
  have hBr : BranchLiftsWithMonodromy := branchLiftsWithMonodromy_of_uniformisation piHol' alTop' hTF
  have hE : EisensteinSeriesAreSections := SeriesExtension.eisenstein_seriesAreSections_of_growth_osgood (PeterssonGrowth.growth_of_local_growth PeterssonGrowth.growLoc) hAN hTD hBr
  exact ⟨hE, sectionsAreForms_of_holomorphic piHol', existsSectionFamily_of_series hE hAN hfam hNz, alTop', hBr, algebraicity_integral⟩
end UnitaryCusps
end
