import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.NoetherNormalisation
import Gln.Functoriality.SmallRank.Algebra.CommutativeAlgebra.RegularElementsGenericFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ZariskiMainChart
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps.CuspInstanceLemmas
variable [IwahoriModel.Rank]

theorem qs_of_isAffineHom {Z X : SmallScheme₂} (a : Z ⟶ X) [IsAffineHom a] [IsQuasiCompactSeparated X] : IsQuasiCompactSeparated Z := by
  have h1 : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace a
  have h2 : IsSeparated a := IsSeparated.of_isAffineHom a
  have h3 : IsSeparated (a ≫ terminal.from X) := inferInstance
  refine ⟨h1, ?_⟩
  have e : terminal.from Z = a ≫ terminal.from X := Subsingleton.elim _ _
  exact ⟨e ▸ h3⟩

theorem kill {B : Type} [CommRing B] [IsReduced B] {p : Ideal B} (hp : p ∈ minimalPrimes B) {g : B} (hg : g ∈ p) :
    ∃ w, w ∉ p ∧ w * g = 0 := by
  have hpr : p.IsPrime := hp.isPrime
  let S := Localization.AtPrime p
  have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (R := B) (A := S) p ⊥ hp
  have h2 : algebraMap B S g ∈ ((⊥ : Ideal B).map (algebraMap B S)).radical := by
    rw [h1]
    exact Ideal.mem_map_of_mem _ hg
  obtain ⟨n, hn⟩ := h2
  rw [Ideal.map_bot, Ideal.mem_bot, ← map_pow, IsLocalization.map_eq_zero_iff p.primeCompl S] at hn
  obtain ⟨m, hm⟩ := hn
  refine ⟨m.1, m.2, ?_⟩
  have : (m.1 * g) ^ (n + 1) = 0 := by
    have e : (m.1 * g) ^ (n + 1) = m.1 ^ n * g * (m.1 * g ^ n) := by ring
    rw [e, hm, mul_zero]
  exact IsReduced.eq_zero _ ⟨_, this⟩

theorem exists_notMem {Y : SmallScheme₂} [IsReduced Y] {U : Y.Opens} {ι : Type} (s : Finset ι) (v : ι → Γ(Y, U))
    (hs : ⨆ i ∈ s, Y.basicOpen (v i) = U) (p : Ideal Γ(Y, U)) (hp : p ∈ minimalPrimes Γ(Y, U)) : ∃ i ∈ s, v i ∉ p := by
  classical
  by_contra hc
  push Not at hc
  have hpr : p.IsPrime := hp.isPrime
  choose! w hw hw0 using fun i (hi : i ∈ s) => kill hp (hc i hi)
  have hW : ∏ i ∈ s, w i ∉ p := fun h => by
    obtain ⟨i, hi, h'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hpr)).1 h
    exact hw i hi h'
  have h0 : ∏ i ∈ s, w i = 0 := by
    rw [← basicOpen_eq_bot_iff, eq_bot_iff]
    have hle : Y.basicOpen (∏ i ∈ s, w i) ≤ ⨆ i ∈ s, Y.basicOpen (v i) := by rw [hs]; exact Y.basicOpen_le _
    intro x hx
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ Y.basicOpen (v i) := by simpa using hle hx
    have hd : (∏ i ∈ s, w i) * v i = 0 := by
      rw [← Finset.mul_prod_erase s w hi, mul_right_comm, hw0 i hi, zero_mul]
    have : x ∈ Y.basicOpen ((∏ i ∈ s, w i) * v i) := by rw [Scheme.basicOpen_mul]; exact ⟨hx, hxi⟩
    rw [hd, Scheme.basicOpen_zero] at this
    exact this
  exact hW (h0 ▸ p.zero_mem)

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_mul {a b : GL BlockIndex₅ F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  unfold IsUni at *
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConjugation F))ᵀ * (((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val)) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hb]

theorem uni_inv {a : GL BlockIndex₅ F} (ha : IsUni a) : IsUni a⁻¹ := by
  unfold IsUni at *
  have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have h1 : ((a⁻¹).val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, h2]; simp
  calc _ = ((a⁻¹).val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * (a⁻¹).val := by rw [ha]
    _ = (((a⁻¹).val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ) * Sfm F * (a.val * (a⁻¹).val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

def weightDiagonalElement (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 0 < T) : GL BlockIndex₅ F where
  val := diagonal fun i => (T : F) ^ wtW one i
  inv := diagonal fun i => ((T : F) ^ wtW one i)⁻¹
  val_inv := by
    have : (T : F) ≠ 0 := by exact_mod_cast hT.ne'
    rw [diagonal_mul_diagonal, show (fun i => (T : F) ^ wtW one i * ((T : F) ^ wtW one i)⁻¹) = fun _ => 1 from
      funext fun i => mul_inv_cancel₀ (zpow_ne_zero _ this)]
    exact diagonal_one
  inv_val := by
    have : (T : F) ≠ 0 := by exact_mod_cast hT.ne'
    rw [diagonal_mul_diagonal, show (fun i => ((T : F) ^ wtW one i)⁻¹ * (T : F) ^ wtW one i) = fun _ => 1 from
      funext fun i => inv_mul_cancel₀ (zpow_ne_zero _ this)]
    exact diagonal_one

theorem isUni_weightDiagonalElement (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 0 < T) : IsUni (weightDiagonalElement (F := F) one T hT) := by
  have hT' : (T : F) ≠ 0 := by exact_mod_cast hT.ne'
  have hc : ∀ n : ℤ, cmConjugation F ((T : F) ^ n) = (T : F) ^ n := fun n => by simp
  have hw : ∀ i, wtW one (Sum.inr i) = - wtW one (Sum.inl i) := fun i => by
    simp only [wtW]; split_ifs <;> simp
  have e : (diagonal fun i => (T : F) ^ wtW one i).map (cmConjugation F) = diagonal fun i => (T : F) ^ wtW one i := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    exact hc _
  have e2 : (weightDiagonalElement (F := F) one T hT).val = diagonal fun i => (T : F) ^ wtW one i := rfl
  unfold IsUni
  rw [e2, e, diagonal_transpose]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  have hp : ∀ i, (T : F) ^ wtW one (Sum.inl i) * (T : F) ^ wtW one (Sum.inr i) = 1 := fun i => by
    rw [hw, _root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hT')]
  rcases a with i | i <;> rcases b with j | j <;> simp only [Sfm, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
  · by_cases h : i = j
    · subst h
      simp only [Matrix.one_apply_eq, mul_one, hp]
    · simp [Matrix.one_apply_ne h]
  · by_cases h : i = j
    · subst h
      simp only [Matrix.one_apply_eq, mul_one, mul_comm _ ((T : F) ^ wtW one (Sum.inl i)), hp]
    · simp [Matrix.one_apply_ne h]

omit [IsCMField F] in
theorem lev_eq (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 0 < T) :
    cuspLeviElement g one T = (g * weightDiagonalElement one T hT * g⁻¹).val := rfl

theorem neg_lev (hA : StandardSequenceProperties) {g : GL BlockIndex₅ F} (one : Fin IwahoriModel.Rank.r) {T : ℕ} (hT : 0 < T) (hg : IsUni g) {Z : InfiniteFrame F}
    (hZ : IsNeg Z) : IsNeg (actF (cuspLeviElement g one T) Z) := by
  rw [lev_eq g one T hT]
  exact (hA F).2.1 Z _ (uni_mul (uni_mul hg (isUni_weightDiagonalElement one T hT)) (uni_inv hg)) hZ
end UnitaryCusps.CuspInstanceLemmas
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology Opposite
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IntegralOfBoundedOnLines Contr Cor RingTheoreticFiniteness CharactersAndPoints IdealIntegralDependenceProperties tCpt tNoeth)
namespace ContractionRestriction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem contr_main (hA : StandardSequenceProperties) (hInt : IntegralOfBoundedOnLines) (hV : IdealIntegralDependenceProperties) (hR : RingTheoreticFiniteness) (hT : CharactersAndPoints) (hB : BoundaryCharactersAreLimits) (hAd : AdaptedCorrespondenceSituation)
    (hI : BaseVarietyProperties) (hY : AdaptedPullbackFinite) (hF : AdaptedFunctionsExist) (h12 : BoundaryPointEstimates) (h3a : BoundaryEquationsFromCuspForms) (h3s : AnalyticBoundaryDecay) (x : BaseVarietyData F) {l : ℕ} {𝒞 : Type}
    (c : 𝒞 → Cor l x.f x.ω)
    (rich : ∀ (j : x.u.J) (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T₀ : ℕ), IsUni g → ∃ (g' : GL BlockIndex₅ F) (T : ℕ) (a : 𝒞), IsUni g' ∧
      cuspSubspace g' one = cuspSubspace g one ∧ T₀ ≤ T ∧ (c a).AdaptedR x.u j g' one T) :
    Contr c (algebraMap x.R ℂ) x.fC x.b x.U (x.G x.i) := by
  obtain ⟨⟨hQ, hSm, hAf, hLN, hRed, hFT, hMin⟩, hYI⟩ := hI F x
  obtain ⟨N, hN, ν, hE⟩ := hR hInt hV tCpt tNoeth x.B (x.G x.i) hMin
  have hT₀ := fun n => h3s F x (ν n)
  choose T₀ hT₀ using hT₀
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, ∀ n, T₀ n ≤ T₁ := by
    obtain ⟨T₁, h⟩ := (Set.finite_range T₀).bddAbove
    exact ⟨T₁, fun n => h ⟨n, rfl⟩⟩
  have hsieg := fun j => x.sieg (x.u.Γ j) (x.u.Λ j) x.u.n (x.u.ari j)
  choose G₀ 𝔖 hG₀ using hsieg
  have pick : ∀ p : (Σ j : x.u.J, {g // g ∈ G₀ j} × Fin IwahoriModel.Rank.r), ∃ (cc : 𝒞) (y : AdaptedSituation x (c cc)),
      y.ι y.j' = p.1 ∧ y.one = p.2.2 ∧ cuspSubspace y.g y.one = cuspSubspace p.2.1.1 p.2.2 ∧ T₁ + 1 ≤ y.T := by
    rintro ⟨j, ⟨g, hg⟩, one⟩
    obtain ⟨g', T, cc, hu, hc, hle, ad⟩ := rich j g one (T₁ + 1) ((hG₀ j).uni g hg)
    obtain ⟨y, e1, e2, e3, e4⟩ := hAd F x l (c cc) j g' one T hu (by omega) ad
    exact ⟨cc, y, e1, e3, by rw [e2, e3]; exact hc, by omega⟩
  choose cc y hι hone hcusp hTy using pick
  have hfun := fun p => hF F x l (c (cc p)) (y p)
  choose w hw hzf hβ using hfun
  have instQ : ∀ p, IsQuasiCompactSeparated (y p).y.Y := fun p => (hYI l _ (y p)).1
  have instL : ∀ p, LocallyOfFiniteType (y p).y.g := fun p => by
    have h1 := (hYI l _ (y p)).2.1
    have h2 : Smooth (y p).y.g := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) _
    infer_instance
  have hNx : IsNoetherianRing x.B := Algebra.FiniteType.isNoetherianRing ℂ x.B
  have noeth : ∀ p, IsNoetherianRing Γ((y p).y.Y, (y p).U₁) := fun p => by
    have h1 := hY F x l _ (y p)
    letI := (y p).pull.toRingHom.toAlgebra
    have h2 : Module.Finite x.B (y p).B := h1
    exact (IsNoetherianRing.of_finite x.B (y p).B)
  refine contr_pack hT c cc y noeth ?_
  intro χ hχ hG
  obtain ⟨j, g, hg, ζ, δ, h, hs, ht⟩ := exists_standardSequence_tendsto_character hB x hFT G₀ 𝔖 hG₀ χ hχ hG
  let p : (Σ j : x.u.J, {g // g ∈ G₀ j} × Fin IwahoriModel.Rank.r) := ⟨j, ⟨⟨g, hg⟩, δ.1⟩⟩
  obtain ⟨ζ', δ', h', hsome, hs', ht'⟩ := move_std hA x (hι p) ((hG₀ j).uni g hg) (y p).uni h hs
    (by have := hcusp p; rw [hone p] at this; exact this) χ ht
  let χa : x.B →ₐ[ℂ] ℂ := { toRingHom := χ, commutes' := fun r => congr($hχ r) }
  obtain ⟨d, L, m, β, d1, dw, hBs, dβ, dσ, dl⟩ := h12 F x l _ (y p) ζ' δ' χa h' (w p) hs'
    (hsome.trans (hone p).symm) ht' (hw p)
  refine ⟨p, d.toRingHom, RingHom.ext fun t => DFunLike.congr_fun d1 t, ?_, fun d' hd => dl d' hd⟩
  refine good_of hV hT h3a (y p) (w p) (hw p) (hzf p) β ?_ d.toRingHom dw dβ dσ
  intro e τ z hmf hc hb hinv hval
  have hdec : ∀ n, (ν n).Dec (y p).pull β z := fun n =>
    hT₀ n l _ (y p) (((hT₁ n).trans (Nat.le_succ _)).trans (hTy p)) L m β e τ z hBs hmf hc hb hinv hval
  have hred : IsReduced (y p).B := by
    have := (hYI l _ (y p)).2.2.2.2.1
    exact inferInstanceAs (IsReduced Γ((y p).y.Y, (y p).U₁))
  obtain ⟨m₀, h⟩ := hE (y p).B (y p).pull β z (hY F x l _ (y p)) (hYI l _ (y p)).2.2.2.2.2.2.2.1 hdec
  exact ⟨m₀, h⟩
end ContractionRestriction

theorem coreC_of : StandardSequenceProperties → ExistsSectionFamily → IntegralOfBoundedOnLines → IdealIntegralDependenceProperties → RingTheoreticFiniteness → CharactersAndPoints → GoodChartsExist → BoundaryCharactersAreLimits → AdaptedCorrespondenceSituation → BaseVarietyProperties → AdaptedPullbackFinite → AdaptedFunctionsExist →
    BoundaryPointEstimates → BoundaryEquationsFromCuspForms → AnalyticBoundaryDecay → CoreC := by
  intro hA hFam hInt hV hR hT hG hB hAd hI hY hF h12 h3a h3s F _ _ _ l R _ _ X XC _ f _ ω fC b u 𝒞 c cod sq sieg rich
  have h1 : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension (unitaryDomainDim F)) :=
    smoothOfRelativeDimension_isStableUnderBaseChange ..
  have h2 : SmoothOfRelativeDimension (unitaryDomainDim F) fC :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (unitaryDomainDim F)) sq inferInstance
  have h3 : IsQuasiCompactSeparated XC := CuspInstanceLemmas.qs_of_isAffineHom b
  obtain ⟨k, M, s, φ, fam⟩ := hFam F X XC fC ω b u sieg
  obtain ⟨r, G, good⟩ := hG F X XC fC ω b u cod sieg k M s φ fam
  refine ⟨k, M, s, r, G, good, fun i => ?_⟩
  exact ContractionRestriction.contr_main hA hInt hV hR hT hB hAd hI hY hF h12 h3a h3s
    ({ R := R, X := X, XC := XC, f := f, ω := ω, fC := fC, b := b, u := u, sq := sq, sieg := sieg, cod := cod, k := k, M := M,
       s := s, φ := φ, fam := fam, r := r, G := G, good := good, i := i } : BaseVarietyData F) c rich
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IsRat LocalSectionFamily₂ SectionsOfCocyclePowers)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
section rep
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)

theorem PrimeAvoidanceOnCover.phi_ne {i : ω.I} {j : u.J} {Z : InfiniteFrame F} (hZ : IsNeg Z) (h : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) :
    u.φ i j Z ≠ 0 :=
  u.φ_ne i j Z hZ (by rwa [Scheme.Hom.comp_preimage])

theorem PrimeAvoidanceOnCover.rep_nz (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] {k : ℕ} {s : LocalSectionFamily₂ ω a}
    {φ : u.J → InfiniteFrame F → ℂ} (hs : ω.Sec a k s) (hφ : u.Rep k s φ) (j : u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    ⊤ ≤ u.π j Z ⁻¹ᵁ ω.nz a s ↔ φ j Z ≠ 0 := by
  obtain ⟨⟨i, hi⟩, h2⟩ := (hS X Y ω a k s hs).2.2.1 (u.π j Z)
  rw [(h2 i hi).1, hφ i j Z hi hZ]
  have := PrimeAvoidanceOnCover.phi_ne u hZ hi
  simp [this]

theorem rep_rat (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] {k e : ℕ} {s t : LocalSectionFamily₂ ω a}
    {φ τ : u.J → InfiniteFrame F → ℂ} {r : Γ(Y, ω.nz a s)} (hs : ω.Sec a k s) (hφ : u.Rep k s φ)
    (hτ : u.Rep (k * e) t τ) (hr : IsRat ω a s t e r) (j : u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    (⊤ ≤ u.π j Z ⁻¹ᵁ ω.nz a s ↔ φ j Z ≠ 0) ∧
      ∀ h : ⊤ ≤ u.π j Z ⁻¹ᵁ ω.nz a s, evalAt _ _ h r * φ j Z ^ e = τ j Z := by
  refine ⟨PrimeAvoidanceOnCover.rep_nz u hS hs hφ j hZ, fun h => ?_⟩
  obtain ⟨⟨i, hi⟩, h2⟩ := (hS X Y ω a k s hs).2.2.1 (u.π j Z)
  have h3 := (h2 i hi).2 t e r h hr
  rw [hφ i j Z hi hZ, hτ i j Z hi hZ] at h3
  have hne := pow_ne_zero (k * e) (PrimeAvoidanceOnCover.phi_ne u hZ hi)
  apply mul_right_cancel₀ hne
  rw [h3, mul_pow, ← pow_mul]
  ring_nf

end rep
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace PrimeAvoidanceOnCover

theorem exists_kill {S : Type} [CommRing S] [IsReduced S] {p : Ideal S} (hp : p ∈ minimalPrimes S) {g : S}
    (hg : g ∈ p) : ∃ w, w ∉ p ∧ w * g = 0 := by
  have hpp : p.IsPrime := hp.1.1
  by_cases h0 : (0 : S) ∈ p.primeCompl ⊔ Submonoid.powers g
  · obtain ⟨w, hw, b, ⟨n, rfl⟩, e⟩ := Submonoid.mem_sup.1 h0
    refine ⟨w, hw, ?_⟩
    have hn : IsNilpotent (w * g) := ⟨n + 1, by
      rw [mul_pow, pow_succ g]
      calc w ^ (n + 1) * (g ^ n * g) = w ^ n * g * (w * (fun x => g ^ x) n) := by ring
        _ = 0 := by rw [e, mul_zero]⟩
    exact hn.eq_zero
  · exfalso
    have hd : Disjoint ((⊥ : Ideal S) : Set S) ((p.primeCompl ⊔ Submonoid.powers g : Submonoid S) : Set S) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have : x = 0 := by simpa using hx
      exact h0 (this ▸ hx')
    obtain ⟨q, hq, -, hdq⟩ := Ideal.exists_le_prime_disjoint _ _ hd
    have hle : q ≤ p := fun x hx => by
      by_contra hxp
      exact Set.disjoint_left.1 hdq hx (Submonoid.mem_sup_left (show x ∈ p.primeCompl from hxp))
    have hge : p ≤ q := hp.2 ⟨hq, bot_le⟩ hle
    exact Set.disjoint_left.1 hdq (hge hg) (Submonoid.mem_sup_right (Submonoid.mem_powers g))

theorem prime_miss {S : Type} [CommRing S] [IsReduced S] (G : Set S) (hG : G.Finite)
    (hann : ∀ w, (∀ g ∈ G, w * g = 0) → w = 0) : ∀ p ∈ minimalPrimes S, ∃ g ∈ G, g ∉ p := by
  intro p hp
  by_contra hall
  push Not at hall
  have hpp : p.IsPrime := hp.1.1
  have key : ∀ T : Set S, T.Finite → T ⊆ G → ∃ w, w ∉ p ∧ ∀ g ∈ T, w * g = 0 := by
    intro T hT
    refine hT.induction_on _ (fun _ => ⟨1, fun h => hpp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩) ?_
    intro a T' _ _ ih hsub
    obtain ⟨w, hw, hw0⟩ := ih fun x hx => hsub (Set.mem_insert_of_mem _ hx)
    obtain ⟨v, hv, hv0⟩ := exists_kill hp (hall a (hsub (Set.mem_insert _ _)))
    refine ⟨w * v, fun h => (hpp.mem_or_mem h).elim hw hv, ?_⟩
    rintro g (rfl | hg)
    · rw [mul_assoc, hv0, mul_zero]
    · rw [mul_right_comm, hw0 g hg, zero_mul]
  obtain ⟨w, hw, hw0⟩ := key G hG subset_rfl
  exact hw ((hann w hw0) ▸ p.zero_mem)

theorem exists_const_subseq {T : Type} [Finite T] (p : ℕ → T) : ∃ (t : T) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ m, p (ψ m) = t := by
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber p
  have : ∃ᶠ n in atTop, p n = t := Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht)
  obtain ⟨ψ, h1, h2⟩ := extraction_of_frequently_atTop this
  exact ⟨t, ψ, h1, h2⟩

theorem evalAt_congr {X : SmallScheme₂} {T : Type} [CommRing T] {x x' : Sp T ⟶ X} (e : x = x') {U : X.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) (h' : ⊤ ≤ x' ⁻¹ᵁ U) (t : Γ(X, U)) : evalAt x U h t = evalAt x' U h' t := by
  subst e; rfl

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem cont_frame (g : Matrix BlockIndex₅ BlockIndex₅ F) : Continuous fun ζ : PlacewiseMatrix F => actF g (standardFrame ζ) := by
  refine continuous_pi fun w => Continuous.matrix_mul continuous_const (continuous_matrix fun i j => ?_)
  rcases i with i | i
  · exact (continuous_apply w).matrix_elem i j
  · exact continuous_const

theorem pi_frame {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a) {j : u.J} {Z W : InfiniteFrame F}
    {γ : GL BlockIndex₅ F} {h : PlacewiseMatrix F} (hZ : IsNeg Z) (hW : IsNeg W) (hγ : γ ∈ u.Γ j) (hh : placeDetProduct h ≠ 0)
    (e : actF γ.val Z = changeFrame₂ W h) : u.π j W = u.π j Z := by
  refine (u.eq_iff j j W Z hW hZ).2 ⟨rfl, γ⁻¹, inv_mem hγ, h, hh, ?_⟩
  funext w
  have e1 := congrFun e w
  simp only [actF, changeFrame₂] at e1 ⊢
  have e2 : (γ⁻¹).val.map w.embedding * γ.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [Matrix.mul_assoc, ← e1, ← Matrix.mul_assoc, e2, Matrix.one_mul]

end PrimeAvoidanceOnCover
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IsRat LocalSectionFamily₂ CharactersAndPoints SectionsOfCocyclePowers sectionsStructureHom tDens)
namespace PrimeAvoidanceOnCover
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem seq_frames (hN : StandardSequenceProperties) (u : Unif F f ω a) (G₀ : u.J → Finset (GL BlockIndex₅ F)) (𝔖 : u.J → Set (PlacewiseMatrix F))
    (hG : ∀ j, IsSieg (u.Γ j) (G₀ j) (𝔖 j)) (y : ℕ → (Sp ℂ ⟶ Y)) (hy : ∀ n, y n ≫ f = 𝟙 _) :
    ∃ (j : u.J), ∃ g ∈ G₀ j, ∃ (ζ : ℕ → PlacewiseMatrix F) (ψ : ℕ → ℕ), StrictMono ψ ∧
      (∀ m, u.π j (actF g.val (standardFrame (ζ m))) = y (ψ m)) ∧ (∀ m, InDom (ζ m)) ∧
      ((∃ ζ₀, InDom ζ₀ ∧ Tendsto ζ atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardBoundarySequence ζ δ) := by
  have step : ∀ n, ∃ (p : Σ j, G₀ j) (ζ : PlacewiseMatrix F), ζ ∈ 𝔖 p.1 ∧
      u.π p.1 (actF p.2.1.val (standardFrame ζ)) = y n := by
    intro n
    obtain ⟨j, Z, hZ, e₀⟩ := u.surj (y n) (hy n)
    obtain ⟨γ, hγ, g, hg, ζ, hζ, h, hh, e⟩ := (hG j).cov Z hZ
    have hW : IsNeg (actF g.val (standardFrame ζ)) := (hN F).1 ζ ((hG j).dom ζ hζ) g ((hG j).uni g hg)
    exact ⟨⟨j, g, hg⟩, ζ, hζ, (pi_frame u hZ hW hγ hh e).trans e₀⟩
  choose p ζ hζ hπ using step
  have : Finite (Σ j, G₀ j) := inferInstance
  obtain ⟨⟨j, g, hg⟩, ψ, hψ, hc⟩ := exists_const_subseq p
  have hζ' : ∀ m, ζ (ψ m) ∈ 𝔖 j := fun m => by
    have := hζ (ψ m)
    rwa [hc m] at this
  have hπ' : ∀ m, u.π j (actF g.val (standardFrame (ζ (ψ m)))) = y (ψ m) := fun m => by
    have := hπ (ψ m)
    rwa [hc m] at this
  obtain ⟨ψ', hψ', hcase⟩ := (hG j).sub (fun m => ζ (ψ m)) hζ'
  exact ⟨j, g, hg, fun m => ζ (ψ (ψ' m)), fun m => ψ (ψ' m), hψ.comp hψ', fun m => hπ' (ψ' m),
    fun m => (hG j).dom _ (hζ' (ψ' m)), hcase⟩

theorem mem_sup {U : Y.Opens} {G : Finset Γ(Y, U)} (hsup : ⨆ g ∈ G, Y.basicOpen g = U) {y : ComplexPointsOver f} (h : In y U) :
    ∃ g ∈ G, ev U g y ≠ 0 := by
  have h1 := (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff y U).1 h
  rw [← hsup] at h1
  simp only [TopologicalSpace.Opens.mem_iSup] at h1
  obtain ⟨g, hg, h2⟩ := h1
  exact ⟨g, hg, (UnitarySimilitudeShimura.AutomorphicAmpleness.in_basicOpen g h).1 ((UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff y _).2 h2)⟩

theorem not_conv (hN : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [SmoothOfRelativeDimension (unitaryDomainDim F) f] [IsAffineHom a]
    (u : Unif F f ω a) {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → InfiniteFrame F → ℂ} (fam : u.Fam k M s φ)
    (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i))) (G : Finset Γ(Y, ω.nz a (s i)))
    (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (hsup : ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i))
    (j : u.J) (g : GL BlockIndex₅ F) (hg : IsUni g) (ζ : ℕ → PlacewiseMatrix F) (hζ : ∀ m, InDom (ζ m)) (ζ₀ : PlacewiseMatrix F) (h0 : InDom ζ₀)
    (ht : Tendsto ζ atTop (𝓝 ζ₀)) (h : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ ω.nz a (s i)) (c : Fin M → ℂ)
    (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (r l)) atTop (𝓝 (c l))) :
    ∃ g' ∈ G, ¬ Tendsto (fun m => evalAt _ _ (h m) g') atTop (𝓝 0) := by
  have hs' : Smooth f := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) f
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hW : ∀ m, IsNeg (actF g.val (standardFrame (ζ m))) := fun m => (hN F).1 _ (hζ m) g hg
  have hW₀ : IsNeg (actF g.val (standardFrame ζ₀)) := (hN F).1 _ h0 g hg
  have tW : Tendsto (fun m => actF g.val (standardFrame (ζ m))) atTop (𝓝 (actF g.val (standardFrame ζ₀))) :=
    ((cont_frame g.val).tendsto ζ₀).comp ht
  have hrep : ∀ l, u.Rep (k * 1) (s l) (φ l) := fun l => by simpa using fam.rep l
  have heq : ∀ l m, evalAt _ _ (h m) (r l) * φ i j (actF g.val (standardFrame (ζ m))) = φ l j (actF g.val (standardFrame (ζ m))) :=
    fun l m => by
      simpa using (rep_rat u hS (fam.sec i) (fam.rep i) (hrep l) (hr l) j (hW m)).2 (h m)
  have hlim : ∀ l, Tendsto (fun m => φ l j (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (φ l j (actF g.val (standardFrame ζ₀)))) :=
    fun l => (((fam.fam j).mf l).hol.continuousOn _ hW₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tW, Eventually.of_forall hW⟩)
  have hval : ∀ l, φ l j (actF g.val (standardFrame ζ₀)) = c l * φ i j (actF g.val (standardFrame ζ₀)) := fun l =>
    tendsto_nhds_unique (hlim l) (((hc l).mul (hlim i)).congr fun m => heq l m)
  obtain ⟨l, hl⟩ := (fam.fam j).int _ hW₀
  have hi : φ i j (actF g.val (standardFrame ζ₀)) ≠ 0 := fun e => hl (by rw [hval l, e, mul_zero])
  have h₀ := (PrimeAvoidanceOnCover.rep_nz u hS (fam.sec i) (fam.rep i) j hW₀).2 hi
  obtain ⟨g', hg', hne⟩ := mem_sup (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) hsup h₀
  refine ⟨g', hg', fun hz => hne ?_⟩
  have := ((hT F X Y f ω a u).1 j _ _ _ h₀ hW hW₀ tW).2 h g'
  have e := tendsto_nhds_unique this hz
  exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) g' h₀).trans e

end PrimeAvoidanceOnCover

theorem boundaryCharactersAreLimits_of_standardSequence : StandardSequenceProperties → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BoundaryCharactersAreLimits := by
  intro hN hT hP hS F _ _ _ X Y _ f hsm ω a _ u k M s φ fam G₀ 𝔖 sieg i r G hr isAffineOpen_coverInter hsup
  let := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  intro S hfin hrS hGS hloc χ hχ
  have hs' : Smooth f := hsm.smooth
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hred : IsReduced Y := UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth hs'
  have hSred : _root_.IsReduced S := isReduced_of_injective S.val Subtype.val_injective
  have hFiniteAdelicSubgroup : {x : S | x.1 ∈ G}.Finite :=
    Set.Finite.of_injOn (f := Subtype.val) (t := (G : Set _)) (fun x hx => hx) Subtype.val_injective.injOn G.finite_toSet
  have hann : ∀ w : S, (∀ g ∈ {x : S | x.1 ∈ G}, w * g = 0) → w = 0 := by
    intro w hw
    apply Subtype.ext
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.ext_ev (f := f) fun y hy => ?_
    obtain ⟨g, hg, hne⟩ := PrimeAvoidanceOnCover.mem_sup hsup hy
    have h1 := congrArg Subtype.val (hw ⟨g, hGS g hg⟩ hg)
    have h2 : ev _ (w.1 * g) y = 0 := by
      have : w.1 * g = 0 := h1
      rw [this]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.ev_zero y
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_mul _ _ hy] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right hne
    rw [h3]
    exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_zero y).symm
  obtain ⟨x, hx1, hx2⟩ := tDens S {x : S | x.1 ∈ G} (PrimeAvoidanceOnCover.prime_miss _ hFiniteAdelicSubgroup hann) χ
  choose g' hg' hg'ne using hx1
  have pts := fun n => (hP Y f (ω.nz a (s i))).2.1 S (g' n) (x n) (isAffineOpen_coverInter _ (hg' n)) (hloc _ (hg' n)) (hg'ne n)
  choose y hy hyf hyv using pts
  obtain ⟨j, g, hg, ζ, ψ, hψ, hπ, hdom, hcase⟩ := PrimeAvoidanceOnCover.seq_frames hN u G₀ 𝔖 sieg y hyf
  have hin : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ ω.nz a (s i) := fun m => by
    rw [hπ m]; exact hy (ψ m)
  have lim : ∀ x' : S, Tendsto (fun m => evalAt _ _ (hin m) x'.1) atTop (𝓝 (χ x')) := fun x' =>
    ((hx2 x').comp hψ.tendsto_atTop).congr fun m => by
      rw [PrimeAvoidanceOnCover.evalAt_congr (hπ m) (hin m) (hy (ψ m)), hyv]; rfl
  rcases hcase with ⟨ζ₀, h0, ht⟩ | ⟨δ, hδ⟩
  · exfalso
    obtain ⟨g'', hgG, hne⟩ := PrimeAvoidanceOnCover.not_conv hN hT hS u fam i r G hr hsup j g ((sieg j).uni g hg) ζ hdom ζ₀ h0 ht hin
      (fun l => χ ⟨r l, hrS l⟩) (fun l => lim ⟨r l, hrS l⟩)
    apply hne
    have := lim ⟨g'', hGS _ hgG⟩
    rwa [hχ ⟨g'', hGS _ hgG⟩ hgG] at this
  · exact ⟨j, g, hg, ζ, δ, hin, hδ, lim⟩
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IsRat LocalSectionFamily₂ SectionsOfCocyclePowers integralClosureAdjoin)
namespace PrimeAvoidanceOnCover
section ring
variable {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] {M : ℕ} (r : Fin M → Γ)

theorem r_mem (j : Fin M) : r j ∈ integralClosureAdjoin r := by
  have h : r j ∈ Algebra.adjoin ℂ (Set.range r) := Algebra.subset_adjoin ⟨j, rfl⟩
  exact isIntegral_algebraMap (R := Algebra.adjoin ℂ (Set.range r)) (A := Γ) (x := ⟨r j, h⟩)

theorem finiteType_integralClosureAdjoin
    (hf : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ)) :
    Algebra.FiniteType ℂ (integralClosureAdjoin r) := by
  have h1 : Algebra.FiniteType ℂ (Algebra.adjoin ℂ (Set.range r)) :=
    Subalgebra.fg_iff_finiteType _ |>.1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range r, rfl⟩)
  let : Algebra (Algebra.adjoin ℂ (Set.range r)) (integralClosureAdjoin r) :=
    inferInstanceAs (Algebra _ (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ))
  have : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosureAdjoin r) := hf
  have : IsScalarTower ℂ (Algebra.adjoin ℂ (Set.range r)) (integralClosureAdjoin r) :=
    ⟨fun c x y => Subtype.ext (smul_assoc c x (y : Γ))⟩
  exact Algebra.FiniteType.trans h1 inferInstance

theorem fin_eval
    (hf : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ))
    (ht : integralClosureAdjoin r = ⊤) : (MvPolynomial.eval₂Hom (algebraMap ℂ Γ) r).Finite := by
  have hsurj : Function.Surjective
      ((integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ).val.toLinearMap) := fun b => by
    have hb : b ∈ integralClosureAdjoin r := ht ▸ Algebra.mem_top
    exact ⟨⟨b, hb⟩, rfl⟩
  have hm : Module.Finite (Algebra.adjoin ℂ (Set.range r)) Γ := Module.Finite.of_surjective _ hsurj
  have hA : (algebraMap (Algebra.adjoin ℂ (Set.range r)) Γ).Finite := RingHom.finite_algebraMap.2 hm
  have hmem : ∀ x, MvPolynomial.aeval r x ∈ Algebra.adjoin ℂ (Set.range r) := fun x => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨x, rfl⟩
  let q : MvPolynomial (Fin M) ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range r) := (MvPolynomial.aeval r).codRestrict _ hmem
  have hq : Function.Surjective q := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨x, rfl⟩ := hb
    exact ⟨x, rfl⟩
  have e : MvPolynomial.eval₂Hom (algebraMap ℂ Γ) r =
      (algebraMap (Algebra.adjoin ℂ (Set.range r)) Γ).comp q.toRingHom := by
    refine RingHom.ext fun x => ?_
    change MvPolynomial.eval₂ (algebraMap ℂ Γ) r x = MvPolynomial.aeval r x
    rw [MvPolynomial.aeval_def]
  rw [e]
  exact hA.comp (RingHom.Finite.of_surjective _ hq)
end ring

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

omit [IsCMField F] in
theorem isOpen_neg : IsOpen {z : InfinitePlace F → ℂ | ∀ w, (z w).re < 0} := by
  have e : {z : InfinitePlace F → ℂ | ∀ w, (z w).re < 0} = ⋂ w, {z | (z w).re < 0} := by
    ext z; simp
  rw [e]
  exact isOpen_iInter_of_finite fun w => isOpen_lt (Complex.continuous_re.comp (continuous_apply w)) continuous_const

variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem fib_fin (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] (u : Unif F f ω a) {k M : ℕ}
    {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → InfiniteFrame F → ℂ} (fam : u.Fam k M s φ) (i : Fin M)
    (r : Fin M → Γ(Y, ω.nz a (s i))) (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (t : Fin M → ℂ) :
    {y : Sp ℂ ⟶ Y | y ≫ f = 𝟙 _ ∧ ∃ h : ⊤ ≤ y ⁻¹ᵁ ω.nz a (s i), ∀ l, evalAt y _ h (r l) = t l}.Finite := by
  refine (fam.fib t).subset ?_
  rintro y ⟨hy, h, ht⟩
  obtain ⟨j, Z, hZ, rfl⟩ := u.surj y hy
  refine ⟨j, Z, φ i j Z, hZ, rfl, fun l => ?_⟩
  have hrep : u.Rep (k * 1) (s l) (φ l) := by simpa using fam.rep l
  have := (rep_rat u hS (fam.sec i) (fam.rep i) hrep (hr l) j hZ).2 h
  rw [← this, ht l, pow_one, mul_comm]

theorem cov_top (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [LocallyOfFiniteType f] [IsAffineHom a] (u : Unif F f ω a)
    {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → InfiniteFrame F → ℂ} (fam : u.Fam k M s φ) :
    ⨆ i, ω.nz a (s i) = ⊤ := by
  refine top_le_iff.1 (UnitarySimilitudeShimura.AutomorphicAmpleness.opens_le_of_complexPoints (f := f) ?_)
  rintro ⟨y, hy⟩ -
  obtain ⟨j, Z, hZ, rfl⟩ := u.surj y hy
  obtain ⟨i, hi⟩ := (fam.fam j).int Z hZ
  exact UnitarySimilitudeShimura.AutomorphicAmpleness.in_iSup.2 ⟨i, (PrimeAvoidanceOnCover.rep_nz u hS (fam.sec i) (fam.rep i) j hZ).2 hi⟩
end PrimeAvoidanceOnCover
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IntegralOfBoundedOnLines IsRat QuasiAffineChartData LocalSectionFamily₂ KoecherPrinciple CharactersAndPoints ZariskiMainTheoremChart SectionsOfCocyclePowers integralClosureAdjoin sectionsStructureHom)
namespace PrimeAvoidanceOnCover
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def cZero : Fin IwahoriModel.Rank.r := ⟨0, IwahoriModel.Rank.pos⟩

theorem cZero_lt_of_lt {c i : Fin IwahoriModel.Rank.r} (h : c < i) : cZero < i :=
  show (0 : ℕ) < i.1 from Nat.lt_of_le_of_lt (Nat.zero_le _) h

abbrev KIx (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F × BIx cZero × BIx cZero

def zOf (c : Fin IwahoriModel.Rank.r) (y : KIx F → ℂ) : BoundaryCoordinates F c :=
  fun w i j => y (w, ⟨i.1, cZero_lt_of_lt i.2⟩, ⟨j.1, cZero_lt_of_lt j.2⟩)

open Classical in
def boundaryPointCoords (c : Fin IwahoriModel.Rank.r) (z : BoundaryCoordinates F c) : KIx F → ℂ :=
  fun p => if h : c < p.2.1.1 ∧ c < p.2.2.1 then z p.1 ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

theorem zOf_zIn (c : Fin IwahoriModel.Rank.r) (z : BoundaryCoordinates F c) : zOf c (boundaryPointCoords c z) = z := by
  funext w i j
  have h : c < i.1 ∧ c < j.1 := ⟨i.2, j.2⟩
  simp [zOf, boundaryPointCoords, h]

theorem zOf_cont (c : Fin IwahoriModel.Rank.r) : Continuous (zOf (F := F) c) :=
  continuous_pi fun _ => continuous_matrix fun _ _ => continuous_apply _

theorem zOf_diff (c : Fin IwahoriModel.Rank.r) : Differentiable ℂ (zOf (F := F) c) := by
  let L : (KIx F → ℂ) →ₗ[ℂ] BoundaryCoordinates F c :=
    { toFun := zOf c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).differentiable

theorem isOpen_setOf_posDef₂ {n X : Type} [Fintype n] [TopologicalSpace X] (f : X → Matrix n n ℂ) (hf : Continuous f)
    (hh : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  rw [isOpen_iff_eventually]
  intro A₀ hA
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1) *ᵥ p.2).re :=
    Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd)
      ((hf.comp continuous_fst).matrix_mulVec continuous_snd))
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun A x => 0 < (star x ⬝ᵥ (f A) *ᵥ x).re) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < (star x ⬝ᵥ (f A₀) *ᵥ x).re := (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx0)).1
    exact (hc.tendsto (A₀, x)).eventually (lt_mem_nhds h0)
  filter_upwards [h1] with A hA'
  refine PosDef.of_dotProduct_mulVec_pos (hh A) fun x hx => ?_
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
  have h3 : 0 < (star x ⬝ᵥ (f A) *ᵥ x).re := (pos_iff_pos_of_mul_pos h2).1 (by positivity)
  have h4 := (hh A).im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h3, by simpa using h4.symm⟩

theorem open_gradedCompletionDom (c : Fin IwahoriModel.Rank.r) : IsOpen {z : BoundaryCoordinates F c | InBoundaryDomain z} := by
  have e : {z : BoundaryCoordinates F c | InBoundaryDomain z} = ⋂ w, {z : BoundaryCoordinates F c | (-(z w + (z w)ᴴ)).PosDef} := by
    ext z
    simp [InBoundaryDomain]
  rw [e]
  refine isOpen_iInter_of_finite fun w => isOpen_setOf_posDef₂ (fun z : BoundaryCoordinates F c => -(z w + (z w)ᴴ)) ?_ fun z => ?_
  · have h : Continuous fun z : BoundaryCoordinates F c => z w := continuous_apply w
    exact (h.add (h.matrix_conjTranspose)).neg
  · simp only [IsHermitian, conjTranspose_neg, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem card_index_add_two_le_dimX (cod : Codim F) : Fintype.card (KIx F) + 2 ≤ unitaryDomainDim F := by
  have hd : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
  have hb : Fintype.card (BIx cZero) < IwahoriModel.Rank.r := by
    have := Fintype.card_subtype_lt (p := fun i : Fin IwahoriModel.Rank.r => cZero < i) (x := cZero) (lt_irrefl _)
    simpa using this
  rw [Fintype.card_prod, Fintype.card_prod]
  show _ + 2 ≤ IwahoriModel.Rank.r ^ 2 * _
  unfold Codim at cod
  generalize Fintype.card (BIx cZero) = b at hb
  generalize IwahoriModel.Rank.r = r at hb cod ⊢
  generalize Fintype.card (InfinitePlace F) = d at hd cod ⊢
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have h0 : b ≤ t := by omega
  have h2 := Nat.mul_le_mul h0 h0
  rcases cod with h | h
  · have h1 : b * b + 3 ≤ (t + 1) ^ 2 := by nlinarith
    calc d * (b * b) + 2 ≤ d * (b * b) + 3 * d := by omega
      _ = (b * b + 3) * d := by ring
      _ ≤ _ := Nat.mul_le_mul_right d h1
  · have h1 : b * b + 1 ≤ (t + 1) ^ 2 := by nlinarith
    calc d * (b * b) + 2 ≤ d * (b * b) + 1 * d := by omega
      _ = (b * b + 1) * d := by ring
      _ ≤ _ := Nat.mul_le_mul_right d h1

theorem boundary_ratio_eq_div_boundary_values {k M : ℕ} (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] (u : Unif F f ω a)
    {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → InfiniteFrame F → ℂ} (fam : u.Fam k M s φ) (i : Fin M)
    (r : Fin M → Γ(Y, ω.nz a (s i))) (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (j : u.J) (g : GL BlockIndex₅ F) (hg : IsUni g)
    (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) (hζ : ∀ m, IsNeg (actF g.val (standardFrame (ζ m))))
    (h : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ ω.nz a (s i)) (hδ : IsStandardBoundarySequence ζ δ)
    (c v : Fin M → ℂ) (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (r l)) atTop (𝓝 (c l)))
    (hv : ∀ l, Tendsto (fun m => φ l j (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (v l))) :
    v i ≠ 0 ∧ ∀ l, c l = v l / v i := by
  have hrep : ∀ l, u.Rep (k * 1) (s l) (φ l) := fun l => by simpa using fam.rep l
  have heq : ∀ l m, evalAt _ _ (h m) (r l) * φ i j (actF g.val (standardFrame (ζ m))) = φ l j (actF g.val (standardFrame (ζ m))) :=
    fun l m => by
      simpa using (rep_rat u hS (fam.sec i) (fam.rep i) (hrep l) (hr l) j (hζ m)).2 (h m)
  have hval : ∀ l, v l = c l * v i := fun l =>
    tendsto_nhds_unique (hv l) (((hc l).mul (hv i)).congr fun m => heq l m)
  have hne : v i ≠ 0 := by
    intro e
    obtain ⟨l, hl⟩ := (fam.fam j).boundary₂ g hg ζ δ hδ
    apply hl
    have := hv l
    rwa [hval l, e, mul_zero] at this
  exact ⟨hne, fun l => by rw [hval l, mul_div_cancel_right₀ _ hne]⟩

theorem integralClosureAdjoin_top (hN : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hI : IntegralOfBoundedOnLines) (hP : CharactersAndPoints) (hS : SectionsOfCocyclePowers) (hK : KoecherPrinciple) (cod : Codim F) [IsQuasiCompactSeparated Y]
    [SmoothOfRelativeDimension (unitaryDomainDim F) f] [IsAffineHom a] (u : Unif F f ω a) {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a}
    {φ : Fin M → u.J → InfiniteFrame F → ℂ} (fam : u.Fam k M s φ) (G₀ : u.J → Finset (GL BlockIndex₅ F)) (𝔖 : u.J → Set (PlacewiseMatrix F))
    (sieg : ∀ j, IsSieg (u.Γ j) (G₀ j) (𝔖 j)) (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i)))
    (G : Finset Γ(Y, ω.nz a (s i))) (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l))
    (isAffineOpen_coverInter : ∀ g ∈ G, IsAffineOpen (Y.basicOpen g)) (hsup : ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i)) :
    letI := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
    QuasiAffineChartData (unitaryDomainDim F) r G → integralClosureAdjoin r = ⊤ := by
  let := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  intro hQ
  have hs' : Smooth f := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) f
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hv : ∀ (p : Σ j, G₀ j) (l : Fin M), ∃ v : CuspBoundaryDatum F → ℂ,
      (∀ c, DifferentiableOn ℂ (fun z : BoundaryCoordinates F c => v ⟨c, z⟩) {z | InBoundaryDomain z}) ∧
      ∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => φ l p.1 (actF p.2.1.val (standardFrame (ζ m)))) atTop (𝓝 (v δ)) :=
    fun p l => ((fam.fam p.1).bv l) p.2.1 ((sieg p.1).uni _ p.2.2)
  choose v hvd hvt using hv
  let O : ((Σ j, G₀ j) × Fin IwahoriModel.Rank.r) → Set (KIx F → ℂ) := fun ν =>
    {y | InBoundaryDomain (zOf ν.2 y)} ∩ (fun y => v ν.1 i ⟨ν.2, zOf ν.2 y⟩) ⁻¹' {0}ᶜ
  let ψ : ((Σ j, G₀ j) × Fin IwahoriModel.Rank.r) → (KIx F → ℂ) → Fin M → ℂ := fun ν y l =>
    v ν.1 l ⟨ν.2, zOf ν.2 y⟩ / v ν.1 i ⟨ν.2, zOf ν.2 y⟩
  have hd : ∀ (p : Σ j, G₀ j) (c : Fin IwahoriModel.Rank.r) (l : Fin M),
      DifferentiableOn ℂ (fun y => v p l ⟨c, zOf c y⟩) {y : KIx F → ℂ | InBoundaryDomain (zOf c y)} := fun p c l =>
    DifferentiableOn.comp (g := fun z : BoundaryCoordinates F c => v p l ⟨c, z⟩) (hvd p l c) (zOf_diff c).differentiableOn fun _ hy => hy
  have hOψ : ∀ ν, IsOpen (O ν) ∧ DifferentiableOn ℂ (ψ ν) (O ν) := by
    rintro ⟨p, c⟩
    refine ⟨(hd p c i).continuousOn.isOpen_inter_preimage ((open_gradedCompletionDom c).preimage (zOf_cont c))
      isOpen_compl_singleton, ?_⟩
    refine differentiableOn_pi.2 fun l => ?_
    have h1 := (hd p c l).mono (Set.inter_subset_left (t := (fun y => v p i ⟨c, zOf c y⟩) ⁻¹' {0}ᶜ))
    have h2 := (hd p c i).mono (Set.inter_subset_left (t := (fun y => v p i ⟨c, zOf c y⟩) ⁻¹' {0}ᶜ))
    have hnz : ∀ y ∈ {y : KIx F → ℂ | InBoundaryDomain (zOf c y)} ∩ (fun y => v p i ⟨c, zOf c y⟩) ⁻¹' {0}ᶜ,
        v p i ⟨c, zOf c y⟩ ≠ 0 := fun y hy => hy.2
    exact (h1.mul (h2.inv hnz)).congr fun y _ => div_eq_mul_inv _ _
  refine hK hI Γ(Y, ω.nz a (s i)) (unitaryDomainDim F) M r G (KIx F) ((Σ j, G₀ j) × Fin IwahoriModel.Rank.r) O ψ hQ (card_index_add_two_le_dimX cod) hOψ ?_
  intro χ hχ
  obtain ⟨j, g, hg, ζ, δ, h, hδ, hlim⟩ := boundaryCharactersAreLimits_of_standardSequence hN hT hP hS F X Y f ω a u k M s φ fam G₀ 𝔖 sieg i r G hr isAffineOpen_coverInter hsup
    (integralClosureAdjoin r) (finiteType_integralClosureAdjoin r hQ.fin) (r_mem r) hQ.mem hQ.loc χ hχ
  have hgu := (sieg j).uni g hg
  have hneg : ∀ m, IsNeg (actF g.val (standardFrame (ζ m))) := fun m => (hN F).1 _ (hδ.dom m) g hgu
  obtain ⟨hne, hrat⟩ := boundary_ratio_eq_div_boundary_values hS u fam i r hr j g hgu ζ δ hneg h hδ (fun l => χ ⟨r l, r_mem r l⟩)
    (fun l => v ⟨j, g, hg⟩ l δ) (fun l => hlim ⟨r l, r_mem r l⟩) (fun l => hvt ⟨j, g, hg⟩ l ζ δ hδ)
  have hx : ∀ (l : Fin M) (x : integralClosureAdjoin r), x.1 = r l → χ x = χ ⟨r l, r_mem r l⟩ := fun l x e =>
    congrArg χ (Subtype.ext e)
  have hz := zOf_zIn δ.1 δ.2
  refine ⟨(⟨j, g, hg⟩, δ.1), boundaryPointCoords δ.1 δ.2, ⟨?_, ?_⟩, fun l x e => (hx l x e).trans ((hrat l).trans ?_)⟩
  · show InBoundaryDomain (zOf δ.1 (boundaryPointCoords δ.1 δ.2))
    rw [hz]
    exact hδ.neg
  · show v ⟨j, g, hg⟩ i ⟨δ.1, zOf δ.1 (boundaryPointCoords δ.1 δ.2)⟩ ≠ 0
    rw [hz]
    exact hne
  · show _ = v ⟨j, g, hg⟩ l ⟨δ.1, zOf δ.1 (boundaryPointCoords δ.1 δ.2)⟩ / v ⟨j, g, hg⟩ i ⟨δ.1, zOf δ.1 (boundaryPointCoords δ.1 δ.2)⟩
    rw [hz]
end PrimeAvoidanceOnCover

theorem tGood : StandardSequenceProperties → UniformisationContinuousOpen → IntegralOfBoundedOnLines → CharactersAndPoints → SectionsOfCocyclePowers → ZariskiMainTheoremChart → KoecherPrinciple → GoodChartsExist := by
  intro hN hT hI hP hS hQ hK F _ _ _ X Y _ f hsm ω a _ u cod sg k M s φ fam
  have hs' : Smooth f := hsm.smooth
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  choose G₀ 𝔖 sieg using fun j => sg (u.Γ j) (u.Λ j) u.n (u.ari j)
  have hex : ∀ i l, ∃ r, IsRat ω a (s i) (s l) 1 r := fun i l =>
    (hS X Y ω a k (s i) (fam.sec i)).1 1 (s l) (by simpa using fam.sec l)
  choose r hr using hex
  have hq := fun i => hQ Y f (unitaryDomainDim F) (ω.nz a (s i)) M (r i) (PrimeAvoidanceOnCover.fib_fin hS u fam i (r i) (hr i))
  choose G hG hGa hGs using hq
  refine ⟨r, G, fam.pos, fam.sec, hr, PrimeAvoidanceOnCover.cov_top hS u fam, fun i => ?_, hGa, hGs⟩
  let := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  exact PrimeAvoidanceOnCover.fin_eval (r i) (hG i).fin
    (PrimeAvoidanceOnCover.integralClosureAdjoin_top hN hT hI hP hS hK cod u fam G₀ 𝔖 sieg i (r i) (G i) (hr i) (hGa i) (hGs i) (hG i))
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor sectionsStructureHom)
open UniformisedCompactification.NoetherNormalisationLemmas (min_contr)
namespace CuspInstanceLemmas
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem fin_chart (x : BaseVarietyData F) : Algebra.FiniteType ℂ x.B := by
  have h := x.good.fin x.i
  have h1 : algebraMap ℂ x.B =
      (MvPolynomial.eval₂Hom (sectionsStructureHom x.fC x.U) (x.r x.i)).comp (algebraMap ℂ (MvPolynomial (Fin x.M) ℂ)) :=
    RingHom.ext fun c => (MvPolynomial.eval₂_C (sectionsStructureHom x.fC x.U) (x.r x.i) c).symm
  rw [← RingHom.finiteType_algebraMap, h1]
  exact RingHom.FiniteType.comp h.finiteType (RingHom.finiteType_algebraMap.2 inferInstance)

theorem loc_noeth {Y : SmallScheme₂} (g : Y ⟶ Sp ℂ) [LocallyOfFiniteType g] : IsLocallyNoetherian Y :=
  LocallyOfFiniteType.isLocallyNoetherian g

theorem x_base (x : BaseVarietyData F) : IsQuasiCompactSeparated x.XC ∧ SmoothOfRelativeDimension (unitaryDomainDim F) x.fC ∧ IsAffineHom x.b ∧
    IsLocallyNoetherian x.XC ∧ IsReduced x.XC := by
  have h1 : IsAffineHom x.b := MorphismProperty.of_isPullback (P := @IsAffineHom) x.sq.flip inferInstance
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension (unitaryDomainDim F)) :=
    smoothOfRelativeDimension_isStableUnderBaseChange ..
  have h2 : SmoothOfRelativeDimension (unitaryDomainDim F) x.fC :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (unitaryDomainDim F)) x.sq inferInstance
  have h3 : Smooth x.fC := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) x.fC
  exact ⟨qs_of_isAffineHom x.b, h2, h1, loc_noeth x.fC, UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth h3⟩

variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

theorem squareY (y : AdaptedSituation x c) : IsPullback y.y.b y.y.q₁ c.p₁ x.b := by
  have s : IsPullback y.y.b (y.y.q₁ ≫ x.fC) (c.p₁ ≫ x.f) (specMapOfRingHom₂ (algebraMap x.R ℂ)) := by
    rw [y.y.q₁h]; exact y.y.sq
  exact IsPullback.of_bot s y.y.q₁a.symm x.sq

theorem y_base (y : AdaptedSituation x c) : IsQuasiCompactSeparated y.y.Y ∧ SmoothOfRelativeDimension (unitaryDomainDim F) y.y.g ∧
    IsAffineHom (y.y.b ≫ c.p₁) ∧ IsLocallyNoetherian y.y.Y ∧ IsReduced y.y.Y ∧ IsFinite y.y.q₁ ∧ Etale y.y.q₁ := by
  obtain ⟨-, -, hb, -, -⟩ := x_base x
  have h1 : IsFinite y.y.q₁ := MorphismProperty.of_isPullback (P := @IsFinite) (squareY y) inferInstance
  have h2 : Etale y.y.q₁ := MorphismProperty.of_isPullback (P := @Etale) (squareY y) inferInstance
  have h3 : IsAffineHom (y.y.b ≫ c.p₁) := by rw [← y.y.q₁a]; infer_instance
  have h4 : SmoothOfRelativeDimension (0 + unitaryDomainDim F) (c.p₁ ≫ x.f) := inferInstance
  rw [zero_add] at h4
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension (unitaryDomainDim F)) :=
    smoothOfRelativeDimension_isStableUnderBaseChange ..
  have h5 : SmoothOfRelativeDimension (unitaryDomainDim F) y.y.g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (unitaryDomainDim F)) y.y.sq h4
  have h6 : Smooth y.y.g := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) y.y.g
  exact ⟨qs_of_isAffineHom (y.y.b ≫ c.p₁), h5, h3, loc_noeth y.y.g, UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth h6, h1, h2⟩

theorem y_min (y : AdaptedSituation x c) (q : Ideal y.B) (hq : q ∈ minimalPrimes y.B) : q.comap y.pull ∈ minimalPrimes x.B := by
  obtain ⟨h1, -, -, -, -⟩ := x_base x
  obtain ⟨h2, -, -, -, h3, h4, h5⟩ := y_base y
  exact min_contr y.y.q₁ (x.G x.i) (x.good.aff x.i) (x.good.sup x.i) q hq
end CuspInstanceLemmas

theorem tInst : StandardSequenceProperties → BaseVarietyProperties := by
  intro hA F _ _ _ x
  obtain ⟨h1, h2, h3, h4, h5⟩ := CuspInstanceLemmas.x_base x
  refine ⟨⟨h1, h2, h3, h4, h5, CuspInstanceLemmas.fin_chart x, fun p hp => ?_⟩, fun l c y => ?_⟩
  · exact CuspInstanceLemmas.exists_notMem (x.G x.i) id (x.good.sup x.i) p hp
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := CuspInstanceLemmas.y_base y
    exact ⟨g1, g2, g3, g4, g5, g6, g7, CuspInstanceLemmas.y_min y, fun Z hZ => CuspInstanceLemmas.neg_lev hA y.one y.ParameterPos y.uni hZ⟩
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev ev_of in_iff in_basicOpen ev_add ev_rho rho complexPointsOver_ext_of_ev_eq ext_ev)
noncomputable section
namespace UnitaryCusps.CuspInstanceLemmas
variable [IwahoriModel.Rank]
open UniformisedCompactification (sectionsStructureHom appLE_structureMap_apply)

theorem ev_congr {Y : SmallScheme₂} {p p' : Sp ℂ ⟶ Y} (e : p = p') {U : Y.Opens} (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p' ⁻¹ᵁ U)
    (t : Γ(Y, U)) : evalAt p U h t = evalAt p' U h' t := by
  subst e; rfl

theorem evalAt_comp {Y Z : SmallScheme₂} (q : Y ⟶ Z) (p : Sp ℂ ⟶ Y) (U : Z.Opens) (V : Y.Opens) (le : V ≤ q ⁻¹ᵁ U)
    (h : ⊤ ≤ p ⁻¹ᵁ V) (h' : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U) (t : Γ(Z, U)) :
    evalAt p V h ((q.appLE U V le).hom t) = evalAt (p ≫ q) U h' t := by
  have e : q.appLE U V le ≫ p.appLE V ⊤ h = (p ≫ q).appLE U ⊤ h' := Scheme.Hom.appLE_comp_appLE ..
  unfold evalAt
  rw [← e]
  rfl

theorem pre_of {X Y Z : SmallScheme₂} {q : Y ⟶ Z} {a : Z ⟶ X} {a' : Y ⟶ X} (e : q ≫ a = a') {p : Sp ℂ ⟶ Y} {W : X.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ (a' ⁻¹ᵁ W)) : ⊤ ≤ (p ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ W) := by
  subst e
  simpa [Scheme.Hom.comp_preimage] using h

theorem complex_point_ext_closedPoint {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {y y' : ComplexPointsOver f}
    (hp : y.1 (IsLocalRing.closedPoint ℂ) = y'.1 (IsLocalRing.closedPoint ℂ)) : y = y' := by
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.1 (IsLocalRing.closedPoint ℂ)) (by simp)
  have h : In y W := (in_iff y W).2 hx
  have h' : In y' W := (in_iff y' W).2 (hp ▸ hx)
  refine complexPointsOver_ext_of_ev_eq hW h h' fun b => ?_
  have e0 : ev W (b + rho f W (-ev W b y)) y = 0 := by
    rw [ev_add _ _ h, ev_rho _ h]; ring
  have n : ¬ In y (Y.basicOpen (b + rho f W (-ev W b y))) := fun hh => (in_basicOpen _ h).1 hh e0
  have n' : ¬ In y' (Y.basicOpen (b + rho f W (-ev W b y))) := fun hh =>
    n ((in_iff _ _).2 (hp ▸ (in_iff _ _).1 hh))
  have e1 : ev W (b + rho f W (-ev W b y)) y' = 0 := by
    by_contra hne
    exact n' ((in_basicOpen _ h').2 hne)
  rw [ev_add _ _ h', ev_rho _ h'] at e1
  linear_combination -e1

theorem fib_finite {Y Z : SmallScheme₂} (q : Y ⟶ Z) [IsFinite q] (g : Y ⟶ Sp ℂ) (S : Set (Sp ℂ ⟶ Y))
    (hS : ∀ y ∈ S, y ≫ g = 𝟙 _) (hT : ((fun y => y ≫ q) '' S).Finite) : S.Finite := by
  have hinj : Set.InjOn (fun y : Sp ℂ ⟶ Y => y (IsLocalRing.closedPoint ℂ)) S := fun y hy y' hy' e =>
    congrArg Subtype.val (complex_point_ext_closedPoint (y := ⟨y, hS y hy⟩) (y' := ⟨y', hS y' hy'⟩) e)
  refine Set.Finite.of_finite_image ?_ hinj
  have hf : (⋃ z ∈ (fun y => y ≫ q) '' S, ⇑q ⁻¹' {z (IsLocalRing.closedPoint ℂ)}).Finite :=
    hT.biUnion fun z _ => q.finite_preimage_singleton _
  refine hf.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_iUnion]
  exact ⟨y ≫ q, ⟨y, hy, rfl⟩, by simp; rfl⟩

theorem fin_of_rat {Y Z : SmallScheme₂} (q : Y ⟶ Z) (hZ : Z ⟶ Sp ℂ) (hY : Y ⟶ Sp ℂ) (e : q ≫ hZ = hY) [IsReduced Y]
    [LocallyOfFiniteType hY] (U : Z.Opens) (V : Y.Opens) (hV : V = q ⁻¹ᵁ U) {M : ℕ} (r : Fin M → Γ(Z, U))
    (r' : Fin M → Γ(Y, V))
    (hval : ∀ (p : Sp ℂ ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ V) (h' : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U) (j : Fin M),
      evalAt p V h (r' j) = evalAt (p ≫ q) U h' (r j))
    (fin : (MvPolynomial.eval₂Hom (sectionsStructureHom hY V) r').Finite) : (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom.Finite := by
  subst hV
  have hr : ∀ j, r' j = (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom (r j) := fun j => ext_ev (f := hY) fun y hy => by
    have h2 : ⊤ ≤ y.1 ⁻¹ᵁ (q ⁻¹ᵁ U) := hy
    have h' : ⊤ ≤ (y.1 ≫ q) ⁻¹ᵁ U := by simpa [Scheme.Hom.comp_preimage] using h2
    rw [ev_of _ hy, ev_of _ hy, hval y.1 hy h' j]
    exact (evalAt_comp q y.1 U _ le_rfl hy h' (r j)).symm
  have hc : MvPolynomial.eval₂Hom (sectionsStructureHom hY (q ⁻¹ᵁ U)) r' =
      (q.appLE U (q ⁻¹ᵁ U) le_rfl).hom.comp (MvPolynomial.eval₂Hom (sectionsStructureHom hZ U) r) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
      exact (appLE_structureMap_apply q hZ hY e U _ le_rfl c).symm
    · intro j
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, RingHom.comp_apply, hr]
  rw [hc] at fin
  exact RingHom.Finite.of_comp_finite fin

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem famA_of_subgroup_le {Γ Γ' : Subgroup (GL BlockIndex₅ F)} (hle : Γ' ≤ Γ) {k M : ℕ} {f : Fin M → InfiniteFrame F → ℂ}
    (h : FormFamilyWithoutCommonZero Γ k f) : FormFamilyWithoutCommonZero Γ' k f :=
  ⟨fun i => ⟨(h.mf i).hol, (h.mf i).hom, fun γ hγ => (h.mf i).inv γ (hle hγ)⟩, h.mod, h.bv, h.int, h.boundary₂, h.low⟩
end UnitaryCusps.CuspInstanceLemmas
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor LocalSectionFamily₂ CharactersAndPoints SectionsOfCocyclePowers)
namespace CuspInstanceLemmas
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

theorem fam_pull (y : AdaptedSituation x c) [IsFinite y.y.q₁] (s' : Fin x.M → LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁))
    (hsec : ∀ i, x.ω.Sec (y.y.b ≫ c.p₁) x.k (s' i))
    (hev : ∀ i (p : Sp ℂ ⟶ y.y.Y) i₀ (h : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i₀))
      (h' : ⊤ ≤ (p ≫ y.y.q₁) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₀)), evalAt p _ h (s' i i₀) = evalAt (p ≫ y.y.q₁) _ h' (x.s i i₀)) :
    y.u'.Fam x.k x.M s' (fun i m => x.φ i (y.ι m)) where
  pos := x.fam.pos
  sec := hsec
  rep i i₀ j Z h hZ := by
    have hp := y.π₁ j Z hZ
    have h' := pre_of y.y.q₁a h
    have h'' : ⊤ ≤ x.u.π (y.ι j) Z ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₀) := hp ▸ h'
    rw [hev i _ i₀ h h', ev_congr hp h' h'', x.fam.rep i i₀ (y.ι j) Z h'' hZ, y.φeq j Z hZ i₀]
  fam j := famA_of_subgroup_le (y.sub j) (x.fam.fam (y.ι j))
  fib t := by
    refine fib_finite y.y.q₁ y.y.g _ ?_ ((x.fam.fib t).subset ?_)
    · rintro _ ⟨j, Z, c', hZ, rfl, -⟩
      exact y.u'.ovr j Z hZ
    · rintro _ ⟨_, ⟨j, Z, c', hZ, rfl, h⟩, rfl⟩
      exact ⟨y.ι j, Z, c', hZ, (y.π₁ j Z hZ).symm, h⟩

theorem pull_fin (hS : SectionsOfCocyclePowers) (hG : GoodChartsExist) (hI : BaseVarietyProperties) (y : AdaptedSituation x c) : y.pull.toRingHom.Finite := by
  obtain ⟨⟨xQ, xS, xA, xN, xR, -, -⟩, hY⟩ := hI F x
  obtain ⟨yQ, yS, yA, yN, yR, yF, yE, -, -⟩ := hY l c y
  have h4 := fun i => (hS x.X x.XC x.ω x.b x.k (x.s i) (x.fam.sec i)).2.2.2.1 y.y.Y y.y.q₁ (y.y.b ≫ c.p₁) y.y.q₁a
  choose s' hsec hnz hev using h4
  have fam := fam_pull y s' hsec hev
  obtain ⟨r', G', good⟩ := hG F x.X y.y.Y y.y.g x.ω (y.y.b ≫ c.p₁) y.u' x.cod x.sieg x.k x.M s' _ fam
  have h6 : Smooth y.y.g := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) y.y.g
  refine fin_of_rat y.y.q₁ x.fC y.y.g y.y.q₁h x.U (x.ω.nz _ (s' x.i)) (hnz x.i) (x.r x.i) (r' x.i) ?_ (good.fin x.i)
  intro p h h' j
  obtain ⟨⟨i₀, h₀⟩, H⟩ := (hS x.X y.y.Y x.ω _ x.k (s' x.i) (hsec x.i)).2.2.1 p
  obtain ⟨A, B⟩ := H i₀ h₀
  have h₀' := pre_of y.y.q₁a h₀
  obtain ⟨-, B'⟩ := ((hS x.X x.XC x.ω x.b x.k (x.s x.i) (x.fam.sec x.i)).2.2.1 (p ≫ y.y.q₁)).2 i₀ h₀'
  have e1 := B (s' j) 1 (r' x.i j) h (good.rat x.i j)
  have e2 := B' (x.s j) 1 (x.r x.i j) h' (x.good.rat x.i j)
  have ne := A.1 h
  rw [hev x.i p i₀ h₀ h₀'] at ne
  rw [hev j p i₀ h₀ h₀', hev x.i p i₀ h₀ h₀', pow_one] at e1
  rw [pow_one] at e2
  exact mul_right_cancel₀ ne (e1.symm.trans e2)
end CuspInstanceLemmas

theorem tFinY : StandardSequenceProperties → SectionsOfCocyclePowers → GoodChartsExist → BaseVarietyProperties → CharactersAndPoints → AdaptedPullbackFinite :=
  fun _ hS hG hI _ _ _ _ _ _ _ _ y => CuspInstanceLemmas.pull_fin hS hG hI y
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps.Cfx
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor IsRat LocalSectionFamily₂ CharactersAndPoints SectionsOfCocyclePowers)
open UniformisedCompactification.Cfx (chart_ex ev_congr ev_mul evalAt_appLE ev_pow ev_res nz_iff)

theorem top_le_preimage_inf_of_correspondence {P Y Yc X Z : SmallScheme₂} (p : P ⟶ Y) (b : Y ⟶ Yc) (p₁ p₂ : Yc ⟶ X) (q₂ : Y ⟶ Z) (a : Z ⟶ X)
    (e : q₂ ≫ a = b ≫ p₂) {U V : X.Opens} (h₁ : ⊤ ≤ p ⁻¹ᵁ ((b ≫ p₁) ⁻¹ᵁ U)) (h₂ : ⊤ ≤ (p ≫ q₂) ⁻¹ᵁ (a ⁻¹ᵁ V)) :
    ⊤ ≤ (p ≫ b) ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) := by
  have h₂' : ⊤ ≤ p ⁻¹ᵁ ((b ≫ p₂) ⁻¹ᵁ V) := by
    rw [← e]; simpa only [Scheme.Hom.comp_preimage] using h₂
  intro z hz
  exact ⟨h₁ hz, h₂' hz⟩

theorem pre_comp {P Y Z X : SmallScheme₂} (p : P ⟶ Y) (q : Y ⟶ Z) (a : Z ⟶ X) (a' : Y ⟶ X) (e : q ≫ a = a') {U : X.Opens}
    (h : ⊤ ≤ (p ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ U)) : ⊤ ≤ p ⁻¹ᵁ (a' ⁻¹ᵁ U) := by
  subst e; simpa only [Scheme.Hom.comp_preimage] using h

theorem pre_comp' {P Y Z X : SmallScheme₂} (p : P ⟶ Y) (q : Y ⟶ Z) (a : Z ⟶ X) (a' : Y ⟶ X) (e : q ≫ a = a') {U : X.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ (a' ⁻¹ᵁ U)) : ⊤ ≤ (p ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ U) := by
  subst e; simpa only [Scheme.Hom.comp_preimage] using h

theorem alg_val {κ zv φ τ Θ B A T S tt : ℂ} {k e : ℕ} (hA : A ≠ 0) (e1 : tt = zv * S ^ e) (e2 : tt = Θ ^ (k * e) * T)
    (e3 : T = τ * B ^ (k * e)) (e4 : S = φ * A ^ k) (e5 : A = κ * Θ * B) : κ ^ (k * e) * zv * φ ^ e = τ := by
  subst e3 e4 e5
  have hΘB : Θ * B ≠ 0 := fun h => hA (by rw [mul_assoc, h, mul_zero])
  apply mul_right_cancel₀ (pow_ne_zero (k * e) hΘB)
  have : zv * (φ * (κ * Θ * B) ^ k) ^ e = Θ ^ (k * e) * (τ * B ^ (k * e)) := e1.symm.trans e2
  linear_combination this

theorem alg_z {zv wv gv S Θ σ A₁ A₂ : ℂ} {k e : ℕ} (hS : S ≠ 0) (e1 : A₁ = zv * S ^ e) (e2 : A₁ = Θ ^ (k * e) * (gv * σ ^ e))
    (e3 : A₂ = wv * S ^ 1) (e4 : A₂ = Θ ^ (k * 1) * σ) : zv = wv ^ e * gv := by
  apply mul_right_cancel₀ (pow_ne_zero e hS)
  have h : wv * S = Θ ^ k * σ := by simpa using e3.symm.trans e4
  have h2 : (wv * S) ^ e = (Θ ^ k * σ) ^ e := by rw [h]
  have h3 : zv * S ^ e = Θ ^ (k * e) * (gv * σ ^ e) := e1.symm.trans e2
  linear_combination h3 - gv * h2

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

structure IsPullbackOfSection (y : AdaptedSituation x c) (s' : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)) : Prop where
  sec : x.ω.Sec _ x.k s'
  nz : x.ω.nz _ s' = y.U₁
  val : ∀ (p : Sp ℂ ⟶ y.y.Y) i (h : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i))
    (h' : ⊤ ≤ (p ≫ y.y.q₁) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i)), evalAt p _ h (s' i) = evalAt (p ≫ y.y.q₁) _ h' (x.s x.i i)

def TransT (y : AdaptedSituation x c) (m : ℕ) (t : LocalSectionFamily₂ x.ω x.b) (tt : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)) : Prop :=
  ∀ (p : Sp ℂ ⟶ y.y.Y) i i' (h₁ : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i)) (h₂ : ⊤ ≤ (p ≫ y.y.q₂) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i'))
    (h₃ : ⊤ ≤ (p ≫ y.y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ x.ω.U i ⊓ c.p₂ ⁻¹ᵁ x.ω.U i')),
    evalAt p _ h₁ (tt i) = evalAt _ _ h₃ (c.θ i i' : Γ(c.Y, _)) ^ m * evalAt _ _ h₂ (t i')

def IsSectionRatio (y : AdaptedSituation x c) (e : ℕ) (s' tt : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)) (z : Γ(y.y.Y, y.U₁)) : Prop :=
  ∀ (p : Sp ℂ ⟶ y.y.Y) i (h : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i)) (h' : ⊤ ≤ p ⁻¹ᵁ y.U₁),
    evalAt p _ h (tt i) = evalAt p y.U₁ h' z * evalAt p _ h (s' i) ^ e

section
variable (y : AdaptedSituation x c) [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem charts (hS : SectionsOfCocyclePowers) (p : Sp ℂ ⟶ y.y.Y) : ∃ i₀ i₁, ⊤ ≤ (p ≫ y.y.q₁) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₀) ∧
    ⊤ ≤ (p ≫ y.y.q₂) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₁) := by
  obtain ⟨i₀, h₀⟩ := chart_ex hS (x.good.sec x.i) (p ≫ y.y.q₁)
  obtain ⟨i₁, h₁⟩ := chart_ex hS (x.good.sec x.i) (p ≫ y.y.q₂)
  exact ⟨i₀, i₁, h₀, h₁⟩

theorem isVal_of (hS : SectionsOfCocyclePowers) (hneg : ∀ Z, IsNeg Z → IsNeg (actF y.lev Z)) {e : ℕ} {τ : x.u.J → InfiniteFrame F → ℂ}
    {t : LocalSectionFamily₂ x.ω x.b} {s' tt : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)} {z : Γ(y.y.Y, y.U₁)} (hτ : x.u.Rep (x.k * e) t τ)
    (hs : IsPullbackOfSection y s') (htt : TransT y (x.k * e) t tt) (hz : IsSectionRatio y e s' tt z) : y.IsVal e (τ (y.ι y.j')) z := by
  intro Z h hZ
  have e₁ : y.u'.π y.j' Z ≫ y.y.q₁ = x.u.π (y.ι y.j') Z := y.π₁ _ _ hZ
  have e₂ : y.u'.π y.j' Z ≫ y.y.q₂ = x.u.π (y.ι y.j') (actF y.lev Z) := y.π₂ Z hZ
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := charts y hS (y.u'.π y.j' Z)
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have h₃ := top_le_preimage_inf_of_correspondence (y.u'.π y.j' Z) y.y.b c.p₁ c.p₂ y.y.q₂ x.b y.y.q₂a h₁ hi₁
  have r₀ := x.fam.rep x.i i₀ (y.ι y.j') Z (e₁ ▸ hi₀) hZ
  have r₁ := hτ i₁ (y.ι y.j') (actF y.lev Z) (e₂ ▸ hi₁) (hneg Z hZ)
  have hA := PrimeAvoidanceOnCover.phi_ne x.u hZ (e₁ ▸ hi₀)
  refine alg_val hA (hz _ i₀ h₁ h) (htt _ i₀ i₁ h₁ hi₁ h₃) ((ev_congr e₂ hi₁ _ _).trans r₁)
    ((hs.val _ i₀ h₁ hi₀).trans ((ev_congr e₁ hi₀ _ _).trans r₀)) (y.θeq i₀ i₁ Z h₃ hZ)

theorem isZ_of_isSectionRatio (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) [IsQuasiCompactSeparated y.y.Y] [IsLocallyNoetherian y.y.Y] [IsAffineHom (y.y.b ≫ c.p₁)]
    [LocallyOfFiniteType y.y.g] [IsReduced y.y.Y]
    {e : ℕ} {t : LocalSectionFamily₂ x.ω x.b} {s' tt tw : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)} {z w : Γ(y.y.Y, y.U₁)} {g : Γ(x.XC, x.U)}
    (hr : IsRat x.ω x.b (x.s x.i) t e g) (hs : IsPullbackOfSection y s') (htt : TransT y (x.k * e) t tt) (hz : IsSectionRatio y e s' tt z)
    (htw : TransT y (x.k * 1) (x.s x.i) tw) (hw : IsSectionRatio y 1 s' tw w) : y.IsTwistedPullback w e g z := by
  refine (hP _ y.y.g _).2.2.2.2.1 inferInstance _ _ fun p h hov => ?_
  have hu₁ : ⊤ ≤ p ⁻¹ᵁ y.U₁ := h.trans (Scheme.Hom.preimage_mono p inf_le_left)
  have hu₂ : ⊤ ≤ p ⁻¹ᵁ y.U₂ := h.trans (Scheme.Hom.preimage_mono p inf_le_right)
  have hu₂' : ⊤ ≤ (p ≫ y.y.q₂) ⁻¹ᵁ x.U := by simpa only [Scheme.Hom.comp_preimage] using hu₂
  rw [ev_res p _ h hu₁, ev_mul, ev_pow, ev_res p _ h hu₁, evalAt_appLE _ _ p h hu₂']
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := charts y hS p
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have h₃ := top_le_preimage_inf_of_correspondence p y.y.b c.p₁ c.p₂ y.y.q₂ x.b y.y.q₂a h₁ hi₁
  have hne := (nz_iff hS hs.sec hs.nz p i₀ h₁).1 hu₁
  have hrat := (((hS _ _ x.ω x.b x.k _ (x.good.sec x.i)).2.2.1 (p ≫ y.y.q₂)).2 i₁ hi₁).2 t e g hu₂' hr
  exact alg_z hne (hz p i₀ h₁ hu₁) ((htt p i₀ i₁ h₁ hi₁ h₃).trans (by rw [hrat]))
    (hw p i₀ h₁ hu₁) (htw p i₀ i₁ h₁ hi₁ h₃)
end
end UnitaryCusps.Cfx
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps.Cfx
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor LocalSectionFamily₂ CharactersAndPoints SectionsOfCocyclePowers)
open UniformisedCompactification.Cfx (chart_ex ev_congr nz_iff rat_ex)

theorem basicOpen_ratio_eq_inf (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] {ω : Coc X} {a : Y ⟶ X} [IsAffineHom a]
    (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] {m₁ m₂ : ℕ} {sA sB : LocalSectionFamily₂ ω a} (hA : ω.Sec a m₁ sA) (hB : ω.Sec a m₂ sB)
    {WA WB : Y.Opens} (eA : ω.nz a sA = WA) (eB : ω.nz a sB = WB) {r : Γ(Y, WA)}
    (hr : ∀ (p : Sp ℂ ⟶ Y) i (h : ⊤ ≤ p ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h' : ⊤ ≤ p ⁻¹ᵁ WA),
      evalAt p _ h (sB i) = evalAt p WA h' r * evalAt p _ h (sA i) ^ 1) : Y.basicOpen r = WA ⊓ WB := by
  have key : ∀ (p : Sp ℂ ⟶ Y) (h₁ : ⊤ ≤ p ⁻¹ᵁ WA), ⊤ ≤ p ⁻¹ᵁ WB ↔ evalAt p WA h₁ r ≠ 0 := fun p h₁ => by
    obtain ⟨i, hi⟩ := chart_ex hS hA p
    rw [nz_iff hS hB eB p i hi, hr p i hi h₁, pow_one]
    have := (nz_iff hS hA eA p i hi).1 h₁
    simp [this]
  apply le_antisymm
  · refine (hP Y f _).2.2.2.1 _ fun p hov hp => ?_
    have h₁ : ⊤ ≤ p ⁻¹ᵁ WA := hp.trans (Scheme.Hom.preimage_mono p (Y.basicOpen_le r))
    have h₂ := (key p h₁).2 ((((hP Y f WA).1 p h₁ hov).2 r).1 hp)
    intro z hz
    exact ⟨h₁ hz, h₂ hz⟩
  · refine (hP Y f _).2.2.2.1 _ fun p hov hp => ?_
    have h₁ : ⊤ ≤ p ⁻¹ᵁ WA := hp.trans (Scheme.Hom.preimage_mono p inf_le_left)
    have h₂ : ⊤ ≤ p ⁻¹ᵁ WB := hp.trans (Scheme.Hom.preimage_mono p inf_le_right)
    exact (((hP Y f WA).1 p h₁ hov).2 r).2 ((key p h₁).1 h₂)

theorem alg_inv {κ Θ Θ' B B' A A' E E' τ τ' : ℂ} {m : ℕ} (hA : A ≠ 0) (e1 : A = κ * Θ * B) (e2 : A' = κ * Θ' * B')
    (e3 : A' = A) (e4 : Θ' = Θ) (e5 : E = τ * B ^ m) (e6 : E' = τ' * B' ^ m) (e7 : E = E') : τ' = τ := by
  subst e4 e3 e5 e6
  have hB : B ≠ 0 := fun h => hA (by rw [e1, h, mul_zero])
  have hk : κ * Θ' ≠ 0 := fun h => hA (by rw [e1, h, zero_mul])
  have hBB : B' = B := mul_left_cancel₀ hk (e2.symm.trans e1)
  subst hBB
  exact (mul_right_cancel₀ (pow_ne_zero m hB) e7).symm

theorem alg_b {bv φ E A S Sv : ℂ} {k m : ℕ} (hA : A ≠ 0) (e1 : Sv = E * A ^ (k * m)) (e2 : Sv = bv * S ^ m)
    (e3 : S = φ * A ^ k) : bv * φ ^ m = E := by
  subst e3
  apply mul_right_cancel₀ (pow_ne_zero (k * m) hA)
  have := e2.symm.trans e1
  linear_combination this

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}
variable (y : AdaptedSituation x c) [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem tau_inv (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hneg : ∀ Z, IsNeg Z → IsNeg (actF y.lev Z)) {m : ℕ} {t : LocalSectionFamily₂ x.ω x.b}
    {τ : x.u.J → InfiniteFrame F → ℂ} (hτ : x.u.Rep m t τ) {γ : GL BlockIndex₅ F} (hγ : γ ∈ y.u'.Γ y.j') {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    τ (y.ι y.j') (actF y.lev (actF γ.val Z)) = τ (y.ι y.j') (actF y.lev Z) := by
  have hZ' : IsNeg (actF γ.val Z) := (hN F).2.1 Z γ ((y.u'.ari y.j').uni γ hγ) hZ
  have eπ : y.u'.π y.j' Z = y.u'.π y.j' (actF γ.val Z) :=
    (y.u'.eq_iff _ _ _ _ hZ hZ').2 ⟨rfl, γ, hγ, fun _ => 1, by simp [placeDetProduct], by funext w; simp [changeFrame₂]⟩
  have e₂ := y.π₂ Z hZ
  have e₂' : y.u'.π y.j' Z ≫ y.y.q₂ = x.u.π (y.ι y.j') (actF y.lev (actF γ.val Z)) := by
    rw [eπ]; exact y.π₂ _ hZ'
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := charts y hS (y.u'.π y.j' Z)
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have h₃ := top_le_preimage_inf_of_correspondence (y.u'.π y.j' Z) y.y.b c.p₁ c.p₂ y.y.q₂ x.b y.y.q₂a h₁ hi₁
  have h₃' : ⊤ ≤ (y.u'.π y.j' (actF γ.val Z) ≫ y.y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ x.ω.U i₀ ⊓ c.p₂ ⁻¹ᵁ x.ω.U i₁) := eπ ▸ h₃
  have e₁ : y.u'.π y.j' Z ≫ y.y.q₁ = x.u.π (y.ι y.j') Z := y.π₁ _ _ hZ
  have hA := PrimeAvoidanceOnCover.phi_ne x.u hZ (e₁ ▸ hi₀)
  exact alg_inv hA (y.θeq i₀ i₁ Z h₃ hZ) (y.θeq i₀ i₁ _ h₃' hZ') (x.u.φ_inv i₀ _ Z hZ γ (y.sub _ hγ))
    (ev_congr (by rw [eπ]) _ _ _) (hτ i₁ _ _ (e₂ ▸ hi₁) (hneg _ hZ)) (hτ i₁ _ _ (e₂' ▸ hi₁) (hneg _ hZ'))
    (ev_congr (e₂.symm.trans e₂') _ _ _)

open Classical in
theorem isB_of_isSectionRatio (hS : SectionsOfCocyclePowers) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ} {s' S : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)} {β : Γ(y.y.Y, y.U₁)}
    (hs : IsPullbackOfSection y s')
    (hrep : y.u'.Rep (x.k * m) S fun j' Z => if j' = y.j' then poincareEisensteinSeries (y.u'.Γ y.j') L (2 * (x.k * m)) Z else 0)
    (hβ : IsSectionRatio y m s' S β) (hL : IsSemi L) (hr : planeRadical L = cuspSubspace y.g y.one) (hW : IsWt (2 * x.k * m)) : y.IsNormalisedSeriesSection L m β := by
  refine ⟨hL, hr, hW, fun j Z h hZ => ?_⟩
  rw [show 2 * x.k * m = 2 * (x.k * m) from mul_assoc ..]
  have e₁ := y.π₁ j Z hZ
  obtain ⟨i₀, i₁, hi₀, -⟩ := charts y hS (y.u'.π j Z)
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have r₁ := hrep i₀ j Z h₁ hZ
  rw [y.φeq j Z hZ i₀] at r₁
  exact alg_b (PrimeAvoidanceOnCover.phi_ne x.u hZ (e₁ ▸ hi₀)) r₁ (hβ _ i₀ h₁ h)
    ((hs.val _ i₀ h₁ hi₀).trans ((ev_congr e₁ hi₀ _ _).trans (x.fam.rep x.i i₀ _ Z (e₁ ▸ hi₀) hZ)))
end UnitaryCusps.Cfx
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor LocalSectionFamily₂ CharactersAndPoints SectionsOfCocyclePowers)
open UniformisedCompactification.Cfx (chart_ex ev_congr nz_iff rat_ex)
open Cfx
theorem tFun : StandardSequenceProperties → EisensteinSeriesAreSections → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties → AdaptedFunctionsExist := by
  intro hN hE hP hS hI F _ _ _ x l c y
  obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, hneg⟩ := hY l c y
  have hsm : Smooth y.y.g := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) y.y.g
  have hlf : LocallyOfFiniteType y.y.g := inferInstance
  have hsec := x.good.sec x.i
  obtain ⟨s', hs'1, hs'2, hs'3⟩ := (hS _ _ x.ω x.b x.k _ hsec).2.2.2.1 y.y.Y y.y.q₁ _ y.y.q₁a
  have hs : IsPullbackOfSection y s' := ⟨hs'1, hs'2, fun p i h h' => hs'3 p i h h'⟩
  have tr : ∀ e t, x.ω.Sec x.b (x.k * e) t → ∃ tt z, TransT y (x.k * e) t tt ∧ IsSectionRatio y e s' tt z ∧
      x.ω.Sec _ (x.k * e) tt ∧ x.ω.nz _ tt = y.y.q₂ ⁻¹ᵁ x.ω.nz x.b t := by
    intro e t ht
    obtain ⟨tt, h1, h2, h3⟩ := (hS _ _ x.ω x.b (x.k * e) t ht).2.2.2.2 l x.R x.f c (algebraMap x.R ℂ) x.fC y.y
    obtain ⟨z, hz⟩ := rat_ex hS hs.sec hs.nz e tt h1
    exact ⟨tt, z, h3, hz, h1, h2⟩
  have iota_sec1_eq_coord : x.ω.Sec x.b (x.k * 1) (x.s x.i) := by rwa [mul_one]
  have hrep1 : x.u.Rep (x.k * 1) (x.s x.i) (x.φ x.i) := by rw [mul_one]; exact x.fam.rep x.i
  obtain ⟨tw, w, htw, hw, hw1, hw2⟩ := tr 1 _ iota_sec1_eq_coord
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact basicOpen_ratio_eq_inf hS hP y.y.g hs.sec hw1 hs.nz hw2 hw
  · exact isVal_of y hS hneg hrep1 hs htw hw
  · obtain ⟨w₂, hw₂⟩ := rat_ex hS hw1 hw2 1 s' (by rwa [mul_one, mul_one])
    exact ⟨w₂, by rw [basicOpen_ratio_eq_inf hS hP y.y.g hw1 hs.sec hw2 hs.nz hw₂, inf_comm]⟩
  · intro e t g τ ht hr hτ
    obtain ⟨tt, z, h1, h2, -, -⟩ := tr e t ht
    exact ⟨z, isZ_of_isSectionRatio y hS hP hr hs h1 h2 htw hw, isVal_of y hS hneg hτ hs h1 h2,
      fun γ hγ Z hZ => tau_inv y hN hS hneg hτ hγ hZ⟩
  · intro L m hL hr hW
    obtain ⟨S, hS1, hS2⟩ := hE F x.X y.y.Y y.y.g x.ω _ y.u' x.sieg y.j' L (x.k * m) hL (by rwa [← mul_assoc])
    obtain ⟨β, hβ⟩ := rat_ex hS hs.sec hs.nz m S hS1
    exact ⟨β, isB_of_isSectionRatio y hS hs hS2 hβ hL hr hW⟩
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps.Cfx
variable [IwahoriModel.Rank]
open UniformisedCompactification (IsRat LocalSectionFamily₂ CharactersAndPoints SectionsOfCocyclePowers)
open UniformisedCompactification.Cfx (limit_char limit_point ratio_bound)

theorem sec_mul {X Y : SmallScheme₂} {ω : Coc X} {a : Y ⟶ X} {m n : ℕ} {u v : LocalSectionFamily₂ ω a} (hu : ω.Sec a m u) (hv : ω.Sec a n v) :
    ω.Sec a (m + n) (fun i => u i * v i) := by
  intro i j
  simp only [map_mul]
  rw [hu i j, hv i j, pow_add]
  ring

theorem rat_mul {X Y : SmallScheme₂} {ω : Coc X} {a : Y ⟶ X} {s t : LocalSectionFamily₂ ω a} {e : ℕ} {r : Γ(Y, ω.nz a s)}
    (hr : IsRat ω a s t e r) : IsRat ω a s (fun i => t i * s i) (e + 1) r := by
  intro i
  rw [pow_succ, ← mul_assoc, ← hr i]
  exact map_mul _ _ _

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem std_dom {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (m : ℕ) : InDom (ζ m) := h.dom m

theorem nolim_comp {Γ : Subgroup (GL BlockIndex₅ F)} {Z : ℕ → InfiniteFrame F} (h : NoLim Γ Z) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NoLim Γ (fun n => Z (ρ n)) := fun Z₀ φ γ k hZ₀ hφ hγ hk => h Z₀ (ρ ∘ φ) γ k hZ₀ (hρ.comp hφ) hγ hk

variable {x : BaseVarietyData F} [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b] [LocallyOfFiniteType x.fC]

theorem rep_one (l : Fin x.M) : x.u.Rep (x.k * 1) (x.s l) (x.φ l) := by
  rw [mul_one]; exact x.fam.rep l

theorem ratio_eq (hS : SectionsOfCocyclePowers) (l m : Fin x.M) (j : x.u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z)
    (h : ⊤ ≤ x.u.π j Z ⁻¹ᵁ x.ω.nz x.b (x.s l)) : evalAt _ _ h (x.r l m) * x.φ l j Z = x.φ m j Z := by
  simpa using (rep_rat x.u hS (x.good.sec l) (x.fam.rep l) (rep_one m) (x.good.rat l m) j hZ).2 h

theorem form_bound (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) {e : ℕ} {t : LocalSectionFamily₂ x.ω x.b} {τ : x.u.J → InfiniteFrame F → ℂ}
    (ht : x.ω.Sec x.b (x.k * e) t) (hτ : x.u.Rep (x.k * e) t τ) :
    ∃ C : ℝ, ∀ j Z, IsNeg Z → ‖τ j Z‖ ≤ C * familySupNorm (fun i => x.φ i j) Z ^ e := by
  have ex : ∀ l, ∃ (C : ℝ) (ρ : Γ(x.XC, x.ω.nz x.b (x.s l))), IsRat x.ω x.b (x.s l) t e ρ ∧
      ∀ (p : Sp ℂ ⟶ x.XC) (h : ⊤ ≤ p ⁻¹ᵁ x.ω.nz x.b (x.s l)), p ≫ x.fC = 𝟙 _ →
        (∀ m, ‖evalAt p _ h (x.r l m)‖ ≤ 1) → ‖evalAt p _ h ρ‖ ≤ C := fun l => by
    obtain ⟨ρ, hρ⟩ := (hS _ _ x.ω x.b x.k _ (x.good.sec l)).1 e t ht
    obtain ⟨C, hC⟩ := ratio_bound x.fC _ hP (x.r l) (x.good.fin l) ρ 1
    exact ⟨C, ρ, hρ, hC⟩
  choose C ρ hρ hC using ex
  refine ⟨∑ l, |C l|, fun j Z hZ => ?_⟩
  have : Nonempty (Fin x.M) := ⟨x.i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max (fun l => ‖x.φ l j Z‖)
  obtain ⟨i₁, hi₁⟩ := (x.fam.fam j).int Z hZ
  have hne : x.φ l j Z ≠ 0 := by
    intro h0
    apply hi₁
    have := hl i₁
    simp only [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hpt := (PrimeAvoidanceOnCover.rep_nz x.u hS (x.good.sec l) (x.fam.rep l) j hZ).2 hne
  have hb : ‖evalAt _ _ hpt (ρ l)‖ ≤ C l := hC l _ hpt (x.u.ovr j Z hZ) fun m => by
    have e := ratio_eq hS l m j hZ hpt
    have hm := hl m
    simp only [← e, norm_mul] at hm
    exact le_of_mul_le_mul_right (by simpa using hm) (norm_pos_iff.2 hne)
  have ev := (rep_rat x.u hS (x.good.sec l) (x.fam.rep l) hτ (hρ l) j hZ).2 hpt
  rw [← ev, norm_mul, norm_pow]
  have hsup : ‖x.φ l j Z‖ ≤ familySupNorm (fun i => x.φ i j) Z :=
    le_ciSup (f := fun i => ‖x.φ i j Z‖) (Set.finite_range _).bddAbove l
  have hCl : C l ≤ ∑ l, |C l| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  exact mul_le_mul (hb.trans hCl) (pow_le_pow_left₀ (norm_nonneg _) hsup e) (by positivity)
    ((norm_nonneg _).trans (hb.trans hCl))

theorem seq_zero [SmoothOfRelativeDimension (unitaryDomainDim F) x.fC] (hT : UniformisationContinuousOpen) (hP : CharactersAndPoints) (hS : SectionsOfCocyclePowers) {j : x.u.J}
    {Zs : ℕ → InfiniteFrame F} (hZ : ∀ m, IsNeg (Zs m))
    (hNL : NoLim (x.u.Γ j) Zs) {g : Γ(x.XC, x.U)} (hg : g ∈ x.G x.i) {R : ℝ} (h : ∀ n, ⊤ ≤ x.u.π j (Zs n) ⁻¹ᵁ x.U)
    (hR : ∀ n l, ‖x.φ l j (Zs n) / x.φ x.i j (Zs n)‖ ≤ R) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => evalAt _ _ (h (ψ n)) g) atTop (𝓝 0) := by
  have hr : ∀ n l, ‖evalAt _ _ (h n) (x.r x.i l)‖ ≤ R := fun n l => by
    have e := ratio_eq hS x.i l j (hZ n) (h n)
    have hne := (PrimeAvoidanceOnCover.rep_nz x.u hS (x.good.sec x.i) (x.fam.rep x.i) j (hZ n)).1 (h n)
    rw [eq_div_of_mul_eq hne e]
    exact hR n l
  obtain ⟨χ, ψ, hχ, hψ, conv⟩ := limit_char x.fC x.U hP (x.r x.i) (x.good.fin x.i) R (fun n => x.u.π j (Zs n)) h
    (fun n => x.u.ovr j _ (hZ n)) hr
  by_cases hg0 : χ g = 0
  · exact ⟨ψ, hψ, hg0 ▸ conv g⟩
  exfalso
  obtain ⟨y, hy, hyo, N, h', conv'⟩ := limit_point x.fC x.U hP g (x.good.aff x.i g hg) χ hχ hg0
    (fun n => x.u.π j (Zs (ψ n))) (fun n => h _) (fun n => x.u.ovr j _ (hZ _)) conv
  obtain ⟨j₀, Z₀, hZ₀, rfl⟩ := x.u.surj y hyo
  exact (hT F x.X x.XC x.fC x.ω x.b x.u).2 j j₀ (fun n => Zs (ψ (n + N))) Z₀ _ hy h' (x.good.aff x.i g hg)
    (fun _ => hZ _) hZ₀ conv' (nolim_comp hNL (ρ := fun n => ψ (n + N)) (hψ.comp (strictMono_id.add_const N)))

end UnitaryCusps.Cfx
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps.Cfx
variable [IwahoriModel.Rank]
open UniformisedCompactification (CharactersAndPoints SectionsOfCocyclePowers)
open UniformisedCompactification.Cfx (chart_ex ev_mul)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b] [LocallyOfFiniteType x.fC]

theorem cusp_tau [SmoothOfRelativeDimension (unitaryDomainDim F) x.fC] (hA : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hP : CharactersAndPoints) (hS : SectionsOfCocyclePowers)
    (j : x.u.J) {e₀ : ℕ} {τ₀ τ : InfiniteFrame F → ℂ} {g : Γ(x.XC, x.U)} (hg : g ∈ x.G x.i)
    (hbd : ∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ₀ Z‖ ≤ C * familySupNorm (fun i => x.φ i j) Z ^ e₀)
    (hprod : ∀ Z, IsNeg Z → τ Z = τ₀ Z * x.φ x.i j Z)
    (hval : ∀ Z (h : ⊤ ≤ x.u.π j Z ⁻¹ᵁ x.U), IsNeg Z → evalAt _ _ h g * x.φ x.i j Z ^ (e₀ + 1) = τ Z) : IsCusp τ := by
  intro g' hg' ζ δ hstd
  have hZ : ∀ m, IsNeg (actF g'.val (standardFrame (ζ m))) := fun m => (hA F).1 (ζ m) (std_dom hstd m) g' hg'
  have hNL : NoLim (x.u.Γ j) (fun m => actF g'.val (standardFrame (ζ m))) :=
    (hA F).2.2.2.2 _ (x.u.Λ j) x.u.n g' ζ δ (x.u.ari j) hg' hstd
  have lim : ∀ l, ∃ v, Tendsto (fun m => x.φ l j (actF g'.val (standardFrame (ζ m)))) atTop (𝓝 v) := fun l => by
    obtain ⟨v, -, hv⟩ := (x.fam.fam j).bv l g' hg'
    exact ⟨_, hv ζ δ hstd⟩
  choose v hv using lim
  have : Nonempty (Fin x.M) := ⟨x.i⟩
  by_cases hi : v x.i = 0
  · obtain ⟨C, hC⟩ := hbd
    have hb : ∀ l, ∃ b : ℝ, ∀ m, ‖x.φ l j (actF g'.val (standardFrame (ζ m)))‖ ≤ b := fun l => by
      obtain ⟨b, hb⟩ := (hv l).norm.bddAbove_range
      exact ⟨b, fun m => hb ⟨m, rfl⟩⟩
    choose b hb using hb
    have hsup : ∀ m, familySupNorm (fun i => x.φ i j) (actF g'.val (standardFrame (ζ m))) ≤ ∑ l, |b l| := fun m =>
      ciSup_le fun l => ((hb l m).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    have hsup0 : ∀ m, 0 ≤ familySupNorm (fun i => x.φ i j) (actF g'.val (standardFrame (ζ m))) := fun m =>
      Real.iSup_nonneg fun _ => norm_nonneg _
    have hτ₀ : ∀ m, ‖τ₀ (actF g'.val (standardFrame (ζ m)))‖ ≤ |C| * (∑ l, |b l|) ^ e₀ := fun m =>
      (hC _ (hZ m)).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hsup0 m) (hsup m) e₀)
        (pow_nonneg (hsup0 m) _) (abs_nonneg _))
    refine squeeze_zero_norm (a := fun m => (|C| * (∑ l, |b l|) ^ e₀) * ‖x.φ x.i j (actF g'.val (standardFrame (ζ m)))‖)
      (fun m => ?_) ?_
    · rw [hprod _ (hZ m), norm_mul]
      exact mul_le_mul_of_nonneg_right (hτ₀ m) (norm_nonneg _)
    · have := ((hv x.i).norm).const_mul (|C| * (∑ l, |b l|) ^ e₀)
      rw [hi] at this
      simpa using this
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((hv x.i).eventually_ne hi)
    have hb : ∀ l, ∃ b : ℝ, ∀ m, ‖x.φ l j (actF g'.val (standardFrame (ζ m))) / x.φ x.i j (actF g'.val (standardFrame (ζ m)))‖ ≤ b :=
      fun l => by
        obtain ⟨b, hb⟩ := ((hv l).div (hv x.i) hi).norm.bddAbove_range
        exact ⟨b, fun m => hb ⟨m, rfl⟩⟩
    choose b hb using hb
    have hR : ∀ m l, ‖x.φ l j (actF g'.val (standardFrame (ζ m))) / x.φ x.i j (actF g'.val (standardFrame (ζ m)))‖ ≤ ∑ l, |b l| :=
      fun m l => ((hb l m).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ₁, hφ₁, hφ₂⟩ := strictMono_subseq_of_tendsto_atTop hns
    have hρ : StrictMono fun n => ns (φ₁ (n + N)) := hφ₂.comp (strictMono_id.add_const N)
    have hρN : ∀ n, N ≤ ns (φ₁ (n + N)) := fun n => (Nat.le_add_left N n).trans (hφ₂.le_apply)
    have hnz : ∀ n, ⊤ ≤ x.u.π j (actF g'.val (standardFrame (ζ (ns (φ₁ (n + N)))))) ⁻¹ᵁ x.U := fun n =>
      (PrimeAvoidanceOnCover.rep_nz x.u hS (x.good.sec x.i) (x.fam.rep x.i) j (hZ _)).2 (hN _ (hρN n))
    obtain ⟨ψ, hψ, hlim⟩ := seq_zero hT hP hS (Zs := fun n => actF g'.val (standardFrame (ζ (ns (φ₁ (n + N))))))
      (fun n => hZ _) (nolim_comp hNL hρ) hg (R := ∑ l, |b l|) hnz (fun n l => hR _ l)
    refine ⟨fun n => φ₁ (ψ n + N), ?_⟩
    have t2 := hlim.mul (((hv x.i).comp (hρ.tendsto_atTop.comp hψ.tendsto_atTop)).pow (e₀ + 1))
    rw [zero_mul] at t2
    exact t2.congr fun n => hval _ _ (hZ _)
end UnitaryCusps.Cfx
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (CharactersAndPoints SectionsOfCocyclePowers)
open UniformisedCompactification.Cfx (chart_ex ev_mul)
open Cfx
theorem boundaryEquationsFromCuspForms_of_sectionsAreForms : StandardSequenceProperties → SectionsAreForms → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties → BoundaryEquationsFromCuspForms := by
  intro hA hF hT hP hS hI F _ _ _ x g hg
  obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7⟩, -⟩ := hI F x
  have hsm : Smooth x.fC := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) x.fC
  have hlf : LocallyOfFiniteType x.fC := inferInstance
  have hsec := x.good.sec x.i
  obtain ⟨e₀, he⟩ := (hS _ _ x.ω x.b x.k _ hsec).2.1 g
  obtain ⟨t₀, ht₀, hr₀⟩ := he e₀ le_rfl
  have ht : x.ω.Sec x.b (x.k * (e₀ + 1)) (fun i => t₀ i * x.s x.i i) := by
    rw [mul_add, mul_one]; exact sec_mul ht₀ hsec
  obtain ⟨τ₀, hm₀, hp₀⟩ := hF F x.X x.XC x.fC x.ω x.b x.u _ t₀ ht₀
  obtain ⟨τ, hm, hp⟩ := hF F x.X x.XC x.fC x.ω x.b x.u _ _ ht
  have hr := rat_mul hr₀
  obtain ⟨C₀, hC₀⟩ := form_bound hS hP ht₀ hp₀
  obtain ⟨C, hC⟩ := form_bound hS hP ht hp
  refine ⟨e₀ + 1, _, τ, ht, hr, hp, fun j => ⟨?_, ?_, C, hC j⟩⟩
  · rw [mul_assoc]; exact hm j
  · refine cusp_tau hA hT hP hS j hg ⟨C₀, hC₀ j⟩ (fun Z hZ => ?_) fun Z h hZ =>
      (rep_rat x.u hS hsec (x.fam.rep x.i) hp hr j hZ).2 h
    obtain ⟨i, hi⟩ := chart_ex hS hsec (x.u.π j Z)
    have hne := PrimeAvoidanceOnCover.phi_ne x.u hZ hi
    apply mul_right_cancel₀ (pow_ne_zero (x.k * (e₀ + 1)) hne)
    rw [← hp i j Z hi hZ]
    show evalAt _ _ hi (t₀ i * x.s x.i i) = _
    rw [ev_mul, hp₀ i j Z hi hZ, x.fam.rep x.i i j Z hi hZ]
    ring
end UnitaryCusps
end
end
