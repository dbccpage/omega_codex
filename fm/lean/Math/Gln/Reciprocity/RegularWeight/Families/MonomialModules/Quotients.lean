import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.RegularSequenceOfPoint
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
section

open ChangeOfWeight IsLocalRing

noncomputable section
namespace Classicality
namespace MonomialModuleQuotient
section
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem exists_foldl_quotient_map (l : List A) (M : ProfiniteCoefficientModule A Δ) : ∃ q : M.X →ₗ[A] (l.foldl filteredQuotientSMul M).X, Function.Surjective q ∧
    LinearMap.ker q = Ideal.ofList l • ⊤ ∧ (∀ δ v, q (M.act δ v) = (l.foldl filteredQuotientSMul M).act δ (q v)) ∧
    ∀ i, (l.foldl filteredQuotientSMul M).F i = (M.F i).map q := by
  induction l generalizing M with
  | nil =>
    rw [List.foldl_nil]
    exact ⟨LinearMap.id, Function.surjective_id, by simp, fun _ _ => rfl, fun i => by simp⟩
  | cons x l ih =>
    rw [List.foldl_cons]
    obtain ⟨q, h1, h2, h3, h4⟩ := ih (filteredQuotientSMul M x)
    let p : M.X →ₗ[A] (filteredQuotientSMul M x).X := (LinearMap.range (LinearMap.lsmul A M.X x)).mkQ
    refine ⟨q ∘ₗ p, h1.comp (Submodule.mkQ_surjective _), ?_, fun δ v => h3 δ (p v), fun i => ?_⟩
    · have e1 : (Ideal.ofList l • ⊤ : Submodule A (filteredQuotientSMul M x).X) = (Ideal.ofList l • ⊤ : Submodule A M.X).map p := by
        rw [Submodule.map_smul'', Submodule.map_top, (LinearMap.range_eq_top (f := p)).2 (Submodule.mkQ_surjective _)]
      have e2 : LinearMap.range (LinearMap.lsmul A M.X x) = Ideal.span {x} • ⊤ := by
        rw [Submodule.ideal_span_singleton_smul]
        ext v
        simp [Submodule.mem_smul_pointwise_iff_exists]
      rw [LinearMap.ker_comp, h2, e1, Ideal.ofList_cons, Submodule.sup_smul, ← e2]
      exact Submodule.comap_map_mkQ _ _
    · rw [Submodule.map_comp]
      exact h4 i

theorem piMem {S : Type} (l : List A) (w : S → A) (h : ∀ j, w j ∈ Ideal.ofList l) :
    w ∈ (Ideal.ofList l • ⊤ : Submodule A (S → A)) := by
  induction l generalizing w with
  | nil =>
    have : w = 0 := funext fun j => by simpa using h j
    rw [this]; exact zero_mem _
  | cons x l ih =>
    rw [Ideal.ofList_cons] at h
    have h' : ∀ j, ∃ c, ∃ y ∈ Ideal.ofList l, w j = x * c + y := fun j => by
      obtain ⟨p, hp, z, hz, e⟩ := Submodule.mem_sup.1 (h j)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
      exact ⟨c, z, hz, e.symm⟩
    choose c y hy e using h'
    have : w = x • c + y := funext e
    rw [this, Ideal.ofList_cons, Submodule.sup_smul]
    exact Submodule.add_mem_sup (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial) (ih y hy)

theorem equivOf {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] (q : X →+ Y) (π : X →+ Z)
    (hq : Function.Surjective q) (hπ : Function.Surjective π) (h : ∀ v, q v = 0 ↔ π v = 0) :
    ∃ e : Y ≃+ Z, ∀ v, e (q v) = π v := by
  have hk : q.ker = π.ker := AddSubgroup.ext h
  refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective q hq).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hk).trans (QuotientAddGroup.quotientKerEquivOfSurjective π hπ)), fun v => ?_⟩
  have : (QuotientAddGroup.quotientKerEquivOfSurjective q hq).symm (q v) = QuotientAddGroup.mk v :=
    (AddEquiv.symm_apply_eq _).2 rfl
  rw [AddEquiv.trans_apply, this]
  rfl
end

theorem exists_foldl_quotient_equiv {B₀ B O Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (g : B →+* O) (L : List B)
    (hg : Function.Surjective g) (hk : RingHom.ker g = Ideal.ofList L) (hϖ : g (f ϖ) ∈ maximalIdeal O)
    (N : ProfiniteCoefficientModule B Δ) (N₀ : ProfiniteCoefficientModule O Δ) (hN : IsMono 𝔞 f Set.univ N) (hN₀ : IsMono 𝔞 (g.comp f) Set.univ N₀) :
    ∃ e : (L.foldl filteredQuotientSMul N).X ≃+ N₀.X, (∀ b v, e (b • v) = g b • e v) ∧
      (∀ δ v, e ((L.foldl filteredQuotientSMul N).act δ v) = N₀.act δ (e v)) ∧ ∀ i v, v ∈ (L.foldl filteredQuotientSMul N).F i ↔ e v ∈ N₀.F i := by
  classical
  obtain ⟨q, h1, h2, h3, h4⟩ := exists_foldl_quotient_map L N
  obtain ⟨e, hF, ha⟩ := hN
  obtain ⟨e₀, hF₀, ha₀⟩ := hN₀
  let π : N.X →+ N₀.X :=
    { toFun := fun v => e₀.symm fun j => g (e v j)
      map_zero' := by
        rw [LinearEquiv.map_eq_zero_iff]
        funext j; simp
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        funext j; simp }
  have hπ : ∀ v j, e₀ (π v) j = g (e v j) := fun v j => congrFun (e₀.apply_symm_apply _) j
  have hs : ∀ b v, π (b • v) = g b • π v := fun b v => e₀.injective (funext fun j => by
    rw [hπ, e₀.map_smul, Pi.smul_apply, hπ, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul])
  have hsurj : Function.Surjective π := fun y => by
    choose w hw using fun j => hg (e₀ y j)
    exact ⟨e.symm w, e₀.injective (funext fun j => by rw [hπ, e.apply_symm_apply, hw])⟩
  have hker : ∀ v, q.toAddMonoidHom v = 0 ↔ π v = 0 := fun v => by
    change v ∈ LinearMap.ker q ↔ _
    rw [h2]
    constructor
    · intro hv
      refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
      rw [hs, RingHom.mem_ker.1 (hk ▸ hr), zero_smul]
    · intro hv
      have := piMem L (e v) fun j => by
        rw [← hk, RingHom.mem_ker, ← hπ, hv, map_zero, Pi.zero_apply]
      have h5 := Submodule.mem_map_of_mem (f := (e.symm : (_ → B) →ₗ[B] N.X)) this
      rw [Submodule.map_smul''] at h5
      have h6 := Submodule.smul_mono (le_refl (Ideal.ofList L)) le_top h5
      simpa using h6
  have hact : ∀ δ v, π (N.act δ v) = N₀.act δ (π v) := fun δ v => e₀.injective (funext fun j => by
    rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top,
      Ideal.mem_iInf]
    intro r
    let T : Finset (Set.univ : Set Mo) := ((𝔞.fin (deg j + C * r)).preimage Subtype.val_injective.injOn).toFinset
    have hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T := fun l hl => by simp [T, hl]
    have a1 := map_dvd g (ha δ v j r T hT)
    have a2 := ha₀ δ (π v) j r T hT
    rw [map_pow, map_sub, map_sum, ← hπ] at a1
    simp only [map_mul] at a1
    simp only [hπ, RingHom.comp_apply] at a2
    have a3 := dvd_sub a1 a2
    rw [sub_sub_sub_cancel_right] at a3
    obtain ⟨c, hc⟩ := a3
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ r))
  have hm : ∀ k, (maximalIdeal B ^ k).map g = maximalIdeal O ^ k := fun k => by
    rw [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective g hg]
  obtain ⟨ε, hε⟩ := equivOf q.toAddMonoidHom π h1 hsurj hker
  have hε' : ∀ v, ε (q v) = π v := hε
  refine ⟨ε, fun b v => ?_, fun δ v => ?_, fun i v => ?_⟩
  · obtain ⟨v, rfl⟩ := h1 v
    rw [← map_smul, hε', hε', hs]
  · obtain ⟨v, rfl⟩ := h1 v
    rw [← h3, hε', hε', hact]
  · rw [h4, hF₀]
    constructor
    · rintro ⟨w, hw, rfl⟩ j
      rw [hε', hπ, ← hm]
      exact Ideal.mem_map_of_mem g ((hF i w).1 hw j)
    · intro hv
      have : ∀ j : (Set.univ : Set Mo), ∃ x ∈ maximalIdeal B ^ ((i - deg j) / C), g x = e₀ (ε v) j := fun j =>
        (Ideal.mem_map_iff_of_surjective g hg).1 (by rw [hm]; exact hv j)
      choose w hw hw' using this
      refine ⟨e.symm w, (hF i _).2 fun j => by rw [e.apply_symm_apply]; exact hw j, ε.injective ?_⟩
      rw [hε']
      exact e₀.injective (funext fun j => by rw [hπ, e.apply_symm_apply, hw'])
end MonomialModuleQuotient
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialFibrePoint
def ConeNonzeroAt {A Γ 𝒢 σ K : Type} [CommRing A] [Group Γ] [Group 𝒢] [Field K] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (Y : Type)
    [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (u : A) (ζ : (∀ n, MvPolynomial σ (R n)) →+* K) : Prop :=
  ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (𝒳.th a u)).L U j)
def TwMono : Prop := ∀ (O Δ Δ' Mo : Type) [CommRing O] [Monoid Δ] [Monoid Δ'] (ϖ : O) (deg : Mo → ℕ) (C : ℕ)
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ Mo (PowerSeries.C ϖ) deg C) (φ : Δ' →* Δ) (χ : Δ' →* O),
  ∃ 𝔠 : MonoidActionMatrices (PowerSeries O) Δ' Mo (PowerSeries.C ϖ) deg C, (∀ δ j k, 𝔠.a δ j k = PowerSeries.C (χ δ) * 𝔞.a (φ δ) j k) ∧
    ∀ (B : Type) [CommRing B] [IsLocalRing B] (f : PowerSeries O →+* B) (M : ProfiniteCoefficientModule B Δ), IsMono 𝔞 f Set.univ M →
      IsMono 𝔠 f Set.univ (twP (((f.comp PowerSeries.C).toMonoidHom).comp χ) (resP φ M))
def FibPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (J : LvJ L m)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (hB : ℕ) [IsLocalRing (PS E hB)] (ϖ : OE E) (𝒢 σ Mo : Type) [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢)
  (deg : Mo → ℕ) (C : ℕ) (𝔠 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg C) (a : σ) (η : Fin q → PS E hB)
  (c : ℕ → PlaceRankIndex q m → Fin q → LaurentRingAtQ (OE E) q m) (g : PS E hB →ₐ[OE E] OE E)
  (PkB : CochainPackage 𝒬 (maximalIdeal (PS E hB)) (GLq L m) (AdelicGLBiSet L m) η c) (Pk : CochainPackage 𝒬 (Ideal.span {ϖ}) (GLq L m) (AdelicGLBiSet L m) (g ∘ η) c)
  (N : ProfiniteCoefficientModule (PS E hB) P.Δ) (N₀ : ProfiniteCoefficientModule (OE E) P.Δ) (h : ℕ) (v : (PS E hB)ˣ)
  (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hB)) n)) →+* Ql l),
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → 0 < m → GeneralLinearGlobalData 𝒬 J ix → IsHyperspecialOutsideLevel l J S → GeneralLinearAtP l jp J P → (∀ x, η x ∈ maximalIdeal _) →
  (∀ j k, j ≠ k → 𝔠.a (P.t a) j k = 0) → (∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔠.a (P.t a) j j) →
  IsMono 𝔠 (MvPowerSeries.C.comp PowerSeries.constantCoeff) Set.univ N → IsMono 𝔠 PowerSeries.constantCoeff Set.univ N₀ →
  (∀ b, ζ (PkB.𝒟.al σ b) = g b) → ConeNonzeroAt (GLLines L m) PkB.𝒟 P N a ((MvPowerSeries.C ϖ : PS E hB) ^ h * (v : PS E hB)) ζ →
  ∃ (ρ : _) (ζ₀ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l),
    𝒬.IsCoeffBaseChange (maximalIdeal (PS E hB)) (Ideal.span {ϖ}) (g : PS E hB →+* OE E) ρ ∧ ζ₀.comp (piMvPolynomialMap σ ρ) = ζ ∧
    (∀ o, ζ₀ (Pk.𝒟.al σ o) = o) ∧ ConeNonzeroAt (GLLines L m) Pk.𝒟 P N₀ a (ϖ ^ h * g (v : PS E hB)) ζ₀
end MonomialFibrePoint
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

noncomputable section
namespace Classicality
namespace TwistedMonomialModule
theorem twMono : MonomialFibrePoint.TwMono := by
  intro O Δ Δ' Mo _ _ _ ϖ deg C 𝔞 φ χ
  refine ⟨⟨fun δ j k => PowerSeries.C (χ δ) * 𝔞.a (φ δ) j k, 𝔞.pos, 𝔞.fin, fun δ j l r h => (𝔞.bnd _ j l r h).mul_left _,
    fun j l => by rw [map_one, map_one, map_one, one_mul, 𝔞.one], fun δ δ' j l' r S hS => ?_⟩, fun _ _ _ => rfl, ?_⟩
  · have := (𝔞.mul (φ δ) (φ δ') j l' r S hS).mul_left (PowerSeries.C (χ δ) * PowerSeries.C (χ δ'))
    convert this using 1
    rw [map_mul, map_mul, map_mul, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  · rintro B _ _ f M ⟨e, hF, ha⟩
    refine ⟨e, hF, fun δ μ j r T hT => ?_⟩
    have := (ha (φ δ) μ j r T hT).mul_left (f (PowerSeries.C (χ δ)))
    convert this using 1
    have e1 : e ((twP (((f.comp PowerSeries.C).toMonoidHom).comp χ) (resP φ M)).act δ μ) =
        f (PowerSeries.C (χ δ)) • e (M.act (φ δ) μ) := e.map_smul _ _
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · exact congrFun e1 j
    · exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_assoc]; rfl
end TwistedMonomialModule
end Classicality
end
end
section

open ChangeOfWeight Filter IsLocalRing RingTheory.Sequence

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointLiftNonvanishing
theorem ptLift {S S' K M M' : Type} [CommRing S] [CommRing S'] [Field K] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S' M']
    (ρ : S →+* S') (hρ : Function.Surjective ρ) (ε : M ≃+ M') (hε : ∀ (b : S) x, ε (b • x) = ρ b • ε x) (ζ : S →+* K)
    (h : ¬ ZeroAt (RingHom.ker ζ) M) : ∃ ζ₀ : S' →+* K, ζ₀.comp ρ = ζ ∧ ¬ ZeroAt (RingHom.ker ζ₀) M' := by
  have hk : RingHom.ker ρ ≤ RingHom.ker ζ := fun b hb => by
    by_contra hn
    exact h fun x => ⟨b, hn, ε.injective (by rw [hε, RingHom.mem_ker.1 hb, zero_smul, map_zero])⟩
  have hc := RingHom.liftOfSurjective_comp ρ hρ ⟨ζ, hk⟩
  refine ⟨_, hc, fun hz => h fun x => ?_⟩
  obtain ⟨b', hb', e⟩ := hz (ε x)
  obtain ⟨b, rfl⟩ := hρ b'
  refine ⟨b, fun hb => hb' ?_, ε.injective (by rw [hε, e, map_zero])⟩
  exact (RingHom.congr_fun hc b).trans hb

theorem mapP_surjective {σ : Type} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n)
    (h : ∀ n, Function.Surjective (ρ n)) : Function.Surjective (piMvPolynomialMap σ ρ) := fun y => by
  choose x hx using fun n => MvPolynomial.map_surjective (σ := σ) (ρ n) (h n) (y n)
  exact ⟨x, funext hx⟩

theorem mapP_operators {A A' Γ σ : Type} [CommRing A] [CommRing A'] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)]
    [∀ n, CommRing (R' n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A' Γ U R') (ρ : ∀ n, R n →+* R' n) (g : A → A')
    (h : ∀ n a, ρ n (𝒳.s n a) = 𝒴.s n (g a)) :
    (∀ a, piMvPolynomialMap σ ρ (𝒳.al σ a) = 𝒴.al σ (g a)) ∧ ∀ t a, piMvPolynomialMap σ ρ (𝒳.th t a) = 𝒴.th t (g a) := by
  have h1 : ∀ a, piMvPolynomialMap σ ρ (𝒳.al σ a) = 𝒴.al σ (g a) := fun a => funext fun n => by
    change MvPolynomial.map (ρ n) (MvPolynomial.C (𝒳.s n a)) = MvPolynomial.C (𝒴.s n (g a))
    rw [MvPolynomial.map_C, h]
  refine ⟨h1, fun t a => ?_⟩
  rw [PrimeToPFunctor.th, PrimeToPFunctor.th, map_sub, h1]
  congr 1
  funext n
  exact MvPolynomial.map_X _ _

theorem bc_s {O A A' Γ F ℋ Z : Type} [CommRing O] [CommRing A] [CommRing A'] [Algebra O A] [Algebra O A'] [Group Γ] [Field F]
    [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ}
    {J : Ideal A} {J' : Ideal A'} {η : Fin h → A} {η' : Fin h → A'} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
    (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) (f : A →+* A') (ρ : _) (hρ : 𝒬.IsCoeffBaseChange J J' f ρ) (n : ℕ) (a : A) :
    ρ n (Pk.𝒟.s n a) = Pk'.𝒟.s n (f a) := by
  obtain ⟨ρ', h1, h2, -⟩ := hρ n
  refine Subtype.ext ?_
  change InvariantRing.val _ _ (ρ n (Pk.𝒟.s n a)) = InvariantRing.val _ _ (Pk'.𝒟.s n (f a))
  rw [h1, Pk.hD.hs, Pk'.hD.hs, Pk.hE.s, Pk'.hE.s, Pk.hC.s, Pk'.hC.s, h2]

theorem nzFold (hFib : T.FibNz) (hFin : T.FinitenessAndCompactness) (hMF : T.MonomialModuleCompactness) (hOf : T.TwOf) (hLes : T.TowerLongExactSequence) (hLaw : T.TwLaw) (hFi : T.TwFin)
    (hNak : T.TowerNakayama) (hDep : T.TwDep) (hNU : T.NakayamaUniform)
    {B₀ B Γ 𝒢 σ Y Mo K : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Group Γ] [Group 𝒢] [MulAction Γ Y] [Field K]
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor B Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (D : ℕ)
    (hB : 𝒳.HasBoundedCohomology (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D) (hI : 𝒳.I = maximalIdeal B)
    {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ P.Δ Mo ϖ deg C) (f : B₀ →+* B) (a : σ) (N : ProfiniteCoefficientModule B P.Δ) (L : List B)
    (hG : CompleteLocalCoefficient B (f ϖ)) (hN : IsMono 𝔞 f Set.univ N) (hd : ∀ j l, j ≠ l → 𝔞.a (P.t a) j l = 0) (hv : ∀ j, ϖ ^ deg j ∣ 𝔞.a (P.t a) j j)
    (hL : ∀ x ∈ L, x ∈ maximalIdeal B) (hr : IsWeaklyRegular B ([f ϖ] ++ L))
    (hf : ∀ r : ℕ, Finite (B ⧸ (Ideal.ofList L ⊔ Ideal.span {f ϖ ^ r})))
    (h e p : ℕ) (v w : Bˣ) (hp : (p : B) = f ϖ ^ e * w) (he : 0 < e) (hpK : (p : K) ≠ 0)
    (ζ : (∀ n, MvPolynomial σ (R n)) →+* K) (hz : ∀ x ∈ L, ζ (𝒳.al σ x) = 0)
    (hnz : MonomialFibrePoint.ConeNonzeroAt Y 𝒳 P N a (f ϖ ^ h * v) ζ) :
    MonomialFibrePoint.ConeNonzeroAt Y 𝒳 P (L.foldl filteredQuotientSMul N) a (f ϖ ^ h * v) ζ := by
  have := hG.noe
  have := hG.cpl
  have hS := PowerSeriesRegularSequence.splitReg (f ϖ) L hG.mem hL hr hf
  have hM := fun l₁ l₂ (hs : L = l₁ ++ l₂) => hMF B₀ B Γ 𝒢 σ Mo P ϖ deg C 𝔞 f a N l₁ l₂ (h + 1) hG hN hd hv (hs ▸ hL)
    (hS l₁ l₂ hs).1 (hS l₁ l₂ hs).2.1
  have hpr : (RingHom.ker ζ).IsPrime := RingHom.ker_isPrime ζ
  have key := hFib hOf hLaw hNU B Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hB p L N (𝒳.th a (f ϖ ^ h * v)) (RingHom.ker ζ)
    (fun hh => hpK ((map_natCast ζ p).symm.trans hh)) (hI ▸ (hM [] L rfl).2.1) hz (fun l₁ x l₂ hs =>
      ⟨(hM l₁ _ hs).2.2 x (hL x (by simp [hs])) ((hS l₁ _ hs).2.2 x l₂ rfl),
       (hFin hOf hLes hLaw hFi hNak hDep B Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hB (l₁.foldl filteredQuotientSMul N) a (f ϖ) v w (h + 1) h e p
        (x :: l₂) (Nat.lt_succ_self h) hp he hG.mem (fun y hy => hL y (hs ▸ List.mem_append_right _ hy)) hI.le
        (hM l₁ _ hs).2.1 (hM l₁ _ hs).1).1⟩)
  by_contra hn
  obtain ⟨j, hj⟩ := hnz
  exact hj (key.1 (fun j => by
    by_contra hc
    exact hn ⟨j, hc⟩) j)
end PointLiftNonvanishing
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FibrePointRing
theorem exists_regular_list_powerSeries {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) {h : ℕ}
    [IsLocalRing (PS E h)] (g : PS E h →ₐ[OE E] OE E) : ∃ L : List (PS E h), (∀ o, g (MvPowerSeries.C o) = o) ∧
    RingHom.ker (g : PS E h →+* OE E) = Ideal.ofList L ∧ (∀ x ∈ L, x ∈ maximalIdeal _) ∧
    RingTheory.Sequence.IsWeaklyRegular (PS E h) ([MvPowerSeries.C ϖ] ++ L) ∧
    (∀ r : ℕ, Finite (PS E h ⧸ (Ideal.ofList L ⊔ Ideal.span {(MvPowerSeries.C ϖ : PS E h) ^ r}))) ∧
    maximalIdeal (PS E h) ≤ (Ideal.span {ϖ}).comap g := by
  have := UniformizerPowerSeriesLemmas.integers_isDiscreteValuationRing₃ fd
  have hG := GoodPowerSeriesBase.goodB_powerSeries fd hϖ h
  have hO := GoodPowerSeriesBase.goodBase_integers_of_irreducible fd hϖ
  have := hG.noe
  have hmax : maximalIdeal (OE E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hg : ∀ o, (g : PS E h →+* OE E) (MvPowerSeries.C o) = o := fun o => g.commutes o
  have hs : Function.Surjective (g : PS E h →+* OE E) := fun o => ⟨_, hg o⟩
  have hle : maximalIdeal (PS E h) ≤ (Ideal.span {ϖ}).comap g := fun x hx => by
    rw [← hmax, ← IsLocalRing.map_maximalIdeal_of_surjective _ hs]
    exact Ideal.mem_map_of_mem (g : PS E h →+* OE E) hx
  have hX : ∀ i, (MvPowerSeries.X i : PS E h) ∈ maximalIdeal _ := fun i => by
    rw [LocalLiftingRing.A.mem_max]; simp
  have ha : ∀ i, ϖ ∣ (g : PS E h →+* OE E) (MvPowerSeries.X i) := fun i => Ideal.mem_span_singleton.1 (hle (hX i))
  have hk := PowerSeriesRegularSequence.ker_eq_ofList_variableSubPointList hG.mem (g : PS E h →+* OE E) hg ha
  refine ⟨_, hg, hk, fun x hx => ?_, PowerSeriesRegularSequence.isWeaklyRegular_variableSubPointList (fun c hc => (mul_eq_zero.1 hc).resolve_left hϖ.ne_zero) hG.mem hX _ ha,
    fun r => ?_, hle⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, hc⟩ := ha i
    refine sub_mem (hX i) ?_
    change MvPowerSeries.C ((g : PS E h →+* OE E) (MvPowerSeries.X i)) ∈ _
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ hG.mem
  · have : Finite (OE E ⧸ Ideal.span {ϖ ^ r}) := by
      rw [← Ideal.span_singleton_pow, ← hmax]
      have : Finite (OE E ⧸ maximalIdeal (OE E)) := hO.fin
      exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) r
    rw [← hk, ← map_pow]
    exact PowerSeriesRegularSequence.finite_quotient_ker_sup_span (O := OE E) (B := PS E h) MvPowerSeries.C (g : PS E h →+* OE E) hg (ϖ ^ r)

theorem fibPt (hFib : T.FibNz) (hFin : T.FinitenessAndCompactness) (hMF : T.MonomialModuleCompactness) (hOf : T.TwOf) (hLes : T.TowerLongExactSequence) (hLaw : T.TwLaw) (hFi : T.TwFin)
    (hNak : T.TowerNakayama) (hDep : T.TwDep) (hNU : T.NakayamaUniform) (hBr : T.BrF) (hBG : T.GeneralLinearCohomologyBounds) (hBc : T.BaseCh) : MonomialFibrePoint.FibPt := by
  intro l _ E L _ _ m q U _ Λ 𝒬 ix J S hB _ ϖ 𝒢 σ Mo _ P jp deg C 𝔠 a η c g PkB Pk N N₀ h v ζ fd hO hm hGL hJ hAt hη hd hv hN hN₀ hζ hnz
  obtain ⟨Ls, hg, hk, hL, hr, hf, hle⟩ := exists_regular_list_powerSeries fd hO.irr g
  obtain ⟨e, w, hw, he⟩ := UniformizerPowerSeriesLemmas.exists_natCast_eq_irreducible_pow_mul_unit fd hO.irr
  have hG := GoodPowerSeriesBase.goodB_powerSeries fd hO.irr hB
  let f : PowerSeries (OE E) →+* PS E hB := MvPowerSeries.C.comp PowerSeries.constantCoeff
  have hfϖ : f (PowerSeries.C ϖ) = MvPowerSeries.C ϖ := by simp [f]
  have hp : ((l : ℕ) : PS E hB) = MvPowerSeries.C ϖ ^ e *
      (Units.map (MvPowerSeries.C : OE E →+* PS E hB).toMonoidHom w : (PS E hB)ˣ).val := by
    rw [← map_natCast (MvPowerSeries.C : OE E →+* PS E hB), hw, map_mul, map_pow]
    rfl
  have hlm : ((l : ℕ) : PS E hB) ∈ maximalIdeal (PS E hB) := by
    rw [hp]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hG.mem _ he)
  have hBnd := (hBr _ _ _ _ _ _ _ PkB.𝒟 P _ _).1 _
    (hBG L m l q q U Λ 𝒬 J S ix (OE E) (PS E hB) 𝒢 σ _ η c PkB P jp hm hGL hJ hAt hη hlm).1
  have hI : PkB.𝒟.I = maximalIdeal (PS E hB) := PkB.hD.I.trans (PkB.hE.I.trans PkB.hC.I)
  have hs : Function.Surjective (g : PS E hB →+* OE E) := fun o => ⟨_, hg o⟩
  rw [← hfϖ] at hG hr hf hp hnz
  obtain ⟨j, hj⟩ := PointLiftNonvanishing.nzFold hFib hFin hMF hOf hLes hLaw hFi hNak hDep hNU PkB.𝒟 P _ hBnd hI 𝔠 f a N Ls hG hN hd hv hL hr hf
    h e l v _ hp he (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) ζ (fun x hx => by
      have : x ∈ RingHom.ker (g : PS E hB →+* OE E) := hk ▸ Ideal.subset_span hx
      have h0 : g x = 0 := this
      rw [hζ, h0]
      rfl) hnz
  have hcomp : (g : PS E hB →+* OE E).comp f = PowerSeries.constantCoeff := RingHom.ext fun x => hg _
  have hmax : maximalIdeal (OE E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hO.irr
  have hgf : (g : PS E hB →+* OE E) (f (PowerSeries.C ϖ)) = ϖ := by rw [hfϖ]; exact hg ϖ
  obtain ⟨ε, e1, e2, e3⟩ := MonomialModuleQuotient.exists_foldl_quotient_equiv 𝔠 f (g : PS E hB →+* OE E) Ls hs hk
    (by rw [hgf, hmax]; exact Ideal.mem_span_singleton_self _) N N₀ hN (by rw [hcomp]; exact hN₀)
  have hNil : IsTopologicallyNilpotentOn (Ideal.span {ϖ}) N₀ := by
    obtain ⟨e₀, hF, -⟩ := hN₀
    intro i
    refine ⟨i, Submodule.smul_le.2 fun r hr n _ => (hF _ _).2 fun k => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hmax]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hr)
  obtain ⟨ρ, hρ, hsu, htw⟩ := hBc _ _ _ _ _ _ l q m q U Λ 𝒬 _ η c PkB (OE E) (Ideal.span {ϖ}) g Pk hle
  obtain ⟨-, ε', hε'⟩ := htw 𝒢 σ (GLLines L m) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Ls.foldl filteredQuotientSMul N) N₀ ε
    [PkB.𝒟.th a (f (PowerSeries.C ϖ) ^ h * v)] j hNil e1 e2 e3
  have hal := PointLiftNonvanishing.mapP_operators (σ := σ) PkB.𝒟 Pk.𝒟 ρ g (PointLiftNonvanishing.bc_s PkB Pk _ ρ hρ)
  obtain ⟨ζ₀, hc, hz⟩ := PointLiftNonvanishing.ptLift (piMvPolynomialMap σ ρ) (PointLiftNonvanishing.mapP_surjective ρ fun n => (hsu hs n).1) ε' hε' ζ hj
  refine ⟨ρ, ζ₀, hρ, hc, fun o => ?_, j, ?_⟩
  · have := hζ (MvPowerSeries.C o)
    rw [← hc, RingHom.comp_apply, hal.1, hg] at this
    exact this
  · have e4 : g (f (PowerSeries.C ϖ) ^ h * v) = ϖ ^ h * g v := by
      rw [map_mul, map_pow]
      exact congrArg (· ^ h * g v) hgf
    rw [List.map_singleton, hal.2, e4] at hz
    exact hz
end FibrePointRing
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialRescaling
section
open HeckeSumListProduct PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.HeckeSumOperator PhiModuleTheory.InducedModuleActionComparison
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}
theorem mulL (hIw : IwahoriFactorization P.K Kp Km Tp) (ht : ∀ b, (P.t b : 𝒢) ∈ Tp) (l l' : List σ)
    (e : (l.map fun b => (P.t b : 𝒢)).prod = (l'.map fun b => (P.t b : 𝒢)).prod) (n : ℕ) (N : FiniteCoefficientModule A P.Δ) (x : Ind P (𝒳.F n) N) :
    ((l.map X).prod : MvPolynomial σ (R n)) • x = ((l'.map X).prod : MvPolynomial σ (R n)) • x := by
  have h : IwahoriCosetHypotheses P.K Kp Km Tp := ⟨hIw.lp, hIw.lm, hIw.fac, hIw.cp, hIw.cm, hIw.cap⟩
  show indA P (𝒳.F n) N _ x = indA P (𝒳.F n) N _ x
  rw [indA_list, indA_list]
  refine Subtype.ext (funext fun g => ?_)
  rw [← heckeSum_list_prod_eq_prod_U P _ N h x _ (fun b _ => ht b) g, ← heckeSum_list_prod_eq_prod_U P _ N h x _ (fun b _ => ht b) g]
  have h1 := (listProduct_represents_doubleCoset P h l fun b _ => ht b).1
  have h2 := (listProduct_represents_doubleCoset P h l' fun b _ => ht b).1
  have e' : tprod P l = tprod P l' := e
  rw [e'] at h1
  exact heckeSum_congr_transversal P _ N x h1 h2 g
def listMonomial (R : ℕ → Type) [∀ n, CommRing (R n)] (l : List σ) : ∀ n, MvPolynomial σ (R n) := fun _ => (l.map X).prod
theorem listMonomial_cons (b : σ) (l : List σ) : listMonomial R (b :: l) = (fun _ => X b) * listMonomial R l := by
  funext n; simp [listMonomial]
theorem listMonomial_singleton (b : σ) : listMonomial R [b] = fun _ => X b := by
  funext n; simp [listMonomial]
theorem monomial_toFinsupp_eq_listMonomial (l : List σ) (n : ℕ) (c : R n) : monomial (Multiset.toFinsupp (l : Multiset σ)) c = C c * listMonomial R l n := by
  induction l with
  | nil => simp [listMonomial]
  | cons b l ih =>
    rw [listMonomial_cons, Pi.mul_apply, mul_left_comm, ← ih, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton, X, monomial_mul, one_mul]
theorem kills_of_smul_eq_zero (M : ProfiniteCoefficientModule A P.Δ) (b : ∀ n, MvPolynomial σ (R n)) (h : ∀ n (N : FiniteCoefficientModule A P.Δ) (x : Ind P (𝒳.F n) N), b n • x = 0) (j : ℕ) :
    (𝒳.cy P 𝒜 ℬ M).KillsCohomology₂ U j b := fun i => Eventually.of_forall fun n x => by
  refine ConeAnnihilationLevelZero.smul_cohomology_eq_zero _ j _ (fun v => ?_) x
  exact Subtype.ext (funext fun y => h n (M.q i) (v.1 y))
end
section
variable {R R₀ : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R₀ n)] {U : Ultrafilter ℕ}
theorem mem_prime_of_kills (T : ComplexTower₂ R) (θ b : ∀ n, R n) (z : Ideal (∀ n, R n)) [hz : z.IsPrime] (h : ∀ j, T.KillsCohomology₂ U j b)
    (hn : ∃ j, ¬ ZeroAt z ((T.cone θ).L U j)) : b ∈ z := by
  obtain ⟨-, -, -, hK, hC, -⟩ := twLaw_holds R U
  by_contra hb
  obtain ⟨j, hj⟩ := hn
  refine hj fun x => ?_
  cases j with
  | zero => exact ⟨b, hb, hK _ _ _ ((hC T θ).2.2.2.2.2.1 b (h 0)) x⟩
  | succ j => exact ⟨b * b, fun h' => hb ((hz.mem_or_mem h').elim id id), hK _ _ _ ((hC T θ).2.2.2.2.2.2.1 j b b (h _) (h _)) x⟩
end
theorem prime_ex {S T H H' : Type} [CommRing S] [CommRing T] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module T H']
    (f : S →+* T) (e : H ≃+ H') (he : ∀ b x, e (b • x) = f b • e x) (z₀ : Ideal S) [h₀ : z₀.IsPrime] (hn : ¬ ZeroAt z₀ H) :
    ∃ z : Ideal T, z.IsPrime ∧ ¬ ZeroAt z H' ∧ ∀ b, f b ∈ z → b ∈ z₀ := by
  unfold ZeroAt at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  have hd : Disjoint ((Submodule.span T {e x}).annihilator : Set T) (z₀.primeCompl.map f : Submonoid T) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨b, hb, rfl⟩
    refine hx b hb (e.injective ?_)
    rw [he, map_zero]
    exact (Submodule.mem_annihilator_span_singleton _ _).1 h
  obtain ⟨z, h1, h2, h3⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  refine ⟨z, h1, fun hz => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := hz (e x)
    exact hb (h2 ((Submodule.mem_annihilator_span_singleton _ _).2 hb'))
  · by_contra h
    exact Set.disjoint_left.1 h3 hb ⟨b, h, rfl⟩
theorem zero_of {T H H' : Type} [CommRing T] [AddCommGroup H] [Module T H] [AddCommGroup H'] [Module T H'] (φ : H →ₗ[T] H')
    (hφ : Function.Injective φ) (z : Ideal T) (h : ZeroAt z H') : ZeroAt z H := fun x => by
  obtain ⟨b, hb, e⟩ := h (φ x)
  exact ⟨b, hb, hφ (by rw [map_smul, e, map_zero])⟩
theorem zero_to {T H H' : Type} [CommRing T] [AddCommGroup H] [Module T H] [AddCommGroup H'] [Module T H'] (φ : H →ₗ[T] H')
    (hφ : Function.Surjective φ) (z : Ideal T) (h : ZeroAt z H) : ZeroAt z H' := fun y => by
  obtain ⟨x, rfl⟩ := hφ y
  obtain ⟨b, hb, e⟩ := h x
  exact ⟨b, hb, by rw [← map_smul, e, map_zero]⟩
section
variable {R R₀ : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R₀ n)] {U : Ultrafilter ℕ}
theorem prime_tw (T₀ : ComplexTower₂ R₀) (T : ComplexTower₂ R) (ρ : ∀ n, R₀ n →+* R n) (f : (∀ n, R₀ n) →+* ∀ n, R n) (hf : ∀ b n, f b n = ρ n (b n))
    (g : T₀.Hom (T.res ρ)) (hg : g.IsEventualQuasiIso U) (θ : ∀ n, R₀ n) (z₀ : Ideal (∀ n, R₀ n)) [z₀.IsPrime]
    (hn : ∃ j, ¬ ZeroAt z₀ ((T₀.cone θ).L U j)) :
    ∃ z : Ideal (∀ n, R n), z.IsPrime ∧ (∃ j, ¬ ZeroAt z ((T.cone (f θ)).L U j)) ∧ ∀ b, f b ∈ z → b ∈ z₀ := by
  have hfe : ∀ b, f b = fun n => ρ n (b n) := fun b => funext (hf b)
  obtain ⟨j, hj⟩ := hn
  have hb := ((twLaw_holds R₀ U).2.2.1 _ _ _ (((twLaw_holds R₀ U).2.2.1 _ _ g hg).2.2.2.2 θ)).1 j
  have h1 : ¬ ZeroAt z₀ (((T.res ρ).cone θ).L U j) := fun h => hj (zero_of _ hb.1 _ h)
  obtain ⟨e, he⟩ := ((twLaw_holds R U).2.2.2.2.2.2 R₀ ρ T).2.2.2.2 θ j
  obtain ⟨z, z1, z2, z3⟩ := prime_ex f e (fun b x => by rw [he, hfe]) z₀ h1
  exact ⟨z, z1, ⟨j, by rw [hfe]; exact z2⟩, z3⟩
theorem exists_eq_mul_and_cone_nonzero {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ c u : O) (hϖ : Irreducible ϖ) (hc : c ≠ 0) (hu : u ≠ 0)
    (α : O →+* ∀ n, R n) (T : ComplexTower₂ R) (hB : T.Bdd U) (hN : T.Nil U (α ϖ)) (x : ∀ n, R n) (z : Ideal (∀ n, R n)) [hz : z.IsPrime]
    (hα : ∀ o, α o ∈ z → o = 0) (hn : ∃ j, ¬ ZeroAt z ((T.cone (α c * x - α u)).L U j)) :
    ∃ (h : ℕ) (u₀ : Oˣ), u = c * (ϖ ^ h * u₀) ∧ ∃ j, ¬ ZeroAt z ((T.cone (x - α (ϖ ^ h * u₀))).L U j) := by
  by_cases hd : c ∣ u
  · obtain ⟨u', rfl⟩ := hd
    obtain ⟨h, u₀, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (right_ne_zero_of_mul hu) hϖ
    rw [mul_comm] at e
    subst e
    refine ⟨h, u₀, rfl, coneSc_holds twLaw_holds towerLongExactSequence_holds R U T _ (α c) z hB (fun h => hc (hα _ h)) ?_⟩
    rwa [mul_sub, ← map_mul]
  · exfalso
    obtain ⟨c', rfl⟩ := (ValuationRing.dvd_total c u).resolve_left hd
    have hn' : ¬ IsUnit c' := fun h => hd (by
      obtain ⟨v, rfl⟩ := h
      exact ⟨(v⁻¹ : Oˣ), by simp⟩)
    have hm : c' ∈ Ideal.span {ϖ} := hϖ.maximalIdeal_eq ▸ hn'
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hm
    obtain ⟨j, hj⟩ := coneSc_holds twLaw_holds towerLongExactSequence_holds R U T (α (ϖ * d) * x - 1) (α u) z hB (fun h => hu (hα _ h))
      (by rwa [mul_sub, mul_one, ← mul_assoc, ← map_mul])
    refine hj fun y => ⟨1, fun h => hz.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    obtain ⟨e, he⟩ := smallSlopeCone_holds twLaw_holds towerLongExactSequence_holds R U T x (α (ϖ * d)) 1 (α ϖ) hB (fun i j => by
      obtain ⟨e, he⟩ := hN i
      filter_upwards [he] with n hn
      exact ⟨e, fun v => hn j v⟩) ⟨α d, map_mul _ _ _⟩ isUnit_one j y
    rwa [one_pow] at he
end
end MonomialRescaling
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ReindexTwistNonvanishing
def TowerConeNonzeroAt {A Γ 𝒢 σ K : Type} [CommRing A] [Group Γ] [Group 𝒢] [Field K] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (Y : Type)
    [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (u : A) (ζ : (∀ n, MvPolynomial σ (R n)) →+* K) : Prop :=
  ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (𝒳.th a u)).L U j)
def ReTw : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] (ϖ : OE E) (N : ℕ) (Γ σ Y : Type) [Group Γ] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor (OE E) Γ U R) (LA Lc : LocalDataAtPrime l (OE E) E) (I : LocalDataIso LA Lc.dbl)
  (P : HeckeMonoidDatum Γ (LA.G N) σ) (PG : HeckeMonoidDatum Γ (Lc.dbl.G N) (IxG Lc.V N)) (φ : P.Δ →* LA.IwahoriDominantMonoid N) (χ : P.Δ →* OE E) (C D : ℕ) (β : LA.Emb → Fin N → ℤ)
  (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (LA.IwahoriDominantMonoid N) (LA.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) (LA.IwahoriDominantMonoid N)) (a : σ) (u : OE E)
  (ζ₀ : (∀ n, MvPolynomial σ (R n)) →+* Ql l),
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → 0 < N → 𝒳.I = Ideal.span {ϖ} → FinAll (Y := Y) 𝒳 PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D →
  P.K = LA.SemilocalIwahoriSubgroup N → (∀ δ, (φ δ : LA.G N) = δ) → (∀ t, ∃ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) ∧ (P.t t : LA.G N) = LA.tor x) →
  (P.t a : LA.G N) = LA.tor (fun _ k => (N : ℤ) - 1 - k.val) → (∀ δ : P.Δ, (δ : LA.G N) ∈ P.K → χ δ = 1) → (∀ t, χ (P.t t) ≠ 0) →
  PG.K = Lc.dbl.SemilocalIwahoriSubgroup N → PG.Δ = Lc.dbl.IwahoriDominantMonoid N → (∀ b, (PG.t b : Lc.dbl.G N) = Lc.dbl.tor (exG b)) →
  (∀ γ v i j, (PG.ι γ v).val i j = if v.2 = true then I.fk v ((P.ι γ (I.pv v))⁻¹.val j.rev i.rev) else I.fk v ((P.ι γ (I.pv v)).val i j)) →
  LocalDataAtPrime.Pts β (fun _ _ => 0) 𝔞 → IsMono 𝔞 PowerSeries.constantCoeff Set.univ M₀ → (∀ o, ζ₀ (𝒳.al σ o) = o) → u ≠ 0 →
  TowerConeNonzeroAt Y 𝒳 P (twP χ (resP φ M₀)) a u ζ₀ →
  ∃ (ζ : (∀ n, MvPolynomial (IxG Lc.V N) (R n)) →+* Ql l) (h : ℕ) (u₀ : (OE E)ˣ) (C' : ℕ) (η₀ : Lc.dbl.Emb → Fin N → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) PG.Δ (Lc.dbl.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C') (M₁ : ProfiniteCoefficientModule (OE E) PG.Δ),
    LocalDataAtPrime.Pts (dualWeightOn {v : Lc.dbl.V | v.2 = true} fun e => β (I.em e)) η₀ 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₁ ∧
    TowerConeNonzeroAt Y 𝒳 PG M₁ (.inl ()) (ϖ ^ h * u₀) ζ ∧ (∀ r, ζ (cR _ r) = ζ₀ (cR _ r)) ∧
    (∀ t v k, (P.t t : LA.G N) = LA.tor (fun v' x => if v' = I.pv (v, false) ∧ x.val < k.val then 1 else 0) →
      ζ₀ (fun _ => MvPolynomial.X t) = (χ (P.t t) : Ql l) * ζ fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) ∧
    ((∀ t, ζ₀ (fun _ => MvPolynomial.X t) ≠ 0) → (∀ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) → ∃ t, (P.t t : LA.G N) = LA.tor x) →
      ∀ b, ζ (fun _ => MvPolynomial.X b) ≠ 0)
end ReindexTwistNonvanishing
end Classicality
end
end
