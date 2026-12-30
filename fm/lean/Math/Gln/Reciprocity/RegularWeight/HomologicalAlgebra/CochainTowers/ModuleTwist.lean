import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.MonomialModules
import Gln.Reciprocity.RegularWeight.Families.Classicality.AlgebraicRepresentationLattice
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ModuleTwistIso
open MonomialModuleTwist
section mod
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E}
theorem modIso (hP : T.PtsId) (hI : T.LocalIwahoriFactorisation) (hO : CoefficientRingConditions p O E ϖ) {N : ℕ} {Γ σ : Type} [Group Γ] (P : HeckeMonoidDatum Γ (L.G N) σ) {c : ℕ}
    {β η η' : L.Emb → Fin N → ℤ} {sh : L.Emb → ℤ} (χ : L.G N →* Oˣ)
    {𝔟 𝔟' : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c} {M₀ M₀' : ProfiniteCoefficientModule O P.Δ}
    (hK : P.K = L.SemilocalIwahoriSubgroup N) (hΔ : P.Δ = L.IwahoriDominantMonoid N) (ht : ∀ b, (P.t b : L.G N) ∈ L.Tp N)
    (hχ : ∀ k ∈ L.SemilocalIwahoriSubgroup N, algebraMap O E (χ k) = ∏ e, L.τ e (k (L.pl e)).val.det ^ sh e) (h1 : LocalDataAtPrime.Pts β η 𝔟)
    (h2 : LocalDataAtPrime.Pts (fun e i => β e i - sh e) η' 𝔟') (m1 : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀)
    (m2 : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M₀') :
    ∃ ψ : P.Δ →* Oˣ, (∀ δ : P.Δ, (δ : L.G N) ∈ P.K → ψ δ = 1) ∧ (∀ b, ψ (P.t b) = χ (P.t b)) ∧
      FilteredModuleIsomorphic (twP ((Units.coeHom O).comp ψ) (resP (MonoidHom.id _)
        (twP ((Units.coeHom O).comp (χ⁻¹.comp P.Δ.subtype)) M₀))) M₀' := by
  obtain ⟨ρ, hrel, hρK, hρt⟩ := ProportionalWeightMatrices.matRel hP hI hO P χ hK ht hχ h1 h2
  have hϖ : PowerSeries.constantCoeff (PowerSeries.C ϖ) ∈ maximalIdeal O := by
    rw [PowerSeries.constantCoeff_C]
    exact (mem_maximalIdeal _).2 hO.irr.not_isUnit
  obtain ⟨Φ, hΦa, hΦF⟩ := MonomialModuleTwist.monoTw 𝔟 𝔟' PowerSeries.constantCoeff hϖ (fun δ => (ρ δ : O)) hrel m1 m2
  refine ⟨χ.comp P.Δ.subtype * ρ⁻¹, fun δ hδ => ?_, fun b => ?_, Φ, fun δ (v : M₀.X) => ?_, hΦF⟩
  · simp [hρK δ hδ]
  · simp [hρt b]
  · show Φ ((((χ.comp P.Δ.subtype * ρ⁻¹) δ : Oˣ) : O) • ((((χ⁻¹.comp P.Δ.subtype) δ : Oˣ) : O) • M₀.act δ v)) = M₀'.act δ (Φ v)
    rw [map_smul, map_smul, hΦa, smul_smul, smul_smul]
    have : (((χ.comp P.Δ.subtype * ρ⁻¹) δ : Oˣ) : O) * (((χ⁻¹.comp P.Δ.subtype) δ : Oˣ) : O) * (ρ δ : O) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul]
      simp
    rw [this, one_smul]
end mod

theorem modTw_of (hR : T.ReindexAndUnramifiedTwist) (hW : T.TwLaw) (hI : T.LocalIwahoriFactorisation) (hP : T.PtsId) : T.ModTw := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N Γ σ Y _ _ P U R _ 𝒳 𝒜 ℬ c β η η' sh χ 𝔟 𝔟' M₀ M₀' a u K _ ζ hK hΔ ht hχ h1 h2 m1 m2 hocc
  obtain ⟨ψ, hψK, hψt, hiso⟩ := modIso hP hI hO P χ hK hΔ ht hχ h1 h2 m1 m2
  obtain ⟨Kp, Km, hIw, -⟩ := (hI p O E ϖ L hO N).2.2.2.1
  set M₁ := twP ((Units.coeHom O).comp (χ⁻¹.comp P.Δ.subtype)) M₀ with hM₁
  set ψA : P.Δ →* O := (Units.coeHom O).comp ψ with hψA
  set ρ := monomialSubstitution₂ 𝒳 (fun a => ψA (P.t a)) (fun a => Finsupp.single a 1) with hρ
  obtain ⟨f, hf⟩ := hR O Γ (L.G N) σ Y U R 𝒳 P 𝒜 ℬ σ P Kp Km (L.Tp N) (MonoidHom.id _) ψA (fun a => Finsupp.single a 1) M₁
    rfl rfl (hK ▸ hIw) ht (fun δ => rfl) (fun δ hδ => by simp [hψA, hψK δ hδ])
    (fun b => ⟨[b], by simp, by simp⟩)
  have hρX : ∀ n b, ρ n (X b) = C (𝒳.s n (ψA (P.t b))) * X b := fun n b => by
    rw [hρ, C_mul_X_eq_monomial]; simp only [monomialSubstitution₂, eval₂Hom_X']
  have hρC : ∀ n r, ρ n (C r) = C r := fun n r => by simp [hρ, monomialSubstitution₂]
  let ρt : (∀ n, MvPolynomial σ (R n)) →+* ∀ n, MvPolynomial σ (R n) := RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom _ n)
  have hθ : (fun n => ρ n (𝒳.th a (χ (P.t a) * u) n)) = 𝒳.al σ (ψA (P.t a)) * 𝒳.th a u := by
    funext n
    simp only [PrimeToPFunctor.th, PrimeToPFunctor.al, Pi.sub_apply, Pi.mul_apply, RingHom.pi_apply, RingHom.coe_comp, Function.comp_apply, map_sub, hρX, hρC]
    rw [mul_sub, ← map_mul, ← map_mul, hψA]
    simp [hψt]
  have hv : IsUnit (𝒳.al σ (ψA (P.t a))) := (Units.isUnit (ψ (P.t a))).map _
  have hocc' : ∀ b, (∀ j, ((𝒳.cy P 𝒜 ℬ M₀').cone (𝒳.th a (χ (P.t a) * u))).KillsCohomology₂ U j b) → ζ (ρt b) = 0 := by
    intro b hb
    refine hocc (ρt b) fun j => ?_
    have k1 := (kil_cy_cone_congr_pIso hW 𝒳 P 𝒜 ℬ hiso _ b j).2 (hb j)
    have k2 := (kil_cone_iff_of_quasiIso U hW f hf _ b j).1 k1
    have k3 := (kil_res_cone_iff U _ ρ _ b j).1 k2
    rw [hθ] at k3
    exact (kil_cone_unit_mul_iff U _ _ _ _ hv j).1 k3
  set ρ' := monomialSubstitution₂ 𝒳 (fun a => (((ψ (P.t a))⁻¹ : Oˣ) : O)) (fun a => Finsupp.single a 1) with hρ'
  have hinv : ∀ n x, ρ n (ρ' n x) = x := by
    intro n x
    have : (ρ n).comp (ρ' n) = RingHom.id _ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [hρ', monomialSubstitution₂, hρC]
      · have e1 : ρ' n (X i) = C (𝒳.s n (((ψ (P.t i))⁻¹ : Oˣ) : O)) * X i := by
          rw [hρ', C_mul_X_eq_monomial]; simp only [monomialSubstitution₂, eval₂Hom_X']
        rw [RingHom.comp_apply, e1, map_mul, hρC, hρX, RingHom.id_apply, ← mul_assoc, ← map_mul, ← map_mul, hψA]
        simp
    exact congrArg (fun g => g x) this
  refine ⟨ζ.comp ρt, fun b hb => RingHom.mem_ker.2 (hocc' b hb), ?_, fun r => ?_, fun b => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨ρt y, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨fun n => ρ' n (y n), ?_⟩
      show ζ (ρt _) = ζ y
      congr 1
      funext n
      exact hinv n (y n)
  · show ζ (ρt _) = _
    congr 1
    funext n
    exact hρC n (r n)
  · show ζ (ρt _) = _
    rw [← map_mul]
    congr 1
    funext n
    simp [ρt, hρX, PrimeToPFunctor.al, hψA, hψt]
end ModuleTwistIso
end Classicality
end
end
section

open ChangeOfWeight Filter IsLocalRing
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialModuleComparison
theorem div_le_scale {c c' : ℕ} (hc : 0 < c) (i d : ℕ) : (i - d) / c' ≤ (c * i - d) / c := by
  refine le_trans (Nat.div_le_self _ _) ((Nat.le_div_iff_mul_le hc).2 ?_)
  rw [Nat.sub_mul, mul_comm i c]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right d hc) _
theorem monoEq {O Δ Mo B₀ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Monoid Δ] [CommRing B₀] {ϖ : B₀}
    {deg : Mo → ℕ} {C C' : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (𝔞' : MonoidActionMatrices B₀ Δ Mo ϖ deg C') (f : B₀ →+* O) (hϖ : f ϖ ∈ maximalIdeal O)
    {M M' : ProfiniteCoefficientModule O Δ} (hrel : ∀ δ j l, f (𝔞.a δ j l) = f (𝔞'.a δ j l)) (m1 : IsMono 𝔞 f Set.univ M)
    (m2 : IsMono 𝔞' f Set.univ M') : ∃ Φ : M.X ≃ₗ[O] M'.X, (∀ δ v, Φ (M.act δ v) = M'.act δ (Φ v)) ∧
      (∀ i, M.F (C * i) ≤ (M'.F i).comap (Φ : M.X →ₗ[O] M'.X)) ∧ ∀ i, M'.F (C' * i) ≤ (M.F i).comap (Φ.symm : M'.X →ₗ[O] M.X) := by
  obtain ⟨e, hF, ha⟩ := m1
  obtain ⟨e', hF', ha'⟩ := m2
  let Φ := e.trans e'.symm
  have hΦ : ∀ v, e' (Φ v) = e v := fun v => e'.apply_symm_apply _
  have hΦ' : ∀ v, e (Φ.symm v) = e' v := fun v => by rw [← hΦ, Φ.apply_symm_apply]
  refine ⟨Φ, fun δ v => ?_, fun i v hv => ?_, fun i v hv => ?_⟩
  · apply e'.injective
    funext j
    rw [hΦ]
    refine sub_eq_zero.1 (MonomialModuleTwist.sep_zero (f ϖ) hϖ _ fun r => ?_)
    classical
    let T : Finset (Set.univ : Set Mo) := (𝔞.fin (deg j + C * r + C' * r)).toFinset.subtype (· ∈ Set.univ)
    have hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r + C' * r → l ∈ T := fun l hl => by
      simp only [T, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact hl
    have d1 := ha δ v j r T fun l hl => hT l (by omega)
    have d2 := ha' δ (Φ v) j r T fun l hl => hT l (by omega)
    simp only [hΦ, ← hrel] at d2
    have d3 := dvd_sub d1 d2
    rwa [sub_sub_sub_cancel_right] at d3
  · refine (hF' i _).2 fun j => ?_
    show e' (Φ v) j ∈ _
    rw [hΦ]
    exact Ideal.pow_le_pow_right (div_le_scale 𝔞.pos i _) ((hF _ v).1 hv j)
  · refine (hF i _).2 fun j => ?_
    show e (Φ.symm v) j ∈ _
    rw [hΦ']
    exact Ideal.pow_le_pow_right (div_le_scale 𝔞'.pos i _) ((hF' _ v).1 hv j)
section tw
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
theorem lm_inv {T T' : ComplexTower₂ R} (F : T.Hom T') (G : T'.Hom T) (h : ∀ i, i ≤ F.σ (G.σ i))
    (hc : ∀ n i j v, (G.f n i).f j ((F.f n (G.σ i)).f j v) = (T.tr n (h i)).f j v) (j : ℕ) (x : T.L U j) :
    G.lm U j (F.lm U j x) = x := by
  refine Subtype.ext (funext fun i => ?_)
  show upH U (fun n => G.f n i) j (upH U (fun n => F.f n (G.σ i)) j (x.1 (F.σ (G.σ i)))) = x.1 i
  rw [← x.2 i _ (h i)]
  induction x.1 (F.σ (G.σ i)) using Submodule.Quotient.induction_on with
  | H v =>
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show hm (G.f n i) j (hm (F.f n (G.σ i)) j (v n)) = hm (T.tr n (h i)) j (v n)
    rw [cohomologyMap_comp₅]
    exact cohomologyMap_congr₃ _ _ j (fun w => hc n i j w) _
theorem cone_inv {T T' : ComplexTower₂ R} (F : T.Hom T') (G : T'.Hom T) (h : ∀ i, i ≤ F.σ (G.σ i))
    (hc : ∀ n i j v, (G.f n i).f j ((F.f n (G.σ i)).f j v) = (T.tr n (h i)).f j v) (θ : ∀ n, R n) (j : ℕ) (x : (T.cone θ).L U j) :
    (G.cone θ).lm U j ((F.cone θ).lm U j x) = x := by
  refine lm_inv U (F.cone θ) (G.cone θ) h (fun n i j v => ?_) j x
  obtain ⟨a, c⟩ := v
  refine Prod.ext (hc n i j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact hc n i k c
end tw
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]
theorem hom_tr (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M N : ProfiniteCoefficientModule A P.Δ} (f : M.X →ₗ[A] N.X)
    (g : N.X →ₗ[A] M.X) (τ τ' : ℕ → ℕ) (hτ : Monotone τ) (hτ' : Monotone τ')
    (hf : ∀ δ v, f (M.act δ v) = N.act δ (f v)) (hf' : ∀ i, M.F (τ i) ≤ (N.F i).comap f)
    (hg : ∀ δ v, g (N.act δ v) = M.act δ (g v)) (hg' : ∀ i, N.F (τ' i) ≤ (M.F i).comap g) (hgf : ∀ v, g (f v) = v)
    (n i j : ℕ) (h : i ≤ τ (τ' i)) (v) :
    ((𝒳.hom P 𝒜 ℬ g hg τ' hτ' hg').f n i).f j (((𝒳.hom P 𝒜 ℬ f hf τ hτ hf').f n (τ' i)).f j v) =
      ((𝒳.cy P 𝒜 ℬ M).tr n h).f j v := by
  refine Subtype.ext (funext fun y => ?_)
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
    refine (congrArg _ (if_pos hy)).trans ?_
    refine Subtype.ext (funext fun x => (functorMap_comp₂ _ _ _ _).trans ?_)
    show fm (𝒳.F n) _ _ = fm (𝒳.F n) (quotientTransition M h).1 _
    congr 2
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    show Submodule.Quotient.mk (g (f w)) = Submodule.Quotient.mk w
    rw [hgf]
  · exact (if_neg hy).trans (if_neg hy).symm
theorem modC_of (hP : T.PtsId) : T.LimitIndependentOfConstant := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N Γ σ Y _ _ P U R _ 𝒳 𝒜 ℬ c c' β η η' 𝔟 𝔟' M₀ M₀' θ j h1 h2 m1 m2
  have hϖ : PowerSeries.constantCoeff (PowerSeries.C ϖ) ∈ maximalIdeal O := by
    rw [PowerSeries.constantCoeff_C]
    exact (mem_maximalIdeal _).2 hO.irr.not_isUnit
  obtain ⟨e, hact, hf', hg'⟩ := monoEq 𝔟 𝔟' PowerSeries.constantCoeff hϖ (ProportionalWeightMatrices.matEq hP hO 𝔟 𝔟' h1 h2) m1 m2
  have hf : ∀ δ v, e.toLinearMap (M₀.act δ v) = M₀'.act δ (e.toLinearMap v) := hact
  have hg : ∀ δ v, e.symm.toLinearMap (M₀'.act δ v) = M₀.act δ (e.symm.toLinearMap v) := fun δ v =>
    e.injective (by simp [hact])
  have mo : ∀ k : ℕ, Monotone fun i : ℕ => k * i := fun k a b hab => Nat.mul_le_mul_left k hab
  have le1 : ∀ i, i ≤ c * (c' * i) := fun i => (Nat.le_mul_of_pos_left i 𝔟'.pos).trans (Nat.le_mul_of_pos_left _ 𝔟.pos)
  have le2 : ∀ i, i ≤ c' * (c * i) := fun i => (Nat.le_mul_of_pos_left i 𝔟.pos).trans (Nat.le_mul_of_pos_left _ 𝔟'.pos)
  let F := 𝒳.hom P 𝒜 ℬ e.toLinearMap hf (fun i => c * i) (mo c) hf'
  let G := 𝒳.hom P 𝒜 ℬ e.symm.toLinearMap hg (fun i => c' * i) (mo c') hg'
  have i1 := cone_inv U F G le1 (fun n i j v =>
    hom_tr 𝒳 P 𝒜 ℬ _ _ _ _ (mo c) (mo c') hf hf' hg hg' (fun v => e.symm_apply_apply v) n i j (le1 i) v) θ j
  have i2 := cone_inv U G F le2 (fun n i j v =>
    hom_tr 𝒳 P 𝒜 ℬ _ _ _ _ (mo c') (mo c) hg hg' hf hf' (fun v => e.apply_symm_apply v) n i j (le2 i) v) θ j
  exact ⟨LinearEquiv.ofLinear ((F.cone θ).lm U j) ((G.cone θ).lm U j) (LinearMap.ext i2) (LinearMap.ext i1)⟩
end MonomialModuleComparison
end Classicality
end
end
section

namespace Classicality
theorem modTw_holds : Classicality.T.ModTw := ModuleTwistIso.modTw_of reidx_holds twLaw_holds locIw_holds ptsId_holds
theorem modC_holds : Classicality.T.LimitIndependentOfConstant := MonomialModuleComparison.modC_of ptsId_holds
end Classicality
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarLevelComponents
variable {L : Fld} [NumberField L]

theorem cmp_rat (m : ℕ) (w : Pl L) (γ : Lˣ) :
    localComponentGL w (rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ)) =
      Matrix.GeneralLinearGroup.scalar (Fin m) (Units.map (algebraMap L (Fv L w)).toMonoidHom γ) := by
  ext i j
  simp [localComponentGL, rationalToAdelicGL₅, Matrix.scalar_apply, Matrix.diagonal_apply, AutomorphicRepresentationsGL.ev_alg]
  split_ifs <;> simp [AdelicSymplecticBasics.toV]

theorem cmp_loc_self {m : ℕ} (w : Pl L) (g : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w g) = g := by
  ext i j
  simp [localComponentGL, localToAdelicGL, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_self]

theorem cmp_loc_ne {m : ℕ} {w w' : Pl L} (h : w' ≠ w) (g : GL (Fin m) (Fv L w)) : localComponentGL w' (localToAdelicGL w g) = 1 := by
  ext i j
  simp [localComponentGL, localToAdelicGL, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_ne h]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp


theorem sc_val {K : Type} [Field K] (m : ℕ) (c : Kˣ) (i j : Fin m) :
    ((Matrix.GeneralLinearGroup.scalar (Fin m) c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = if i = j then (c : K) else 0 := by
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]

theorem sc_inv_val {K : Type} [Field K] (m : ℕ) (c : Kˣ) (i j : Fin m) :
    (((Matrix.GeneralLinearGroup.scalar (Fin m) c)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j =
      if i = j then ((c⁻¹ : Kˣ) : K) else 0 := by
  rw [← map_inv]; exact sc_val m _ i j

theorem n_le {w : Pl L} (x : Fv L w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have e : WithZero.exp (WithZero.log (Valued.v x)) = Valued.v x := WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)
  have hn := SymplecticTransfer.norm_of_val w e.symm
  rw [hn, ← e, ← WithZero.exp_zero, WithZero.exp_le_exp, zpow_le_one_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w), WithZero.log_exp]

theorem n_lt {w : Pl L} (x : Fv L w) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have e : WithZero.exp (WithZero.log (Valued.v x)) = Valued.v x := WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)
  have hn := SymplecticTransfer.norm_of_val w e.symm
  rw [hn, ← e, ← WithZero.exp_zero, WithZero.exp_lt_exp, zpow_lt_one_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w), WithZero.log_exp]

theorem n_one {w : Pl L} {x : Fv L w} (h : Valued.v x = 1) : ‖x‖ = 1 := by
  have := SymplecticTransfer.norm_of_val w (k := 0) (by rw [WithZero.exp_zero]; exact h)
  simpa using this

theorem v_one_of {w : Pl L} {x : Fv L w} (h : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  have : x = (x - 1) + 1 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])]
  exact map_one _

theorem sc_integralGLSubgroup {w : Pl L} (m : ℕ) (c : (Fv L w)ˣ) (h : ‖(c : Fv L w)‖ = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin m) c ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [sc_val]; split_ifs <;> simp [h]
  · rw [sc_inv_val]; split_ifs <;> simp [h]

theorem scalar_mem_principalCongruenceSubgroupGL {w : Pl L} (m k : ℕ) (hk : 0 < k) (c : (Fv L w)ˣ) (h : ‖(c : Fv L w) - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ k) :
    Matrix.GeneralLinearGroup.scalar (Fin m) c ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) k := by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hk]
  intro i j
  rw [Matrix.sub_apply, sc_val, Matrix.one_apply]
  split_ifs
  · exact h
  · simp only [sub_self, norm_zero]; exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _

theorem open_principalCongruenceSubgroupGL {w : Pl L} {m : ℕ} (J : Subgroup (GL (Fin m) (Fv L w))) (h : IsOpen (J : Set (GL (Fin m) (Fv L w)))) :
    ∃ k, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) k ≤ J := by
  obtain ⟨k, -, hk⟩ := (SymplecticTransfer.principalCongruenceSubgroupGL_basis (v := w) (ι := Fin m)).mem_iff.1 (h.mem_nhds J.one_mem)
  exact ⟨k, hk⟩

theorem scalar_mem_iwahori_of_valuation_eq_one {w : Pl L} (m : ℕ) (c : (Fv L w)ˣ) (h1 : Valued.v (c : Fv L w) = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin m) c ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := by
  have h2 : Valued.v (((c⁻¹ : (Fv L w)ˣ)) : Fv L w) = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, h1, inv_one]
  refine Subgroup.subset_closure ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [sc_val]; split_ifs <;> simp [h1]
  · rw [sc_inv_val]; split_ifs
    · rw [h2]
    · simp
  · rw [sc_val, if_neg (fun e => by subst e; exact lt_irrefl _ hij)]; simp

theorem scalar_mem_iwahoriPowerSubgroup {w : Pl L} (m M : ℕ) (c : (Fv L w)ˣ) (h : Valued.v ((c : Fv L w) - 1) < 1) :
    Matrix.GeneralLinearGroup.scalar (Fin m) c ∈ NormFunctor.IwahoriPowerSubgroup w m M := by
  have h1 := v_one_of h
  refine ⟨scalar_mem_iwahori_of_valuation_eq_one m c h1, Subgroup.subset_closure ⟨scalar_mem_iwahori_of_valuation_eq_one m c h1, fun i => ⟨1, by simp, ?_⟩⟩⟩
  rw [sc_val, if_pos rfl, one_pow]; exact h

end ScalarLevelComponents
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformizerNormComparison
variable {L : Fld} [NumberField L] [IsCMField L]
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem mem_localIntegers_iff_norm_le_one (hL : IsLoc Lc pv κ) (v : Lc.V) (y : Lc.K v) : y ∈ Lc.Ov v ↔ ‖κ v y‖ ≤ 1 := by
  rw [hL.int, ScalarLevelComponents.n_le]

theorem norm_unit (hL : IsLoc Lc pv κ) (v : Lc.V) (u : (Lc.K v)ˣ) (h1 : u.val ∈ Lc.Ov v) (h2 : (u⁻¹).val ∈ Lc.Ov v) :
    ‖κ v u‖ = 1 := by
  rw [mem_localIntegers_iff_norm_le_one hL] at h1 h2
  have h3 : ‖κ v u‖ * ‖κ v (u⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h4 : 0 ≤ ‖κ v u‖ := norm_nonneg _
  have h5 : 0 ≤ ‖κ v (u⁻¹).val‖ := norm_nonneg _
  nlinarith

theorem norm_pi_lt (hL : IsLoc Lc pv κ) (v : Lc.V) : ‖κ v (Lc.ϖ v)‖ < 1 := by
  have h1 := (mem_localIntegers_iff_norm_le_one hL v _).1 (Lc.mem v).1
  have h2 : ¬ ‖κ v ((Lc.ϖ v)⁻¹).val‖ ≤ 1 := fun h => (Lc.mem v).2 ((mem_localIntegers_iff_norm_le_one hL v _).2 h)
  have h3 : ‖κ v (Lc.ϖ v)‖ * ‖κ v ((Lc.ϖ v)⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · rw [h, one_mul] at h3; exact absurd h3.le h2

theorem alg_mem (v : Lc.V) (y : ℤ_[l]) : algebraMap ℚ_[l] (Lc.K v) (y : ℚ_[l]) ∈ Lc.Ov v := by
  rw [Lc.int]
  intro i
  have h1 := (Lc.int v 1).1 (Lc.Ov v).one_mem i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ (PadicInt.norm_le_one y) (norm_nonneg _) h1

theorem zeta_norm (hL : IsLoc Lc pv κ) (v : Lc.V) (ζ : ℤ_[l]ˣ) :
    ‖κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ : ℤ_[l]) : ℚ_[l]))‖ = 1 := by
  have hne : algebraMap ℚ_[l] (Lc.K v) ((ζ : ℤ_[l]) : ℚ_[l]) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap ℚ_[l] (Lc.K v)).injective]
    rw [PadicInt.coe_eq_zero]; exact ζ.ne_zero
  refine norm_unit hL v (Units.mk0 _ hne) (alg_mem v _) ?_
  have : ((Units.mk0 _ hne)⁻¹ : (Lc.K v)ˣ).val = algebraMap ℚ_[l] (Lc.K v) (((ζ⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← map_inv₀]
    congr 1
    have h : ((ζ : ℤ_[l]) : ℚ_[l]) * (((ζ⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = 1 := by
      rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
    exact inv_eq_of_mul_eq_one_right h
  rw [this]; exact alg_mem v _

theorem unif_le (hL : IsLoc Lc pv κ) (v : Lc.V) : ‖(SymplecticTransfer.unif (pv v) : Fv L (pv v))‖ ≤ ‖κ v (Lc.ϖ v)‖ := by
  obtain ⟨k, u, hu1, hu2, hx⟩ := Lc.fac v (Units.map (κ v).symm.toRingHom.toMonoidHom (SymplecticTransfer.unif (pv v)))
  have h1 : ‖(SymplecticTransfer.unif (pv v) : Fv L (pv v))‖ = ‖κ v (Lc.ϖ v)‖ ^ k := by
    have := congrArg (fun x : (Lc.K v)ˣ => ‖κ v x‖) hx
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.apply_symm_apply,
      Units.val_mul, map_mul, norm_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, norm_zpow] at this
    rw [norm_unit hL v u hu1 hu2, mul_one] at this
    rw [← this]
    congr 2
    exact ((κ v).apply_symm_apply _).symm
  have ha1 := norm_pi_lt hL v
  have ha0 : 0 < ‖κ v (Lc.ϖ v)‖ := norm_pos_iff.2 (by simp)
  have hq : ‖(SymplecticTransfer.unif (pv v) : Fv L (pv v))‖ < 1 := by
    rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ _)
  rw [h1] at hq ⊢
  have hk : 0 < k := (zpow_lt_one_iff_right_of_lt_one₀ ha0 ha1).1 hq
  calc ‖κ v (Lc.ϖ v)‖ ^ k ≤ ‖κ v (Lc.ϖ v)‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ ha0 ha1.le hk
    _ = _ := zpow_one _

theorem conv (hL : IsLoc Lc pv κ) (v : Lc.V) (y : Lc.K v) (k e : ℕ) (hke : k ≤ e)
    (h : ‖κ v y‖ ≤ ‖(SymplecticTransfer.unif (pv v) : Fv L (pv v))‖ ^ e) : y * (((Lc.ϖ v)⁻¹ ^ k : (Lc.K v)ˣ) : Lc.K v) ∈ Lc.Ov v := by
  rw [mem_localIntegers_iff_norm_le_one hL, map_mul, norm_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, Units.val_inv_eq_inv_val, map_inv₀, norm_inv]
  have ha1 := norm_pi_lt hL v
  have ha0 : 0 < ‖κ v (Lc.ϖ v)‖ := norm_pos_iff.2 (by simp)
  have h2 : ‖κ v y‖ ≤ ‖κ v (Lc.ϖ v)‖ ^ k :=
    h.trans ((pow_le_pow_left₀ (norm_nonneg _) (unif_le hL v) e).trans (pow_le_pow_of_le_one ha0.le ha1.le hke))
  rw [inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (pow_pos ha0 k)).2 h2

end UniformizerNormComparison
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarLimitValues
variable {L : Fld} [NumberField L] [IsCMField L]
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

def localUnitValue (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (γ : Lˣ) (v : Lc.V) : (Lc.K v)ˣ :=
  Units.map (κ v).symm.toRingHom.toMonoidHom (Units.map (algebraMap L (Fv L (pv v))).toMonoidHom γ)
def conjLocalUnitValue (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (γ : Lˣ) (v : Lc.V) : (Lc.K v)ˣ :=
  Units.map ((κ v).symm.toRingHom.comp (UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)))).toMonoidHom
    (Units.map (algebraMap L (Fv L (cP (pv v)))).toMonoidHom γ⁻¹)
def doubledLocalUnitValue (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (γ : Lˣ) (v : Lc.dbl.V) : (Lc.dbl.K v)ˣ :=
  if v.2 then conjLocalUnitValue κ γ v.1 else localUnitValue κ γ v.1

theorem jG_ratGL_scalar [Rank] (hG : T.GlobEx) (hL : IsLoc Lc pv κ) (𝒢 : Glob Lc pv κ) (γ : Lˣ) (v : Lc.dbl.V) :
    𝒢.jG (rationalToAdelicGL₅ L Rank.r (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) γ)) v =
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (doubledLocalUnitValue κ γ v) := by
  obtain ⟨-, h⟩ := hG L l O E Lc pv κ hL
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := h 𝒢
  obtain ⟨v, b⟩ := v
  ext i j
  cases b
  · rw [h9, ScalarLevelComponents.cmp_rat, ScalarLevelComponents.sc_val, ScalarLevelComponents.sc_val]
    simp only [doubledLocalUnitValue, localUnitValue, Bool.false_eq_true, if_false]
    split_ifs <;> simp
  · apply (κ v).injective
    rw [h10, ← map_inv, ← map_inv, ScalarLevelComponents.cmp_rat, ScalarLevelComponents.sc_val, ScalarLevelComponents.sc_val]
    simp only [doubledLocalUnitValue, conjLocalUnitValue, if_true, Fin.rev_inj]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, Ne.symm hij]

theorem unif_pow_lt (w : Pl L) {e : ℕ} (he : 0 < e) : ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ e < 1 :=
  pow_lt_one₀ (norm_nonneg _) (by rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)) he.ne'

theorem norm_eq_one {w : Pl L} {y X : Fv L w} (hX : ‖X‖ = 1) (h : ‖y * X⁻¹ - 1‖ < 1) : ‖y‖ = 1 := by
  have hX0 : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hX; exact zero_ne_one hX
  have h1 := ScalarLevelComponents.n_one (ScalarLevelComponents.v_one_of ((ScalarLevelComponents.n_lt _).1 h))
  have : y = (y * X⁻¹) * X := by field_simp
  rw [this, norm_mul, h1, hX, one_mul]

def doubledLimitPoint (ζ : Lc.V → ℤ_[l]ˣ) (v : Lc.dbl.V) : (Lc.dbl.K v)ˣ :=
  if v.2 then 1 else Units.map (algebraMap ℚ_[l] (Lc.K v.1)).toMonoidHom (Units.map (PadicInt.Coe.ringHom).toMonoidHom (ζ v.1))

theorem val_doubledLimitPoint (ζ : Lc.V → ℤ_[l]ˣ) (v : Lc.V) :
    (doubledLimitPoint ζ (v, false)).val = algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l]) ∧ doubledLimitPoint ζ (v, true) = 1 := by
  constructor
  · simp [doubledLimitPoint]
    try rfl
  · simp [doubledLimitPoint]

theorem valD_sub_limZ_mul_inv_pow_mem (hL : IsLoc Lc pv κ) (ζ : Lc.V → ℤ_[l]ˣ) (γ : Lˣ) (e : ℕ) (he : 0 < e)
    (hf : ∀ v, ‖algebraMap L (Fv L (pv v)) γ * (κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])))⁻¹ - 1‖ ≤
      ‖(SymplecticTransfer.unif (pv v) : Fv L (pv v))‖ ^ e)
    (ht : ∀ v, ‖algebraMap L (Fv L (cP (pv v))) γ - 1‖ ≤ ‖(SymplecticTransfer.unif (cP (pv v)) : Fv L (cP (pv v)))‖ ^ e) (v : Lc.dbl.V) :
    ((doubledLocalUnitValue κ γ v : Lc.K v.1) ∈ Lc.Ov v.1 ∧ (((doubledLocalUnitValue κ γ v)⁻¹ : (Lc.K v.1)ˣ) : Lc.K v.1) ∈ Lc.Ov v.1) ∧
    ∀ k ≤ e, ((doubledLocalUnitValue κ γ v : Lc.K v.1) - (doubledLimitPoint ζ v : Lc.K v.1)) * (((Lc.ϖ v.1)⁻¹ ^ k : (Lc.K v.1)ˣ) : Lc.K v.1) ∈ Lc.Ov v.1 := by
  obtain ⟨v, b⟩ := v
  cases b
  · have kF : κ v (localUnitValue κ γ v : Lc.K v) = algebraMap L (Fv L (pv v)) γ := by simp [localUnitValue]
    have hX := UniformizerNormComparison.zeta_norm hL v (ζ v)
    have ha := norm_eq_one hX ((hf v).trans_lt (unif_pow_lt _ he))
    have kI : κ v (((localUnitValue κ γ v)⁻¹ : (Lc.K v)ˣ) : Lc.K v) = (algebraMap L (Fv L (pv v)) γ)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, kF]
    simp only [doubledLocalUnitValue, Bool.false_eq_true, if_false]
    refine ⟨⟨(UniformizerNormComparison.mem_localIntegers_iff_norm_le_one hL v _).2 (by rw [kF, ha]), (UniformizerNormComparison.mem_localIntegers_iff_norm_le_one hL v _).2 (by rw [kI, norm_inv, ha, inv_one])⟩,
      fun k hk => UniformizerNormComparison.conv hL v _ k e hk ?_⟩
    rw [(val_doubledLimitPoint ζ v).1, map_sub, kF]
    have hX0 : κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hX; exact zero_ne_one hX
    have : algebraMap L (Fv L (pv v)) γ - κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])) =
        (algebraMap L (Fv L (pv v)) γ * (κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])))⁻¹ - 1) *
          κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])) := by field_simp
    rw [this, norm_mul, hX, mul_one]; exact hf v
  · have kT : κ v (conjLocalUnitValue κ γ v : Lc.K v) = UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((algebraMap L (Fv L (cP (pv v))) γ)⁻¹) := by
      simp [conjLocalUnitValue]
    have ha := norm_eq_one (X := 1) (norm_one : ‖(1 : Fv L (cP (pv v)))‖ = 1) (by rw [inv_one, mul_one]; exact (ht v).trans_lt (unif_pow_lt _ he))
    have ha0 : algebraMap L (Fv L (cP (pv v))) γ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at ha; exact zero_ne_one ha
    have kI : κ v (((conjLocalUnitValue κ γ v)⁻¹ : (Lc.K v)ˣ) : Lc.K v) = (UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((algebraMap L (Fv L (cP (pv v))) γ)⁻¹))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, kT]
    simp only [doubledLocalUnitValue, if_true]
    refine ⟨⟨(UniformizerNormComparison.mem_localIntegers_iff_norm_le_one hL v _).2 (by rw [kT, UnitaryLift.norm_cL, norm_inv, ha, inv_one]),
      (UniformizerNormComparison.mem_localIntegers_iff_norm_le_one hL v _).2 (by rw [kI, norm_inv, UnitaryLift.norm_cL, norm_inv, ha, inv_one, inv_one])⟩,
      fun k hk => UniformizerNormComparison.conv hL v _ k e hk ?_⟩
    rw [(val_doubledLimitPoint ζ v).2, Units.val_one, map_sub, kT, map_one, ← map_one (UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v))), ← map_sub, UnitaryLift.norm_cL]
    have : (algebraMap L (Fv L (cP (pv v))) γ)⁻¹ - 1 = -((algebraMap L (Fv L (cP (pv v))) γ - 1) * (algebraMap L (Fv L (cP (pv v))) γ)⁻¹) := by
      field_simp; ring
    rw [this, norm_neg, norm_mul, norm_inv, ha, inv_one, mul_one]
    refine (ht v).trans (le_of_eq ?_)
    rw [SymplecticTransfer.norm_unif, SymplecticTransfer.norm_unif, UnitaryLift.residueCard_conjPlace₅]

end ScalarLimitValues
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarLevelMembership
variable {L : Fld} [NumberField L] [IsCMField L]

theorem tk_self_eq_scalar_unif (w : Pl L) (m : ℕ) : UnitaryTraceFormula.tk w m m = Matrix.GeneralLinearGroup.scalar (Fin m) (SymplecticTransfer.unif w) := by
  ext i j
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.diagonal_apply, Matrix.scalar_apply]

variable {m l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m}
  {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}

theorem lev_mem (hd : GeneralLinearGlobalData 𝒬 Jl ix) (S T : Finset (Pl L)) (hJ : IsHyperspecialOutsideLevel l Jl S) (hST : S ⊆ T) (n : ℕ) (i : 𝒬.I n) (w : Pl L)
    (hix : ix n i = (w, m, true)) (hwT : w ∉ T) (γ : Lˣ)
    (hw : ‖algebraMap L (Fv L w) γ‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖)
    (hout : ∀ u ∉ T, u ≠ w → ‖algebraMap L (Fv L u) γ‖ = 1)
    (hT : ∀ u ∈ T, u ∉ UnitaryTraceFormula.ovP L l →
      Matrix.GeneralLinearGroup.scalar (Fin m) (Units.map (algebraMap L (Fv L u)).toMonoidHom γ) ∈ Jl u)
    (hQ : ∀ a, Valued.v (algebraMap L (Fv L (Λ.w n a)) γ - 1) < 1) :
    rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ) * (([i].map fun i => localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹)).prod *
      (𝒬.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i ^ (0 : Fin q → ℤ) i * Λ.u n i ^ (0 : Fin q → ℤ) i) Finset.univ))⁻¹ ∈
      (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
  have hj : (fun i => (TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i ^ (0 : Fin q → ℤ) i * Λ.u n i ^ (0 : Fin q → ℤ) i) Finset.univ : TameTaylorWilesSystems.Gv (Λ.w n i) m)) = 1 := by
    funext a
    ext x y
    simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply, Matrix.one_apply]
  have h1 : (ix n i).1 = w := by rw [hix]
  have h2 : (ix n i).2.2 = true := by rw [hix]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hj, map_one, h2, if_true]
  have key : ∀ w' (e : w' = w), localToAdelicGL w' (UnitaryTraceFormula.tk w' m m) = localToAdelicGL w (UnitaryTraceFormula.tk w m m) := by rintro w' rfl; rfl
  rw [key _ h1]
  refine ⟨?_, ?_⟩
  · rw [hd.K]
    show _ ∈ prodGL _
    simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro u
    split_ifs with hu
    · exact Subgroup.mem_top _
    rw [map_mul, map_inv, ScalarLevelComponents.cmp_rat]
    by_cases huw : u = w
    · subst huw
      rw [ScalarLevelComponents.cmp_loc_self, tk_self_eq_scalar_unif, ← map_inv, ← map_mul]
      have hK : Jl u = SymplecticTransfer.IntegralGLSubgroup u (Fin m) := by have := (hd.ops n i).2.1; rwa [hix] at this
      rw [hK]
      refine ScalarLevelComponents.sc_integralGLSubgroup m _ ?_
      have h0 : (SymplecticTransfer.unif u : Fv L u) ≠ 0 := (SymplecticTransfer.unif u).ne_zero
      simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
      erw [hw]
      exact mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)
    · rw [ScalarLevelComponents.cmp_loc_ne huw, inv_one, mul_one]
      by_cases huT : u ∈ T
      · exact hT u huT hu
      · rw [hJ.off u (fun h => huT (hST h))]
        exact ScalarLevelComponents.sc_integralGLSubgroup m _ (by simpa using hout u huT huw)
  · show _ ∈ (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)).comap (𝒬.D n).p
    rw [Subgroup.mem_comap]
    intro a _
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hd.proj, hd.proj, ScalarLevelComponents.cmp_rat]
    have hne : Λ.w n a ≠ w := by have := (hd.ops n i).2.2.1 a; rw [hix] at this; exact fun h => this h.symm
    rw [ScalarLevelComponents.cmp_loc_ne hne, inv_one, mul_one]
    exact ScalarLevelComponents.scalar_mem_iwahoriPowerSubgroup m _ _ (by simpa using hQ a)

end ScalarLevelMembership
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ApproximationTargets
variable {L : Fld} [NumberField L] [IsCMField L]
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L}

def limitPointLocalUnit (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (ζ : Lc.V → ℤ_[l]ˣ) (v : Lc.V) : (Fv L (pv v))ˣ :=
  Units.map (κ v).toRingHom.toMonoidHom (ScalarLimitValues.doubledLimitPoint ζ (v, false))

def approximationTarget (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (ζ : Lc.V → ℤ_[l]ˣ) (u : Pl L) : (Fv L u)ˣ :=
  if h : ∃ v, pv v = u then h.choose_spec ▸ limitPointLocalUnit κ ζ h.choose else 1

theorem approximationTarget_pv_eq_tgtZ (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (ζ : Lc.V → ℤ_[l]ˣ) (hinj : Function.Injective pv) (v : Lc.V) :
    approximationTarget κ ζ (pv v) = limitPointLocalUnit κ ζ v := by
  have h : ∃ v', pv v' = pv v := ⟨v, rfl⟩
  rw [approximationTarget, dif_pos h]
  have key : ∀ v' (hs : pv v' = pv v), (hs ▸ limitPointLocalUnit κ ζ v' : (Fv L (pv v))ˣ) = limitPointLocalUnit κ ζ v := by
    intro v' hs; obtain rfl := hinj hs; rfl
  exact key _ h.choose_spec

theorem approximationTarget_off (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (ζ : Lc.V → ℤ_[l]ˣ) (u : Pl L) (hu : ∀ v, pv v ≠ u) :
    approximationTarget κ ζ u = 1 := by
  rw [approximationTarget, dif_neg (fun ⟨v, hv⟩ => hu v hv)]

theorem val_inv_limitPointLocalUnit (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (ζ : Lc.V → ℤ_[l]ˣ) (v : Lc.V) :
    (((limitPointLocalUnit κ ζ v)⁻¹ : (Fv L (pv v))ˣ) : Fv L (pv v)) = (κ v (algebraMap ℚ_[l] (Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])))⁻¹ := by
  rw [Units.val_inv_eq_inv_val, limitPointLocalUnit, Units.coe_map, ← (ScalarLimitValues.val_doubledLimitPoint ζ v).1]
  rfl

theorem exists_n [Rank] {E : Cf l} {q : ℕ} {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)] (F : UnitaryHeckeFrame l E L q U) (hF : F.Ok)
    (E₀ : Fld) (hE₀ : UnitarySimilitudeShimura.Base L E₀) (hPE : T.PrincipalSplitPrimeExists) (hRF : T.RayClassFieldExists) (ζ : F.Lc.V → ℤ_[l]ˣ) (n : ℕ) :
    ∃ (γ : Lˣ) (i : F.𝒬₂.I n), (F.ix₂ n i).2.1 = Rank.r ∧
      rationalToAdelicGL₅ L Rank.r (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) γ) * (([i].map fun i => localToAdelicGL (F.ix₂ n i).1
        (if (F.ix₂ n i).2.2 then UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r else (UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r)⁻¹)).prod *
        (F.𝒬₂.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (F.Λ₂.π n i ^ (0 : Fin (q + q) → ℤ) i * F.Λ₂.u n i ^ (0 : Fin (q + q) → ℤ) i)
          Finset.univ))⁻¹ ∈ (F.𝒬₂.D n).lev (IwahoriPowerSubgroupPi (F.Λ₂.w n) Rank.r (l ^ n)) ∧
      (∀ v, ‖algebraMap L (Fv L (F.pv v)) γ * (F.κ v (algebraMap ℚ_[l] (F.Lc.K v) ((ζ v : ℤ_[l]) : ℚ_[l])))⁻¹ - 1‖ ≤
        ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ (n + 1)) ∧
      (∀ v, ‖algebraMap L (Fv L (cP (F.pv v))) γ - 1‖ ≤ ‖(SymplecticTransfer.unif (cP (F.pv v)) : Fv L (cP (F.pv v)))‖ ^ (n + 1)) := by
  have hL := hF.loc
  have hgood := hF.lev.good
  choose dJ hdJ using fun u => ScalarLevelComponents.open_principalCongruenceSubgroupGL (F.J u) (hgood.lev.1 u).1
  set T : Finset (Pl L) := F.S ∪ Finset.univ.image (F.Λ₂.w n) with hT
  obtain ⟨w, γ, hwT, -, -, hcw, -, hP1, hP2⟩ :=
    (hPE hRF L E₀ hE₀).2 T ∅ (fun u => n + 1 + dJ u) (approximationTarget F.κ ζ)
  have hST : F.S ⊆ T := Finset.subset_union_left
  have hovS : ∀ u ∈ UnitaryTraceFormula.ovP L l, u ∈ T := fun u hu => hST (hgood.ell u hu)
  have hpv : ∀ v, F.pv v ∈ UnitaryTraceFormula.ovP L l := fun v => (hL.mem _).2 ⟨v, Or.inl rfl⟩
  have hcpv : ∀ v, cP (F.pv v) ∈ UnitaryTraceFormula.ovP L l := fun v => (hL.mem _).2 ⟨v, Or.inr rfl⟩
  have hx1 : ∀ u ∉ UnitaryTraceFormula.ovP L l, approximationTarget F.κ ζ u = 1 := fun u hu => approximationTarget_off _ _ u (fun v h => hu (h ▸ hpv v))
  have hle : ∀ u, ‖(SymplecticTransfer.unif u : Fv L u)‖ ^ (n + 1 + dJ u) ≤ ‖(SymplecticTransfer.unif u : Fv L u)‖ ^ (n + 1) := fun u =>
    pow_le_pow_of_le_one (norm_nonneg _) (by rw [SymplecticTransfer.norm_unif]; exact (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ u)).le)
      (by omega)
  have hnear : ∀ u ∈ T, u ∉ UnitaryTraceFormula.ovP L l → ‖algebraMap L (Fv L u) γ - 1‖ ≤ ‖(SymplecticTransfer.unif u : Fv L u)‖ ^ (n + 1 + dJ u) := by
    intro u hu hu'
    have := hP1 u hu
    rwa [hx1 u hu', inv_one, Units.val_one, mul_one] at this
  have hwS : w ∉ F.S := fun h => hwT (hST h)
  have hwQ : ∀ a, w ≠ F.Λ₂.w n a := fun a h =>
    hwT (by rw [h, hT]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  obtain ⟨i, hi⟩ := hF.all₂ n w Rank.r true hwS hcw hwQ le_rfl
  refine ⟨γ, i, by rw [hi], ?_, ?_, ?_⟩
  · refine ScalarLevelMembership.lev_mem hF.generalLinearData F.S T hgood hST n i w hi hwT γ ?_ ?_ ?_ ?_
    · have := hP2 w hwT; rwa [Finsupp.single_eq_same, zpow_one] at this
    · intro u hu huw; have := hP2 u hu; rwa [Finsupp.single_apply, if_neg (fun h => huw h.symm), zpow_zero] at this
    · intro u hu hu'
      refine hdJ u (SymplecticTransfer.principalCongruenceSubgroupGL_anti (show dJ u ≤ n + 1 + dJ u by omega) (ScalarLevelComponents.scalar_mem_principalCongruenceSubgroupGL _ _ (by omega) _ ?_))
      simpa [SymplecticTransfer.norm_unif] using hnear u hu hu'
    · intro a
      have ha : F.Λ₂.w n a ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      exact (ScalarLevelComponents.n_lt _).1 ((hnear _ ha (hF.generalLinearData.off n a).1).trans_lt (ScalarLimitValues.unif_pow_lt _ (by omega)))
  · intro v
    have := hP1 (F.pv v) (hovS _ (hpv v))
    rw [approximationTarget_pv_eq_tgtZ F.κ ζ hL.inj, val_inv_limitPointLocalUnit] at this
    exact this.trans (hle _)
  · intro v
    have := hP1 (cP (F.pv v)) (hovS _ (hcpv v))
    rw [approximationTarget_off F.κ ζ _ (fun v' h => hL.sep v v' h.symm), inv_one, Units.val_one, mul_one] at this
    exact this.trans (hle _)

end ApproximationTargets
end Classicality
end
end
