import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
section

noncomputable section
namespace ChangeOfWeight
namespace AnchoredKilling

theorem upKill (U : Ultrafilter ℕ) {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type}
    [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] (f : ∀ n, H n)
    (h : ∀ᶠ n in (U : Filter ℕ), ∀ v : X n, f n • v = 0) (y : UPr U H X) : f • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show ∀ᶠ n in (U : Filter ℕ), (f • x) n = 0
    filter_upwards [h] with n hn
    exact hn (x n)

theorem locKill {R : Type} [CommRing R] (S : Submonoid R) {M : Type} [AddCommGroup M] [Module R M]
    (f : R) (h : ∀ m : M, f • m = 0) (y : LocalizedModule S M) :
    algebraMap R (Localization S) f • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h m s => rw [algebraMap_smul, LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk]

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem klKill (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ y : 𝔇.FiniteSlopeCohomology n t u (Pk.finiteQuotientModule M W) j, f n • y = 0)
    (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) : f • x = 0 :=
  Subtype.ext (funext fun W => upKill U f (h W) (x.1 W))

theorem kl0Kill (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ y : (𝔇.D n (Pk.finiteQuotientModule M W)).H j, f n • y = 0)
    (x : Pk.PlainCohomologyLimit 𝔇 M j) : f • x = 0 :=
  Subtype.ext (funext fun W => upKill U f (h W) (x.1 W))

theorem localized_limit_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ m : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, f • m = 0)
    (y : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j)) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h m s => rw [algebraMap_smul, LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk]

theorem localized_plainLimit_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ m : Pk.PlainCohomologyLimit 𝔇 M j, f • m = 0)
    (y : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j)) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h m s => rw [algebraMap_smul, LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk]

theorem anchored_smul_eq_zero_of_eventually (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
    (hA : IsAnchoredToCones 𝔇 t u p 𝒦 ∨ IsAnchoredToPlainComplexes 𝔇 p 𝒦) (M : ProfiniteCoefficientModule A Δ) (f : ∀ n, 𝔇.H n)
    (h : ∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (𝔇.D n (Pk.finiteQuotientModule M W)).X j), f n • v = 0)
    (j : ℕ) (v : 𝒦.K j M) : algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0 := by
  rcases hA with hA | hA
  · obtain ⟨e⟩ := hA M j
    have hk : ∀ m : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, f • m = 0 := klKill 𝔇 t u M j f fun W => by
      filter_upwards [h W] with n hn
      exact fun y => smul_cohomology_eq_zero_of_smul_cochain_eq_zero _ _ (killCone _ _ _ hn) j y
    apply e.injective
    rw [map_smul, map_zero]
    exact localized_limit_smul_eq_zero 𝔇 t u p M j f hk (e v)
  · obtain ⟨e⟩ := hA M j
    have hk : ∀ m : Pk.PlainCohomologyLimit 𝔇 M j, f • m = 0 := kl0Kill 𝔇 M j f fun W => by
      filter_upwards [h W] with n hn
      exact fun y => smul_cohomology_eq_zero_of_smul_cochain_eq_zero _ _ hn j y
    apply e.injective
    rw [map_smul, map_zero]
    exact localized_plainLimit_smul_eq_zero 𝔇 p M j f hk (e v)

theorem anchored_hecke_sub_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
    (hA : IsAnchoredToCones 𝔇 t u p 𝒦) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (v : 𝒦.K j M) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.ut n t - 𝔇.s n u) • v = 0 := by
  obtain ⟨e⟩ := hA M j
  have hk : ∀ m : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, (fun n => 𝔇.ut n t - 𝔇.s n u) • m = 0 :=
    klKill 𝔇 t u M j _ fun W => Filter.Eventually.of_forall fun n y =>
      coneSelf _ (𝔇.phi n t u (Pk.finiteQuotientModule M W)) (𝔇.ut n t - 𝔇.s n u) (fun j v => rfl) j y
  apply e.injective
  rw [map_smul, map_zero]
  exact localized_limit_smul_eq_zero 𝔇 t u p M j _ hk (e v)
end
end AnchoredKilling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem anchored_killing_holds : ChangeOfWeight.T.AnchoredAnnihilation := by
  intro A _ Δ _ Tp _ U 𝔇 p _ t u 𝒦 hA
  refine ⟨fun M f h j v => AnchoredKilling.anchored_smul_eq_zero_of_eventually 𝔇 t u p 𝒦 hA M f h j v, fun x M hx j v => ?_, fun hA' M j v => ?_⟩
  · have e : 𝔇.alg p x = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) := rfl
    rw [e]
    refine AnchoredKilling.anchored_smul_eq_zero_of_eventually 𝔇 t u p 𝒦 hA M _ (fun W => ?_) j v
    obtain ⟨k, hk⟩ := 𝔇.nil (Pk.finiteQuotientModule M W)
    filter_upwards [𝔇.lim.eventually (Filter.eventually_ge_atTop k)] with n hn
    intro i w
    have hI : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A (Pk.finiteQuotientModule M W).X) = ⊥ :=
      eq_bot_iff.2 ((Submodule.smul_mono_left (Ideal.pow_le_pow_right hn)).trans hk.le)
    have hsm : FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) x = FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      show x • z = (0 : A) • z
      rw [zero_smul]
      revert z
      show ∀ z : M.X ⧸ W.1, x • z = 0
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H z0 => rw [← Submodule.Quotient.mk_smul, hx, Submodule.Quotient.mk_zero]
    calc 𝔇.s n x • w = (𝔇.map n (FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) x)).f i w := (𝔇.map_smul n _ x i w hI).symm
      _ = (𝔇.map n (FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) 0)).f i w := by rw [hsm]
      _ = 𝔇.s n 0 • w := 𝔇.map_smul n _ 0 i w hI
      _ = 0 := by rw [map_zero, zero_smul]
  · have e : 𝔇.utT p t - 𝔇.alg p u =
        algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.ut n t - 𝔇.s n u) := by
      rw [show (fun n => 𝔇.ut n t - 𝔇.s n u) = (fun n => 𝔇.ut n t) - (fun n => 𝔇.s n u) from rfl,
        map_sub]
      rfl
    rw [e, pow_two, mul_smul, AnchoredKilling.anchored_hecke_sub_smul_eq_zero 𝔇 t u p 𝒦 hA' M j v, smul_zero]

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace UltraproductUnitAction
open Classicality

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [One σ] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)) (M : FiniteCoefficientModule A P.Δ)

theorem rep_one_mem (h1 : (P.t 1 : 𝒢) = 1) : ∀ x ∈ P.rep 1, (x : 𝒢) ∈ P.K := fun x hx => by
  obtain ⟨k, hk, k', hk', e⟩ := P.dc 1 x hx
  rw [e, h1, mul_one]; exact mul_mem hk hk'

theorem indU_one_apply (h1 : (P.t 1 : 𝒢) = 1) (f : IndS P F M) : indU P F M 1 f = f := by
  obtain ⟨x₀, ⟨hx₀, -⟩, hu⟩ := P.uniq 1 1 (one_mem _)
  have hs : P.rep 1 = {x₀} := by
    ext x; constructor
    · intro hx
      refine Finset.mem_singleton.2 (hu x ⟨hx, ?_⟩)
      rw [one_mul, h1, mul_one]; exact inv_mem (rep_one_mem P h1 x hx)
    · intro hx; rw [Finset.mem_singleton.1 hx]; exact hx₀
  have hk := rep_one_mem P h1 x₀ hx₀
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P.rep 1, fm F (M.act x) (f.1 (g * x)) = f.1 g
  rw [hs, Finset.sum_singleton]
  exact f.2 _ hk g
end

section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}

theorem heckeU_one_smul (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (h1 : (P.t 1 : 𝒢) = 1) (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ)
    (v : (𝔇.D n a).X j) : 𝔇.ut n 1 • v = v := by
  obtain ⟨w, rfl⟩ := (ε n a j).surjective v
  rw [hP.ut, ← hP.lin]
  congr 1
  refine Subtype.ext (funext fun y => ?_)
  show (MvPolynomial.X 1 : MvPolynomial Tp (R n)) • (w.1 y) = w.1 y
  show indA P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) (MvPolynomial.X 1) (w.1 y) = w.1 y
  rw [indA_X]
  exact indU_one_apply P _ _ h1 _
end
end UltraproductUnitAction

theorem heckeOne_identity_holds : ChangeOfWeight.T.HeckeOperatorOne := by
  intro A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e 𝔇 φ ε hP h1 n a j v _
  exact UltraproductUnitAction.heckeU_one_smul hP h1 n a j v

theorem heckeOne_sub_one_smul_eq_zero {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (hp : p.Prime) (t : Tp) (u : A) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
    (hK : IsAnchoredToCones 𝔇 t u p 𝒦 ∨ IsAnchoredToPlainComplexes 𝔇 p 𝒦)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n 1 • v = v) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (v : 𝒦.K j M) :
    (𝔇.utT p 1 - 1) • v = 0 := by
  have := (anchored_killing_holds A Δ Tp U 𝔇 p hp t u 𝒦 hK).1 M (fun n => 𝔇.ut n 1 - 1)
    (fun W => Filter.Eventually.of_forall fun n j v => by rw [sub_smul, h, one_smul, sub_self]) j v
  have e : (fun n => 𝔇.ut n 1 - 1 : ∀ n, 𝔇.H n) = (fun n => 𝔇.ut n 1) - 1 := rfl
  rw [e, map_sub, map_one] at this
  exact this

theorem heckeOne_sub_one_smul_patched {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : Classicality.PrimeToPFunctor A Γ U R} {P : Classicality.HeckeMonoidDatum Γ 𝒢 Tp}
    {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
    {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (Classicality.cyC 𝒜 ℬ (Classicality.indRep P (𝒳.F n) (Classicality.restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}
    (hP : Classicality.IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (h1 : (P.t 1 : 𝒢) = 1) (p : ℕ) (hp : p.Prime) (t : Tp) (u : A)
    (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (hK : IsAnchoredToCones 𝔇 t u p 𝒦 ∨ IsAnchoredToPlainComplexes 𝔇 p 𝒦) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (v : 𝒦.K j M) :
    (𝔇.utT p 1 - 1) • v = 0 :=
  heckeOne_sub_one_smul_eq_zero 𝔇 p hp t u 𝒦 hK (UltraproductUnitAction.heckeU_one_smul hP h1) M j v

end ChangeOfWeight

end
end
