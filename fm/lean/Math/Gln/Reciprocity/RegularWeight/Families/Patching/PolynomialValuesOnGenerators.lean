import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.MultiplicityOneProduct
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Families.Patching.ChainMapCohomology
import Mathlib.RingTheory.Filtration
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Index
section

namespace ChangeOfWeight.PolynomialValuesGeneration
open PolynomialEvaluationFiniteness SpanAnnihilation

theorem ev_sub_sum {A B V : Type} [CommRing A] [CommRing B] (σ : A →+* B) (ev : MvPolynomial V A →+* B)
    (hev : ∀ r, ev (MvPolynomial.C r) = σ r) (g : MvPolynomial V A) {κ : Type} (s0 : Finset κ)
    (c : κ → A) (y : κ → MvPolynomial V A) :
    ev (g - ∑ k ∈ s0, MvPolynomial.C (c k) * y k) = ev g - ∑ k ∈ s0, σ (c k) * ev (y k) := by
  simp only [map_sub, map_sum, map_mul, hev]

theorem mul_smul_eq_sum_of_smul_eq_zero {A B L : Type} [CommRing A] [CommRing B] (σ : A →+* B) [AddCommMonoid L] [Module B L]
    (π a : B) {κ : Type} (s0 : Finset κ) (c : κ → A) (e : κ → B) (w : L)
    (h : (π * (a - ∑ k ∈ s0, σ (c k) * e k)) • w = 0) :
    (π * a) • w = ∑ k ∈ s0, σ (c k) • (π * e k) • w := by
  letI := Module.addCommMonoidToAddCommGroup B (M := L)
  rw [mul_sub, sub_smul, sub_eq_zero, Finset.mul_sum, Finset.sum_smul] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_smul, ← mul_assoc, mul_comm π, mul_assoc]

variable {A : Type} [CommRing A] [IsNoetherianRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

abbrev GeneratorIndex₂ (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) : Type := Σ (i : ι) (j : Fin D), ↥(sq i j)

theorem fin_gen (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (hspan : ∀ i j, j < D → ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j → A,
      π • x = ∑ y ∈ sq i j, (RingHom.pi 𝔇.s) (coef y) • y) {V : Type}
    (ev : MvPolynomial V A →+* ∀ n, 𝔇.H n) (hev : ∀ r, ev (MvPolynomial.C r) = RingHom.pi 𝔇.s r) :
    ∃ s0 : Finset (MvPolynomial V A), ∀ g, ∃ coef : MvPolynomial V A → A,
      ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, (π * ev (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) •
        (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) = 0 := by
  have hsp : ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val → A,
      π • x = ∑ y ∈ sq γ.1 γ.2.1, (RingHom.pi 𝔇.s) (coef y) • y := fun γ x => hspan γ.1 γ.2.1 γ.2.1.2 x
  exact @fin_ev A (∀ n, 𝔇.H n) V _ _ _ (RingHom.pi 𝔇.s) (GeneratorIndex₂ 𝔇 t u M D sq) _ (fun γ => Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val)
    (fun γ => Module.addCommMonoidToAddCommGroup (∀ n, 𝔇.H n)) (fun γ => inferInstance)
    (fun γ => sq γ.1 γ.2.1) π hsp ev hev (fun γ => γ.2.2.1)

theorem part2 (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (hD : 𝔇.TopDegree + 2 ≤ D) (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (hspan : ∀ i j, j < D → ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j → A,
      π • x = ∑ y ∈ sq i j, (RingHom.pi 𝔇.s) (coef y) • y) {V : Type}
    (ev : MvPolynomial V A →+* ∀ n, 𝔇.H n) (hev : ∀ r, ev (MvPolynomial.C r) = RingHom.pi 𝔇.s r) :
    ∃ s0 : Finset (MvPolynomial V A), ∀ g, ∃ coef : MvPolynomial V A → A,
      ∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j), (π * π * ev (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) • x = 0 := by
  obtain ⟨s0, hs0⟩ := fin_gen 𝔇 t u M D sq π hspan ev hev
  refine ⟨s0, fun g => ?_⟩
  obtain ⟨coef, hc⟩ := hs0 g
  refine ⟨coef, ?_⟩
  have hh : ∀ i j, j < D → ∀ y ∈ sq i j,
      (π * ev (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) • y = 0 := by
    intro i j hj
    obtain ⟨jj, rfl⟩ : ∃ jj : Fin D, jj.val = j := ⟨⟨j, hj⟩, rfl⟩
    intro y hy
    have h' := hc ⟨i, jj, ⟨y, hy⟩⟩
    dsimp only at h'
    exact h'
  exact kill_all 𝔇 t u M D hD sq π hspan _ hh

end ChangeOfWeight.PolynomialValuesGeneration
end
section

namespace ChangeOfWeight.CombinationExtensionality
open AnnihilationInductionStep FiltrationAnnihilation PolynomialValuesGeneration SpanAnnihilation ScalarAnnihilationEvaluation CompatibleFamilyCombination

theorem sub_smul_zero {R L : Type} [Ring R] [AddCommMonoid L] [Module R L] (b b' : R) (x : L)
    (h : b • x = b' • x) : (b - b') • x = 0 := by
  letI := Module.addCommMonoidToAddCommGroup R (M := L)
  rw [sub_smul, h, sub_self]

theorem eq_of_sub_smul {R L : Type} [Ring R] [AddCommMonoid L] [Module R L] (b b' : R) (x : L)
    (h : (b - b') • x = 0) : b • x = b' • x := by
  letI := Module.addCommMonoidToAddCommGroup R (M := L)
  rwa [sub_smul, sub_eq_zero] at h

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ}

abbrev CompactnessLevel (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (l : ℕ) : Type :=
  ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, 𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule (M γ.1) (AdicOpenSubmodule (M γ.1) l)) γ.2.1.val

noncomputable def tmL (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (l : ℕ) :
    CompactnessLevel 𝔇 t u M D sq (l + 1) →ₗ[∀ n, 𝔇.H n] CompactnessLevel 𝔇 t u M D sq l :=
  LinearMap.pi fun γ => (Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom (M γ.1) (wl_succ_le (M γ.1) l)) γ.2.1.val).comp (LinearMap.proj γ)

omit [IsNoetherianRing A] in
theorem transitionMap_apply_finiteSlope (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (l : ℕ) (v : CompactnessLevel 𝔇 t u M D sq (l + 1)) (γ : GeneratorIndex₂ 𝔇 t u M D sq) :
    tmL 𝔇 t u M D sq l v γ = Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom (M γ.1) (wl_succ_le (M γ.1) l)) γ.2.1.val (v γ) := rfl

noncomputable abbrev levelAddCommGroup (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (l : ℕ) : AddCommGroup (CompactnessLevel 𝔇 t u M D sq l) :=
  Module.addCommMonoidToAddCommGroup (∀ n, 𝔇.H n)

noncomputable def lev (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π x : ∀ n, 𝔇.H n) (l : ℕ) : CompactnessLevel 𝔇 t u M D sq l :=
  fun γ => ((π * x) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val)).1 (AdicOpenSubmodule (M γ.1) l)

omit [IsNoetherianRing A] in
theorem lev_cmp (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π x : ∀ n, 𝔇.H n) :
    @Cmp (∀ n, 𝔇.H n) _ (CompactnessLevel 𝔇 t u M D sq) (levelAddCommGroup 𝔇 t u M D sq) (fun _ => inferInstance) (tmL 𝔇 t u M D sq)
      (lev 𝔇 t u M D sq π x) := by
  intro l
  funext γ
  rw [transitionMap_apply_finiteSlope]
  exact ((π * x) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val)).2 _ _ (wl_succ_le _ l)

omit [IsNoetherianRing A] in
theorem comb_apply (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (S : ∀ n, Set (𝔇.H n)) (s0 : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A)) (c : s0 → A) (l : ℕ) (γ : GeneratorIndex₂ 𝔇 t u M D sq) :
    @comb A _ (∀ n, 𝔇.H n) _ (RingHom.pi 𝔇.s) (CompactnessLevel 𝔇 t u M D sq) (levelAddCommGroup 𝔇 t u M D sq) (fun _ => inferInstance) s0 _
        (fun y => lev 𝔇 t u M D sq π (MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1)) c l γ =
      ∑ y : s0, ((RingHom.pi 𝔇.s (c y) • (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val)) :
        Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val).1 (AdicOpenSubmodule (M γ.1) l) := by
  show (∑ y : s0, RingHom.pi 𝔇.s (c y) • lev 𝔇 t u M D sq π (MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1) l) γ = _
  rw [Finset.sum_apply]
  rfl

omit [IsNoetherianRing A] in
theorem ext_of (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (S : ∀ n, Set (𝔇.H n)) (s0 : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A)) (f : ∀ n, 𝔇.H n) (c : s0 → A)
    (hc : ∀ l, @comb A _ (∀ n, 𝔇.H n) _ (RingHom.pi 𝔇.s) (CompactnessLevel 𝔇 t u M D sq) (levelAddCommGroup 𝔇 t u M D sq) (fun _ => inferInstance) s0 _
        (fun y => lev 𝔇 t u M D sq π (MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1)) c l = lev 𝔇 t u M D sq π f l) (γ : GeneratorIndex₂ 𝔇 t u M D sq) :
    (π * f) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) =
      ∑ y : s0, RingHom.pi 𝔇.s (c y) • (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) := by
  apply kl_ext 𝔇 t u (M γ.1) γ.2.1.val
  intro l
  have h1 := congrFun (hc l) γ
  rw [comb_apply] at h1
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact h1.symm

end ChangeOfWeight.CombinationExtensionality
end
section

namespace ChangeOfWeight.GenerationInductionStep
open AnnihilationInductionStep FiltrationAnnihilation PolynomialValuesGeneration SpanAnnihilation ScalarAnnihilationEvaluation CompatibleFamilyCombination CombinationExtensionality

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ}

set_option maxHeartbeats 1000000 in
theorem step (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (S : ∀ n, Set (𝔇.H n)) (s0 : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A)) (hS : ∀ n, (S n).Nonempty) (hA : Finite (A ⧸ IsLocalRing.maximalIdeal A))
    (hgen : ∀ n (h : 𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ S n ∪ {y | ∃ x ∈ S n, x * y = 1}),
      ∀ (a : FiniteCoefficientModule A Δ), (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v)
    (hs0 : ∀ g, ∃ coef : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A → A,
      ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val
        (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) = 0)
    (f : ∀ n, 𝔇.H n) (l : ℕ) :
    ∃ c ∈ (Set.univ : Set (s0 → A)), @comb A _ (∀ n, 𝔇.H n) _ (RingHom.pi 𝔇.s) (CompactnessLevel 𝔇 t u M D sq) (levelAddCommGroup 𝔇 t u M D sq) (fun _ => inferInstance) s0 _
        (fun y => lev 𝔇 t u M D sq π (MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1)) c l = lev 𝔇 t u M D sq π f l := by
  classical
  set σ := RingHom.pi 𝔇.s
  set ev := MvPolynomial.eval₂Hom (R := A) (σ := {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n}) σ Subtype.val
  have hev : ∀ r, ev (MvPolynomial.C r) = σ r := fun r => MvPolynomial.eval₂Hom_C _ _ r
  obtain ⟨gl, hgl⟩ := exists_mvPolynomial_sub_smul_eq_zero 𝔇 t u S hS hA hgen
    (fun γ : GeneratorIndex₂ 𝔇 t u M D sq => Pk.finiteQuotientModule (M γ.1) (AdicOpenSubmodule (M γ.1) l)) (fun γ => γ.2.1.val) f
  obtain ⟨coef, hc⟩ := hs0 gl
  refine ⟨fun y => coef y, Set.mem_univ _, funext fun γ => ?_⟩
  rw [comb_apply]
  have e1 : (π * ev gl) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) =
      ∑ y ∈ s0, σ (coef y) • (π * ev y) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) :=
    mul_smul_eq_sum_of_smul_eq_zero σ π (ev gl) s0 coef (fun y => ev y) _ (by rw [← ev_sub_sum σ ev hev]; exact hc γ)
  have e2 : lev 𝔇 t u M D sq π f l γ = ((π * ev gl) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val)).1 (AdicOpenSubmodule (M γ.1) l) := by
    show (π * f) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val).1 (AdicOpenSubmodule (M γ.1) l) =
      (π * ev gl) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val).1 (AdicOpenSubmodule (M γ.1) l)
    rw [mul_smul, mul_smul, eq_of_sub_smul _ _ _ (hgl γ _)]
  rw [e2, e1, Submodule.coe_sum, Finset.sum_apply, ← Finset.sum_coe_sort s0]

end ChangeOfWeight.GenerationInductionStep
end
section

namespace ChangeOfWeight.GeneratorPolynomialValues
open AnnihilationInductionStep FiltrationAnnihilation PolynomialValuesGeneration SpanAnnihilation ScalarAnnihilationEvaluation CompatibleFamilyCombination CombinationExtensionality GenerationInductionStep

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ}

set_option maxHeartbeats 1000000 in
theorem part1a (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (S : ∀ n, Set (𝔇.H n)) (s0 : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A)) (hS : ∀ n, (S n).Nonempty) (hA : Finite (A ⧸ IsLocalRing.maximalIdeal A))
    (hgen : ∀ n (h : 𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ S n ∪ {y | ∃ x ∈ S n, x * y = 1}),
      ∀ (a : FiniteCoefficientModule A Δ), (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v)
    (hs0 : ∀ g, ∃ coef : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A → A,
      ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val
        (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) = 0)
    (f : ∀ n, 𝔇.H n) [IsAdicComplete (IsLocalRing.maximalIdeal A) A] :
    ∃ c : s0 → A, ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, (π * f) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) =
      ∑ y : s0, RingHom.pi 𝔇.s (c y) • (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) := by
  classical
  have hfinA : ∀ l, Finite (A ⧸ IsLocalRing.maximalIdeal A ^ l) := fun l =>
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) l
  obtain ⟨c, -, hc⟩ := @closeC A _ (∀ n, 𝔇.H n) _ (RingHom.pi 𝔇.s) (IsLocalRing.maximalIdeal A)
    (CompactnessLevel 𝔇 t u M D sq) (levelAddCommGroup 𝔇 t u M D sq) (fun _ => inferInstance) _ hfinA (tmL 𝔇 t u M D sq)
    (fun l a ha v => funext fun γ => ultraproductCone_smul_eq_zero_of_smul_eq_zero 𝔇 t u _ a (smul_eq_zero_of_mem_maximalIdeal_pow (M γ.1) l a ha) _ (v γ)) s0 _
    (fun y => lev 𝔇 t u M D sq π (MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1)) (fun y => lev_cmp 𝔇 t u M D sq π _)
    (lev 𝔇 t u M D sq π f) (lev_cmp 𝔇 t u M D sq π f) Set.univ 0 (fun _ _ _ h => h)
    (step 𝔇 t u M D sq π S s0 hS hA hgen hs0 f)
  exact ⟨c, ext_of 𝔇 t u M D sq π S s0 f c hc⟩

set_option maxHeartbeats 1000000 in
omit [IsLocalRing A] [IsNoetherianRing A] in
theorem part1b (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (S : ∀ n, Set (𝔇.H n)) (s0 : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A)) (hD : 𝔇.TopDegree + 2 ≤ D)
    (hspan : ∀ i j, j < D → ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j → A,
      π • x = ∑ y ∈ sq i j, (RingHom.pi 𝔇.s) (coef y) • y) (f : ∀ n, 𝔇.H n) (c : s0 → A)
    (hc : ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, (π * f) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) =
      ∑ y : s0, RingHom.pi 𝔇.s (c y) • (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val)) :
    ∃ g : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A, ∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j),
      (π * π * (f - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g)) • x = 0 := by
  classical
  let g : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A := ∑ y : s0, MvPolynomial.C (c y) * y.1
  have hB : π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g = ∑ y : s0, RingHom.pi 𝔇.s (c y) * (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val y.1) := by
    simp only [g, map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  have hh : ∀ i j, j < D → ∀ y ∈ sq i j, (π * (f - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g)) • y = 0 := by
    intro i j hj
    obtain ⟨jj, rfl⟩ : ∃ jj : Fin D, jj.val = j := ⟨⟨j, hj⟩, rfl⟩
    intro y hy
    have h' := hc ⟨i, jj, ⟨y, hy⟩⟩
    dsimp only at h'
    rw [mul_sub]
    apply sub_smul_zero
    rw [h', hB, Finset.sum_smul]
    simp only [mul_smul]
  exact ⟨g, kill_all 𝔇 t u M D hD sq π hspan _ hh⟩

theorem part1 (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {ι : Type} [Fintype ι] (M : ι → ProfiniteCoefficientModule A Δ) (D : ℕ)
    (hD : 𝔇.TopDegree + 2 ≤ D) (sq : ∀ i j, Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (π : ∀ n, 𝔇.H n)
    (hspan : ∀ i j, j < D → ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j → A,
      π • x = ∑ y ∈ sq i j, (RingHom.pi 𝔇.s) (coef y) • y)
    (S : ∀ n, Set (𝔇.H n)) (hS : ∀ n, (S n).Nonempty) (hA : Finite (A ⧸ IsLocalRing.maximalIdeal A))
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hgen : ∀ n (h : 𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ S n ∪ {y | ∃ x ∈ S n, x * y = 1}),
      ∀ (a : FiniteCoefficientModule A Δ), (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v)
    (s0 : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A))
    (hs0 : ∀ g, ∃ coef : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A → A,
      ∀ γ : GeneratorIndex₂ 𝔇 t u M D sq, (π * MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val
        (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) • (γ.2.2 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M γ.1) γ.2.1.val) = 0)
    (f : ∀ n, 𝔇.H n) :
    ∃ g : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A, ∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j),
      (π * π * (f - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g)) • x = 0 := by
  obtain ⟨c, hc⟩ := part1a 𝔇 t u M D sq π S s0 hS hA hgen hs0 f
  exact part1b 𝔇 t u M D sq π S s0 hD hspan f c hc

end ChangeOfWeight.GeneratorPolynomialValues
end
section

namespace ChangeOfWeight.AdmissibleTransitionMaps
open KilledUltraproductFinite CompatibleFamilyCombination
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

def ultraproductTransition (P : ProfiniteCoefficientModule A Δ) (j : ℕ) (l : ℕ) : CohomologyUltraproduct 𝔇 (P.q (l + 1)) j →ₗ[∀ n, 𝔇.H n] CohomologyUltraproduct 𝔇 (P.q l) j :=
  CohomologyUltraproductMap 𝔇 (P.tr l) j

def Adm (P : ProfiniteCoefficientModule A Δ) : Prop := ∀ l, IsKilledByIdealPow 𝔇 (P.q l) l

abbrev IsCompatibleLevelFamily (P : ProfiniteCoefficientModule A Δ) (j : ℕ) (y : ∀ l, CohomologyUltraproduct 𝔇 (P.q l) j) : Prop :=
  Cmp (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 (P.q l) j) (ultraproductTransition 𝔇 P j) y

abbrev LimitFinitelyGenerated (P : ProfiniteCoefficientModule A Δ) (j : ℕ) : Prop :=
  FamilyNakayama.CompatibleFamiliesFG (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 (P.q l) j) (Pi.ringHom 𝔇.s) (ultraproductTransition 𝔇 P j)

def Nat' {P Q : ProfiniteCoefficientModule A Δ} (φ : ∀ l, FiniteCoefficientModule.Hom (P.q l) (Q.q l)) : Prop :=
  ∀ l, (Q.tr l).comp (φ (l + 1)) = (φ l).comp (P.tr l)

theorem tL_VM_comm_of_natural {P Q : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (hQ : Adm 𝔇 Q) (φ : ∀ l, FiniteCoefficientModule.Hom (P.q l) (Q.q l))
    (hφ : Nat' φ) (j l : ℕ) (x : CohomologyUltraproduct 𝔇 (P.q (l + 1)) j) :
    ultraproductTransition 𝔇 Q j l (CohomologyUltraproductMap 𝔇 (φ (l + 1)) j x) = CohomologyUltraproductMap 𝔇 (φ l) j (ultraproductTransition 𝔇 P j l x) := by
  simp only [ultraproductTransition]
  rw [← VM_comp_apply 𝔇 _ _ (l + 1) (hP _) (hQ _) (kil_of_le 𝔇 (hQ l) (Nat.le_succ l)),
    ← VM_comp_apply 𝔇 _ _ (l + 1) (hP _) (kil_of_le 𝔇 (hP l) (Nat.le_succ l))
      (kil_of_le 𝔇 (hQ l) (Nat.le_succ l)), hφ]

theorem lim_exact {P Q R : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (hQ : Adm 𝔇 Q) (hR : Adm 𝔇 R)
    (ι : ∀ l, FiniteCoefficientModule.Hom (P.q l) (Q.q l)) (π : ∀ l, FiniteCoefficientModule.Hom (Q.q l) (R.q l)) (hι : Nat' ι)
    (hs : ∀ l, FiniteCoefficientModule.IsShortExact₂ (ι l) (π l)) (j : ℕ) (y : ∀ l, CohomologyUltraproduct 𝔇 (Q.q l) j) (hy : Cmp (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 (Q.q l) j) (ultraproductTransition 𝔇 Q j) y)
    (h0 : ∀ l, CohomologyUltraproductMap 𝔇 (π l) j (y l) = 0) :
    ∃ z, Cmp (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 (P.q l) j) (ultraproductTransition 𝔇 P j) z ∧ ∀ l, CohomologyUltraproductMap 𝔇 (ι l) j (z l) = y l := by
  let S : ℕ → Type := fun l => {z : CohomologyUltraproduct 𝔇 (P.q l) j // CohomologyUltraproductMap 𝔇 (ι l) j z = y l}
  have h1 : ∀ l, Finite (S l) := fun l => by have := finite_VV 𝔇 (P.q l) j; exact Subtype.finite
  have h2 : ∀ l, Nonempty (S l) := fun l => by
    obtain ⟨z, hz⟩ := exists_VM_eq_of_VM_eq_zero 𝔇 (ι l) (π l) l (hP l) (hQ l) (hR l) (hs l) j (y l) (h0 l)
    exact ⟨⟨z, hz⟩⟩
  let f : ∀ l, S (l + 1) → S l := fun l z => ⟨ultraproductTransition 𝔇 P j l z.1, by
    rw [← tL_VM_comm_of_natural 𝔇 hP hQ ι hι, z.2, hy l]⟩
  obtain ⟨z, hz⟩ := KonigSequenceLemma.konigSeq S f
  exact ⟨fun l => (z l).1, fun l => congrArg Subtype.val (hz l), fun l => (z l).2⟩

def trN (P : ProfiniteCoefficientModule A Δ) {l l' : ℕ} (h : l ≤ l') : FiniteCoefficientModule.Hom (P.q l') (P.q l) :=
  ⟨Submodule.factor (P.anti h), fun δ v => by induction v using Submodule.Quotient.induction_on; rfl⟩

theorem levelTransition_refl (P : ProfiniteCoefficientModule A Δ) (l : ℕ) : trN P (le_refl l) = FiniteCoefficientModule.smulHom₂ (P.q l) 1 :=
  Subtype.ext (LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; simp [trN, FiniteCoefficientModule.smulHom₂]; rfl)

theorem levelTransition_succ (P : ProfiniteCoefficientModule A Δ) (l d : ℕ) :
    trN P (Nat.le_add_right l (d + 1)) = (trN P (Nat.le_add_right l d)).comp (P.tr (l + d)) :=
  Subtype.ext (LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; rfl)

theorem compatible_levelTransition {P : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (j : ℕ) (y : ∀ l, CohomologyUltraproduct 𝔇 (P.q l) j)
    (hy : Cmp (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 (P.q l) j) (ultraproductTransition 𝔇 P j) y) (l : ℕ) : ∀ d, CohomologyUltraproductMap 𝔇 (trN P (Nat.le_add_right l d)) j (y (l + d)) = y l
  | 0 => by
    change CohomologyUltraproductMap 𝔇 (trN P (le_refl l)) j (y l) = y l
    rw [levelTransition_refl, VM_smulH_apply 𝔇 _ l (hP l), map_one, one_smul]
  | d + 1 => by
    rw [levelTransition_succ, VM_comp_apply 𝔇 _ _ (l + d + 1) (hP _) (kil_of_le 𝔇 (hP _) (by omega))
      (kil_of_le 𝔇 (hP _) (by omega))]
    change CohomologyUltraproductMap 𝔇 _ j (ultraproductTransition 𝔇 P j (l + d) (y (l + d + 1))) = y l
    rw [hy (l + d)]
    exact compatible_levelTransition hP j y hy l d

end ChangeOfWeight.AdmissibleTransitionMaps
end
section

namespace ChangeOfWeight.LimitSurjectivity
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem lim_surj {P Q : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (hQ : Adm 𝔇 Q) (ρ : ∀ l, FiniteCoefficientModule.Hom (P.q l) (Q.q l))
    (hρ : Nat' ρ) (hcof : ∀ l, ∃ d, ∃ θ : FiniteCoefficientModule.Hom (Q.q (l + d)) (P.q l),
      (ρ l).comp θ = trN Q (Nat.le_add_right l d)) (j : ℕ) (y : ∀ l, CohomologyUltraproduct 𝔇 (Q.q l) j)
    (hy : IsCompatibleLevelFamily 𝔇 Q j y) : ∃ x, IsCompatibleLevelFamily 𝔇 P j x ∧ ∀ l, CohomologyUltraproductMap 𝔇 (ρ l) j (x l) = y l := by
  let S : ℕ → Type := fun l => {x : CohomologyUltraproduct 𝔇 (P.q l) j // CohomologyUltraproductMap 𝔇 (ρ l) j x = y l}
  have h1 : ∀ l, Finite (S l) := fun l => by have := finite_VV 𝔇 (P.q l) j; exact Subtype.finite
  have h2 : ∀ l, Nonempty (S l) := fun l => by
    obtain ⟨d, θ, hθ⟩ := hcof l
    refine ⟨⟨CohomologyUltraproductMap 𝔇 θ j (y (l + d)), ?_⟩⟩
    rw [← VM_comp_apply 𝔇 _ _ (l + d) (hQ _) (kil_of_le 𝔇 (hP l) (by omega)) (kil_of_le 𝔇 (hQ l) (by omega)),
      hθ]
    exact compatible_levelTransition 𝔇 hQ j y hy l d
  let f : ∀ l, S (l + 1) → S l := fun l x => ⟨ultraproductTransition 𝔇 P j l x.1, by
    rw [← tL_VM_comm_of_natural 𝔇 hP hQ ρ hρ, x.2, hy l]⟩
  obtain ⟨x, hx⟩ := KonigSequenceLemma.konigSeq S f
  exact ⟨fun l => (x l).1, fun l => congrArg Subtype.val (hx l), fun l => (x l).2⟩

theorem lim_base {P : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (hb : ∀ l, 1 ≤ l → P.F (l + 1) = P.F l) (j : ℕ) :
    LimitFinitelyGenerated 𝔇 P j := by
  apply FamilyNakayama.fg_of_finite
  apply FamilyNakayama.finite_of_inj _ _ (finite_VV 𝔇 (P.q 1) j)
  intro l hl
  let ψ : FiniteCoefficientModule.Hom (P.q l) (P.q (l + 1)) :=
    ⟨Submodule.factor (hb l hl).ge, fun δ v => by induction v using Submodule.Quotient.induction_on; rfl⟩
  have e1 : (P.tr l).comp ψ = FiniteCoefficientModule.smulHom₂ (P.q l) 1 := Subtype.ext (LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; simp [FiniteCoefficientModule.smulHom₂]; rfl)
  have e2 : ψ.comp (P.tr l) = FiniteCoefficientModule.smulHom₂ (P.q (l + 1)) 1 := Subtype.ext (LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; simp [FiniteCoefficientModule.smulHom₂]; rfl)
  refine VM_injective_of_bijective 𝔇 (P.tr l) (l + 1) (fun n hn j => ?_) j
  have k1 := kil_of_le 𝔇 (hP l) (show l ≤ 𝔇.κ n by omega)
  have k2 := kil_of_le 𝔇 (hP (l + 1)) hn
  have i1 : ∀ v, (𝔇.map n (P.tr l)).f j ((𝔇.map n ψ).f j v) = v := fun v => by
    rw [← 𝔇.map_comp n ψ (P.tr l) j v k1 k2 k1, e1, 𝔇.map_smul n _ 1 j v k1, map_one, one_smul]
  have i2 : ∀ v, (𝔇.map n ψ).f j ((𝔇.map n (P.tr l)).f j v) = v := fun v => by
    rw [← 𝔇.map_comp n (P.tr l) ψ j v k2 k1 k2, e2, 𝔇.map_smul n _ 1 j v k2, map_one, one_smul]
  exact ⟨Function.LeftInverse.injective i2, Function.RightInverse.surjective i1⟩

end ChangeOfWeight.LimitSurjectivity
end
section

namespace ChangeOfWeight.ArtinReesFiltration
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (I : Ideal A)

theorem smul_top_map {N N' : Type} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    (f : N →ₗ[A] N') (J : Ideal A) (v : N) (hv : v ∈ (J • ⊤ : Submodule A N)) :
    f v ∈ (J • ⊤ : Submodule A N') := by
  have := Submodule.mem_map_of_mem (f := f) hv
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

theorem finite_quotient_pow_smul_top [IsNoetherianRing A] (hA : Finite (A ⧸ I)) (N : Type) [AddCommGroup N] [Module A N]
    [Module.Finite A N] (l : ℕ) : Finite (N ⧸ (I ^ l • ⊤ : Submodule A N)) := by
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian I) l
  exact Module.finite_of_finite (A ⧸ I ^ l)

def adicProfiniteModule (N : Type) [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
    (hfin : ∀ l, Finite (N ⧸ (I ^ l • ⊤ : Submodule A N))) : ProfiniteCoefficientModule A Δ where
  X := N
  act := act
  F l := I ^ l • ⊤
  anti := fun _ _ h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  stab := fun _ δ v hv => smul_top_map (act δ) _ v hv
  fin := hfin

def stableSubmoduleAction₂ {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N) (S : Submodule A N)
    (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S) : Δ →* Module.End A S where
  toFun δ := (act δ).restrict (hS δ)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' δ δ' := LinearMap.ext fun v => Subtype.ext (by simp [Module.End.mul_apply])

def stableQuotientAction {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N) (S : Submodule A N)
    (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S) : Δ →* Module.End A (N ⧸ S) where
  toFun δ := S.mapQ S (act δ) (hS δ)
  map_one' := LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; simp
  map_mul' δ δ' := LinearMap.ext fun v => by
    induction v using Submodule.Quotient.induction_on; simp [Module.End.mul_apply]

theorem mapQ_comap_inj {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (f : M →ₗ[A] M') (q : Submodule A M') :
    Function.Injective (Submodule.mapQ (q.comap f) q f le_rfl) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact hx

def inducedFiltration (N : Type) [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
    (hfin : ∀ l, Finite (N ⧸ (I ^ l • ⊤ : Submodule A N))) (S : Submodule A N)
    (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S) : ProfiniteCoefficientModule A Δ where
  X := S
  act := stableSubmoduleAction₂ act S hS
  F l := (I ^ l • ⊤ : Submodule A N).comap S.subtype
  anti := fun _ _ h => Submodule.comap_mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right h))
  stab := fun _ δ v hv => smul_top_map (act δ) _ _ hv
  fin := fun l => by
    have := hfin l
    exact Finite.of_injective _ (mapQ_comap_inj S.subtype (I ^ l • ⊤ : Submodule A N))

theorem artinRees [IsNoetherianRing A] {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (S : Submodule A N) : ∃ c, ∀ l, ∀ v : S, (v : N) ∈ (I ^ (l + c) • ⊤ : Submodule A N) →
      v ∈ (I ^ l • ⊤ : Submodule A S) := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I S
  refine ⟨k, fun l v hv => ?_⟩
  have h1 : (v : N) ∈ I ^ (l + k) • ⊤ ⊓ S := ⟨hv, v.2⟩
  rw [hk (l + k) (by omega), Nat.add_sub_cancel] at h1
  have h2 : (v : N) ∈ I ^ l • S := Submodule.smul_mono le_rfl inf_le_right h1
  have h3 : I ^ l • S = (I ^ l • (⊤ : Submodule A S)).map S.subtype := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [h3] at h2
  obtain ⟨w, hw, hwv⟩ := h2
  rwa [← Subtype.ext hwv]

end ChangeOfWeight.ArtinReesFiltration
end
section

namespace ChangeOfWeight.AdmissibleShortExact
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps LimitSurjectivity ArtinReesFiltration
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem adm_of (P : ProfiniteCoefficientModule A Δ) (h : ∀ l, ∀ v : P.X, v ∈ (𝔇.I ^ l • ⊤ : Submodule A P.X) → v ∈ P.F l) :
    Adm 𝔇 P := fun l => eq_bot_iff.2 (Submodule.smul_le.2 fun a ha x _ => by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    show (Submodule.Quotient.mk (a • v) : P.X ⧸ P.F l) ∈ (⊥ : Submodule A (P.X ⧸ P.F l))
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact h l _ (Submodule.smul_mem_smul ha trivial))

theorem limitFinitelyGenerated_of_surjective {P Q : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (hQ : Adm 𝔇 Q) (ρ : ∀ l, FiniteCoefficientModule.Hom (P.q l) (Q.q l))
    (hρ : Nat' ρ) (j : ℕ)
    (hs : ∀ y, IsCompatibleLevelFamily 𝔇 Q j y → ∃ x, IsCompatibleLevelFamily 𝔇 P j x ∧ ∀ l, CohomologyUltraproductMap 𝔇 (ρ l) j (x l) = y l)
    (h : LimitFinitelyGenerated 𝔇 P j) : LimitFinitelyGenerated 𝔇 Q j := by
  obtain ⟨r, g, hg, hgy⟩ := h
  refine ⟨r, fun i l => CohomologyUltraproductMap 𝔇 (ρ l) j (g i l), fun i l => ?_, fun y hy => ?_⟩
  · change ultraproductTransition 𝔇 Q j l (CohomologyUltraproductMap 𝔇 (ρ (l + 1)) j (g i (l + 1))) = CohomologyUltraproductMap 𝔇 (ρ l) j (g i l)
    rw [tL_VM_comm_of_natural 𝔇 hP hQ ρ hρ, hg i l]
  · obtain ⟨x, hx, hxy⟩ := hs y hy
    obtain ⟨c, hc⟩ := hgy x hx
    exact ⟨c, fun l => by rw [← hxy l, ← hc l]; simp only [comb, map_sum, LinearMap.map_smul]⟩

variable {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
  (hfin : ∀ l, Finite (N ⧸ (𝔇.I ^ l • ⊤ : Submodule A N))) (S : Submodule A N)
  (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S)

theorem adm_madic : Adm 𝔇 (adicProfiniteModule 𝔇.I N act hfin) := adm_of 𝔇 _ fun _ _ h => h

theorem adm_inducedFiltration : Adm 𝔇 (inducedFiltration 𝔇.I N act hfin S hS) :=
  adm_of 𝔇 _ fun _ v h => smul_top_map S.subtype _ v h

def ιS (l : ℕ) : FiniteCoefficientModule.Hom ((inducedFiltration 𝔇.I N act hfin S hS).q l) ((adicProfiniteModule 𝔇.I N act hfin).q l) :=
  ⟨Submodule.mapQ _ _ S.subtype le_rfl, fun δ v => by
    induction v using Submodule.Quotient.induction_on; rfl⟩

def πS (hfQ : ∀ l, Finite ((N ⧸ S) ⧸ (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ S)))) (l : ℕ) :
    FiniteCoefficientModule.Hom ((adicProfiniteModule 𝔇.I N act hfin).q l) ((adicProfiniteModule 𝔇.I (N ⧸ S) (stableQuotientAction act S hS) hfQ).q l) :=
  ⟨Submodule.mapQ _ _ S.mkQ (fun v hv => smul_top_map S.mkQ _ v hv), fun δ v => by
    induction v using Submodule.Quotient.induction_on; rfl⟩

theorem ιS_nat : Nat' (ιS 𝔇 act hfin S hS) := fun l => Subtype.ext (LinearMap.ext fun v => by
  induction v using Submodule.Quotient.induction_on; rfl)

theorem πS_nat (hfQ : ∀ l, Finite ((N ⧸ S) ⧸ (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ S)))) :
    Nat' (πS 𝔇 act hfin S hS hfQ) := fun l => Subtype.ext (LinearMap.ext fun v => by
  induction v using Submodule.Quotient.induction_on; rfl)

theorem shortExact_sub_quotient (hfQ : ∀ l, Finite ((N ⧸ S) ⧸ (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ S)))) (l : ℕ) :
    FiniteCoefficientModule.IsShortExact₂ (ιS 𝔇 act hfin S hS l) (πS 𝔇 act hfin S hS hfQ l) := by
  refine ⟨mapQ_comap_inj S.subtype _, fun y => ?_, ?_⟩
  · induction y using Submodule.Quotient.induction_on with
    | H w =>
      obtain ⟨v, rfl⟩ := S.mkQ_surjective w
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        change Submodule.Quotient.mk (S.mkQ (S.subtype v)) = 0
        have hv0 : S.mkQ (S.subtype v) = 0 := (Submodule.Quotient.mk_eq_zero S).2 v.2
        rw [hv0]; rfl
    · induction y using Submodule.Quotient.induction_on with
      | H v =>
        change N at v
        intro hy
        change (Submodule.Quotient.mk (S.mkQ v) : (N ⧸ S) ⧸ (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ S))) = 0 at hy
        rw [Submodule.Quotient.mk_eq_zero] at hy
        have e : (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ S)) = (𝔇.I ^ l • ⊤ : Submodule A N).map S.mkQ := by
          rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
        rw [e] at hy
        obtain ⟨w, hw, hwv⟩ := hy
        have hvw : v - w ∈ S := by
          rw [← Submodule.Quotient.eq]; exact hwv.symm
        refine ⟨Submodule.Quotient.mk ⟨v - w, hvw⟩, ?_⟩
        change (Submodule.Quotient.mk (v - w) : N ⧸ (𝔇.I ^ l • ⊤ : Submodule A N)) = Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq, sub_sub_cancel_left]
        exact neg_mem hw

end ChangeOfWeight.AdmissibleShortExact
end
