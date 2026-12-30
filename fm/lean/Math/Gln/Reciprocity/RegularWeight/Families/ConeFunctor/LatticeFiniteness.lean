import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.LocalizationQuotient
import Gln.Reciprocity.RegularWeight.Families.Patching.LengthsUnderFlatMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.CoinducedRetract
import Gln.Reciprocity.RegularWeight.Families.Patching.CommonAnnihilators
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Away.Basic
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralExtensionDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic
import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.CutChain
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.Patching.PowerSeriesTorsion
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeSubringExtension
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.LevelRingSplitting
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  (V₀ : ProfiniteCoefficientModule A Δ) (l : ℕ) (c : ℕ → ℕ)

abbrev sig : A →+* (∀ n, 𝔇.H n) := RingHom.pi fun n => 𝔇.s n

def ScaledCohomologyLattice (j : ℕ) : Submodule (∀ n, 𝔇.H n) (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) :=
  LinearMap.range ((((l : ℕ) : ∀ n, 𝔇.H n) ^ c j) • LinearMap.id)

theorem nn_sub (j : ℕ) (hj : 𝔇.TopDegree + 1 ≤ j) : Subsingleton (ScaledCohomologyLattice 𝔇 V₀ l c j) := by
  have : Subsingleton (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) := Pk.subsingleton_plainCohomologySystem_lim 𝔇 V₀ j hj
  infer_instance

theorem nn_fin [IsNoetherianRing A] (j : ℕ) (S : Finset (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j))
    (hS : ∀ x : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j, ∃ coef : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j → A,
      (((l : ℕ) : ∀ n, 𝔇.H n) ^ c j) • x = ∑ y ∈ S, sig 𝔇 (coef y) • y) :
    ∃ t : Finset (ScaledCohomologyLattice 𝔇 V₀ l c j), ∀ v : ScaledCohomologyLattice 𝔇 V₀ l c j, ∃ coef : ScaledCohomologyLattice 𝔇 V₀ l c j → A,
      v = ∑ x ∈ t, sig 𝔇 (coef x) • x := by
  let _ : Module A (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) := Module.compHom _ (sig 𝔇)
  have hsm : ∀ (a : A) (v : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j), a • v = sig 𝔇 a • v := fun _ _ => rfl
  let SA := Submodule.span A (S : Set (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j))
  let NA := Submodule.span A (ScaledCohomologyLattice 𝔇 V₀ l c j : Set (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j))
  have hle : NA ≤ SA := by
    refine Submodule.span_le.mpr fun v hv => ?_
    obtain ⟨x, rfl⟩ := hv
    obtain ⟨coef, hc⟩ := hS x
    show (((l : ℕ) : ∀ n, 𝔇.H n) ^ c j • LinearMap.id) x ∈ SA
    rw [LinearMap.smul_apply, LinearMap.id_apply, hc]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [← hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  have hSA : SA.FG := ⟨S, rfl⟩
  have hfg : NA.FG := Submodule.FG.of_le hSA hle
  obtain ⟨t', ht'⟩ := hfg
  have hmem : ∀ x ∈ t', x ∈ ScaledCohomologyLattice 𝔇 V₀ l c j := by
    intro x hx
    have h1 : x ∈ NA := ht' ▸ Submodule.subset_span hx
    refine Submodule.span_induction (p := fun x _ => x ∈ ScaledCohomologyLattice 𝔇 V₀ l c j) (fun y hy => hy)
      (Submodule.zero_mem _) (fun _ _ _ _ h h' => Submodule.add_mem _ h h')
      (fun a _ _ h => ?_) h1
    rw [hsm]
    exact Submodule.smul_mem _ _ h
  classical
  refine ⟨t'.subtype (· ∈ ScaledCohomologyLattice 𝔇 V₀ l c j), fun v => ?_⟩
  have hv : (v : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) ∈ NA := Submodule.subset_span v.2
  rw [← ht', Submodule.mem_span_finset] at hv
  obtain ⟨f, -, hf⟩ := hv
  refine ⟨fun x => f x, Subtype.ext ?_⟩
  rw [← hf, Submodule.coe_sum]
  rw [← Finset.sum_subtype_of_mem (fun x => f x • x) hmem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul]
  rfl
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  (V₀ : ProfiniteCoefficientModule A Δ) (l : ℕ) (c : ℕ → ℕ)

abbrev ScaledCohomologyLatticeType (j : ℕ) : Type := ScaledCohomologyLattice 𝔇 V₀ l c j

abbrev LatticeOperatorRing : Type := AnnihilatorQuotientRing (∀ n, 𝔇.H n) (ScaledCohomologyLatticeType 𝔇 V₀ l c) (𝔇.TopDegree + 1)

def pii : (∀ n, 𝔇.H n) →+* LatticeOperatorRing 𝔇 V₀ l c := Ideal.Quotient.mk _

theorem pii_zero (g : ∀ n, 𝔇.H n) (h : ∀ j (v : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j), g • v = 0) : pii 𝔇 V₀ l c g = 0 := by
  rw [pii, Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
  intro m
  funext j
  exact Subtype.ext (h j _)

theorem y_kill (yA : A) (hy : ∀ v : V₀.X, yA • v = 0) (j : ℕ) (v : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) :
    (fun n => 𝔇.s n yA) • v = 0 :=
  LocalizedLimitAnnihilation.smul_plainCohomologyLimit_eq_zero 𝔇 V₀ yA hy j v

theorem off_kill (i : ℕ) (g : ∀ n, 𝔇.H n) (hg : ∀ n, i ≤ 𝔇.κ n → g n = 0) (j : ℕ) (v : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) :
    g • v = 0 := by
  refine Subtype.ext (funext fun W => ?_)
  show g • v.1 W = 0
  refine Pk.up_kill g ?_ (v.1 W)
  filter_upwards [Filter.tendsto_atTop.mp 𝔇.lim i] with n hn
  intro x
  rw [hg n hn, zero_smul]

theorem pii_y (yA : A) (hy : ∀ v : V₀.X, yA • v = 0) : pii 𝔇 V₀ l c (fun n => 𝔇.s n yA) = 0 :=
  pii_zero 𝔇 V₀ l c _ (y_kill 𝔇 V₀ yA hy)
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  (V₀ : ProfiniteCoefficientModule A Δ) (l : ℕ) (c : ℕ → ℕ)

def nfMod (j : ℕ) : Module (LatticeOperatorRing 𝔇 V₀ l c) (ScaledCohomologyLatticeType 𝔇 V₀ l c j) :=
  rMod _ _ _ (fun j hj => nn_sub 𝔇 V₀ l c j hj) j

def heckeQuotientAlgebra : Algebra A (LatticeOperatorRing 𝔇 V₀ l c) := rAlg _ (sig 𝔇) _ _

theorem nf_smul (j : ℕ) (g : ∀ n, 𝔇.H n) (v : ScaledCohomologyLatticeType 𝔇 V₀ l c j) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (nfMod 𝔇 V₀ l c j).toSMul) (pii 𝔇 V₀ l c g) v = g • v :=
  rMod_smul _ _ _ (fun j hj => nn_sub 𝔇 V₀ l c j hj) j g v

theorem natCast_pow_mem_adjoin (B : ∀ n, Subring (𝔇.H n)) (k : ℕ) (n : ℕ) :
    (((l : ℕ) : ∀ n, 𝔇.H n) ^ k) n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) := by
  rw [Pi.pow_apply, Pi.natCast_apply]
  exact Subalgebra.pow_mem _ (Subalgebra.natCast_mem _ l) k
end

theorem ut_mem_adjoin {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
    (B : ∀ n, Subring (𝔇.H n)) (t : Tp) (n : ℕ) : 𝔇.ut n t ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) :=
  Algebra.subset_adjoin ⟨t, rfl⟩

theorem b_adj {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
    (B : ∀ n, Subring (𝔇.H n)) (n : ℕ) (x : 𝔇.H n) (hx : x ∈ B n) :
    x ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) :=
  Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : B n)

theorem phi_split {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
    (t : Tp) (u₀ yA : A) : (fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) =
      (fun n => 𝔇.ut n t - 𝔇.s n u₀) - (fun n => 𝔇.s n u₀) * (fun n => 𝔇.s n yA) := by
  funext n
  simp only [Pi.sub_apply, Pi.mul_apply, map_mul, map_add, map_one]
  ring

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
  (V₀ : ProfiniteCoefficientModule A Δ) (l : ℕ) (c : ℕ → ℕ)

def IsCoefficientwiseShiftEquiv (Vy : ProfiniteCoefficientModule A Δ) (yA : A) (B : ∀ n, Subring (𝔇.H n)) (j : ℕ)
    (Θ : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j)) : Prop :=
  (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) → ∀ v m, Θ (g • v) m = g • Θ v m) ∧
    ∀ v, Θ ((fun n => 𝔇.s n yA) • v) = LocalizedLimitAnnihilation.psSh (∀ n, 𝔇.H n) (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) (Θ v)

omit l c in
theorem theta_smul_eq_sum_convolution (Vy : ProfiniteCoefficientModule A Δ) (yA : A) (B : ∀ n, Subring (𝔇.H n)) (j : ℕ)
    (Θ : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j)) (hΘ : IsCoefficientwiseShiftEquiv 𝔇 V₀ Vy yA B j Θ)
    (g : ∀ n, 𝔇.H n) (cc : ℕ → ∀ n, 𝔇.H n) (hc : ∀ i n, cc i n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)))
    (hg : ∀ k, ∃ r, g = ∑ i ∈ Finset.range k, cc i * (fun n => 𝔇.s n yA) ^ i +
      (fun n => 𝔇.s n yA) ^ k * r) (w : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j) (m : ℕ) :
    Θ (g • w) m = ∑ i ∈ Finset.range (m + 1), cc i • Θ w (m - i) :=
  th_conv Θ (fun n => 𝔇.s n yA) (fun g => ∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) (fun g hg v => funext (hΘ.1 g hg v))
    (fun w m => by rw [hΘ.2]; rfl) g cc (fun i n => hc i n) hg w m

theorem huniq (Vy : ProfiniteCoefficientModule A Δ) (yA : A) (B : ∀ n, Subring (𝔇.H n))
    (hΘ : ∀ j, ∃ Θ : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j), IsCoefficientwiseShiftEquiv 𝔇 V₀ Vy yA B j Θ)
    (cc : ℕ → ∀ n, 𝔇.H n) (hc : ∀ i n, cc i n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)))
    (hz : ∀ k, ∃ r, (0 : ∀ n, 𝔇.H n) = ∑ i ∈ Finset.range k, cc i * (fun n => 𝔇.s n yA) ^ i +
      (fun n => 𝔇.s n yA) ^ k * r) (i : ℕ) : pii 𝔇 V₀ l c (cc i) = 0 := by
  rw [pii, Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
  intro m
  funext j
  apply Subtype.ext
  obtain ⟨Θ, hΘj⟩ := hΘ j
  have key := theta_smul_eq_sum_convolution 𝔇 V₀ Vy yA B j Θ hΘj 0 cc hc hz (Θ.symm (Pi.single 0 ((m j : ScaledCohomologyLatticeType 𝔇 V₀ l c j) : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j))) i
  rw [zero_smul, map_zero, AddEquiv.apply_symm_apply, Pi.zero_apply,
    Finset.sum_eq_single i] at key
  · rw [Nat.sub_self, Pi.single_eq_same] at key
    rw [Pi.smul_apply, Pi.zero_apply, Submodule.coe_smul, ZeroMemClass.coe_zero]
    exact key.symm
  · intro k hk hki
    have : i - k ≠ 0 := by
      have := Finset.mem_range.mp hk
      omega
    rw [Pi.single_eq_of_ne this, smul_zero]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace LocalizedLimitAnnihilation

theorem phiSplit {G : Type} [CommRing G] (v u y : G) : v - u * (1 + y) = (v - u) - u * y := by ring

abbrev InverseLimitCohomology {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)
    (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : Type := ↥(Pk.finiteSlopeSystem 𝔇 t u M j).lim

theorem cone_long_exact_limitCohomology (hPC : T.PiCone) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) :
    ∃ (α : ∀ j, InverseLimitCohomology 𝔇 t u M j →ₗ[∀ n, 𝔇.H n] DegreeLimitModule 𝔇 M j) (β : ∀ j, DegreeLimitModule 𝔇 M j →ₗ[∀ n, 𝔇.H n] InverseLimitCohomology 𝔇 t u M (j + 1)),
    Function.Injective (α 0) ∧ ∀ j,
      LinearMap.range (α j) = LinearMap.ker ((fun n => 𝔇.ut n t - 𝔇.s n u) • LinearMap.id :
        DegreeLimitModule 𝔇 M j →ₗ[∀ n, 𝔇.H n] DegreeLimitModule 𝔇 M j) ∧
      LinearMap.range ((fun n => 𝔇.ut n t - 𝔇.s n u) • LinearMap.id :
        DegreeLimitModule 𝔇 M j →ₗ[∀ n, 𝔇.H n] DegreeLimitModule 𝔇 M j) = LinearMap.ker (β j) ∧
      LinearMap.range (β j) = LinearMap.ker (α (j + 1)) := hPC A Δ Tp U 𝔇 t u M

theorem idAbs (hT : T.PowerSeriesBoundedTorsion₂) (hPC : T.PiCone) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (l : ℕ) (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A) (Vy V₀ : ProfiniteCoefficientModule A Δ)
    (B : ∀ n, Subring (𝔇.H n))
    (e₀ : ∀ j, 𝒦₀.K j V₀ ≃ₗ[𝔇.Tr l] LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (DegreeLimitModule 𝔇 V₀ j))
    (e : ∀ j, 𝒦.K j Vy ≃ₗ[𝔇.Tr l]
      LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (InverseLimitCohomology 𝔇 t (u₀ * (1 + yA)) Vy j))
    (hy : ∀ v : V₀.X, yA • v = 0) (hu0 : ∀ n, 𝔇.s n u₀ ∈ B n)
    (ha : ∀ n, Algebra.adjoin (B n) (insert (𝔇.s n yA) (Set.range (𝔇.ut n))) = ⊤)
    (hu : IsUnit (𝔇.alg l u₀))
    (hΘ : ∀ j, ∃ Θ : DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → DegreeLimitModule 𝔇 V₀ j), ScaledCohomologyLattices.IsCoefficientwiseShiftEquiv 𝔇 V₀ Vy yA B j Θ)
    (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ j, Module.Finite R (N j)] (π : (∀ n, 𝔇.H n) →+* R) (hπ : Function.Surjective π) (c : ℕ → ℕ)
    (ν : ∀ j, N j →+ DegreeLimitModule 𝔇 V₀ j) (hν : ∀ j, Function.Injective (ν j)) (hνl : ∀ j g v, ν j (π g • v) = g • ν j v)
    (hνs : ∀ j v, ∃ x, ν j x = ((l : ℕ) : ∀ n, 𝔇.H n) ^ c j • v)
    (hfa : ∀ g : ∀ n, 𝔇.H n, (∀ j (v : DegreeLimitModule 𝔇 V₀ j), g • v = 0) → π g = 0) :
    ∃ ρ : (∀ n, 𝔇.H n) →+* PowerSeries R, Function.Surjective ρ ∧
    (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) → ρ g = PowerSeries.C (π g)) ∧
    ρ (fun n => 𝔇.s n yA) = PowerSeries.X ∧ (∀ g, PowerSeries.constantCoeff (ρ g) = π g) ∧
    (∀ j, ∃ κ₀ : N j →+ 𝒦₀.K j V₀, (∀ g v, κ₀ (π g • v) = algebraMap _ (𝔇.Tr l) g • κ₀ v) ∧
      (∀ v, κ₀ v = 0 → ∃ k : ℕ, ((l : R) ^ k) • v = 0) ∧
      ∀ x, ∃ (k : ℕ) (v : N j), κ₀ v = (((l : ℕ) : 𝔇.Tr l) ^ k) • x) ∧
    (∀ j, ∃ κ : Quo (ρ fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j)) →+ 𝒦.K (j + 1) Vy,
      (∀ g v, κ (ρ g • v) = algebraMap _ (𝔇.Tr l) g • κ v) ∧
      (∀ v, κ v = 0 → ∃ k : ℕ, ((l : PowerSeries R) ^ k) • v = 0) ∧
      ∀ x, ∃ (k : ℕ) (v : Quo (ρ fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) (PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j))),
        κ v = (((l : ℕ) : 𝔇.Tr l) ^ k) • x) ∧
    Subsingleton (𝒦.K 0 Vy) := by
  have huq : ∀ cc : ℕ → ∀ n, 𝔇.H n, (∀ i n, cc i n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) →
      (∀ k, ∃ r, (0 : ∀ n, 𝔇.H n) = ∑ i ∈ Finset.range k, cc i * (fun n => 𝔇.s n yA) ^ i +
        (fun n => 𝔇.s n yA) ^ k * r) → ∀ i, π (cc i) = 0 := by
    intro cc hc hz i
    refine hfa _ fun j v => ?_
    obtain ⟨Θ, hΘj⟩ := hΘ j
    have key := ScaledCohomologyLattices.theta_smul_eq_sum_convolution 𝔇 V₀ Vy yA B j Θ hΘj 0 cc hc hz (Θ.symm (Pi.single 0 v)) i
    rw [zero_smul, map_zero, AddEquiv.apply_symm_apply, Pi.zero_apply, Finset.sum_eq_single i] at key
    · rw [Nat.sub_self, Pi.single_eq_same] at key
      exact key.symm
    · intro k hk hki
      have : i - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      rw [Pi.single_eq_of_ne this, smul_zero]
    · intro hi
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi
  obtain ⟨ρ, cf, hρs, hρC, hρy, hρc, hcf, hρcf, htr⟩ :=
    TorsionLatticeAction.rhoEx (K := fun n => ↥(Algebra.adjoin (B n) (Set.range (𝔇.ut n)))) (fun n => 𝔇.s n yA)
      (fun n => ScaledCohomologyLattices.adjoin_top _ _ (ha n)) π hπ (hfa _ (ScaledCohomologyLattices.y_kill 𝔇 V₀ yA hy)) 𝔇.κ
      (fun i g hg => hfa g (ScaledCohomologyLattices.off_kill 𝔇 V₀ i g hg))
      (fun cc hc hz0 i => huq cc (fun i n => by obtain ⟨k, hk⟩ := hc i n; rw [hk]; exact k.2) hz0 i)
  have hρC' : ∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) →
      ρ g = PowerSeries.C (π g) := fun g hg => hρC g fun n => ⟨⟨_, hg n⟩, rfl⟩
  have hlat : ∀ j, ∃ ι : PowerSeriesModuleOperator.PowerSeriesBaseChange R (N j) →+ DegreeLimitModule 𝔇 Vy j, Function.Injective ι ∧ (∀ g z, ι (ρ g • z) = g • ι z) ∧
      ∀ w, ∃ z, ι z = ((l : ℕ) : ∀ n, 𝔇.H n) ^ c j • w := by
    intro j
    obtain ⟨Θ, hΘj⟩ := hΘ j
    exact TorsionLatticeAction.lat π ρ Θ (fun n => 𝔇.s n yA) (fun g => ∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)))
      (fun g hg w => funext (hΘj.1 g hg w)) (fun w m => by rw [hΘj.2]; rfl) cf
      (fun i g n => by obtain ⟨k, hk⟩ := hcf i g n; rw [hk]; exact k.2) hρcf htr
      (ν j) (hν j) (hνl j) _ (ScaledCohomologyLattices.natCast_pow_mem_adjoin 𝔇 l B (c j)) (hνs j)
  obtain ⟨hh, kk, hk⟩ := ScaledCohomologyLattices.unit_dvd ((l : ℕ) : ∀ n, 𝔇.H n) (fun n => 𝔇.s n u₀) hu
  have hgu : ∀ n, 𝔇.s n u₀ ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) := fun n => ScaledCohomologyLattices.b_adj 𝔇 B n _ (hu0 n)
  have hρgu := hρC' (fun n => 𝔇.s n u₀) hgu
  have hρa := hρC' (fun n => 𝔇.ut n t - 𝔇.s n u₀) fun n => Subalgebra.sub_mem _ (ScaledCohomologyLattices.ut_mem_adjoin 𝔇 B t n) (hgu n)
  have hφ : (fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) =
      (fun n => 𝔇.ut n t - 𝔇.s n u₀) - (fun n => 𝔇.s n u₀) * (fun n => 𝔇.s n yA) := funext fun n => by
    rw [map_mul, map_add, map_one]; exact phiSplit _ _ _
  have hρφ : ρ (fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) =
      PowerSeriesModuleOperator.phi (π fun n => 𝔇.ut n t - 𝔇.s n u₀) (π fun n => 𝔇.s n u₀) := by
    rw [hφ, map_sub, map_mul, hρa, hρgu, hρy]; rfl
  have htor : ∀ j (w : DegreeLimitModule 𝔇 Vy j), (fun n => 𝔇.ut n t - 𝔇.s n (u₀ * (1 + yA))) • w = 0 →
      ∃ r : ℕ, ((l : ℕ) : ∀ n, 𝔇.H n) ^ r • w = 0 := by
    intro j w hw
    obtain ⟨N₀, hN⟩ := hT R (π fun n => 𝔇.ut n t - 𝔇.s n u₀) (π fun n => 𝔇.s n u₀) (N j)
    obtain ⟨ι, hi, hl, hs⟩ := hlat j
    exact TorsionLatticeAction.tors l ρ ι hi hl (c j) hs _ _ hh kk N₀ hk (fun z hz => by rw [hρgu]; exact hN z (hρφ ▸ hz)) w hw
  obtain ⟨α, β, hα, hx⟩ := cone_long_exact_limitCohomology hPC 𝔇 t (u₀ * (1 + yA)) Vy
  refine ⟨ρ, hρs, hρC', hρy, hρc, fun j => TorsionLatticeAction.plain l π (ν j) (hν j) (hνl j) (c j) (hνs j) (e₀ j), fun j => ?_,
    TorsionLatticeAction.zero l (W := DegreeLimitModule 𝔇 Vy 0) (e 0) _ (α 0) hα (hx 0).1 (htor 0)⟩
  obtain ⟨ι, hi, hl, hs⟩ := hlat j
  exact TorsionLatticeAction.cone l ρ (W₁ := DegreeLimitModule 𝔇 Vy (j + 1)) ι hi hl (c j) hs (e (j + 1)) _ (β j) (α (j + 1)) (hx j).2.1 (hx j).2.2
    (hx (j + 1)).1 (htor (j + 1))

end LocalizedLimitAnnihilation

theorem patchedOperatorRingIdentification_of_boundedTorsion (hT : T.PowerSeriesBoundedTorsion₂) : T.PatchedOperatorRingIdentification := by
  intro hPC hPP l _ E A' Δ Tp _ _ U 𝔇 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV _ hyp hprem hu
  obtain ⟨hA0, hA, -, hy, -, -, -, -, -, hu0, -, hB, -, ha, -⟩ := id hyp
  choose S c hS using hprem
  have hz : ∀ j, 𝔇.TopDegree + 1 ≤ j → Subsingleton (ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c j) := fun j hj => ScaledCohomologyLattices.nn_sub 𝔇 V₀ l c j hj
  have hf : ∀ j, ∃ t : Finset (ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c j), ∀ v : ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c j, ∃ coef : ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c j → A'.R,
      v = ∑ x ∈ t, ScaledCohomologyLattices.sig 𝔇 (coef x) • x := fun j => ScaledCohomologyLattices.nn_fin 𝔇 V₀ l c j (S j) (hS j)
  let iA : Algebra A'.R (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c) := ScaledCohomologyLattices.heckeQuotientAlgebra 𝔇 V₀ l c
  let iM : ∀ j, Module (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c) (ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c j) := ScaledCohomologyLattices.nfMod 𝔇 V₀ l c
  have hfinA : Module.Finite A'.R (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c) := ScaledCohomologyLattices.rFin _ (ScaledCohomologyLattices.sig 𝔇) _ _ hz hf
  have hnoeth : IsNoetherianRing (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c) :=
    isNoetherian_of_tower A'.R (isNoetherian_of_isNoetherianRing_of_finite A'.R (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c))
  have hfinN : ∀ j, Module.Finite (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c) (ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c j) := ScaledCohomologyLattices.rMod_fin _ (ScaledCohomologyLattices.sig 𝔇) _ _ hz hf
  have hΘ : ∀ j, ∃ Θ : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j), ScaledCohomologyLattices.IsCoefficientwiseShiftEquiv 𝔇 V₀ Vy yA B j Θ := by
    intro j
    obtain ⟨Θ, h1, h2, -⟩ := hPP A'.R Δ Tp U 𝔇 l 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV hyp j
    exact ⟨Θ, h1, h2⟩
  obtain ⟨ρ, h1, h2⟩ := LocalizedLimitAnnihilation.idAbs hT hPC 𝔇 l 𝒦₀ 𝒦 t u₀ yA Vy V₀ B (fun j => (hA0 V₀ j).some) (fun j => (hA Vy j).some)
    hy (fun n => hB n u₀ hu0) ha hu hΘ (ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c) (ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c) (ScaledCohomologyLattices.pii 𝔇 V₀ l c)
    Ideal.Quotient.mk_surjective c (fun j => (ScaledCohomologyLattices.ScaledCohomologyLattice 𝔇 V₀ l c j).subtype.toAddMonoidHom)
    (fun _ => Subtype.val_injective) (fun j g v => congrArg Subtype.val (ScaledCohomologyLattices.nf_smul 𝔇 V₀ l c j g v))
    (fun j v => ⟨⟨(((l : ℕ) : ∀ n, 𝔇.H n) ^ c j) • v, v, rfl⟩, rfl⟩) (ScaledCohomologyLattices.pii_zero 𝔇 V₀ l c)
  exact ⟨ScaledCohomologyLattices.LatticeOperatorRing 𝔇 V₀ l c, inferInstance, iA, hfinA, ScaledCohomologyLattices.ScaledCohomologyLatticeType 𝔇 V₀ l c, inferInstance, iM, hfinN, ScaledCohomologyLattices.pii 𝔇 V₀ l c, ρ,
    Ideal.Quotient.mk_surjective, h1, fun _ => rfl, h2⟩

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesQuotientDimension
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def psOver (B : CompleteNoetherianLocalAlgebra E) : CompleteNoetherianLocalAlgebra E :=
  have := B.complete
  have := ps_prec (σ := Unit) (O := B.R)
  { R := PowerSeries B.R
    complete := ⟨⟩
    lam := fun o ho => mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using B.lam o ho)
    res := fun r => by
      obtain ⟨o, ho⟩ := B.res (MvPowerSeries.constantCoeff r)
      exact ⟨o, mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using ho)⟩ }

theorem psOver_R (B : CompleteNoetherianLocalAlgebra E) : (psOver B).R = PowerSeries B.R := rfl

theorem locDim {S C : Type} [CommRing S] [CommRing C] (f : S →+* C) (hf : f.IsIntegral)
    (hi : Function.Injective f) (r : S) :
    ringKrullDim (Localization.Away (f r)) = ringKrullDim (Localization.Away r) := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral S C := ⟨hf⟩
  have h1 : (Localization.awayMap (algebraMap S C) r).IsIntegral := isIntegral_localization
  let _ := (Localization.awayMap f r).toAlgebra
  have : Algebra.IsIntegral (Localization.Away r) (Localization.Away (f r)) := ⟨h1⟩
  refine FramedDeformation.FiniteDomainLocalComplete.dim_eq ?_
  show Function.Injective (Localization.awayMap f r)
  rw [Localization.awayMap_injective_iff]
  intro a ha
  exact ⟨0, by simpa using hi (ha.trans (map_zero f).symm)⟩

theorem locSurj {S C : Type} [CommRing S] [CommRing C] (f : S →+* C) (hf : Function.Surjective f) (r : S) :
    Function.Surjective (Localization.awayMap f r) := by
  rw [Localization.awayMap_surjective_iff]
  intro a
  obtain ⟨b, rfl⟩ := hf a
  exact ⟨b, 0, by simp⟩

theorem addOneLe {a b : WithBot ℕ∞} (hb : b ≠ ⊤) (h : a + 1 ≤ b + 1) : a ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe b =>
      have hb' : b ≠ ⊤ := fun e => hb (by rw [e]; rfl)
      have h' : a + 1 ≤ b + 1 := by exact_mod_cast h
      have := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).1 h'
      exact_mod_cast this

theorem addOneEq {a b : WithBot ℕ∞} (hb : b ≠ ⊤) (h : a + 1 = b + 1) : a = b := by
  refine le_antisymm (addOneLe hb h.le) (addOneLe ?_ h.ge)
  rintro rfl
  apply hb
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h (WithBot.coe_ne_bot (a := (⊤ : ℕ∞) + 1))
  | coe c =>
    have h2 : (⊤ : ℕ∞) + 1 = c + 1 := WithBot.coe_injective h
    have h3 : c + 1 = ⊤ := h2.symm.trans (top_add _)
    rcases WithTop.add_eq_top.1 h3 with h4 | h4
    · exact congrArg WithBot.some h4
    · exact absurd h4 ENat.one_ne_top

theorem natNeTop (n : ℕ) : ((n : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
  intro h
  have h' : (((n : ℕ∞)) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
  exact ENat.natCast_ne_top n (WithBot.coe_injective h')

theorem topAddOne : (⊤ : WithBot ℕ∞) + 1 = ⊤ := rfl

end PowerSeriesQuotientDimension
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing PowerSeries

noncomputable section
namespace ChangeOfWeight

theorem powerSeriesDimensionBound_holds : ChangeOfWeight.T.PowerSeriesDimensionBound := by
  intro l _ E A' R _ _ _ a u ξ' _ fd hφ hu hl
  have hRn : IsNoetherianRing R := isNoetherian_of_tower A'.R inferInstance
  set q : Ideal R := ξ'.comap (C : R →+* R⟦X⟧) with hq_def
  have hqP : q.IsPrime := Ideal.comap_isPrime _ _
  set p₀ : Ideal A'.R := q.comap (algebraMap A'.R R) with hp₀_def
  have hp₀P : p₀.IsPrime := Ideal.comap_isPrime _ _
  have hp₀m : p₀ ≤ maximalIdeal A'.R := le_maximalIdeal hp₀P.ne_top
  let B0 : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal A' p₀ hp₀m
  let Ab : CompleteNoetherianLocalAlgebra E := PowerSeriesQuotientDimension.psOver B0
  have hlR : ((l : ℕ) : R) ∉ q := by
    rw [hq_def, Ideal.mem_comap, map_natCast]
    exact hl
  have hlA : ((l : ℕ) : A'.R) ∉ p₀ := by
    rw [hp₀_def, Ideal.mem_comap, map_natCast]
    exact hlR
  let ι : B0.R →+* R ⧸ q := Ideal.quotientMap q (algebraMap A'.R R) le_rfl
  have hιi : Function.Injective ι := Ideal.quotientMap_injective
  have hιf : ι.Finite := by
    have h1 : (ι.comp (Ideal.Quotient.mk p₀)).Finite := by
      have e : ι.comp (Ideal.Quotient.mk p₀) = (Ideal.Quotient.mk q).comp (algebraMap A'.R R) := by
        ext x; rfl
      rw [e]
      exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
        (RingHom.finite_algebraMap.2 inferInstance)
    exact RingHom.Finite.of_comp_finite h1
  have hD : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q
  let ιs : Ab.R →+* (R ⧸ q)⟦X⟧ := PowerSeries.map ι
  have hιsi : Function.Injective ιs := PowerSeriesQuotientDimension.mapInj ι hιi
  have hιsf : ιs.Finite := PowerSeriesQuotientDimension.psMapFinite ι hιf
  let σ : R⟦X⟧ →+* (R ⧸ q)⟦X⟧ := PowerSeries.map (Ideal.Quotient.mk q)
  have hσ : Function.Surjective σ := PowerSeriesQuotientDimension.mapSurj _ Ideal.Quotient.mk_surjective
  have hqfg : q.FG := IsNoetherian.noetherian q
  have hker : RingHom.ker σ ≤ ξ' := PowerSeriesQuotientDimension.mapMkKer q hqfg ξ' (fun r hr => hr)
  let πd := PowerSeriesQuotientDimension.quotFactorOfSurjective σ hσ ξ' hker
  have hπd : ∀ f, πd (σ f) = Ideal.Quotient.mk ξ' f := PowerSeriesQuotientDimension.quotFactorOfSurjective_apply σ hσ ξ' hker
  have hπs : Function.Surjective πd := fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨σ f, hπd f⟩
  set L : (R ⧸ q)⟦X⟧ := ιs ((l : ℕ) : Ab.R) with hL_def
  have hLnat : L = ((l : ℕ) : (R ⧸ q)⟦X⟧) := map_natCast _ _
  have hπL : πd L = ((l : ℕ) : R⟦X⟧ ⧸ ξ') := by rw [hLnat, map_natCast]
  have hπL0 : πd L ≠ 0 := by
    rw [hπL]
    intro h
    apply hl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  have hL0 : L ≠ 0 := fun h => hπL0 (by rw [h, map_zero])
  have huq : u ∉ q := by
    rw [hq_def, Ideal.mem_comap]
    exact hu
  have hx0 : σ (PowerSeriesModuleOperator.phi a u) ≠ 0 := by
    intro h
    have h1 := congrArg (coeff 1) h
    simp [PowerSeriesModuleOperator.phi, σ] at h1
    exact huq ((Ideal.Quotient.eq_zero_iff_mem).1 h1)
  have hxk : πd (σ (PowerSeriesModuleOperator.phi a u)) = 0 := by
    rw [hπd, Ideal.Quotient.eq_zero_iff_mem]
    exact hφ
  have hstep := PowerSeriesQuotientDimension.dimStep πd L hπs hL0 _ hx0 hxk
  rw [hπL] at hstep
  obtain ⟨n, hn⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top (A := A') (I := p₀) hp₀P.ne_top
  have hdl : ringKrullDim (Localization.Away ((l : ℕ) : A'.R ⧸ p₀)) + 1 = quotientKrullDim A' p₀ :=
    ChangeOfWeight.dimLocHolds l E A' p₀ fd hp₀P hlA
  have eD : ringKrullDim (Localization.Away ((l : ℕ) : R ⧸ q)) =
      ringKrullDim (Localization.Away ((l : ℕ) : A'.R ⧸ p₀)) := by
    have h := PowerSeriesQuotientDimension.locDim ι hιf.to_isIntegral hιi ((l : ℕ) : B0.R)
    rw [map_natCast] at h
    exact h
  have hlAb : ((l : ℕ) : Ab.R) ≠ 0 := fun h => hL0 (by rw [hL_def, h, map_zero])
  have eL : ringKrullDim (Localization.Away L) = ringKrullDim (Localization.Away ((l : ℕ) : Ab.R)) :=
    PowerSeriesQuotientDimension.locDim ιs hιsf.to_isIntegral hιsi _
  have hB0D : IsDomain B0.R := (show IsDomain (A'.R ⧸ p₀) from Ideal.Quotient.isDomain p₀)
  have hAbD : IsDomain Ab.R := (show IsDomain (PowerSeries B0.R) from inferInstance)
  have hbot : ringKrullDim (Localization.Away ((l : ℕ) : Ab.R ⧸ (⊥ : Ideal Ab.R))) + 1 = quotientKrullDim Ab ⊥ :=
    ChangeOfWeight.dimLocHolds l E Ab ⊥ fd Ideal.isPrime_bot (by rw [Ideal.mem_bot]; exact hlAb)
  have eBot : ringKrullDim (Localization.Away ((l : ℕ) : Ab.R ⧸ (⊥ : Ideal Ab.R))) =
      ringKrullDim (Localization.Away ((l : ℕ) : Ab.R)) := by
    have hi : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal Ab.R)) := fun x y h => by
      rwa [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h
    have h := PowerSeriesQuotientDimension.locDim (Ideal.Quotient.mk (⊥ : Ideal Ab.R))
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) hi ((l : ℕ) : Ab.R)
    rw [map_natCast] at h
    exact h
  have eKd : quotientKrullDim Ab ⊥ = ringKrullDim B0.R + 1 := by
    have h1 : quotientKrullDim Ab ⊥ = ringKrullDim Ab.R := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot Ab.R)
    have h2 : ringKrullDim (PowerSeries B0.R) = ringKrullDim B0.R + 1 := ImprimitiveImage.dim_ps_one _
    rw [h1]
    exact h2
  have eB0 : ringKrullDim B0.R = quotientKrullDim A' p₀ := rfl
  have hLn : ringKrullDim (Localization.Away L) = n := by
    rw [eL]
    refine PowerSeriesQuotientDimension.addOneEq (b := (n : WithBot ℕ∞)) (PowerSeriesQuotientDimension.natNeTop n) ?_
    rw [← eBot, hbot, eKd, eB0, hn]
  have hDn : ringKrullDim (Localization.Away ((l : ℕ) : R ⧸ q)) + 1 = n := by rw [eD, hdl, hn]
  have hTopDegree : ringKrullDim (Localization.Away ((l : ℕ) : R ⧸ q)) ≠ ⊤ := by
    intro h
    rw [h, PowerSeriesQuotientDimension.topAddOne] at hDn
    exact PowerSeriesQuotientDimension.natNeTop n hDn.symm
  refine ⟨PowerSeriesQuotientDimension.addOneLe hTopDegree (by rw [hDn, ← hLn]; exact hstep), fun hmin => ?_⟩
  let _ : Algebra (Localization.Away ((l : ℕ) : Ab.R)) (Localization.Away L) :=
    (Localization.awayMap ιs ((l : ℕ) : Ab.R)).toAlgebra
  have hfin : Module.Finite (Localization.Away ((l : ℕ) : Ab.R)) (Localization.Away L) :=
    RingHom.localization_away_map_finite _ _ _ _ ιs _ hιsf
  have hLD : IsDomain (Localization.Away L) := PowerSeriesQuotientDimension.locDom L hL0
  have hx : algebraMap _ (Localization.Away L) (σ (PowerSeriesModuleOperator.phi a u)) ≠ 0 := fun h =>
    hx0 (PowerSeriesQuotientDimension.locInj0 L hL0 (h.trans (map_zero _).symm))
  have hQ := PowerSeriesQuotientDimension.kerPrime πd L hπL0
  have hxQ : Ideal.span {algebraMap _ (Localization.Away L) (σ (PowerSeriesModuleOperator.phi a u))} ≤
      RingHom.ker (Localization.awayMap πd L) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, PowerSeriesQuotientDimension.awayMap_alg, hxk, map_zero]
  have hk : ∀ f, πd (σ f) = 0 ↔ f ∈ ξ' := fun f => by rw [hπd, Ideal.Quotient.eq_zero_iff_mem]
  have hmin2 : ∀ Q₀ : Ideal R⟦X⟧, Q₀.IsPrime → RingHom.ker σ ≤ Q₀ → PowerSeriesModuleOperator.phi a u ∈ Q₀ → Q₀ ≤ ξ' →
      Q₀ = ξ' := fun Q₀ hQ₀ hk₀ hφ₀ hle₀ => by
    refine hmin Q₀ hQ₀ ?_ hφ₀ hle₀
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    apply hk₀
    rw [RingHom.mem_ker]
    show PowerSeries.map (Ideal.Quotient.mk q) (C r) = 0
    rw [map_C, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  have hcat := ChangeOfWeight.dimCatCHolds l E Ab (Localization.Away L) fd hAbD hlAb _ _ hx hQ hxQ
    (PowerSeriesQuotientDimension.minTransport πd L σ hσ ξ' hk hπL0 (PowerSeriesModuleOperator.phi a u) hmin2)
  rw [PowerSeriesQuotientDimension.quotKerDim πd L hπs, hπL, hLn, ← hDn] at hcat
  exact PowerSeriesQuotientDimension.addOneEq hTopDegree hcat

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight

theorem plainConeHolds : T.PlainCone :=
  T.plainConeOf piConeHolds piPowHolds (patchedOperatorRingIdentification_of_boundedTorsion powerSeries_torsion_holds) powerSeriesQuotientLength_holds powerSeriesGoingDown_holds powerSeriesDimensionBound_holds powerSeries_point_holds lengthTransferUpToTorsion_holds dimensionTransferUpToTorsion_holds

end ChangeOfWeight
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.HeckeVariableExtension₂
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.StandardModuleFiniteness
section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : _root_.ChangeOfWeight.LocalDataAtP O} {s : ℕ} {ϖ : O}
theorem std_finite (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {A : Type}
    [CommRing A] [IsLocalRing A] [Algebra O A] [IsNoetherianRing A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (hV : hL.IsStd lam hlam I V) : Module.Finite A V.X := by
  obtain ⟨ε, hsm, -, -⟩ := hV
  let εl : V.X ≃ₗ[A] (classicalSpace lam s _root_.Finset.univ →ₗ[O] A ⧸ I) :=
    { ε with
      map_smul' := fun a x => by
        ext f
        change ε (a • x) f = (a • ε x) f
        rw [hsm, _root_.LinearMap.smul_apply, _root_.Algebra.smul_def, Ideal.Quotient.algebraMap_eq] }
  have : Module.Finite O (classicalSpace lam s _root_.Finset.univ) := Module.Finite.iff_fg.2 (classicalSpace_fg lam s _root_.Finset.univ)
  have : Module.Finite (A ⧸ I) (classicalSpace lam s _root_.Finset.univ →ₗ[O] A ⧸ I) := dual_finite _
  have : Module.Finite A (A ⧸ I) :=
    _root_.Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
  have : Module.Finite A (classicalSpace lam s _root_.Finset.univ →ₗ[O] A ⧸ I) := _root_.Module.Finite.trans (A ⧸ I) _
  exact _root_.Module.Finite.equiv εl.symm
end
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]
def StdOut (y : A) (A₀ : Subring A) (Vy V₀ : ProfiniteCoefficientModule A Δ) : Prop :=
  ProfiniteCoefficientModule.IsCokernelOfSmul y Vy V₀ ∧ (∀ v : V₀.X, y • v = 0) ∧ (∀ a' : A, ∃ b' ∈ A₀, ∃ c : A, a' = b' + y * c) ∧
    ∃ eV : Vy.X ≃+ (ℕ → V₀.X), (∀ δ v, eV (Vy.act δ v) = fun k => V₀.act δ (eV v k)) ∧
      (∀ c ∈ A₀, ∀ v, eV (c • v) = fun k => c • eV v k) ∧
      (∀ v k, eV (y • v) k = if k = 0 then 0 else eV v (k - 1)) ∧
      (∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) ∧
      ∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ V₀.F k) → v ∈ Vy.F i
end
section
variable {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [_root_.One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A'.R Δ Tp U) (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A'.R Δ)) (t : Tp) (uc : _root_.LocalLiftingRing.OE E) (y : A'.R) (Vy V₀ : ProfiniteCoefficientModule A'.R Δ)
  (δ : ℕ) (Ag : (𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l) → (𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l) → Prop)
def Con : Prop :=
  (∀ z : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l, z (𝔇.alg l y) = 0 → ‖z (𝔇.utT l t) / (uc : _root_.AutomorphyLiftingStatement.Ql l) - 1‖ < 1 →
    _root_.ChangeOfWeight.Good 𝒦₀ V₀ (_root_.RingHom.ker z) δ → (∀ o : _root_.LocalLiftingRing.OE E, z (𝔇.alg l (algebraMap (_root_.LocalLiftingRing.OE E) A'.R o)) = (o : _root_.AutomorphyLiftingStatement.Ql l)) →
    ∃ z' : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l, Ag z z' ∧ (∀ t, z' (𝔇.utT l t) = z (𝔇.utT l t)) ∧
      z' (𝔇.alg l y) = z (𝔇.utT l t) / (uc : _root_.AutomorphyLiftingStatement.Ql l) - 1 ∧ _root_.ChangeOfWeight.Good 𝒦 Vy (_root_.RingHom.ker z') δ) ∧
  ∀ z' : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l, (∃ (P' : Ideal (𝔇.Tr l)) (_ : P'.IsPrime), P' ≤ _root_.RingHom.ker z' ∧ 𝒦.Sup P' Vy) →
    ∃ z : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l, Ag z' z ∧ (∀ t, z (𝔇.utT l t) = z' (𝔇.utT l t)) ∧
      (_root_.ChangeOfWeight.Good 𝒦 Vy (_root_.RingHom.ker z') δ → _root_.ChangeOfWeight.Good 𝒦₀ V₀ (_root_.RingHom.ker z) δ) ∧
      ∀ (P' : Ideal (𝔇.Tr l)) (_ : P'.IsPrime), P' ≤ _root_.RingHom.ker z' → 𝒦.Sup P' Vy →
        ∃ (P : Ideal (𝔇.Tr l)) (_ : P.IsPrime), P ≤ _root_.RingHom.ker z ∧ 𝒦₀.Sup P V₀ ∧
          ringKrullDim (𝔇.Tr l ⧸ P') ≤ ringKrullDim (𝔇.Tr l ⧸ P)
theorem con_of (fd : FiniteDimensional ℚ_[l] E) (A₀ : Subring A'.R) (B : ∀ n, Subring (𝔇.H n))
    (h0 : IsAnchoredToPlainComplexes 𝔇 l 𝒦₀) (h1 : IsAnchoredToCones 𝔇 t (algebraMap (_root_.LocalLiftingRing.OE E) A'.R uc * (1 + y)) l 𝒦) (hst : StdOut y A₀ Vy V₀)
    (hyb : CoefficientExtensionForSubring 𝔇 y A₀ B) (halg : ∀ o : _root_.LocalLiftingRing.OE E, algebraMap (_root_.LocalLiftingRing.OE E) A'.R o ∈ A₀) (hV : Module.Finite A'.R V₀.X)
    (huc : uc ≠ 0)
    (hAg : ∀ z z' : 𝔇.Tr l →+* _root_.AutomorphyLiftingStatement.Ql l, (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) →
      z' (algebraMap _ (𝔇.Tr l) g) = z (algebraMap _ (𝔇.Tr l) g)) → (∀ a ∈ A₀, z' (𝔇.alg l a) = z (𝔇.alg l a)) → Ag z z') :
    Con 𝔇 𝒦₀ 𝒦 t uc y Vy V₀ δ Ag := by
  obtain ⟨hSes, hy0, hdec, eV, he1, he2, he3, he4, he5⟩ := hst
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hyb
  have hres : Finite (A'.R ⧸ maximalIdeal A'.R) := by
    have h := _root_.PolarisedDeformation.ca2.fin_pow fd A' 1
    rw [_root_.pow_one] at h
    exact h
  have hfin : ∀ j, ∃ (s : Finset (Pk.PlainCohomologyLimit 𝔇 V₀ j)) (c : ℕ), ∀ x : Pk.PlainCohomologyLimit 𝔇 V₀ j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V₀ j → A'.R,
      (((l : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ w ∈ s, (_root_.RingHom.pi fun n => 𝔇.s n) (coef w) • w := by
    intro j
    have hq := _root_.ChangeOfWeight.plainLimit_finite_holds A'.R Δ Tp U 𝔇 hres A'.complete V₀ hV j
    obtain ⟨s, hs⟩ := hq
    exact ⟨s, 0, fun y => by have hy := hs y; obtain ⟨coef, h⟩ := hy; exact ⟨coef, by rw [pow_zero, one_smul]; exact h⟩⟩
  have hpc := _root_.ChangeOfWeight.plainConeHolds l E A' Δ Tp U 𝔇 𝒦₀ 𝒦 t (algebraMap (_root_.LocalLiftingRing.OE E) A'.R uc) y Vy V₀ δ A₀ B eV fd
    h0 h1 hSes hy0 he1 he2 he3 he4 he5 (halg uc) hdec hB1 hB2 hB3 hB4 halg hfin (_root_.ChangeOfWeight.HeckeVariableExtension₂.alg_unit 𝔇 uc huc)
  obtain ⟨H1, H2⟩ := hpc
  refine ⟨fun z hz0 hsl hgood hlin => ?_, fun z' hP' => ?_⟩
  · have hzu := hlin uc
    have h1 := H1 z hlin hz0 (by rw [hzu]; exact hsl) hgood
    obtain ⟨z', hB', hA', -, hut', hy', hg'⟩ := h1
    exact ⟨z', hAg _ _ hB' hA', hut', by rw [hy', hzu], hg'⟩
  · have h2 := H2 z' hP'
    obtain ⟨z, -, hB, hA, hut, hgood, hdim⟩ := h2
    exact ⟨z, hAg _ _ hB hA, hut, hgood, hdim⟩
end
end NonPolarizableAndCovers.StandardModuleFiniteness
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.HeckeVariableExtension₂
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.PlainConeAtPoint
open NonPolarizableAndCovers.StandardModuleFiniteness
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E _root_.IwahoriModel.Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L _root_.IwahoriModel.Rank.r} {S : Finset (_root_.AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : _root_.ChangeOfWeight.WeightChangeSteps.Cx D Λp)
theorem stdOut (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (lam : _root_.ChangeOfWeight.WeightChangeSteps.Dom b) (a : Fin r → ℕ) :
    StdOut (A := b.A.R) b.y (_root_.ChangeOfWeight.HeckeVariableExtension₂.A0 (E := E) q r) (b.Vμ (lam, a, false)) (b.Vμ (lam, a, true)) := std_out b x hA lam a
theorem finV (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (μ : _root_.ChangeOfWeight.PatchingLocalRings.ClassicalWeightIndex b.LM.Emb _root_.IwahoriModel.Rank.r r) : Module.Finite b.A.R (b.Vμ μ).X :=
  @std_finite _ _ b.O' b.lO b.LocalRingAtRank b.s b.ϖ' b.hL μ.1.1 μ.1.2 b.A.R _ b.A.lr b.aO b.A.noeth _ _ (hA.std μ)
theorem point_agree_of_generators (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (hH : ChangeOfWeight.WeightChangeSteps.AutomorphicDatumConditions b x) (z z' : _root_.ChangeOfWeight.WeightChangeSteps.Tr b →+* _root_.AutomorphyLiftingStatement.Ql l)
    (hB : ∀ g : ∀ n, b.𝒜.𝔇.H n, (∀ n, g n ∈ (b.𝒬.sub (@maximalIdeal _ _ b.kA.lr) (_root_.ChangeOfWeight.HeckeVariableExtension₂.A0 q r) n).map
      ((b.W.φ n).toRingHom.comp _root_.MvPolynomial.C)) →
      z' (algebraMap _ (b.𝒜.𝔇.Tr l) g) = z (algebraMap _ (b.𝒜.𝔇.Tr l) g))
    (hA0 : ∀ a ∈ _root_.ChangeOfWeight.HeckeVariableExtension₂.A0 (E := E) q r, z' (b.𝒜.𝔇.alg l a) = z (b.𝒜.𝔇.alg l a)) : (_root_.ChangeOfWeight.WeightChangeSteps.PlainSetting b x).HeckeValuesAgree z z' := by
  have h1 : ∀ γ i, z' (b.𝒜.Th γ i) = z (b.𝒜.Th γ i) := fun γ i => by
    have e := hH.th γ i
    have h := hB (fun n => b.W.φ n (_root_.MvPolynomial.C (b.levelwiseMap n (γ n) i))) fun n =>
      _root_.Subring.mem_map.2 ⟨b.levelwiseMap n (γ n) i, thn_mem_sub b x hH n (γ n) i, _root_.rfl⟩
    exact ((congrArg z' e).trans h).trans (congrArg z e).symm
  have h2 : ∀ s, z' (b.𝒜.𝔇.alg l (b.sA s)) = z (b.𝒜.𝔇.alg l (b.sA s)) := fun s => hA0 _ (sA_mem b x hA s)
  exact ⟨h1, h2⟩
theorem plainConeAtStandardModule_of (uc : _root_.LocalLiftingRing.OE E) (𝒦 : DeltaFunctor (_root_.ChangeOfWeight.WeightChangeSteps.Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)) (lam : _root_.ChangeOfWeight.WeightChangeSteps.Dom b) (a : Fin r → ℕ)
    (h : Con (A' := b.A) b.𝒜.𝔇 b.𝒜.𝒦₀ 𝒦 b.LocalRingAtRank.t0c uc b.y (b.Vμ (lam, a, false)) (b.Vμ (lam, a, true)) x.δ
      (_root_.ChangeOfWeight.WeightChangeSteps.PlainSetting b x).HeckeValuesAgree) : ChangeOfWeight.WeightChangeSteps.PlainConeAtStandardModule b x uc 𝒦 lam a := h
theorem plainConeAtStandardModule_of_anch (hN : ChangeOfWeight.WeightChangeSteps.Need b x) (uc : _root_.LocalLiftingRing.OE E) (𝒦 : DeltaFunctor (_root_.ChangeOfWeight.WeightChangeSteps.Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)) (lam : _root_.ChangeOfWeight.WeightChangeSteps.Dom b)
    (a : Fin r → ℕ) (huc : uc ≠ 0) (hanch : IsAnchoredToCones b.𝒜.𝔇 b.LocalRingAtRank.t0c (_root_.ChangeOfWeight.WeightChangeSteps.slopeElement b uc) l 𝒦) : ChangeOfWeight.WeightChangeSteps.PlainConeAtStandardModule b x uc 𝒦 lam a := by
  have hst := stdOut b x hN.A lam a
  have hyb := coefficientExtensionForSubring_base b x IntegralDuality.natQ hN.A hN.H hst.2.2.1
  have h := con_of (A' := b.A) b.𝒜.𝔇 b.𝒜.𝒦₀ 𝒦 b.LocalRingAtRank.t0c uc b.y (b.Vμ (lam, a, false)) (b.Vμ (lam, a, true)) x.δ
    (_root_.ChangeOfWeight.WeightChangeSteps.PlainSetting b x).HeckeValuesAgree hN.A.fd (_root_.ChangeOfWeight.HeckeVariableExtension₂.A0 q r) _ b.𝒜.anchor₀ hanch hst hyb alg_mem_A0 (_root_.NonPolarizableAndCovers.PlainConeAtPoint.finV b x hN.A (lam, a, true)) huc
    (point_agree_of_generators b x hN.A hN.H)
  exact plainConeAtStandardModule_of b x uc 𝒦 lam a h
end
end NonPolarizableAndCovers.PlainConeAtPoint
end

theorem NonPolarizableAndCovers.plainCone_standardModules_holds : ChangeOfWeight.WeightChangeSteps.T.PcY := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN uc 𝒦 lam a huc hanch
  exact NonPolarizableAndCovers.PlainConeAtPoint.plainConeAtStandardModule_of_anch b x hN uc 𝒦 lam a huc hanch
end
