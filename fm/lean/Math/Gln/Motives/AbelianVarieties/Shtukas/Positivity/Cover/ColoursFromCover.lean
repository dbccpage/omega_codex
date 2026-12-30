import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.StageLattice
import Gln.Motives.AbelianVarieties.Shtukas.Model.Defs
import Gln.Motives.AbelianVarieties.Model.BaseHypothesis
import Gln.Motives.AbelianVarieties.Covers.Curve.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

structure Fit (Zn : Zones L) (c : GaussianFoundations.Curve L 𝒵) (γ : 𝒵 →ₜ* GalQ) : Prop extends Tied Zn c γ where
  realised : Realised c γ
  parts {𝒵' : Flow} (π : Onto 𝒵 𝒵') {p : Nat.Primes} {θ U} : 𝒵'.Lie → 5 ≤ p.val → IsFrob c π p θ → MeasurableSet U →
    IsPart Zn.primes p (θ ⁻¹' U)

structure Carries (X : Colours 𝒲) (I : 𝒲.In S) (c : GaussianFoundations.Curve L 𝒵) (π₀ : Onto 𝒵 (Z.flow X.G)) : Prop where
  five : 5 ≤ X.q₀
  frob (q : Nat.Primes) : X.q₀ ≤ q.val → ∃ θ, IsFrob c π₀ q θ ∧ ∀ ω, 𝒲.char ω = q.val → X.g ω = (θ (I.site ω).v).g
  av {Ω : Type} [Finite Ω] [Nonempty Ω] {C : 𝒲.Place → 𝒲.Flag Ω} : X.Step C → ∃ m : PrimePlace L → 𝒲.Flag Ω, Marks Zn.D m ∧
    (∀ ω, C ω = m (I.site ω).x) ∧ (∀ x ∉ S.good, m x = 0) ∧ GaussianFoundations.Flag.map (X.hn C) I.sub = av Zn.D fun x => GaussianFoundations.Flag.map (m x) I.sub

namespace Tied
variable (t : Tied Zn c γ) {p : Nat.Primes} (I : 𝒲.In S)
include t

theorem arith : GaussianFoundations.Crossings.Arith c :=
  have := GaussianFoundations.Zeros.riemann GaussianFoundations.Main.riemann
  GaussianFoundations.Crossings.arith t.isMatch.arithmetic

theorem real (x : ℝ) : γ (𝒵.real x) = 1 := (fun _ => GaussianFoundations.Motives.Conductors.map_real γ x) t

theorem drawn (h : 5 ≤ p.val) : AbelianMotives.Cloth.Drawn c p := ⟨_, Zn.primes.div_nonneg p, t.ord_eq p h⟩

theorem placesOver_eq (h : 5 ≤ p.val) : GaussianFoundations.Integers.placesOver Zn.primes p = AbelianMotives.Cloth.above c p :=
  withDensity_congr_ae ((t.ord_eq p h).fun_comp ENNReal.ofReal)

theorem law (h : 5 ≤ p.val) : MeasurePreserving (fun ω => (I.site ω).v) (𝒲.above p.val) (AbelianMotives.Cloth.above c p) := by
  have m : MeasurableSet {x : Site S | x.pri.p = p.val} := Site.measurePreserving_underlyingPrime.measurable (AlgebraicPrime.measurableSet_p (· = p.val))
  have e : I.site ⁻¹' {x : Site S | x.pri.p = p.val} = {ω | 𝒲.char ω = p.val} := Set.ext fun ω => (I.char_site ω).congr_left.symm
  have l := I.law_site.restrict_preimage m
  rw [e] at l
  rw [← placesOver_eq t h]
  exact (Site.measurePreserving_v p).comp l

theorem ae_ord (h : 5 ≤ p.val) : ∀ᵐ ω ∂𝒲.above p.val, (I.site ω).ord = c.ord p (I.site ω).v := by
  have a : ∀ᵐ v ∂AbelianMotives.Cloth.above c p, Zn.primes.ord p v = c.ord p v := (withDensity_absolutelyContinuous _ _).ae_le (t.ord_eq p h)
  filter_upwards [(law t I h).quasiMeasurePreserving.ae a, 𝒲.ae_above p.val] with ω e k
  exact ((I.site ω).ord_eq ((I.char_site ω).symm.trans k)).trans e

theorem ae_frob (h : 5 ≤ p.val) : ∀ᵐ ω ∂𝒲.above p.val, GaussianFoundations.Motives.IsFrobenius p.val (𝒲.frob ω) ∧ ∀ (j : ℕ), ∀ u ∈ c.stab (I.site ω).v,
    𝒵.pos u = j * Real.log p.val → (γ u)⁻¹ * 𝒲.frob ω ^ j ∈ GaussianFoundations.Motives.inertia p.val := by
  have := arith t
  have a := t.frob p h
  rw [placesOver_eq t h] at a
  have q := (law t I h).quasiMeasurePreserving
  filter_upwards [q.ae a, q.ae (AbelianMotives.Cloth.ae_above_iff.2 (GaussianFoundations.Crossings.ae_over c p)), 𝒲.ae_above p.val] with ω a o k
  have pr : (𝒲.char ω).Prime := k ▸ p.2
  have e : (𝒲.pri ω).p = p.val := (𝒲.underlyingPrime_p_eq_char ω).trans k
  have F : (𝒲.pri ω).IsFrob (𝒲.frob ω) := (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr pr)])).conj _
  have one (z) (m : z ∈ c.stab (I.site ω).v) (l : 𝒵.pos z = Real.log p.val) :
      (γ z : GalQ ⧸ GaussianFoundations.Motives.inertia p.val) = 𝒲.frob ω := by
    obtain ⟨σ, s, i⟩ := a _ (Zn.selects_prime_of_liesOver (I.site ω).liesOver) z m l
    have s' : (𝒲.pri ω).IsFrob σ := I.prime_site ω ▸ s
    have n : GaussianFoundations.Motives.InInertia p.val (σ⁻¹ * 𝒲.frob ω) := by
      obtain ⟨P, a, b, d⟩ := (AlgebraicPrime.exists_pow_iff (σ := σ⁻¹ * 𝒲.frob ω) p.2 1).2 ⟨_, e, by simpa only [pow_one] using (s'.isInertia F).2⟩
      exact ⟨P, a, b, by simpa only [pow_one] using d⟩
    exact (QuotientGroup.eq.2 i).symm.trans (QuotientGroup.eq.2 n.mem)
  refine ⟨(AlgebraicPrime.exists_pow_iff p.2 p.val).2 ⟨_, e, e ▸ F.2⟩, fun j u m l => QuotientGroup.eq.1 ?_⟩
  obtain ⟨x, mx, lx⟩ := o.length.mem
  have := one (u / x ^ j * x) (mul_mem (div_mem m (pow_mem mx j)) mx) (by simp [l, lx])
  rw [map_mul, map_div, map_pow, QuotientGroup.mk_mul, QuotientGroup.mk_div, QuotientGroup.mk_pow, one x mx lx, mul_eq_right, div_eq_one] at this
  rw [this, QuotientGroup.mk_pow]

end Tied

theorem inertia_le {p : ℕ} (h : p.Prime) {N : Subgroup GalQ} (o : IsOpen (N : Set GalQ))
    (un : ∀ (v : AlgebraicPrime) σ, v.p = p → v.IsInertia σ → σ ∈ N) : GaussianFoundations.Motives.inertia p ≤ N := by
  refine (GaussianFoundations.Motives.inertia_le (N.isClosed_of_isOpen o)).2 fun σ ⟨P, a, b, d⟩ => ?_
  obtain ⟨v, e, k⟩ := (AlgebraicPrime.exists_pow_iff (σ := σ) h 1).1 ⟨P, a, b, by simpa only [pow_one] using d⟩
  exact un v σ e ⟨e ▸ h, by simpa only [pow_one] using k⟩

open scoped Matrix.Norms.Operator in
theorem Embeds.lie {G : QGroup} {r : URep G} (h : Embeds r) : (Z.flow G).Lie := by
  obtain ⟨C, -, a⟩ := h
  let ρ : Z G →* ℝ × Matrix r.ι r.ι ℂ := ⟨⟨fun z => (z.R, r.σ z.g), by simp⟩, by simp⟩
  exact GaussianFoundations.Galois.noSmallSubgroups_of_injective ρ (Z.continuous_R.prodMk (r.continuous.comp Z.continuous_g)) fun x y e =>
    Z.ext (Real.exp_injective (congrArg Prod.fst e)) (a.injective (congrArg Prod.snd e))

end ShtukaTheory.Positive.Cover
