import Gln.Motives.AbelianVarieties.Model.BaseHypothesis
import Gln.Motives.AbelianVarieties.Model.Table
import Gln.Motives.AbelianVarieties.Covers.Curve.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Scaling Set
open AbelianMotives.Cloth (IsRed Drawn InPeriod above fil kf lift)
open GaussianFoundations (Lin Sheaves Places Flow Bdl)
open GaussianFoundations.Rules (IsOpenProfile)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto RegularPlace redAt)
open GaussianFoundations.Crossings (IsFrob Arith)
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {𝒵 : Flow} {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}
  {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ}

theorem inertia_le {p : ℕ} (h : p.Prime) {N : Subgroup GalQ} (o : IsOpen (N : Set GalQ))
    (un : ∀ (v : AlgebraicPrime) σ, v.p = p → v.IsInertia σ → σ ∈ N) : GaussianFoundations.Motives.inertia p ≤ N :=
  (GaussianFoundations.Motives.inertia_le (N.isClosed_of_isOpen o)).2 fun σ i => by
    have := (AlgebraicPrime.exists_pow_iff (σ := σ) h 1).1 (by simp only [pow_one]; exact i)
    obtain ⟨v, e, k⟩ := this
    exact un v σ e ⟨e ▸ h, fun x hx => by simpa only [pow_one] using k x hx⟩

theorem isRed_redAt {v : L.Place} {a : ℝ} (reg : RegularPlace v) (pos : 0 < a) : IsRed v a (R := (GaussianFoundations.Motives.Loc v a).Sub Unit) (.ofSpec (redAt v a)) := by
  refine ⟨⟨(redAt v a).rk_eq⟩, fun X Y => ?_⟩
  show a * GaussianFoundations.exc (redAt v a X) (redAt v a Y) = _
  rw [GaussianFoundations.SlidingFunctions.Curves.excTo_eq_locDist _ _ _ pos.le, reg.locDist_eq pos, GaussianFoundations.dist_eq_two_mul_excess,
    (redAt v a).rk_eq, (redAt v a).rk_eq]
  ring

theorem placesOver_rpOf_eq_primes (q : Nat.Primes) : placesOver Zn.D (rationalPrimeOfIndex q) = placesOver Zn.primes q := by
  rw [placesOver, placesOver, Zn.div_rpOf_eq_primes_div]

theorem eq_rpOf_of_prime_eq {ω : PrimePlace L} {q : Nat.Primes} (e : (Zn.pri ω).p = q) : ω.1 = rationalPrimeOfIndex q := by
  rw [← e, Zn.divisor_underlyingPrime_p, rpOf_natOf_eq]

namespace Tied
variable (t : Tied Zn c γ) {q : Nat.Primes}
include t

theorem arith : Arith c :=
  have := GaussianFoundations.Zeros.riemann GaussianFoundations.Main.riemann
  GaussianFoundations.Crossings.arith t.isMatch.arithmetic

theorem drawn (h : 5 ≤ q.val) : Drawn c q := ⟨Zn.primes.div q, Zn.primes.div_nonneg q, t.ord_eq q h⟩

theorem above_eq (h : 5 ≤ q.val) : above c q = placesOver Zn.primes q :=
  withDensity_congr_ae ((t.ord_eq q h).mono fun _ e => congrArg ENNReal.ofReal e.symm)

theorem ae_of_above {P : Nat.Primes → L.Place → Prop} (h : ∀ q, 5 ≤ q.val → ∀ᵐ v ∂above c q, P q v) :
    ∀ᵐ ω ∂allPlaces Zn.D, ∀ q : Nat.Primes, 5 ≤ q.val → (Zn.pri ω).p = q → P q ω.2 := by
  refine (ae_allPlaces _).2 fun r => ae_all_iff.2 fun q => ?_
  by_cases l : 5 ≤ q.val
  · by_cases e : r = rationalPrimeOfIndex q
    · have := h q l
      rw [t.above_eq l, ← placesOver_rpOf_eq_primes, ← e] at this
      exact this.mono fun _ k _ _ => k
    · exact .of_forall fun v _ k => (e (eq_rpOf_of_prime_eq k)).elim
  · exact .of_forall fun v k => (l k).elim

theorem ae_above {P : PrimePlace L → Prop} (h : ∀ᵐ ω ∂allPlaces Zn.D, P ω) (l : 5 ≤ q.val) : ∀ᵐ v ∂above c q, P (rationalPrimeOfIndex q, v) := by
  rw [t.above_eq l, ← placesOver_rpOf_eq_primes]
  exact (ae_allPlaces _).1 h _

theorem measurePreserving_underlyingPrime (l : 5 ≤ q.val) : MeasurePreserving (fun v => Zn.pri (rationalPrimeOfIndex q, v)) (above c q) (AlgebraicPrime.lawAt q) := by
  have a := Zn.measurePreserving_underlyingPrime.restrict_preimage (s := {u : AlgebraicPrime | u.p = q}) (AlgebraicPrime.measurableSet_p (· = q.val))
  have e : Zn.pri ⁻¹' {u : AlgebraicPrime | u.p = q} = {ω | ω.1 = rationalPrimeOfIndex q} :=
    Set.ext fun ω => ⟨eq_rpOf_of_prime_eq, fun k => (Zn.divisor_underlyingPrime_p ω).trans ((congrArg natOf k).trans (natOf_rpOf_of_prime (.inr q.2)))⟩
  rw [e, restrict_allPlaces, AlgebraicPrime.volume_restrict (.inr q.2), placesOver_rpOf_eq_primes, ← t.above_eq l] at a
  exact a.comp ⟨measurable_prodMk_left, rfl⟩

theorem ae_isRed : ∀ᵐ ω ∂allPlaces Zn.D, ∀ q : Nat.Primes, 5 ≤ q.val → (Zn.pri ω).p = q →
    0 < c.ord q ω.2 ∧ ∀ Δ > 0, IsRed ω.2 (Δ * c.ord q ω.2) (redTo Zn.D ω Δ) := by
  have a : ∀ᵐ ω ∂allPlaces Zn.D, GaussianFoundations.Motives.LiesOver Zn.D ω.1 ω.2 := (ae_allPlaces _).2 (GaussianFoundations.Motives.ae_liesOver _)
  have b := t.ae_of_above (P := fun q v => Zn.primes.ord q v = c.ord q v) fun q l => (withDensity_absolutelyContinuous _ _).ae_le (t.ord_eq q l)
  filter_upwards [a, b] with ω o k q l e
  have E : c.ord q ω.2 = Zn.D.ord ω.1 ω.2 := by
    rw [← k q l e, eq_rpOf_of_prime_eq e, GaussianFoundations.PrimeDivisors.ord, GaussianFoundations.PrimeDivisors.ord, Zn.div_rpOf_eq_primes_div]
  rw [E]
  exact ⟨o.pos, fun Δ p => isRed_redAt o.regular (mul_pos p o.pos)⟩

end Tied

end ShtukaTheory.ModelOverPrimes
