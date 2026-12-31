import Gln.PadicHodgeTheory.DeRham.PeriodRings.DeRhamPeriodRing
import Gln.PadicHodgeTheory.DeRham.Invariants.Hilbert90
import Gln.PadicHodgeTheory.DeRham.PeriodRings.PeriodMatrix

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

namespace DescentAux

theorem isLift_comp {g h : PadicAbsoluteGaloisGroup₃ p} {φ ψ : DeRhamPeriodRingPlus p →+* DeRhamPeriodRingPlus p} (hφ : IsLift g φ) (hψ : IsLift h ψ) :
    IsLift (g * h) (φ.comp ψ) := by
  intro a
  rw [RingHom.comp_apply, hψ, hφ]
  congr 1
  ext1 n
  simp only [WittVector.map_coeff, ← smul_flat_def, mul_smul]

theorem exists_pow_le {δ : ℝ} (pos : 0 < δ) : ∃ m : ℕ, 𝐪 ^ m ≤ δ := by
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos (inv_lt_one_of_one_lt₀ this)
  exact ⟨m, hm.le⟩

end DescentAux

open DescentAux in
theorem hasWeightsIn_of_eigen {w : ℕ} {δ : ℝ} (pos : 0 < δ) (Z : ℕ → ℕ → Matrix d d (ExtendedRobbaInterval p))
    (cauchy : ∀ k K i j, tI p ^ K ∣ (Z k (K + 1) - Z k K) i j)
    (eigen : ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ k K i j, tI p ^ K ∣ (star ρ g (Z k K) - (1 + cyclotomicCharSubOne g) ^ k • Z k K) i j)
    (unit : thetaI p (∑ k ∈ Finset.range (w + 1), Z k 1).det ≠ 0) : HasWeightsIn ρ w := by
  obtain ⟨j, θ, hj, hθ, hker, hfil, hlift, ht, hcomp, hunit⟩ := exists_hom_to_deRhamPeriodRingPlus p
  choose φ hφ huniq using fun g : PadicAbsoluteGaloisGroup₃ p => existsUnique_lift g
  have φ_mul : ∀ g h x, φ (g * h) x = φ g (φ h x) := fun g h x => by
    rw [← huniq (g * h) _ (isLift_comp (hφ g) (hφ h))]; rfl
  set ι : ℤ_[p] →+* DeRhamPeriodRingPlus p := (iota p).comp (zW p) with hι
  have ιj : ∀ x : ℤ_[p], j (algebraMap ℚ_[p] (ExtendedRobbaInterval p) x) = ι x := fun x => by rw [← jI_zW_eq_algebraMap, hj]; rfl
  have φι : ∀ g x, φ g (ι x) = ι x := fun g x => by
    change φ g (iota p (zW p x)) = iota p (zW p x)
    rw [hφ g, map_padicIntToAinf]
  let c : PadicAbsoluteGaloisGroup₃ p →* DeRhamPeriodRingPlus p := ι.toMonoidHom.comp ((Units.coeHom ℤ_[p]).comp (chi p))
  have jc : ∀ g (k : ℕ) (b : ExtendedRobbaInterval p), j ((1 + cyclotomicCharSubOne g) ^ k • b) = c g ^ k * j b := fun g k b => by
    rw [Algebra.smul_def, map_mul, map_pow, map_pow, cyclotomicCharSubOne, add_sub_cancel, ιj]; rfl
  let R : PadicAbsoluteGaloisGroup₃ p →* Matrix d d (DeRhamPeriodRingPlus p) := (ι.mapMatrix : Matrix d d ℤ_[p] →+* _).toMonoidHom.comp ρ
  have φt : ∀ g, φ g (j (tI p)) = c g * j (tI p) := fun g => by
    rw [(hlift g _ (hφ g)).1, smul_period, ← pow_one (1 + cyclotomicCharSubOne g), jc, pow_one]
  have hker' : ∀ x, θ x = 0 ↔ j (tI p) ∣ x := fun x => by
    rw [← RingHom.mem_ker, hker, hfil, Ideal.mem_span_singleton]
  have := θ.domain_nontrivial
  have hc1 : IsAdicComplete (Ideal.span {j (tI p)}) (DeRhamPeriodRingPlus p) := hfil ▸ hcomp
  have hc2 : IsAdicComplete (RingHom.ker θ) (DeRhamPeriodRingPlus p) := hker ▸ hcomp
  have lim : ∀ k a b, ∃ L, ∀ K, j (tI p) ^ K ∣ j (Z k K a b) - L := fun k a b => exists_lim fun K => by
    simpa using map_dvd j (cauchy k K a b)
  choose z hz using lim
  obtain ⟨m, hm⟩ := exists_pow_le (p := p) pos
  have pm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have θε : θ (j (ainfToRobbaInterval p (WittVector.teichmuller p (rt m (flat (eps p)))))) = toC p ((eps p).1 m) := by
    rw [hθ, thetaInterval_toInterval, theta_teichmuller, sharp_root_flat]
  obtain ⟨ζ, hζ, θζ⟩ := exists_root_lift θ hunit pm
    (x := j (ainfToRobbaInterval p (WittVector.teichmuller p (rt m (flat (eps p))))))
    (by rw [θε, ← map_pow, (eps_prim m).pow_eq_one, map_one])
  rw [θε] at θζ
  have θφζ : ∀ g, θ (φ g ζ) = toC p (g • (eps p).1 m) := fun g => by
    rw [(hlift g _ (hφ g)).2, θζ, galoisPadicComplex_toPadicComplex]
  have : Finite (PadicAbsoluteGaloisGroup₃ p ⧸ MulAction.stabilizer (PadicAbsoluteGaloisGroup₃ p) ((eps p).1 m)) :=
    have := (finite_orbit_padicAlgClIntegers ((eps p).1 m)).to_subtype
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (PadicAbsoluteGaloisGroup₃ p) ((eps p).1 m))
  obtain ⟨M, N, h1, h2⟩ := exists_period_matrix φ φ_mul c (fun g h => φι g _) R (fun g h a b => φι g _) ht
    (exists_associated fun x hx => hunit x fun h => hx ((hker' x).1 h)) φt
    (MulAction.stabilizer (PadicAbsoluteGaloisGroup₃ p) ((eps p).1 m)) ζ
    (fun u hu => root_lift_unique θ hunit pm (by rw [← map_pow, hζ, map_one]) hζ (by
      rw [θφζ, θζ, MulAction.mem_stabilizer_iff.1 hu]))
    (fun g hg => hunit _ fun h => hg (by
      rw [map_sub, θφζ, θζ, sub_eq_zero] at h
      exact (toPadicComplex_injective h).symm))
    w (fun k => Matrix.of (z k))
    (fun u hu k => by
      refine Matrix.ext fun a b => ?_
      refine sub_eq_zero.1 (eq_zero_of_dvd (t := j (tI p)) fun K => ?_)
      have e1 := map_dvd j (eigen u (((smul_eps_eq_iff u m).1 hu).trans hm) k K a b)
      have e2 : j (star ρ u (Z k K) a b) = ∑ x, φ u (j (Z k K a x)) * R u⁻¹ x b := by
        rw [star, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, (hlift u _ (hφ u)).1]
        exact congrArg _ (ιj _)
      rw [map_pow, Matrix.sub_apply, map_sub, Matrix.smul_apply, jc, e2] at e1
      have e3 : j (tI p) ^ K ∣ ∑ x, φ u (j (Z k K a x) - z k a x) * R u⁻¹ x b :=
        Finset.dvd_sum fun x _ => Dvd.dvd.mul_right (by
          refine Dvd.dvd.trans ?_ (map_dvd (φ u) (hz k a x K))
          rw [map_pow, φt, mul_pow]
          exact dvd_mul_left _ _) _
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib] at e3
      have e4 := (e1.sub e3).add ((hz k a b K).mul_left (c u ^ k))
      convert e4 using 1
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      ring)
    (hunit _ (by
      rw [← hθ, ← RingHom.comp_apply, RingHom.map_det] at unit
      rw [RingHom.map_det]
      convert unit using 2
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Matrix.ext fun a b => ?_
      have := (hker' _).2 (pow_one (j (tI p)) ▸ hz k a b 1)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm))
  exact ⟨M, N, j (tI p), hfil, h1, fun g ψ hψ => huniq g ψ hψ ▸ h2 g⟩

end DeRhamLocal
