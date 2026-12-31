import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import Gln.GaussianModel.Foundations.Statement.RiemannHypothesisMotives
import Gln.GaussianModel.Foundations.Motives.Conductors.GaloisCharacters

noncomputable section
namespace SteinbergRankThree.Full
open Filter Automorphic NumberField GaussianFoundations GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors
open Complex (I exp)

variable {Y : Flow} {H : Subgroup Y}

theorem isChar_exp_pos (Y : Flow) (τ : ℝ) : IsChar 1 fun z : Y => exp (τ * Y.pos z * I) :=
  isChar_one_iff.2 ⟨by have := Y.continuous_pos; fun_prop, fun _ => by simp [Complex.norm_exp], fun _ _ => by
    simp [Y.pos_mul, mul_add, add_mul, Complex.exp_add]⟩

theorem isChar_induced (o : IsOpen (H : Set Y)) {d} {f : H → ℂ} (c : IsChar d f) : IsChar (H.index * d) (ind f) := by
  have := Curve.finite_cosets o
  refine Curve.char_induction (P := fun d f => IsChar (H.index * d) (ind f)) c ((isChar_const 0).of_eq rfl (by simp [ind]))
    (fun _ _ a b => (a.add b).of_eq (mul_add ..).symm fun z => ?_) fun ρ k u irr => ?_
  · exact (finsum_add_distrib (Set.toFinite _) (Set.toFinite _)).symm.trans (finsum_congr fun _ => by split <;> simp)
  obtain ⟨σ, τ, dim, e, -⟩ := Curve.exists_untwisted o ρ k u irr
  exact ((isChar_trace σ.hom σ.continuous fun z => Matrix.mem_unitaryGroup_iff.2 (by rw [← σ.unitary, ← map_mul, mul_inv_cancel, map_one])).mul
    (isChar_exp_pos Y τ)).of_eq ((mul_one _).trans (dim.trans (by simp))) fun z => (e z).symm

theorem exists_dirichlet_eq (ψ : Hecke ℚ) : ∃ m ≠ 0, ∃ (χ : (ZMod m)ˣ →* ℂ) (τ : ℝ), ∀ n : ℕ, n ≠ 0 → ∀ u : (ZMod m)ˣ, u.1 = n →
    ψ.χ (.span {(n : 𝓞 ℚ)}) = χ u * exp (τ * Real.log n * I) := by
  obtain ⟨m, ne, mem⟩ : ∃ m : ℕ, m ≠ 0 ∧ (m : 𝓞 ℚ) ∈ ψ.𝔪 := ⟨_, mt Ideal.absNorm_eq_zero_iff.1 ψ.ne_bot, ψ.𝔪.absNorm_mem⟩
  have : NeZero m := ⟨ne⟩
  let f (n : ℕ) := ψ.χ (.span {(n : 𝓞 ℚ)}) / exp (ψ.t Rat.infinitePlace * Real.log n * I)
  have mul {a b} (p : a ≠ 0) (q : b ≠ 0) : f (a * b) = f a * f b := by
    simp only [f]
    rw [Nat.cast_mul, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, map_mul, Real.log_mul (mod_cast p) (mod_cast q),
      Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, mul_div_mul_comm]
  have one {n : ℕ} (p : n ≠ 0) (e : (n : ZMod m) = 1) : f n = 1 := by
    obtain ⟨c, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 n m).1 (by simp [e])
    refine (div_eq_one_iff_eq (Complex.exp_ne_zero _)).2 ?_
    rw [ψ.principal _ (mod_cast p) (ψ.𝔪.mem_of_dvd ⟨c, by simpa using congrArg (Int.cast (R := 𝓞 ℚ)) e⟩ mem),
      Fintype.prod_subsingleton _ Rat.infinitePlace]
    simp [p, Complex.cpow_def]; ring_nf
  have ok (u : (ZMod m)ˣ) : u.1.val + m ≠ 0 := by omega
  have same {n : ℕ} (p : n ≠ 0) (u : (ZMod m)ˣ) (e : u.1 = n) : f n = f (u.1.val + m) :=
    left_inv_eq_right_inv (a := f (u⁻¹.1.val + m)) ((mul p (ok _)).symm.trans (one (mul_ne_zero p (ok _)) (by simp [← e])))
      ((mul (ok _) (ok _)).symm.trans (one (mul_ne_zero (ok _) (ok _)) (by simp)))
  exact ⟨m, ne, ⟨⟨fun u => f (u.1.val + m), one (ok _) (by simp)⟩, fun u v => (same (mul_ne_zero (ok u) (ok v)) _ (by simp)).symm.trans (mul (ok _) (ok _))⟩,
    _, fun n p u e => (div_eq_iff (Complex.exp_ne_zero _)).1 (same p u e)⟩

open Rat.HeightOneSpectrum in
theorem asIdeal_rat (v : Place ℚ) : v.asIdeal = .span {(natGenerator v : 𝓞 ℚ)} := by
  simpa [Ideal.map_span, Ideal.comap_map_of_bijective _ (RingEquiv.bijective _)] using
    congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v).symm

theorem pnorm_rat (v : Place ℚ) : pnorm v = Rat.HeightOneSpectrum.natGenerator v := by
  rw [pnorm, asIdeal_rat, Ideal.absNorm_span_natCast, RingOfIntegers.rank]; simp

theorem place_rat (v : Place ℚ) : (pnorm v).Prime ∧ v.asIdeal = .span {(pnorm v : 𝓞 ℚ)} :=
  pnorm_rat v ▸ ⟨Rat.HeightOneSpectrum.prime_natGenerator v, asIdeal_rat v⟩

theorem injective_pnorm_rat : Function.Injective fun v : Place ℚ => pnorm v := fun v w e =>
  IsDedekindDomain.HeightOneSpectrum.ext (by rw [(place_rat v).2, (place_rat w).2]; simp only [e])

theorem localSum_of_rat (g : ℕ → ℕ → ℂ) {p j : ℕ} (h : p.Prime) (pos : 0 < j) :
    localSum (fun v : Place ℚ => g (pnorm v)) (p ^ j) = Real.log p * g p j := by
  have : Maass.Legs.primesAbove ℚ ⟨p, h⟩ = {Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, h⟩} := Finset.ext fun v => by
    exact Iff.symm <| Finset.mem_singleton.trans <| (Equiv.eq_symm_apply _).trans <| Subtype.ext_iff.trans <| .symm
      ⟨fun m => (pnorm_rat v).symm.trans (((place_rat v).1.pow_eq_iff).1 (Tower.pnorm_eq_pow m).symm).1.symm,
      fun e => Maass.Legs.mem_primesAbove_of_eq ((pnorm_rat v).trans e)⟩
  have e : pnorm (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, h⟩ : Place ℚ) = p :=
    (pnorm_rat _).trans (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _))
  refine (Tower.localSum_eq (p := ⟨p, h⟩) _ pos).trans ?_
  rw [this, Finset.sum_singleton, e, show Tower.degree _ = 1 from (congrArg _ e).trans (ArithmeticFunction.cardFactors_apply_prime h)]
  simp

theorem exists_hecke_rat (𝒢 : SlidingFunctions.Consequences.Lift Y) (pos : ∀ p : ℕ, p.Prime → Y.pos (𝒢.frob p) = Real.log p) (ψ : Hecke ℚ) :
    ∃ χ, IsChar 1 χ ∧ ∀ᶠ v : Place ℚ in cofinite, χ (𝒢.frob (pnorm v)) = ψ.χ v.asIdeal := by
  obtain ⟨m, ne, χ, τ, e⟩ := exists_dirichlet_eq ψ
  have : NeZero m := ⟨ne⟩
  obtain ⟨c, o, h⟩ := exists_cyclotomic m
  have cont : Continuous (χ.comp c) := continuous_of_continuousAt_one (χ.comp c) <| EventuallyEq.continuousAt (y := 1) <|
    mem_of_superset (o.mem_nhds c.ker.one_mem) fun σ m => by simp [c.mem_ker.1 m]
  refine ⟨_, (isChar_one_iff.2 ⟨cont, fun _ => (χ.isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one, map_mul _⟩ |>.comp 𝒢.galois.1 𝒢.galois.2).mul
    (isChar_exp_pos Y τ), ?_⟩
  filter_upwards [injective_pnorm_rat.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop m)] with v lt
  obtain ⟨p, span⟩ := place_rat v
  obtain ⟨σ, f, i⟩ := 𝒢.isFrobenius p
  obtain ⟨ker, val⟩ := h _ p (Nat.coprime_of_lt_prime ne lt p)
  rw [span, e _ p.ne_zero _ (val σ f), ← c.eq_iff.2 (ker i), ← pos _ p]; rfl

end SteinbergRankThree.Full
