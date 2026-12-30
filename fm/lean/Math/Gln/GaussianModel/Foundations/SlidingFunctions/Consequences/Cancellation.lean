import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Riemann
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.PrimesErrorTerm

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Matrix Systems Asymptotics Polynomial
open Motives (IsFrobenius InInertia inertia)
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ℓ r p : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {θ : ℝ} {w : ℤ}
  {ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]} {u : GalQ → ℂ} {φ : G → ℂ} {σ : GalQ}

theorem mem_rational (σ : GalQ) : σ ∈ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp

theorem selects_rational {𝔭} (h : Selects (k := ⊥) σ 𝔭) : degOf 𝔭 = 1 := Nat.dvd_one.1 (h.pow_mem.1 (mem_rational _))

variable [Calculus]

theorem HasExponent.exists_system (h : HasExponent ρ θ) :
    ∃ S : System ⊥ ℓ, (∀ σ, S.f σ = (ρ σ).trace) ∧ SmallTraces S.ρ θ ∧ ∀ p, IsGoodPrime ρ p → S.Good p := by
  let ρ' := ρ.comp ⟨(⊥ : IntermediateField ℚ Qbar).fixingSubgroup.subtype, continuous_subtype_val⟩
  have small : SmallTraces ρ' θ := h.small.imp fun C s => Densities.densityOne_iff.2 <| usual_of_eventually <| by
    filter_upwards [s, h.unramified] with p s u prime 𝔭 e σ f
    obtain ⟨τ, t, i⟩ := Ideals.isFrobAt_exists_pow f fun _ _ => mem_rational _
    obtain rfl : primeOf 𝔭 = p := by rw [← e, Ideals.normOf_eq, selects_rational t, pow_one]
    rw [selects_rational t, pow_one] at i
    rw [show ρ' σ = ρ τ from ρ.toMonoidHom.eq_iff.2 (Motives.map_inertia ρ (u prime) i), e]
    exact s prime τ t.isFrobenius
  obtain ⟨S, -, e⟩ := Calculus.semisimplify ρ' ((tendsto_primeOf.eventually h.unramified).mono fun 𝔭 u σ i =>
    u (Ideals.prime_primeOf 𝔭) _ (@Ideals.inInertiaAt_inInertia ⊥ inferInstance _ _ _ i)) ⟨θ, small⟩
  exact ⟨S, fun σ => (dite_eq_left (mem_rational σ)).trans (e _).1, by simpa only [SmallTraces, (e _).1] using small,
    fun p g => ⟨g.1, g.2.1, fun i => ⟨mem_rational _, (e _).2.2 (g.2.2 _ i)⟩⟩⟩

theorem rational_traces (int : IntegerTraces) {S : System ⊥ ℓ} (small : SmallTraces S.ρ θ) (good : S.Good p) (f : IsFrobenius p σ) (ι : ℚ_[ℓ] →+* ℂ) :
    (∃ a : ℤ, S.f σ = a) ∧ ∀ z ∈ eigen (S.char ι) σ, ‖z‖ ≤ (p : ℝ) ^ θ := by
  obtain ⟨𝔭, all, s, -⟩ := Ideals.exists_selects good.prime f good.inertia_le
  have e := (all _).2 ⟨1, rfl⟩
  obtain ⟨Q, poly, le⟩ := int ⊥ ℓ S (𝔭 1) (System.goodAt_iff.2 (e ▸ good))
  replace poly := poly ⟨σ, mem_rational σ⟩ (by simpa [selects_rational (s 1)] using (s 1).isFrobAt)
  refine ⟨⟨-Q.nextCoeff, (dite_eq_left (mem_rational σ)).trans ?_⟩, fun z m => ?_⟩
  · rw [trace_eq_neg_charpoly_nextCoeff, poly, nextCoeff_map (RingHom.injective_int _)]; simp
  · rw [S.eigen_char ι ⟨σ, mem_rational σ⟩, poly, Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)] at m
    simpa [Ideals.normOf_eq, selects_rational (s 1), e] using le θ small z m

theorem error_mono {β : ℝ} (l : β ≤ θ) : (fun x : ℝ => x ^ β * error x) =O[atTop] fun x => x ^ θ * error x :=
  .mul (.of_norm_eventuallyLE ((eventually_ge_atTop 1).mono fun x one => (Real.norm_of_nonneg (by positivity)).trans_le (Real.rpow_le_rpow_of_exponent_le one l)))
    (isBigO_refl _ _)

variable [Weights] (𝒢 : Lift G) [𝒢.IsDense]

variable {𝒢} (ι) in
theorem Lift.gives_cyclo (j : ℤ) : 𝒢.Gives ⊤ (cycloPow ι j) (2 * j) 1 := by simpa using (Lift.Gives.unit 𝒢 (H := ⊤) isOpen_univ).twist ι j

variable [𝒢.Analytic]

theorem sum_motive [𝒢.Carries ι] (m : IsMotive ι ⊤ u) (le : ∀ w, OfWeight u w → w / 2 ≤ θ) {good : ℕ → Prop} (prime : ∀ p, good p → p.Prime)
    (most : ∀ᶠ p in atTop, p.Prime → good p) :
    (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with good p, u (𝒢.galois (𝒢.frob p)) * Real.log p) -
      if u = cyclo ι ^ ⌊θ⌋₊ then (x : ℂ) ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1) else 0) =O[atTop] fun x => x ^ θ * error x := by
  obtain ⟨w, φ, h, irr, pure, pos⟩ := 𝒢.exists_gives m
  replace le := le w pure
  obtain ⟨z, a, o, e⟩ := 𝒢.exists_formula ⟨h.1, h.2⟩
  have main : (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with good p, u (𝒢.galois (𝒢.frob p)) * Real.log p) -
      mult ⊤ φ 1 * (x ^ (w / 2 + 1 : ℝ) / (w / 2 + 1) : ℝ)) =O[atTop] fun x => x ^ θ * error x := by
    refine ((sum_rpow (by positivity) (sum_primes o (c := fun p => if good p then Real.log p * (u (𝒢.galois (𝒢.frob p)) / radius p w) else 0) ?_)).trans
      (error_mono le)).congr_left fun x => congrArg (· - _) ?_
    · filter_upwards [most, e, Lift.at_frob h.eq] with p most e h
      refine if_ctx_congr ⟨prime p, most⟩ (fun prime => congrArg _ (div_eq_of_eq_mul (mod_cast (radius_positive prime w).ne') ?_)) fun _ => rfl
      simpa only [← e prime 1 one_pos, mul_comm, Nat.cast_one, one_mul, pow_one (𝒢.galois _), pow_one (_ : ℂ)] using h prime 1
    · simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext p; simpa using fun g _ => (prime p g).pos) fun p m => ?_
      rw [← radius, mul_left_comm, mul_div_cancel₀ _ (mod_cast (radius_positive (prime p (Finset.mem_filter.1 m).2) w).ne'), mul_comm]
  have iff := (Lift.Gives.unit 𝒢 (H := ⊤) isOpen_univ).eq_iff h (.unit isOpen_univ) m
  simp only [Subgroup.comap_top, unit_top, mul_one] at iff
  rw [IsIrr.mult_eq (H := ⊤) irr] at main
  by_cases one : 1 = φ
  swap; simpa [one, show u ≠ cyclo ι ^ ⌊θ⌋₊ from fun e => one (iff.2 ⟨⌊θ⌋₊, e⟩)] using main
  have weight {j} (e : u = cycloPow ι j) : 2 * j = w := ((Lift.gives_cyclo ι j).unique (e ▸ h)).2 one_ne_zero
  obtain ⟨j, eq⟩ := iff.1 one
  obtain rfl := weight eq
  lift j to ℕ using by omega
  simp only [Int.cast_mul, Int.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), Int.cast_natCast, ← Nat.cast_succ, Real.rpow_natCast] at le main
  obtain rfl | lt := (Nat.le_floor le).eq_or_lt
  · simpa [one, show u = cyclo ι ^ ⌊θ⌋₊ from eq] using main
  have small : (fun x : ℝ => (x : ℂ) ^ (j + 1)) =O[atTop] fun x => x ^ θ * error x := .of_norm_eventuallyLE <| by
    filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x one big
    grw [error, ← big, ← Real.one_le_sqrt.2 one, ← (Nat.le_floor_iff' j.succ_ne_zero).1 lt, Real.rpow_natCast]
    simp [abs_of_pos (one_pos.trans_le one)]
  refine (main.add (small.const_mul_left (j + 1 : ℂ)⁻¹)).congr_left fun x => ?_
  rw [ite_eq_right (c := u = _) fun e => by have := weight (j := ⌊θ⌋₊) e; omega]; simp [one]; ring

include 𝒢 in
theorem squareRootCancellation [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι] (int : IntegerTraces) : SquareRootCancellation := by
  intro ℓ r _ ρ θ ι h
  obtain ⟨S, e, small, good⟩ := h.exists_system
  have most : ∀ᶠ p in atTop, p.Prime → IsGoodPrime ρ p := (h.unramified.and (eventually_ne_atTop ℓ)).mono fun _ h prime => ⟨prime, h.2, h.1 prime⟩
  have traces (p) (g : IsGoodPrime ρ p) := rational_traces int small (good p g) (isFrobenius_frobOf g.1) ι
  choose! a ha using fun p g => (traces p g).1
  have sys : IsSystem ι ⊤ (S.char ι) := by simpa using S.isSystem ι
  have val {p σ} (g : IsGoodPrime ρ p) (f : Motives.IsFrobMod p σ) : S.char ι σ = a p := by
    simpa [System.char, ha p g] using ((good p g).isGood ι).frob_pow sys.isChar.mem_classes f (isFrobenius_frobOf g.1).mod 1
  simp only [← e]
  refine ⟨a, fun p σ g f => ι.injective ((val g f.mod).trans (map_intCast ..).symm), Complex.isBigO_ofReal_left.1 ?_⟩
  refine (IsBigO.fun_sum (s := parts ⊤ (S.char ι)) fun u m => (sum_motive 𝒢 (θ := θ) ⟨_, sys, mem_parts.1 m⟩ (fun w pure => ?_)
    (fun _ => And.left) most).const_mul_left (mult ⊤ (S.char ι) u : ℂ)).congr' (.of_forall fun x => ?_) ((eventually_gt_atTop 0).mono fun x p => ?_)
  · obtain ⟨p, prime, g⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually most).exists
    have i := isIrr_of_mem (mem_parts.1 m)
    obtain ⟨z, root⟩ := Multiset.card_pos_iff_exists_mem.1 (i.dim_pos.trans_eq (i.isChar.card_eigen (σ := frobOf p) trivial).symm)
    have := PureSystem.norm_eigen (S := S) (ι := ι) (j := 1) (by simpa using m) pure (good p (g prime)) (isFrobenius_frobOf prime).mod (mem_rational _) z (by simpa)
    refine (Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.2 prime.one_lt)).1 ((this.trans (pow_one _)).ge.trans ((traces p (g prime)).2 z ?_))
    rw [sys.isChar.eigen_eq_bind trivial]; exact Multiset.mem_bind.2 ⟨u, mem_parts.1 m, root⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_sum]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr (by congr) fun p m => ?_
      have g := (Finset.mem_filter.1 m).2
      simpa [Finset.sum_mul, mul_assoc] using congrArg (· * (Real.log p : ℂ)) ((congrFun sys.isChar.sum_parts _).trans (val g (𝒢.isFrobenius g.1)))
    · rw [show (fun σ => ι (S.f σ)) = S.char ι from rfl, occurrences_single sys.isChar]
      simp +contextual [mul_div_assoc, mult_eq_zero.2]
  · simp [error, Real.rpow_add p, Real.sqrt_eq_rpow, mul_assoc]

end GaussianFoundations.SlidingFunctions.Consequences
