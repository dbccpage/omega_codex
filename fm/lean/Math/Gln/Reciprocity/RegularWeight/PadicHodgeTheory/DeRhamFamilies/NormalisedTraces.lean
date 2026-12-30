import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CoordinateTraceAverage

theorem chi_eq_one_of_mem_hinf {H : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) : chi h = 1 := by
  by_contra h1
  have h3 : chi h - 1 ≠ 0 := sub_ne_zero.2 h1
  have h4 := (CyclotomicGenerator.cyclotomicKernelSubgroup_le_level H ((chi h - 1).valuation + 1) hh).2
  change ‖chi h - 1‖ ≤ _ at h4
  rw [PadicInt.norm_eq_zpow_neg_valuation h3, zpow_le_zpow_iff_right₀ CyclotomicGenerator.one_lt_p] at h4
  push_cast at h4
  omega

theorem mem_of_mem_hinf {H : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) : h ∈ H :=
  CyclotomicGenerator.Hmm_le H 0 (CyclotomicGenerator.cyclotomicKernelSubgroup_le_level H 0 hh)

theorem conj_mem_hinf {H : Subgroup (Γ p)} {g h : Γ p} (hg : g ∈ H) (hh : h ∈ CyclotomicKernelSubgroup₃ H) :
    g⁻¹ * h * g ∈ CyclotomicKernelSubgroup₃ H := by
  refine CyclotomicGenerator.mem_cyclotomicKernelSubgroup (mul_mem (mul_mem (inv_mem hg) (mem_of_mem_hinf hh)) hg) ?_
  rw [chi_mul, chi_mul, chi_eq_one_of_mem_hinf hh]
  linear_combination CyclotomicGenerator.chi_inv_mul g

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ} {I : Type}
  {c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]}

theorem c_inj (hc : IsFixedOrthonormalBasis σ I c) {x y : Λ} (h : c x = c y) : x = y := by
  have := (hc.le (x - y) 0 le_rfl).2 fun i => by simp [map_sub, h]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem c_le (hc : IsFixedOrthonormalBasis σ I c) (x : Λ) (i : I) : ‖c x i‖ ≤ ‖x‖ :=
  (hc.le x ‖x‖ (norm_nonneg _)).1 le_rfl i

theorem fixed_coord (hc : IsFixedOrthonormalBasis σ I c) {U : Subgroup (Γ p)} {x : Λ} (h : Fxd σ U x) (i : I) :
    Fxd (Λ := ℂ_[p]) σC U (c x i) := fun g hg => by rw [← hc.eqv, h g hg]

theorem fixed_of_coord (hc : IsFixedOrthonormalBasis σ I c) {U : Subgroup (Γ p)} {x : Λ}
    (h : ∀ i, Fxd (Λ := ℂ_[p]) σC U (c x i)) : Fxd σ U x := fun g hg =>
  c_inj hc (funext fun i => by rw [hc.eqv, h i g hg])

theorem ex_lift (hc : IsFixedOrthonormalBasis σ I c) (b : I → ℂ_[p]) (x : Λ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b i‖ ≤ C * ‖c x i‖) : ∃ y, c y = b := by
  refine hc.surj b fun ε hε => ?_
  rcases hC.eq_or_lt with h0 | h0
  · refine Set.Finite.subset Set.finite_empty fun i hi => ?_
    have := h i
    rw [← h0, zero_mul] at this
    exact absurd (lt_of_lt_of_le hε hi) (not_lt.2 this)
  · refine (hc.null x (ε / C) (by positivity)).subset fun i hi => ?_
    change ε ≤ ‖b i‖ at hi
    change ε / C ≤ ‖c x i‖
    rw [div_le_iff₀ h0]
    linarith [h i, mul_comm C ‖c x i‖]

def CoordinatewiseTrace (c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]) (R : ℂ_[p] → ℂ_[p]) (x : Λ) : Λ :=
  Classical.epsilon fun y => c y = fun i => R (c x i)

variable {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : ℂ_[p] → ℂ_[p]}

theorem basis_normalisedTrace_compat (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) : c (CoordinatewiseTrace c R x) = fun i => R (c x i) :=
  Classical.epsilon_spec (ex_lift hc _ x hC fun i => hT.bd _ (fixed_coord hc hx i))

theorem c_Rl' (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) (i : I) : c (CoordinatewiseTrace c R x) i = R (c x i) :=
  congrFun (basis_normalisedTrace_compat hc hC hT hx) i

theorem fixedBy_add₂ {U : Subgroup (Γ p)} {x y : Λ} (hx : Fxd σ U x) (hy : Fxd σ U y) : Fxd σ U (x + y) :=
  fun g hg => by rw [map_add, hx g hg, hy g hg]
theorem fixedBy_sub {U : Subgroup (Γ p)} {x y : Λ} (hx : Fxd σ U x) (hy : Fxd σ U y) : Fxd σ U (x - y) :=
  fun g hg => by rw [map_sub, hx g hg, hy g hg]
theorem fixedBy_mul₂ {U : Subgroup (Γ p)} {x y : Λ} (hx : Fxd σ U x) (hy : Fxd σ U y) : Fxd σ U (x * y) :=
  fun g hg => by rw [map_mul, hx g hg, hy g hg]
theorem fxd_of_le {U W : Subgroup (Γ p)} (h : W ≤ U) {x : Λ} (hx : Fxd σ U x) : Fxd σ W x :=
  fun g hg => hx g (h hg)

theorem fixedBy_cyclotomicKernel_of_fixedBy (H : Subgroup (Γ p)) (m : ℕ) {x : Λ} (hx : Fxd σ (Hmm H m) x) : Fxd σ (CyclotomicKernelSubgroup₃ H) x :=
  fxd_of_le (CyclotomicGenerator.cyclotomicKernelSubgroup_le_level H m) hx

theorem coordinatewiseTrace_add (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x y : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) (hy : Fxd σ (CyclotomicKernelSubgroup₃ H) y) : CoordinatewiseTrace c R (x + y) = CoordinatewiseTrace c R x + CoordinatewiseTrace c R y :=
  c_inj hc (funext fun i => by
    rw [c_Rl' hc hC hT (fixedBy_add₂ hx hy), map_add, Pi.add_apply, map_add, Pi.add_apply,
      c_Rl' hc hC hT hx, c_Rl' hc hC hT hy]
    exact hT.add _ _ (fixed_coord hc hx i) (fixed_coord hc hy i))

theorem coordinatewiseTrace_bound (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) : ‖CoordinatewiseTrace c R x‖ ≤ C * ‖x‖ :=
  (hc.le _ _ (by positivity)).2 fun i => by
    rw [c_Rl' hc hC hT hx]
    exact (hT.bd _ (fixed_coord hc hx i)).trans (mul_le_mul_of_nonneg_left (c_le hc x i) hC)

theorem p_mul (y : Λ) (r : ℕ) : (p : Λ) ^ r * y = ((p : ℂ_[p]) ^ r) • y := by
  rw [Algebra.smul_def, map_pow, map_natCast]

theorem coordinatewiseTrace_average (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) (r : ℕ) {x : Λ}
    (hx : Fxd σ (Hmm H (m + r)) x) :
    (p : Λ) ^ r * CoordinatewiseTrace c R x = ∑ i ∈ Finset.range (p ^ r), σ (γ ^ i) x := by
  have hx' := fixedBy_cyclotomicKernel_of_fixedBy H _ hx
  refine c_inj hc (funext fun i => ?_)
  rw [p_mul, map_smul, Pi.smul_apply, c_Rl' hc hC hT hx', map_sum, Finset.sum_apply, smul_eq_mul,
    hT.avg r _ (fixed_coord hc hx i)]
  exact Finset.sum_congr rfl fun j _ => (hc.eqv _ _ _).symm

theorem coordinatewiseTrace_dense (hc : IsFixedOrthonormalBasis σ I c) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (y : Λ), Fxd σ (Hmm H (m + r)) y ∧ ‖x - y‖ ≤ ε := by
  classical
  choose r z hz hxz using fun i => hT.dens (c x i) (fixed_coord hc hx i) ε hε
  let F : Finset I := (hc.null x ε hε).toFinset
  have hF : ∀ i, i ∈ F ↔ ε ≤ ‖c x i‖ := fun i => by simp [F]
  let b : I → ℂ_[p] := fun i => if i ∈ F then z i else 0
  obtain ⟨y, hy⟩ := hc.surj b fun ε' _ => F.finite_toSet.subset fun i hi => by
    by_contra h
    have h0 : b i = 0 := if_neg h
    have hi' : ε' ≤ ‖b i‖ := hi
    rw [h0, norm_zero] at hi'
    linarith
  refine ⟨F.sup r, y, fixed_of_coord hc fun i => ?_, (hc.le _ _ hε.le).2 fun i => ?_⟩
  · rw [hy]
    by_cases hi : i ∈ F
    · change Fxd (Λ := ℂ_[p]) σC _ (if i ∈ F then z i else 0)
      rw [if_pos hi]
      exact fxd_of_le (CyclotomicGenerator.Hmm_anti H (by have := Finset.le_sup (f := r) hi; omega)) (hz i)
    · change Fxd (Λ := ℂ_[p]) σC _ (if i ∈ F then z i else 0)
      rw [if_neg hi]
      exact fun g _ => map_zero _
  · rw [map_sub, Pi.sub_apply, hy]
    by_cases hi : i ∈ F
    · change ‖c x i - (if i ∈ F then z i else 0)‖ ≤ ε
      rw [if_pos hi]
      exact hxz i
    · change ‖c x i - (if i ∈ F then z i else 0)‖ ≤ ε
      rw [if_neg hi, sub_zero]
      exact (not_le.1 fun h => hi ((hF i).2 h)).le

end
end CoordinateTraceAverage
end
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CoordinateTraceLinear
open CoordinateTraceAverage

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ} {I : Type}
  {c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]} {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : ℂ_[p] → ℂ_[p]}

theorem coordinatewiseTrace_linear_aux (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) (r : ℕ) {a y : Λ}
    (ha : Fxd σ (Hmm H m) a) (hy : Fxd σ (Hmm H (m + r)) y) : CoordinatewiseTrace c R (a * y) = a * CoordinatewiseTrace c R y := by
  have hle : Hmm H (m + r) ≤ Hmm H m := CyclotomicGenerator.Hmm_anti H (by omega)
  have h1 := coordinatewiseTrace_average hc hC hT r (fixedBy_mul₂ (fxd_of_le hle ha) hy)
  have h2 := coordinatewiseTrace_average hc hC hT r hy
  have hγ : ∀ i : ℕ, γ ^ i ∈ Hmm H m := fun i => pow_mem hT.mem i
  have h3 : (p : Λ) ^ r * CoordinatewiseTrace c R (a * y) = (p : Λ) ^ r * (a * CoordinatewiseTrace c R y) := by
    rw [h1, mul_left_comm, h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ha _ (hγ i)]
  rw [p_mul, p_mul] at h3
  have hp : (p : ℂ_[p]) ^ r ≠ 0 := pow_ne_zero _ p_ne_zero
  have := congrArg (fun z => ((p : ℂ_[p]) ^ r)⁻¹ • z) h3
  simpa only [inv_smul_smul₀ hp] using this

theorem coordinatewiseTrace_linear (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {a x : Λ}
    (ha : Fxd σ (Hmm H m) a) (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) : CoordinatewiseTrace c R (a * x) = a * CoordinatewiseTrace c R x := by
  have hA : Fxd σ (CyclotomicKernelSubgroup₃ H) a := fixedBy_cyclotomicKernel_of_fixedBy H m ha
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  set D : ℝ := 2 * (C * ‖a‖) + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨r, y, hy, hxy⟩ := coordinatewiseTrace_dense hc hT hx (show 0 < ε / D by positivity)
  have hyi := fixedBy_cyclotomicKernel_of_fixedBy H _ hy
  have he := fixedBy_sub hx hyi
  have e1 : x = y + (x - y) := by ring
  have e2 : CoordinatewiseTrace c R (a * x) - a * CoordinatewiseTrace c R x = CoordinatewiseTrace c R (a * (x - y)) - a * CoordinatewiseTrace c R (x - y) := by
    conv_lhs => rw [e1, mul_add, coordinatewiseTrace_add hc hC hT (fixedBy_mul₂ hA hyi) (fixedBy_mul₂ hA he),
      coordinatewiseTrace_add hc hC hT hyi he, coordinatewiseTrace_linear_aux hc hC hT r ha hy]
    ring
  rw [e2]
  have b1 : ‖CoordinatewiseTrace c R (a * (x - y))‖ ≤ C * ‖a‖ * ‖x - y‖ :=
    (coordinatewiseTrace_bound hc hC hT (fixedBy_mul₂ hA he)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hC)
  have b2 : ‖a * CoordinatewiseTrace c R (x - y)‖ ≤ C * ‖a‖ * ‖x - y‖ :=
    (norm_mul_le _ _).trans (by
      have := mul_le_mul_of_nonneg_left (coordinatewiseTrace_bound hc hC hT he) (norm_nonneg a)
      nlinarith)
  have b3 : D * ‖x - y‖ ≤ ε := by
    rw [le_div_iff₀ hD0] at hxy
    linarith [mul_comm D ‖x - y‖]
  have b4 := norm_sub_le (CoordinatewiseTrace c R (a * (x - y))) (a * CoordinatewiseTrace c R (x - y))
  have : 0 ≤ ‖x - y‖ := norm_nonneg _
  nlinarith

theorem coordinatewiseTrace_injectivity (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) : ‖x - CoordinatewiseTrace c R x‖ ≤ C * ‖σ γ x - x‖ :=
  (hc.le _ _ (by positivity)).2 fun i => by
    rw [map_sub, Pi.sub_apply, c_Rl' hc hC hT hx]
    refine (hT.inj _ (fixed_coord hc hx i)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := c_le hc (σ γ x - x) i
    rwa [map_sub, Pi.sub_apply, hc.eqv] at this

theorem coordinatewiseTrace_surjectivity (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) {x : Λ}
    (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) (h0 : CoordinatewiseTrace c R x = 0) :
    ∃ y, Fxd σ (CyclotomicKernelSubgroup₃ H) y ∧ CoordinatewiseTrace c R y = 0 ∧ σ γ y - y = x := by
  have hR : ∀ i, R (c x i) = 0 := fun i => by rw [← c_Rl' hc hC hT hx, h0, map_zero, Pi.zero_apply]
  choose z hz1 hz2 hz3 using fun i => hT.surj (c x i) (fixed_coord hc hx i) (hR i)
  obtain ⟨y, hy⟩ := ex_lift hc z x hC fun i => by
    have := hT.inj (z i) (hz1 i)
    rwa [hz2, sub_zero, hz3] at this
  have hyi : Fxd σ (CyclotomicKernelSubgroup₃ H) y := fixed_of_coord hc fun i => by rw [hy]; exact hz1 i
  refine ⟨y, hyi, c_inj hc (funext fun i => ?_), c_inj hc (funext fun i => ?_)⟩
  · rw [c_Rl' hc hC hT hyi, hy, hz2, map_zero, Pi.zero_apply]
  · rw [map_sub, Pi.sub_apply, hc.eqv, hy, hz3]

theorem fixedBy_cyclotomicKernel_smul (hs : IsIsometricSemilinearAction σ) {g : Γ p} (hg : g ∈ H) {x : Λ} (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) :
    Fxd σ (CyclotomicKernelSubgroup₃ H) (σ g x) := fun h hh => by
  rw [← hs.mul, show h * g = g * (g⁻¹ * h * g) by group, hs.mul, hx _ (conj_mem_hinf hg hh)]

theorem coordinatewiseTrace_equivariant (hs : IsIsometricSemilinearAction σ) (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R)
    {g : Γ p} (hg : g ∈ H) {x : Λ} (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) : CoordinatewiseTrace c R (σ g x) = σ g (CoordinatewiseTrace c R x) :=
  c_inj hc (funext fun i => by
    rw [c_Rl' hc hC hT (fixedBy_cyclotomicKernel_smul hs hg hx), hc.eqv, hc.eqv, c_Rl' hc hC hT hx]
    exact hT.eqv g hg _ (fixed_coord hc hx i))

theorem isTateSenNormalisedTrace_cZero (hs : IsIsometricSemilinearAction σ) (hc : IsFixedOrthonormalBasis σ I c) (hC : 0 ≤ C) (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) :
    IsTateSenNormalisedTrace σ H m γ C (CoordinatewiseTrace c R) where
  op := hT.op
  two := hT.two
  mem := hT.mem
  gen := hT.gen
  add _ _ hx hy := coordinatewiseTrace_add hc hC hT hx hy
  fix x hx := fixed_of_coord hc fun i => by
    rw [c_Rl' hc hC hT hx]
    exact hT.fix _ (fixed_coord hc hx i)
  id x hx := c_inj hc (funext fun i => by
    rw [c_Rl' hc hC hT (fixedBy_cyclotomicKernel_of_fixedBy H m hx)]
    exact hT.id _ (fixed_coord hc hx i))
  lin _ _ ha hx := coordinatewiseTrace_linear hc hC hT ha hx
  bd _ hx := coordinatewiseTrace_bound hc hC hT hx
  inj _ hx := coordinatewiseTrace_injectivity hc hC hT hx
  surj _ hx h0 := coordinatewiseTrace_surjectivity hc hC hT hx h0
  eqv _ hg _ hx := coordinatewiseTrace_equivariant hs hc hC hT hg hx
  avg r _ hx := coordinatewiseTrace_average hc hC hT r hx
  dens _ hx _ hε := coordinatewiseTrace_dense hc hT hx hε
end

theorem coords (W : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] W] :
    ∃ (d : ℕ) (e : Fin d → ℂ_[p]) (co : Fin d → ℂ_[p] → ℂ_[p]) (B : ℝ), 0 ≤ B ∧ (∀ l, e l ∈ W) ∧
      (∀ l z, ∃ a : ℚ_[p], co l z = algebraMap _ _ a) ∧ (∀ l, ∀ z ∈ W, ‖co l z‖ ≤ B * ‖z‖) ∧
      (∀ l, ∀ z ∈ W, ∀ z' ∈ W, co l (z - z') = co l z - co l z') ∧
      ∀ z ∈ W, z = ∑ l, e l * co l z := by
  classical
  let b := Module.finBasis ℚ_[p] W
  let φ : Fin (Module.finrank ℚ_[p] W) → W →L[ℚ_[p]] ℚ_[p] := fun l =>
    LinearMap.toContinuousLinearMap (b.coord l)
  let co : Fin (Module.finrank ℚ_[p] W) → ℂ_[p] → ℂ_[p] := fun l z =>
    if h : z ∈ W then algebraMap ℚ_[p] ℂ_[p] (φ l ⟨z, h⟩) else 0
  have hco : ∀ l z (h : z ∈ W), co l z = algebraMap ℚ_[p] ℂ_[p] (φ l ⟨z, h⟩) := fun l z h => dif_pos h
  refine ⟨_, fun l => (b l : ℂ_[p]), co, ∑ l, ‖φ l‖, by positivity, fun l => (b l).2, fun l z => ?_,
    fun l z hz => ?_, fun l z hz z' hz' => ?_, fun z hz => ?_⟩
  · by_cases h : z ∈ W
    · exact ⟨_, hco l z h⟩
    · exact ⟨0, by rw [map_zero]; exact dif_neg h⟩
  · rw [hco l z hz, norm_algebraMap']
    refine ((φ l).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun l => ‖φ l‖) (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ l)
  · rw [hco l _ (W.sub_mem hz hz'), hco l z hz, hco l z' hz', ← map_sub, ← map_sub]
    rfl
  · have h1 := b.sum_repr ⟨z, hz⟩
    have h2 := congrArg (Subtype.val) h1
    rw [AddSubmonoidClass.coe_finsetSum] at h2
    change ∑ l, ((b.repr ⟨z, hz⟩ l • b l : W) : ℂ_[p]) = z at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2, hco l z hz, Submodule.coe_smul, Algebra.smul_def, mul_comm]
    rfl

end CoordinateTraceLinear
end
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section

namespace CoordinateFixedPart
open CoordinateTraceAverage CoordinateTraceLinear
variable {p : ℕ} [Fact p.Prime]

theorem fixed_part {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ} {I : Type}
    {c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]} (hc : IsFixedOrthonormalBasis σ I c) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) :
    ∃ (d : ℕ) (k : Fin d → Qp p) (π : Fin d → Λ → Λ),
      (∀ l, ∀ g ∈ U, g (k l) = k l) ∧ (∀ l, ContinuousOn (π l) {x | Fxd σ U x}) ∧
      ∀ x, Fxd σ U x → (∀ l, Fxd σ ⊤ (π l x)) ∧ x = ∑ l, ((k l : Qp p) : ℂ_[p]) • π l x := by
  have := fin_fixed U hU
  let f : IntermediateField.fixedField U →ₗ[ℚ_[p]] ℂ_[p] :=
    (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).toLinearMap ∘ₗ (IntermediateField.val _).toLinearMap
  obtain ⟨d, e, co, B, hB, he, hco1, hco2, hco3, hco4⟩ := coords (LinearMap.range f)
  choose a ha using fun l => he l
  have hmem : ∀ z : ℂ_[p], (∀ g ∈ U, σC g z = z) → z ∈ LinearMap.range f := fun z h => by
    obtain ⟨a', h1, h2⟩ := (tate U hU z).1 h
    exact ⟨⟨a', fun g => h1 g g.2⟩, h2.symm⟩
  let π : Fin d → Λ → Λ := fun l x => Classical.epsilon fun y => c y = fun i => co l (c x i)
  have hm : ∀ x, Fxd σ U x → ∀ i, c x i ∈ LinearMap.range f := fun x hx i => hmem _ (fixed_coord hc hx i)
  have cπ : ∀ l x, Fxd σ U x → ∀ i, c (π l x) i = co l (c x i) := fun l x hx i =>
    congrFun (Classical.epsilon_spec (ex_lift hc (fun i => co l (c x i)) x hB fun i =>
      hco2 l _ (hm x hx i))) i
  refine ⟨d, fun l => ((a l : IntermediateField.fixedField U) : Qp p), π,
    fun l g hg => (a l).2 ⟨g, hg⟩, fun l => ?_, fun x hx => ⟨fun l => ?_, ?_⟩⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := ⟨B, hB⟩) fun x hx y hy => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    refine (hc.le _ _ (by positivity)).2 fun i => ?_
    rw [map_sub, Pi.sub_apply, cπ l x hx, cπ l y hy, ← hco3 l _ (hm x hx i) _ (hm y hy i)]
    have h2 : ‖c x i - c y i‖ ≤ ‖x - y‖ := by
      have := c_le hc (x - y) i
      rwa [map_sub, Pi.sub_apply] at this
    exact (hco2 l _ ((LinearMap.range f).sub_mem (hm x hx i) (hm y hy i))).trans
      (mul_le_mul_of_nonneg_left h2 hB)
  · refine fixed_of_coord hc fun i g _ => ?_
    rw [cπ l x hx]
    obtain ⟨a', ha'⟩ := hco1 l (c x i)
    rw [ha']
    exact (σCa g).commutes a'
  · refine c_inj hc (funext fun i => ?_)
    rw [map_sum, Finset.sum_apply]
    conv_lhs => rw [hco4 _ (hm x hx i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Pi.smul_apply, cπ l x hx, smul_eq_mul, ← ha l]
    rfl

end CoordinateFixedPart

theorem tateSenCoordinatewise_holds (p : ℕ) [Fact p.Prime] : TateSenCoordinatewise p := fun _ _ _ _ _ _ hs hc =>
  ⟨fun _ _ _ _ _ hC hT => ⟨_, CoordinateTraceLinear.isTateSenNormalisedTrace_cZero hs hc hC hT⟩, fun U hU => CoordinateFixedPart.fixed_part hc U hU⟩

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace BinomialEstimate

theorem binom_gen {B : Type} [Ring B] (P : B → Prop) (h0 : P 0) (h1 : P 1)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y)) {A : B} (hA : P A)
    (j : ℕ) : ∃ E, P E ∧ (1 + A) ^ j = 1 + j • A + A * A * E := by
  have hn : ∀ k : ℕ, P (k • (1 : B)) := fun k => by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [succ_nsmul]; exact hadd _ _ ih h1
  induction j with
  | zero => exact ⟨0, h0, by simp⟩
  | succ j ih =>
    obtain ⟨E, hE, e⟩ := ih
    refine ⟨j • 1 + E + E * A, hadd _ _ (hadd _ _ (hn j) hE) (hmul _ _ hE hA), ?_⟩
    rw [pow_succ, e]
    simp only [add_smul, one_smul, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc]
    abel

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem norm_prime_padicComplex₁₇ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [norm_eq_val, PadicComplex.valuation_p]
  simp

section
variable {Λ : Type} [NormedCommRing Λ] [IsUltrametricDist Λ] {n : ℕ}
  {X Y : Matrix (Fin n) (Fin n) Λ} {r s : ℝ}

theorem entriesNormLe_mono₃ (h : r ≤ s) (hX : EntriesNormLe₃ r X) : EntriesNormLe₃ s X := fun i j => (hX i j).trans h
theorem entriesNormLe_add₃ (hX : EntriesNormLe₃ r X) (hY : EntriesNormLe₃ r Y) : EntriesNormLe₃ r (X + Y) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))
theorem entriesNormLe_sub₃ (hX : EntriesNormLe₃ r X) (hY : EntriesNormLe₃ r Y) : EntriesNormLe₃ r (X - Y) := fun i j =>
  by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (by rw [norm_neg]; exact hY i j))
theorem entriesNormLe_mul₃ (hr : 0 ≤ r) (hs : 0 ≤ s) (hX : EntriesNormLe₃ r X) (hY : EntriesNormLe₃ s Y) : EntriesNormLe₃ (r * s) (X * Y) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (hX i k) (hY k j) (norm_nonneg _) hr)
theorem entriesNormLe_zero₃ (hr : 0 ≤ r) : EntriesNormLe₃ r (0 : Matrix (Fin n) (Fin n) Λ) := fun i j => by simpa using hr
theorem entriesNormLe_one₃ (h1 : ‖(1 : Λ)‖ ≤ 1) : EntriesNormLe₃ 1 (1 : Matrix (Fin n) (Fin n) Λ) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs
  · exact h1
  · simp

variable [NormedAlgebra ℂ_[p] Λ]
theorem entriesNormLe_smul₃ (c : ℂ_[p]) (hX : EntriesNormLe₃ r X) : EntriesNormLe₃ (‖c‖ * r) (c • X) := fun i j => by
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _)
theorem entriesNormLe_of_smul {c : ℂ_[p]} (hc : c ≠ 0) (hX : EntriesNormLe₃ r (c • X)) : EntriesNormLe₃ (r / ‖c‖) X := fun i j => by
  have := hX i j
  rw [Matrix.smul_apply, norm_smul] at this
  have h0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [le_div_iff₀ h0]
  linarith [mul_comm ‖c‖ ‖X i j‖]
theorem entriesNormLe_prime_nsmul (hX : EntriesNormLe₃ r X) : EntriesNormLe₃ ((p : ℝ)⁻¹ * r) (p • X) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ_[p], ← norm_prime_padicComplex₁₇]
  exact entriesNormLe_smul₃ _ hX
end

def padicIntToComplexPadic₂ : ℤ_[p] →+* ℂ_[p] := (algebraMap (Qp p) ℂ_[p]).comp (algebraMap ℤ_[p] (Qp p))

theorem norm_padicIntInclusion (x : ℤ_[p]) : ‖padicIntToComplexPadic₂ x‖ = ‖x‖ := by
  rw [padicIntToComplexPadic₂, RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends, norm_algebraMap_padicInt₆]

theorem padicInt_toComplex_eq_algebraMap (x : ℤ_[p]) : padicIntToComplexPadic₂ x = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := by
  change algebraMap (Qp p) ℂ_[p] (algebraMap ℤ_[p] (Qp p) x) = _
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p),
    ← IsScalarTower.algebraMap_apply ℚ_[p] (Qp p) ℂ_[p]]
  rfl

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [IsUltrametricDist Λ] {n : ℕ}

structure Hy (M : Matrix (Fin n) (Fin n) Λ) (c₀ : ℤ_[p]) (a₀ : ℝ) : Prop where
  h1 : ‖(1 : Λ)‖ ≤ 1
  a0 : 0 ≤ a₀
  a1 : a₀ ≤ (p : ℝ)⁻¹
  sm : EntriesNormLe₃ a₀ (M - 1)
  ne : c₀ ≠ 1
  lt : ‖c₀ - 1‖ < ‖(p : ℤ_[p])‖

def PrimePowerSubOne (M : Matrix (Fin n) (Fin n) Λ) (r : ℕ) : Matrix (Fin n) (Fin n) Λ := M ^ p ^ r - 1
def bb (c₀ : ℤ_[p]) (r : ℕ) : ℂ_[p] := padicIntToComplexPadic₂ (c₀ ^ p ^ r - 1)
def Th (M : Matrix (Fin n) (Fin n) Λ) (c₀ : ℤ_[p]) (r : ℕ) : Matrix (Fin n) (Fin n) Λ :=
  (bb c₀ r)⁻¹ • PrimePowerSubOne (p := p) M r

theorem norm_primePowerSubOne_scalar {c₀ : ℤ_[p]} (h : ‖c₀ - 1‖ < ‖(p : ℤ_[p])‖) (r : ℕ) :
    ‖bb c₀ r‖ = ((p : ℝ)⁻¹) ^ r * ‖c₀ - 1‖ := by
  rw [bb, norm_padicIntInclusion, norm_pow_p_pow h, PadicInt.norm_p]

variable {M : Matrix (Fin n) (Fin n) Λ} {c₀ : ℤ_[p]} {a₀ : ℝ}

theorem beta_pos (h : Hy M c₀ a₀) : 0 < ‖c₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne)

theorem primePowerSubOne_scalar_ne_zero (h : Hy M c₀ a₀) (r : ℕ) : bb c₀ r ≠ 0 := by
  have hp := one_lt_p (p := p)
  rw [← norm_pos_iff, norm_primePowerSubOne_scalar h.lt]
  have := beta_pos h
  positivity

theorem q_pos : 0 < (p : ℝ)⁻¹ := inv_pos.2 (by have := one_lt_p (p := p); positivity)
theorem q_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_p
theorem q_pow_le (r : ℕ) : ((p : ℝ)⁻¹) ^ r ≤ 1 := pow_le_one₀ q_pos.le q_lt.le

theorem binomM (h : Hy M c₀ a₀) {A : Matrix (Fin n) (Fin n) Λ} (hA : EntriesNormLe₃ 1 A) (j : ℕ) :
    ∃ E, EntriesNormLe₃ 1 E ∧ (1 + A) ^ j = 1 + j • A + A * A * E :=
  binom_gen (EntriesNormLe₃ 1) (entriesNormLe_zero₃ zero_le_one) (entriesNormLe_one₃ h.h1) (fun _ _ => entriesNormLe_add₃)
    (fun _ _ hx hy => by simpa using entriesNormLe_mul₃ zero_le_one zero_le_one hx hy) hA j

theorem entriesNormLe_primePowerSubOne (h : Hy M c₀ a₀) (r : ℕ) : EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * a₀) (PrimePowerSubOne (p := p) M r) := by
  have hq := q_pos (p := p)
  have ha1 : a₀ ≤ 1 := h.a1.trans q_lt.le
  induction r with
  | zero => simpa [PrimePowerSubOne] using h.sm
  | succ r ih =>
    have ha : ((p : ℝ)⁻¹) ^ r * a₀ ≤ (p : ℝ)⁻¹ :=
      (mul_le_of_le_one_left h.a0 (q_pow_le r)).trans h.a1
    have ha0 : 0 ≤ ((p : ℝ)⁻¹) ^ r * a₀ := mul_nonneg (by positivity) h.a0
    obtain ⟨E, hE, e⟩ := binomM h (entriesNormLe_mono₃ (ha.trans q_lt.le) ih) p
    have e1 : M ^ p ^ r = 1 + PrimePowerSubOne (p := p) M r := by simp [PrimePowerSubOne]
    have e2 : PrimePowerSubOne (p := p) M (r + 1) = p • PrimePowerSubOne (p := p) M r + PrimePowerSubOne (p := p) M r * PrimePowerSubOne (p := p) M r * E := by
      have : M ^ p ^ (r + 1) = (1 + PrimePowerSubOne (p := p) M r) ^ p := by rw [← e1, pow_succ, pow_mul]
      rw [PrimePowerSubOne.eq_1 M (r + 1), this, e]
      abel
    rw [e2]
    refine entriesNormLe_add₃ (entriesNormLe_mono₃ (le_of_eq ?_) (entriesNormLe_prime_nsmul ih)) (entriesNormLe_mono₃ ?_
      (entriesNormLe_mul₃ (mul_nonneg ha0 ha0) zero_le_one (entriesNormLe_mul₃ ha0 ha0 ih ih) hE))
    · ring
    · rw [mul_one]
      calc _ ≤ (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ r * a₀) := mul_le_mul_of_nonneg_right ha ha0
        _ = _ := by ring

def QuadraticErrorConstant (c₀ : ℤ_[p]) (a₀ : ℝ) : ℝ := a₀ * a₀ + ‖c₀ - 1‖ * a₀
def CauchyEstimateConstant (p : ℕ) [Fact p.Prime] (c₀ : ℤ_[p]) (a₀ : ℝ) : ℝ := p * QuadraticErrorConstant c₀ a₀ / ‖c₀ - 1‖

theorem quadraticErrorConstant_nonneg (h : Hy M c₀ a₀) : 0 ≤ QuadraticErrorConstant c₀ a₀ := by
  have := h.a0
  unfold QuadraticErrorConstant
  positivity

theorem kc_nonneg_of_hy (h : Hy M c₀ a₀) : 0 ≤ CauchyEstimateConstant p c₀ a₀ := by
  have := quadraticErrorConstant_nonneg h
  unfold CauchyEstimateConstant
  positivity

theorem key_step (h : Hy M c₀ a₀) (r j : ℕ) :
    EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * ((p : ℝ)⁻¹) ^ r * QuadraticErrorConstant c₀ a₀)
      (M ^ (p ^ r * j) - 1 - (padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1) • Th M c₀ r) := by
  have hb := primePowerSubOne_scalar_ne_zero h r
  have hA := entriesNormLe_primePowerSubOne h r
  have hq := q_pos (p := p)
  have hβ := beta_pos h
  have ha0 : 0 ≤ ((p : ℝ)⁻¹) ^ r * a₀ := mul_nonneg (by positivity) h.a0
  have ha1 : ((p : ℝ)⁻¹) ^ r * a₀ ≤ 1 :=
    (mul_le_of_le_one_left h.a0 (q_pow_le r)).trans (h.a1.trans q_lt.le)
  obtain ⟨E, hE, e⟩ := binomM h (entriesNormLe_mono₃ ha1 hA) j
  have hbn := norm_primePowerSubOne_scalar h.lt r
  have hb1 : ‖bb c₀ r‖ ≤ 1 := by
    rw [hbn]
    exact mul_le_one₀ (q_pow_le r) (norm_nonneg _) (h.lt.le.trans (PadicInt.norm_le_one _))
  obtain ⟨ε, hε, e'⟩ := binom_gen (fun x : ℂ_[p] => ‖x‖ ≤ 1) (by simp) (by simp)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy))
    (fun x y hx hy => by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy) hb1 j
  have e1 : M ^ (p ^ r * j) = (1 + PrimePowerSubOne (p := p) M r) ^ j := by
    rw [pow_mul]
    congr 1
    simp [PrimePowerSubOne]
  have e2 : padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) = (1 + bb c₀ r) ^ j := by
    rw [pow_mul]
    congr 1
    simp [bb, map_sub, map_pow]
  have e3 : (1 + j • bb c₀ r + bb c₀ r * bb c₀ r * ε - 1) * (bb c₀ r)⁻¹ = (j : ℂ_[p]) + bb c₀ r * ε := by
    rw [nsmul_eq_mul]
    field_simp
    ring
  have e4 : M ^ (p ^ r * j) - 1 - (padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1) • Th M c₀ r =
      PrimePowerSubOne (p := p) M r * PrimePowerSubOne (p := p) M r * E - (bb c₀ r * ε) • PrimePowerSubOne (p := p) M r := by
    rw [e1, e2, e, e', Th, smul_smul, e3, add_smul, Nat.cast_smul_eq_nsmul]
    abel
  rw [e4]
  have s1 := entriesNormLe_mul₃ (mul_nonneg ha0 ha0) zero_le_one (entriesNormLe_mul₃ ha0 ha0 hA hA) hE
  have s2 := entriesNormLe_smul₃ (bb c₀ r * ε) hA
  have hqr : 0 ≤ ((p : ℝ)⁻¹) ^ r := by positivity
  refine entriesNormLe_sub₃ (entriesNormLe_mono₃ ?_ s1) (entriesNormLe_mono₃ ?_ s2)
  · have : 0 ≤ ‖c₀ - 1‖ * a₀ := mul_nonneg hβ.le h.a0
    have h2 : 0 ≤ ((p : ℝ)⁻¹) ^ r * ((p : ℝ)⁻¹) ^ r := by positivity
    unfold QuadraticErrorConstant
    nlinarith
  · rw [norm_mul, hbn]
    have h3 : ‖c₀ - 1‖ * ‖ε‖ ≤ ‖c₀ - 1‖ := mul_le_of_le_one_right hβ.le hε
    have h2 : 0 ≤ ((p : ℝ)⁻¹) ^ r * ((p : ℝ)⁻¹) ^ r := by positivity
    have h4 : 0 ≤ a₀ * a₀ := mul_nonneg h.a0 h.a0
    have h5 := mul_le_mul_of_nonneg_right h3 h.a0
    unfold QuadraticErrorConstant
    calc _ = ((p : ℝ)⁻¹) ^ r * ((p : ℝ)⁻¹) ^ r * (‖c₀ - 1‖ * ‖ε‖ * a₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2

theorem step_Th (h : Hy M c₀ a₀) (r : ℕ) :
    EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * CauchyEstimateConstant p c₀ a₀) (Th M c₀ (r + 1) - Th M c₀ r) := by
  have hk := key_step h r p
  have e1 : M ^ (p ^ r * p) - 1 = PrimePowerSubOne (p := p) M (r + 1) := by rw [PrimePowerSubOne, pow_succ]
  have e2 : padicIntToComplexPadic₂ c₀ ^ (p ^ r * p) - 1 = bb c₀ (r + 1) := by
    simp [bb, pow_succ, map_sub, map_pow]
  rw [e1, e2] at hk
  have hb := primePowerSubOne_scalar_ne_zero h (r + 1)
  have e3 : PrimePowerSubOne (p := p) M (r + 1) - bb c₀ (r + 1) • Th M c₀ r =
      bb c₀ (r + 1) • (Th M c₀ (r + 1) - Th M c₀ r) := by
    rw [smul_sub, Th.eq_1 M c₀ (r + 1), smul_smul, mul_inv_cancel₀ hb, one_smul]
  rw [e3] at hk
  refine entriesNormLe_mono₃ (le_of_eq ?_) (entriesNormLe_of_smul hb hk)
  have hβ := beta_pos h
  have hp0 : (p : ℝ) ≠ 0 := by have := one_lt_p (p := p); positivity
  rw [norm_primePowerSubOne_scalar h.lt, CauchyEstimateConstant, pow_succ]
  field_simp

theorem ex_lim [CompleteSpace Λ] (h : Hy M c₀ a₀) : ∃ Θ : Matrix (Fin n) (Fin n) Λ,
    (∀ i j, Tendsto (fun r => Th M c₀ r i j) atTop (𝓝 (Θ i j))) ∧
      ∀ r, EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * CauchyEstimateConstant p c₀ a₀) (Th M c₀ r - Θ) := by
  have hs := step_Th h
  have hq := q_pos (p := p)
  have hK := kc_nonneg_of_hy (p := p) h
  have hc : ∀ i j, CauchySeq fun r => Th M c₀ r i j := fun i j =>
    cauchySeq_of_le_geometric ((p : ℝ)⁻¹) (CauchyEstimateConstant p c₀ a₀) q_lt fun r => by
      rw [dist_comm, dist_eq_norm]
      have := hs r i j
      rw [Matrix.sub_apply] at this
      linarith [mul_comm (((p : ℝ)⁻¹) ^ r) (CauchyEstimateConstant p c₀ a₀)]
  choose Θ hΘ using fun i j => cauchySeq_tendsto_of_complete (hc i j)
  refine ⟨Matrix.of Θ, hΘ, fun r i j => ?_⟩
  have hle : ∀ s, r ≤ s → EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * CauchyEstimateConstant p c₀ a₀) (Th M c₀ s - Th M c₀ r) := fun s hrs => by
    induction s, hrs using Nat.le_induction with
    | base => simpa using entriesNormLe_zero₃ (mul_nonneg (pow_nonneg hq.le r) hK)
    | succ s hrs ih =>
      have e : Th M c₀ (s + 1) - Th M c₀ r = (Th M c₀ (s + 1) - Th M c₀ s) + (Th M c₀ s - Th M c₀ r) := by
        abel
      rw [e]
      exact entriesNormLe_add₃ (entriesNormLe_mono₃ (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq.le q_lt.le hrs) hK) (hs s)) ih
  change ‖Th M c₀ r i j - Θ i j‖ ≤ _
  refine le_of_tendsto ((tendsto_const_nhds.sub (hΘ i j)).norm) ?_
  filter_upwards [eventually_ge_atTop r] with s hs'
  have := hle s hs' i j
  rwa [Matrix.sub_apply, norm_sub_rev] at this

theorem norm_pow_le (c₀ : ℤ_[p]) (r j : ℕ) : ‖padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1‖ ≤ ‖bb c₀ r‖ := by
  obtain ⟨w, hw⟩ := sub_one_dvd_pow_sub_one (c₀ ^ p ^ r) j
  have e : padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1 = bb c₀ r * padicIntToComplexPadic₂ w := by
    rw [bb, ← map_mul, ← hw, ← pow_mul]
    simp [map_sub, map_pow]
  rw [e, norm_mul, norm_padicIntInclusion]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

theorem entriesNormLe_pow_sub_one_sub_smul (h : Hy M c₀ a₀) {Θ : Matrix (Fin n) (Fin n) Λ}
    (hΘ : ∀ r, EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * CauchyEstimateConstant p c₀ a₀) (Th M c₀ r - Θ)) (r j : ℕ) :
    EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * ‖bb c₀ r‖ * (QuadraticErrorConstant c₀ a₀ / ‖c₀ - 1‖ + CauchyEstimateConstant p c₀ a₀))
      (M ^ (p ^ r * j) - 1 - (padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1) • Θ) := by
  have hq := q_pos (p := p)
  have hβ := beta_pos h
  have hK := quadraticErrorConstant_nonneg h
  have hK' := kc_nonneg_of_hy (p := p) h
  have hqr : 0 ≤ ((p : ℝ)⁻¹) ^ r := by positivity
  have e : M ^ (p ^ r * j) - 1 - (padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1) • Θ =
      (M ^ (p ^ r * j) - 1 - (padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1) • Th M c₀ r) +
        (padicIntToComplexPadic₂ c₀ ^ (p ^ r * j) - 1) • (Th M c₀ r - Θ) := by
    rw [smul_sub]
    abel
  rw [e]
  have hKb : 0 ≤ QuadraticErrorConstant c₀ a₀ / ‖c₀ - 1‖ := by positivity
  refine entriesNormLe_add₃ (entriesNormLe_mono₃ ?_ (key_step h r j)) (entriesNormLe_mono₃ ?_ (entriesNormLe_smul₃ _ (hΘ r)))
  · rw [norm_primePowerSubOne_scalar h.lt]
    have e1 : ((p : ℝ)⁻¹) ^ r * ((p : ℝ)⁻¹) ^ r * QuadraticErrorConstant c₀ a₀ =
        ((p : ℝ)⁻¹) ^ r * (((p : ℝ)⁻¹) ^ r * ‖c₀ - 1‖) * (QuadraticErrorConstant c₀ a₀ / ‖c₀ - 1‖) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have := norm_pow_le c₀ r j
    calc _ ≤ ‖bb c₀ r‖ * (((p : ℝ)⁻¹) ^ r * CauchyEstimateConstant p c₀ a₀) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ((p : ℝ)⁻¹) ^ r * ‖bb c₀ r‖ * CauchyEstimateConstant p c₀ a₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem F_mem {Θ : Matrix (Fin n) (Fin n) Λ}
    (hΘ : ∀ i j, Tendsto (fun r => Th M c₀ r i j) atTop (𝓝 (Θ i j))) (F : Subring Λ)
    (hF : IsClosed (F : Set Λ)) (hq : ∀ a : ℚ_[p], algebraMap ℂ_[p] Λ (algebraMap _ _ a) ∈ F)
    (hM : ∀ (k : ℕ) i j, (M ^ k) i j ∈ F) (i j : Fin n) : Θ i j ∈ F := by
  refine hF.mem_of_tendsto (hΘ i j) (Eventually.of_forall fun r => ?_)
  have e : (bb c₀ r)⁻¹ = algebraMap ℚ_[p] ℂ_[p] (((c₀ ^ p ^ r - 1 : ℤ_[p]) : ℚ_[p]))⁻¹ := by
    rw [bb, padicInt_toComplex_eq_algebraMap, map_inv₀]
  change ((bb c₀ r)⁻¹ • PrimePowerSubOne (p := p) M r) i j ∈ F
  rw [Matrix.smul_apply, e, Algebra.smul_def]
  refine F.mul_mem (hq _) ?_
  rw [PrimePowerSubOne, Matrix.sub_apply]
  refine F.sub_mem (hM _ i j) ?_
  rw [Matrix.one_apply]
  split_ifs
  · exact F.one_mem
  · exact F.zero_mem

end
end BinomialEstimate
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section

namespace SmallLevelEstimate
open BinomialEstimate
variable {p : ℕ} [Fact p.Prime]

theorem ex_small {Λ : Type} [NormedCommRing Λ] {n : ℕ} {U : Subgroup (Γ p)}
    {V : Γ p → Matrix (Fin n) (Fin n) Λ} (hU : IsOpen (U : Set (Γ p))) (hc : ContinuousOn V U)
    (h1 : V 1 = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ U₁ : Subgroup (Γ p), IsOpen (U₁ : Set (Γ p)) ∧ U₁ ≤ U ∧ ∀ g ∈ U₁, EntriesNormLe₃ ρ (V g - 1) := by
  have hT : IsOpen {X : Matrix (Fin n) (Fin n) Λ | ∀ i j, ‖(X - 1) i j‖ < ρ} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (((continuous_id.sub continuous_const).matrix_elem i j).norm) continuous_const
  have h2 : ContinuousAt V 1 := hc.continuousAt (hU.mem_nhds U.one_mem)
  have h3 : V ⁻¹' {X : Matrix (Fin n) (Fin n) Λ | ∀ i j, ‖(X - 1) i j‖ < ρ} ∈ 𝓝 (1 : Γ p) :=
    h2.preimage_mem_nhds (hT.mem_nhds (by simp [h1, hρ]))
  have h4 := Filter.inter_mem (hU.mem_nhds U.one_mem) h3
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h4
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun g hg => (hs hg).1,
    fun g hg i j => ((hs hg).2 i j).le⟩

theorem near_one {Λ : Type} [NormedCommRing Λ] {n : ℕ} {U U₁ : Subgroup (Γ p)}
    {V : Γ p → Matrix (Fin n) (Fin n) Λ} (hU₁ : IsOpen (U₁ : Set (Γ p))) (hle : U₁ ≤ U)
    (hc : ContinuousOn V U) (hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ U, V h = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, ∀ h ∈ U₁, h ∈ CyclotomicLevelSubgroup₂ p r → EntriesNormLe₃ δ (V h - 1) := by
  have hT : IsClosed {X : Matrix (Fin n) (Fin n) Λ | ∃ i j, δ ≤ ‖(X - 1) i j‖} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_le continuous_const (((continuous_id.sub continuous_const).matrix_elem i j).norm)
  have hS := (hc.mono hle).preimage_isClosed_of_isClosed (U₁.isClosed_of_isOpen hU₁) hT
  have hcov : (U₁ : Set (Γ p)) ∩ V ⁻¹' {X | ∃ i j, δ ≤ ‖(X - 1) i j‖} ⊆ ⋃ r, ((CyclotomicLevelSubgroup₂ p r : Set (Γ p))ᶜ) := by
    rintro h ⟨h1, i, j, h2⟩
    by_contra h3
    have h4 : h ∈ CyclotomicKernelSubgroup₃ U := Subgroup.mem_iInf.2 fun r => ⟨hle h1, by
      by_contra h5
      exact h3 (Set.mem_iUnion.2 ⟨r, h5⟩)⟩
    rw [hinf h h4, sub_self] at h2
    simp only [Matrix.zero_apply, norm_zero] at h2
    linarith
  obtain ⟨r, hr⟩ := hS.isCompact.elim_directed_cover _
    (fun r => ((CyclotomicLevelSubgroup₂ p r).isClosed_of_isOpen (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ r)).isOpen_compl) hcov
    (fun a b => ⟨max a b,
      fun g hg h => hg (CyclotomicGenerator.cyclotomicLevelSubgroup_anti (le_max_left _ _) h),
      fun g hg h => hg (CyclotomicGenerator.cyclotomicLevelSubgroup_anti (le_max_right _ _) h)⟩)
  refine ⟨r, fun h h1 h2 i j => ?_⟩
  by_contra h3
  exact hr ⟨h1, i, j, (not_le.1 h3).le⟩ h2

theorem V_pow {Λ : Type} [NormedCommRing Λ] {n : ℕ} {U : Subgroup (Γ p)}
    {V : Γ p → Matrix (Fin n) (Fin n) Λ} (hmul : ∀ g ∈ U, ∀ h ∈ U, V (g * h) = V g * V h)
    (h1 : V 1 = 1) {γ : Γ p} (hγ : γ ∈ U) (k : ℕ) : V (γ ^ k) = V γ ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ, pow_succ, hmul _ (pow_mem hγ k) _ hγ, ih]

theorem pow_norm {c₀ : ℤ_[p]} (h : ‖c₀ - 1‖ < ‖(p : ℤ_[p])‖) {j : ℕ} (hj : ¬ p ∣ j) (r : ℕ) :
    ‖c₀ ^ (p ^ r * j) - 1‖ = ‖c₀ ^ p ^ r - 1‖ := by
  have hu : ‖(j : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hj)
  rw [pow_mul, norm_pow_sub_one, hu, one_mul]
  rw [norm_pow_p_pow h, hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (PadicInt.norm_le_one _))).trans_lt (h.trans_le (PadicInt.norm_le_one _))

theorem cyclotomicComplex_eq_coe_cyclotomic (g : Γ p) : chC g = padicIntToComplexPadic₂ (chi g) := by
  rw [chC, G.eC, cyclotomicCharacter_val_eq_algebraMap, PadicComplex.coe_eq]
  rfl

theorem ex_bound {Λ : Type} [NormedCommRing Λ] {n : ℕ} (Θ : Matrix (Fin n) (Fin n) Λ) :
    ∃ T : ℝ, 0 < T ∧ EntriesNormLe₃ T Θ := by
  refine ⟨1 + ∑ i, ∑ j, ‖Θ i j‖, by positivity, fun i j => ?_⟩
  have h1 : ‖Θ i j‖ ≤ ∑ j, ‖Θ i j‖ :=
    Finset.single_le_sum (f := fun j => ‖Θ i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, ‖Θ i j‖ ≤ ∑ i, ∑ j, ‖Θ i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖Θ i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  linarith

theorem ex_level {x : ℝ} (hx : 0 < x) (m r₁ : ℕ) :
    ∃ r₂, r₁ ≤ r₂ ∧ (p : ℝ) ^ (-(m + r₂ : ℕ) : ℤ) < x := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (q_lt (p := p))
  refine ⟨k + r₁, by omega, lt_of_le_of_lt ?_ hk⟩
  have hq := q_pos (p := p)
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one hq.le q_lt.le (by omega)

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [IsUltrametricDist Λ] {n : ℕ}

theorem entriesNormLe_sub_one_sub_cyclotomic_smul {U U₁ : Subgroup (Γ p)} {V : Γ p → Matrix (Fin n) (Fin n) Λ} {m : ℕ} {γ : Γ p}
    {Θ : Matrix (Fin n) (Fin n) Λ} (hU₁ : IsOpen (U₁ : Set (Γ p))) (hle : U₁ ≤ U)
    (hmul : ∀ g ∈ U, ∀ h ∈ U, V (g * h) = V g * V h) (hV1 : V 1 = 1) (hcont : ContinuousOn V U)
    (hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ U, V h = 1) (hsm : ∀ g ∈ U₁, EntriesNormLe₃ ((p : ℝ)⁻¹) (V g - 1))
    (hG : CyclotomicGenerator.IsTowerGenerator U₁ m γ) (hy : Hy (V γ) (chi γ) ((p : ℝ)⁻¹))
    (hΘ : ∀ r, EntriesNormLe₃ (((p : ℝ)⁻¹) ^ r * CauchyEstimateConstant p (chi γ) ((p : ℝ)⁻¹)) (Th (V γ) (chi γ) r - Θ))
    {ε : ℝ} (hε : 0 < ε) {g : Γ p} (hg : g ∈ U₁) (hgm : g ∈ CyclotomicLevelSubgroup₂ p m) (hχ : chi g ≠ 1)
    (hD : ‖chi g - 1‖ * (QuadraticErrorConstant (chi γ) ((p : ℝ)⁻¹) / ‖chi γ - 1‖ + CauchyEstimateConstant p (chi γ) ((p : ℝ)⁻¹)) ≤
      ε * ‖chi γ - 1‖) :
    EntriesNormLe₃ (ε * ‖chC g - 1‖) (V g - 1 - (chC g - 1) • Θ) := by
  have hq := q_pos (p := p)
  have hD0 : 0 < ‖chi g - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hχ)
  have hβ := beta_pos hy
  have hnorm : ‖chC g - 1‖ = ‖chi g - 1‖ := by
    rw [cyclotomicComplex_eq_coe_cyclotomic, ← norm_padicIntInclusion, map_sub, map_one]
  rw [hnorm]
  obtain ⟨T, hT0, hT⟩ := ex_bound Θ
  have hεD : 0 < ε * ‖chi g - 1‖ := by positivity
  obtain ⟨r₁, hr₁⟩ := near_one hU₁ hle hcont hinf hεD
  obtain ⟨r₂, hr12, hr₂⟩ := ex_level (p := p)
    (show 0 < min (ε * ‖chi g - 1‖ / T) ‖chi g - 1‖ by positivity) m r₁
  obtain ⟨N, hN⟩ := CyclotomicGenerator.digits hG hgm r₂
  have hγN : γ ^ N ∈ U₁ := pow_mem hG.mem N
  have hh1 : (γ ^ N)⁻¹ * g ∈ U₁ := mul_mem (inv_mem hγN) hg
  have hh2 : ‖chi ((γ ^ N)⁻¹ * g) - 1‖ ≤ (p : ℝ) ^ (-(m + r₂ : ℕ) : ℤ) := hN
  have hgeq : g = γ ^ N * ((γ ^ N)⁻¹ * g) := by group
  have hchi : chi g = chi γ ^ N * chi ((γ ^ N)⁻¹ * g) := by
    conv_lhs => rw [hgeq, chi_mul, chi_pow]
  have hcl : ‖chi g - chi γ ^ N‖ < min (ε * ‖chi g - 1‖ / T) ‖chi g - 1‖ := by
    have e : chi g - chi γ ^ N = chi γ ^ N * (chi ((γ ^ N)⁻¹ * g) - 1) := by
      rw [mul_sub, ← hchi, mul_one]
    rw [e, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt (hh2.trans_lt hr₂)
  have hN0 : N ≠ 0 := by
    rintro rfl
    have := lt_of_lt_of_le hcl (min_le_right _ _)
    rw [pow_zero] at this
    exact lt_irrefl _ this
  have hcD : ‖chi γ ^ N - 1‖ = ‖chi g - 1‖ := by
    have h1 : ‖chi g - 1‖ ≠ ‖-(chi g - chi γ ^ N)‖ := by
      rw [norm_neg]
      exact (lt_of_lt_of_le hcl (min_le_right _ _)).ne'
    have h2 := PadicInt.norm_add_eq_max_of_ne h1
    rw [norm_neg, max_eq_left (lt_of_lt_of_le hcl (min_le_right _ _)).le] at h2
    rw [← h2]
    congr 1
    ring
  obtain ⟨r, j, hj, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p (Fact.out : p.Prime).ne_one
  have hbD : ‖bb (chi γ) r‖ = ‖chi g - 1‖ := by
    rw [← hcD, hNe, pow_norm hG.lt hj, bb, norm_padicIntInclusion]
  have hqD : ((p : ℝ)⁻¹) ^ r * ‖chi γ - 1‖ = ‖chi g - 1‖ := by rw [← hbD, norm_primePowerSubOne_scalar hG.lt]
  set Kt := QuadraticErrorConstant (chi γ) ((p : ℝ)⁻¹) / ‖chi γ - 1‖ + CauchyEstimateConstant p (chi γ) ((p : ℝ)⁻¹) with hKt
  have hqK : ((p : ℝ)⁻¹) ^ r * Kt ≤ ε := by
    rw [← hqD] at hD
    have : ‖chi γ - 1‖ * (((p : ℝ)⁻¹) ^ r * Kt) ≤ ‖chi γ - 1‖ * ε := by linarith
    exact le_of_mul_le_mul_left this hβ
  have s1 := entriesNormLe_pow_sub_one_sub_smul hy hΘ r j
  rw [← hNe, hbD, ← V_pow hmul hV1 (hle hG.mem)] at s1
  have e : V g - 1 - (chC g - 1) • Θ = (V (γ ^ N) - 1 - (padicIntToComplexPadic₂ (chi γ) ^ N - 1) • Θ) +
      V (γ ^ N) * (V ((γ ^ N)⁻¹ * g) - 1) + padicIntToComplexPadic₂ (chi γ ^ N - chi g) • Θ := by
    have e1 : V g = V (γ ^ N) * V ((γ ^ N)⁻¹ * g) := by
      conv_lhs => rw [hgeq]
      exact hmul _ (hle hγN) _ (hle hh1)
    rw [cyclotomicComplex_eq_coe_cyclotomic, map_sub, map_pow, mul_sub, mul_one, ← e1, sub_smul, sub_smul, sub_smul]
    abel
  rw [e]
  refine entriesNormLe_add₃ (entriesNormLe_add₃ (entriesNormLe_mono₃ ?_ s1) ?_) ?_
  · calc _ = ((p : ℝ)⁻¹) ^ r * Kt * ‖chi g - 1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hqK hD0.le
  · have s2 : EntriesNormLe₃ 1 (V (γ ^ N)) := by
      have := entriesNormLe_add₃ (entriesNormLe_one₃ hy.h1 (n := n)) (entriesNormLe_mono₃ q_lt.le (hsm _ hγN))
      simpa using this
    have := entriesNormLe_mul₃ zero_le_one hεD.le s2 (hr₁ _ hh1 (CyclotomicGenerator.cyclotomicLevelSubgroup_anti (by omega) hN))
    rwa [one_mul] at this
  · refine entriesNormLe_mono₃ ?_ (entriesNormLe_smul₃ _ hT)
    rw [norm_padicIntInclusion, norm_sub_rev]
    have := (lt_of_lt_of_le hcl (min_le_left _ _)).le
    rwa [le_div_iff₀ hT0] at this
end
end SmallLevelEstimate

open BinomialEstimate SmallLevelEstimate in
theorem senOperator_of_factors_through_cyclotomic (p : ℕ) [Fact p.Prime] : SenDerivativeAtOne p := by
  intro Λ _ _ _ _ U n V h1 hU hmul hcont hinf
  have hq := q_pos (p := p)
  have hV1 : V 1 = 1 := hinf 1 (one_mem _)
  obtain ⟨U₁, hU₁, hle, hsm⟩ := ex_small hU hcont hV1 hq
  obtain ⟨m, γ, hG⟩ := CyclotomicGenerator.exists_gen hU₁
  have hne : chi γ ≠ 1 := fun e => by
    have := hG.nrm
    rw [e, sub_self, norm_zero] at this
    exact (zpow_pos (by have := one_lt_p (p := p); positivity) _).ne this
  have hy : Hy (V γ) (chi γ) ((p : ℝ)⁻¹) := ⟨h1, hq.le, le_rfl, hsm γ hG.mem, hne, hG.lt⟩
  obtain ⟨Θ, hΘ1, hΘ2⟩ := ex_lim hy
  refine ⟨Θ, fun ε hε => ?_, fun F hF hqF hVF i j => F_mem hΘ1 F hF hqF (fun k i j => ?_) i j⟩
  swap
  · rw [← V_pow hmul hV1 (hle hG.mem) k]
    exact hVF _ (pow_mem (hle hG.mem) k) i j
  have hβ := beta_pos hy
  have hKk := quadraticErrorConstant_nonneg hy
  have hKc := kc_nonneg_of_hy (p := p) hy
  set Kt := QuadraticErrorConstant (chi γ) ((p : ℝ)⁻¹) / ‖chi γ - 1‖ + CauchyEstimateConstant p (chi γ) ((p : ℝ)⁻¹) with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  obtain ⟨r₀, hr₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (Kt + 1) by positivity) (q_lt (p := p))
  have hr₀' : ((p : ℝ)⁻¹) ^ r₀ * Kt ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hr₀
    have : 0 ≤ ((p : ℝ)⁻¹) ^ r₀ := by positivity
    nlinarith
  refine ⟨U₁ ⊓ CyclotomicLevelSubgroup₂ p (m + r₀), hU₁.inter (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ _), inf_le_left.trans hle, fun g hg => ?_⟩
  by_cases hχ : chi g = 1
  · have hgi : g ∈ CyclotomicKernelSubgroup₃ U := CyclotomicGenerator.mem_cyclotomicKernelSubgroup (hle hg.1) hχ
    rw [hinf g hgi, cyclotomicComplex_eq_coe_cyclotomic, hχ, map_one]
    simpa using entriesNormLe_zero₃ (Λ := Λ) (n := n) (r := 0) le_rfl
  · refine entriesNormLe_sub_one_sub_cyclotomic_smul hU₁ hle hmul hV1 hcont hinf hsm hG hy hΘ2 hε hg.1
      (CyclotomicGenerator.cyclotomicLevelSubgroup_anti (by omega) hg.2) hχ ?_
    have h2 : ‖chi g - 1‖ ≤ ((p : ℝ)⁻¹) ^ r₀ * ‖chi γ - 1‖ := by
      refine le_trans hg.2 (le_of_eq ?_)
      have hp0 : (p : ℝ) ≠ 0 := by have := one_lt_p (p := p); positivity
      rw [hG.nrm, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hp0]
      congr 1
      push_cast
      ring
    calc _ ≤ ((p : ℝ)⁻¹) ^ r₀ * ‖chi γ - 1‖ * Kt := mul_le_mul_of_nonneg_right h2 hKt0
      _ = ((p : ℝ)⁻¹) ^ r₀ * Kt * ‖chi γ - 1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr₀' hβ.le

end
end PhiModuleTheory.T
end
section

end
