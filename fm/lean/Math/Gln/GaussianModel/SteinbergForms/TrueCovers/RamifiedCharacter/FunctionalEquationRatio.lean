import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.Twists
import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.EulerProducts

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical

theorem cancel {Z A B : ℂ → ℂ} {x} (z : Differentiable ℂ Z) (ne : Z x ≠ 0) (a : Differentiable ℂ A) (b : Differentiable ℂ B) (h : ∀ s, Z s * A s = Z s * B s) (s) : A s = B s :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => a.analyticAt z) (fun z _ => b.analyticAt z)
    (((z x).continuousAt.eventually_ne ne).mono fun s n => mul_left_cancel₀ n (h s))) s

variable [Datum] {v : Place F} {f : Frame} {Φ : AlgebraAdeles → ℂ} {φ w w' : AlgebraAdelesˣ → ℂ} {b x : AlgebraAdelesˣ} {s c c' ε κ : ℂ} {α : Place F → Fin n → ℂ}
local notation "K" => v.adicCompletion F

def factor (b : AlgebraAdelesˣ) (c s : ℂ) : ℂ := 1 - c * (size b : ℂ) ^ (s + m / 2)

@[fun_prop] theorem differentiable_factor : Differentiable ℂ (factor b c) := by
  have : NeZero (size b : ℂ) := ⟨mod_cast (size_pos b).ne'⟩
  unfold factor; fun_prop

theorem peel (C : Converges Φ w) (i : b ∈ core f) (e : ∀ g, w (g * b) = c * w g) (ε) (l : n + 1 < s.re) :
    IntegrableOn (term (fun y => Φ y - ε * Φ (y * b⁻¹.1)) w s) (core f) ∧
      factor b (ε * c) s * ∫ g in core f, term Φ w s g = ∫ g in core f, term (fun y => Φ y - ε * Φ (y * b⁻¹.1)) w s g := by
  have int := ((C.integrable l).comp_mul_right b⁻¹).const_mul (ε * c * (size b : ℂ) ^ (s + m / 2))
  rw [show term (fun y => Φ y - ε * Φ (y * b⁻¹.1)) w s = fun g => term Φ w s g - ε * c * (size b : ℂ) ^ (s + m / 2) * term Φ w s (g * b⁻¹) from
    funext ((mul_right_surjective b).forall.2 fun g => ?_)]
  · refine ⟨((C.integrable l).sub int).integrableOn, ?_⟩
    have := (measurePreserving_mul_right volume b⁻¹).setIntegral_preimage_emb (measurableEmbedding_mulRight _) (term Φ w s) (core f)
    rw [show (· * b⁻¹) ⁻¹' (core f : Set AlgebraAdelesˣ) = core f from Set.ext fun _ => mul_mem_cancel_right (inv_mem i)] at this
    rw [integral_sub (C.integrable l).integrableOn int.integrableOn, integral_const_mul, this, factor, one_sub_mul]
  simp only [term, ← Units.val_mul, mul_inv_cancel_right, e, map_mul size, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos g).le (size_pos b).le]; ring

theorem ratio (C : Converges Φ w) (C' : Converges Φ w') (i : b ∈ core f) (e : ∀ g, w (g * b) = c * w g) (e' : ∀ g, w' (g * b) = c' * w' g)
    (h : ∀ g ∈ core f, Φ g ≠ ε * Φ (g * b⁻¹.1) → w' g = κ * w g) (l : n + 1 < s.re) :
    factor b (ε * c') s * ∫ g in core f, term Φ w' s g = κ * (factor b (ε * c) s * ∫ g in core f, term Φ w s g) := by
  rw [(peel C i e ε l).2, (peel C' i e' ε l).2, ← integral_const_mul]
  refine setIntegral_congr_fun (isOpen_core f).measurableSet fun g i => ?_
  by_cases z : Φ g = ε * Φ (g * b⁻¹.1)
  exacts [by simp only [term, z]; ring, by simp only [term, h g i z]; ring]

def Acts (φ : AlgebraAdelesˣ → ℂ) (ξ : (Alg D K)ˣ →ₜ* Circle) : Prop := ∀ a g, φ (g * atPrime v a) = ξ a * φ g

variable (v) in
def component (χ : Class F →ₜ* Circle) : (Alg D K)ˣ →ₜ* Circle :=
  χ.comp ⟨(QuotientGroup.mk' _).comp (det.comp (atPrime v).1), continuous_quot_mk.comp (continuous_unitNrd.comp (atPrime v).2)⟩

variable {ξ : (Alg D (v.adicCompletion F))ˣ →ₜ* Circle} {π : (Alg D (v.adicCompletion F))ˣ} {χ : Class F →ₜ* Circle} {N : ℕ} {a : F} {r : ℝ}

theorem component_apply (a) : component v χ a = pull χ (det (atPrime v a)) := rfl

theorem Acts.twist (h : Acts φ ξ) (χ) : Acts (fun g => φ g * pull χ (det g)) (component v χ * ξ) := fun a g => by
  simp only [h a, map_mul, ContinuousMonoidHom.mul_apply, component_apply, Circle.coe_mul]; ring

theorem Acts.inv (h : Acts φ ξ) (x a g) : φ (x * (g * atPrime v a)⁻¹) = (ξ a : ℂ)⁻¹ * φ (x * g⁻¹) := by
  obtain ⟨c, e⟩ := g.isUnit.map (part v)
  have : g * atPrime v a = atPrime v (c * a * c⁻¹) * g := Units.ext <| by
    rw [Units.val_mul, mul_atPrime, Units.val_mul, val_atPrime, one_add_mul, localExtendByZero_mul, ← e]; simp [mul_sub, sub_mul, -map_sub]
  rw [this, mul_inv_rev, ← mul_assoc, ← map_inv, h]; simp

structure HasRatio (S : Finset (Place F)) (α β : Place F → Fin n → ℂ) (b : AlgebraAdelesˣ) (c d : ℂ) (Z Z' : ℂ → ℂ) : Prop where
  left : Differentiable ℂ Z
  right : Differentiable ℂ Z'
  eq : ∃ κ ≠ 0, ∀ s : ℂ, far < s.re → factor b d s * (product S β s * Z' s) = κ * (factor b c s * (product S α s * Z s))

theorem exists_value {h γ} (ram : Ramified D v) (bad : v ∈ f.S) (p : IsPrime π) (k : Fits ξ π ε h r) (sh : Shares f N a χ) (un : ∀ b, ‖reducedNorm₂ b.1‖ = 1 → component v χ b = 1) :
    ∃ κ, ∀ g ∈ core f, transform (mixed f N a γ h) g ≠ ε * transform (mixed f N a γ h) (g * (atPrime v π)⁻¹.1) → pull χ (det g) = κ := by
  obtain ⟨A, eq⟩ := (sh.unit.map (algebraMap F K)).map (algebraMap K (Alg D K))
  have pos := k.pos
  let E (c : (Alg D K)ˣ) := Kills v (r * ‖reducedNorm₂ π.1‖ * ‖reducedNorm₂ c.1‖) ∧ ¬Kills v (r * ‖reducedNorm₂ c.1‖)
  have le {c d} (x : E c) (y : E d) : ‖reducedNorm₂ c.1‖ ≤ ‖reducedNorm₂ d.1‖ := not_lt.1 fun l => y.2 fun t k => x.1 t (by grw [k, p.le l, mul_assoc])
  refine ⟨component v χ (Classical.epsilon E) / component v χ A, fun g i n => ?_⟩
  obtain ⟨c, e⟩ := g.isUnit.map (part v)
  rw [← map_inv] at n
  have edge : E c := k.edge ram p e.symm n
  have same := un (c * (Classical.epsilon E)⁻¹) <| by
    have := Classical.epsilon_spec ⟨c, edge⟩
    rw [Units.val_mul, norm_reducedNorm_mul_inv, (le edge this).antisymm (le this edge), div_self (norm_reducedNorm_pos _).ne']
  obtain ⟨d, z⟩ : ∃ d, transform (mixed f N a γ h) (g * atPrime v d) ≠ 0 := by
    by_contra! z; exact n (by rw [z, mul_zero]; simpa using z 1)
  have := dual_of_transform bad z (b := part v (g * atPrime v d) * ((d⁻¹ * (c⁻¹ * A)).1 - 1))
  rw [← mul_atPrime, mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel_left] at this
  replace := sh.dual _ (mul_mem i (atPrime_mem bad (c⁻¹ * A))) <| this <| by
    rw [map_sub, map_mul, val_atPrime, ← e, ← Algebra.algebraMap_eq_smul_one, part_algebraMap]; simp [eq]
  rw [map_mul, map_inv, mul_inv_eq_one] at same
  rw [Circle.coe_eq_one, map_mul, map_mul, ← component_apply, mul_eq_one_iff_eq_inv] at this
  simp [this, same, div_eq_inv_mul]

theorem exists_equation {h} (form : IsEigen f α φ) (ne : φ x ≠ 0) (big : f.IsLarge) (ram : Ramified D v) (bad : v ∈ f.S) (other : ∃ w ∈ f.S, w ≠ v) (acts : Acts φ ξ)
    (p : IsPrime π) (k : Fits ξ π ε h r) (sh : Shares f N a χ) (out : ∀ w ∉ f.S, charAt w χ ≠ 0) (un : ∀ b, ‖reducedNorm₂ b.1‖ = 1 → component v χ b = 1)
    (narrow : ∀ᶠ c in 𝓝 0, ∀ g ∈ core f, comp arch (g - 1) = c → part v g = 1 → g.1 - 1 ∈ lattice f N →
      0 ≤ (psi (-(trd (g.1 - 1) * withArch 0 (algebraMap F _ a))) * φ (x * g) / φ x).re) : ∃ Z Z' : ℂ → ℂ, Z (far + 1) ≠ 0 ∧
    HasRatio f.S α (fun v i => charAt v χ * α v i) (atPrime v π) (ε * ξ π) (ε * (component v χ * ξ) π) Z Z' ∧
    HasRatio f.S α⁻¹ (fun v i => charAt v χ * α v i)⁻¹ (atPrime v π) (ε * (ξ π : ℂ)⁻¹) (ε * ((component v χ * ξ) π : ℂ)⁻¹) (Z <| 1 - ·) (Z' <| 1 - ·) := by
  obtain ⟨δ, pos, narrow⟩ := Metric.eventually_nhds_iff.1 narrow
  have o : 0 < ‖comp arch (0 - 1)‖ := norm_pos_iff.2 fun e => one_ne_zero <| (basisD D).ext_elem fun i => mixedEmbedding_injective F <| by
    have := congrFun e i
    rwa [zero_sub, map_neg, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, comp_apply, ← map_one (Alg.of (B := D) _), Alg.coords_apply, Alg.repr_of, arch_algebraMap,
      ← show mixedEmbedding F ((basisD D).repr 0 i) = 0 by simp] at this
  let γ : ContDiffBump (0 : Inf) := ⟨_, _, half_pos (lt_min pos o), half_lt_self (lt_min pos o)⟩
  have B : IsBalanced (mixed f N a γ h) := by
    refine ⟨k.bruhat ram bad sh.ne ⟨(γ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp γ.contDiff), fun _ => rfl⟩, ?_,
      not_not.1 fun z => ?_⟩
    · rw [mixed, test, base, γ.zero_of_le_dist (by rw [dist_zero_right, add_sub_right_comm, map_add, archimedean_singleAt_eq_zero, add_zero]; exact min_le_right ..)]; simp
    obtain ⟨w, i, n⟩ := other
    exact sh.regular (dual_of_transform bad z (b := part v (withArch 0 (algebraMap F (Adele F) a) • 1)) (by simp)) w i (by rw [zero_add, part_singleAt_of_ne n])
  have usual : IsUsual f (mixed f N a γ h) := isUsual_mixed bad (isUsual_test sh.le)
  obtain ⟨κ, value⟩ := exists_value (γ := γ) ram bad p k sh un
  have val {y : AlgebraAdelesˣ} (e : part v y = 1) (c) : (mixed f N a γ h (y * atPrime v c).1 - ε * mixed f N a γ h ((y * atPrime v c).1 * (atPrime v π)⁻¹.1)) * ξ c =
      test f N a γ y * if ‖reducedNorm₂ c.1‖ = 1 then 1 else 0 := by
    rw [← k.direct, ← Units.val_mul, mul_assoc, ← map_inv, ← map_mul]
    simp only [Units.val_mul, mixed_mul, e, sub_self, map_zero, add_zero, one_mul]; ring
  generalize mixed f N a γ h = Φ at B usual value val
  have form' := form.twist out
  have acts' := acts.twist χ
  have right {φ ξ} (h : Acts φ ξ) (g) : φ (x * (g * atPrime v π)) = ξ π * φ (x * g) := by rw [← mul_assoc, h]
  have mem := atPrime_mem bad π
  have l : far < (far + 1 : ℂ).re := by simp
  have nonzero : zeta Φ φ x (far + 1) ≠ 0 := fun z => by
    replace z := (form.euler_direct l x B.1 usual).trans (mul_eq_zero_of_right _ (zeta_eq form.1 B x (of_far l) ▸ z))
    obtain ⟨int, e⟩ := peel (form.direct B.1 x) mem (right acts) ε (of_far l)
    set T := term (fun y => Φ y - ε * Φ (y * (atPrime v π)⁻¹.1)) (fun g => φ (x * g)) (far + 1)
    have cont : Continuous T := by
      have := B.1.rapid.continuous; have := form.continuous
      exact .mul (by fun_prop) (.mul (by fun_prop) ((Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)))
    replace val {y : AlgebraAdelesˣ} (e : part v y = 1) (c) : (T (y * atPrime v c) / φ x).re = if y.1 - 1 ∈ lattice f N ∧ ‖reducedNorm₂ c.1‖ = 1 then
        γ (comp arch (y - 1)) * size (y * atPrime v c) ^ (far + 1 + m / 2 : ℝ) * (psi (-(trd (y.1 - 1) * withArch 0 (algebraMap F _ a))) * φ (x * y) / φ x).re else 0 := by
      simp only [T, term]
      rw [← mul_assoc x, acts, mul_assoc (ξ c : ℂ), ← mul_assoc, val e, test, base]
      by_cases i : y.1 - 1 ∈ lattice f N <;> by_cases j : ‖reducedNorm₂ c.1‖ = 1 <;> simp only [i, j, ite_true, ite_false, and_self, and_false, false_and, zero_mul, mul_zero, zero_div, Complex.zero_re]
      rw [← Complex.re_ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow (size_pos _).le]; congr 1; push_cast; ring
    have := Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae (f := fun g => (T g / φ x).re) (ae_restrict_of_forall_mem (isOpen_core f).measurableSet fun g i => ?_)
      (int.div_const _).re).1 ((integral_re (int.div_const _)).trans (by rw [integral_div, ← e, z]; simp))) (isOpen_core f) (by fun_prop) continuousOn_const
      (mul_mem (one_mem (core f)) (atPrime_mem bad 1))
    · simpa [ne, γ.one_of_mem_closedBall (Metric.mem_closedBall_self γ.rIn_pos.le)] using (val (y := 1) (map_one _) 1).symm.trans this
    obtain ⟨y, c, e, rfl⟩ := exists_mul_atPrime v g
    refine le_of_le_of_eq ?_ (val e c).symm
    split_ifs with j; swap; rfl
    obtain l | l := le_or_gt δ (dist (comp arch (y.1 - 1)) 0)
    · rw [γ.zero_of_le_dist (min_le_of_left_le l)]; simp
    exact mul_nonneg (mul_nonneg γ.nonneg (Real.rpow_nonneg (size_pos _).le _)) (narrow l y ((mul_mem_cancel_right (atPrime_mem bad c)).1 i) rfl e j.1)
  have dZ := differentiable_zeta form.1 B x; have dZ' := differentiable_zeta form'.1 B x
  refine ⟨_, _, nonzero, ⟨dZ, dZ', pull χ (det x), by simp, fun s large => ?_⟩, by fun_prop, by fun_prop, pull χ (det x) / κ, by simp, fun s large => ?_⟩ <;> have l := of_far large
  · rw [zeta_eq form.1 B x l, zeta_eq form'.1 B x l, ← form.euler_direct large x B.1 usual, ← form'.euler_direct large x B.1 usual]
    refine ratio (form.direct B.1 x) (form'.direct B.1 x) mem (right acts) (right acts') (fun g i n => ?_) l
    obtain ⟨y, c, e, rfl⟩ := exists_mul_atPrime v g
    replace n := mul_ne_zero_iff.1 (val e c ▸ mul_ne_zero (sub_ne_zero.2 n) (ξ c).coe_ne_zero)
    simp only [map_mul, Circle.coe_mul, sh.direct y ((mul_mem_cancel_right (atPrime_mem bad c)).1 i) (mem_of_test n.1), ← component_apply,
      un c (ite_ne_right_iff.1 n.2).1, Circle.coe_one]; ring
  replace usual := usual.transform big.different
  have := ratio (ε := ε) (κ := pull χ (det x) / κ) (form.dual B.1 x) (form'.dual B.1 x) mem (acts.inv x π) (acts'.inv x π) (fun g i n => ?_) l
  · rw [form.euler_dual large x B.1 usual, form'.euler_dual large x B.1 usual] at this
    rw [zeta_one_sub form.1 B x l, zeta_one_sub form'.1 B x l]; linear_combination covolume * this
  simp only [map_mul, map_inv, value g i n, Circle.coe_mul, Circle.coe_inv]; ring

end SteinbergForms.Actual.Sign
