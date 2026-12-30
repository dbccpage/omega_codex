import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.TrivialZeros

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi coe_psi_add)
open scoped Classical SchwartzMap
variable [Datum] {v : Place F}
local notation "K" => v.adicCompletion F

theorem norm_reducedNorm_add_le_max_of_ramified (r : Ramified D v) (x y : Alg D K) : ‖reducedNorm₂ (x + y)‖ ≤ max ‖reducedNorm₂ x‖ ‖reducedNorm₂ y‖ :=
  Alg.denseRange_local.induction_on₂ (p := fun x y : Alg D K => ‖reducedNorm₂ (x + y)‖ ≤ max ‖reducedNorm₂ x‖ ‖reducedNorm₂ y‖)
    (isClosed_le (continuous_reducedNorm₃.comp continuous_add).norm (continuous_reducedNorm₃.norm.fst'.max continuous_reducedNorm₃.norm.snd'))
    (fun x y => by simpa only [absReducedNorm_eq, map_add] using r.add_le (le_max_left (absReducedNorm v x) (absReducedNorm v y)) (le_max_right ..)) x y

theorem norm_reducedNorm_pos (a : (Alg D K)ˣ) : 0 < ‖reducedNorm₂ a.1‖ := norm_pos_iff.2 (unitReducedNorm a).ne_zero

theorem norm_reducedNorm_mul_inv (y : Alg D K) (a : (Alg D K)ˣ) : ‖reducedNorm₂ (y * a⁻¹.1)‖ = ‖reducedNorm₂ y‖ / ‖reducedNorm₂ a.1‖ := by rw [map_mul, map_units_inv, norm_mul, norm_inv]; rfl

structure IsPrime (π : (Alg D K)ˣ) : Prop where
  lt : ‖reducedNorm₂ π.1‖ < 1
  pow (a : (Alg D K)ˣ) : ∃ j : ℤ, ‖reducedNorm₂ a.1‖ = ‖reducedNorm₂ π.1‖ ^ j

theorem exists_prime (r : Ramified D v) : ∃ π : (Alg D K)ˣ, IsPrime π := by
  obtain ⟨ϖ, u⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
  obtain ⟨b, k⟩ := r.reducedNorm_surjective ϖ
  lift b to (Alg D K)ˣ using isUnit_reducedNorm₂.1 (k ▸ ϖ.isUnit)
  refine ⟨b, ?_, fun a => ?_⟩ <;> rw [k, norm_eq_zpow u, zpow_neg_one]
  · exact inv_lt_one_of_one_lt₀ (one_lt_two.trans_le (Automorphic.two_le_pnorm v))
  · exact have ⟨j, e⟩ := exists_norm_eq_zpow (unitReducedNorm a).ne_zero; ⟨-j, e.trans (by simp)⟩

theorem IsPrime.le {π a b : (Alg D K)ˣ} (h : IsPrime π) (l : ‖reducedNorm₂ a.1‖ < ‖reducedNorm₂ b.1‖) : ‖reducedNorm₂ a.1‖ ≤ ‖reducedNorm₂ π.1‖ * ‖reducedNorm₂ b.1‖ := by
  obtain ⟨⟨i, x⟩, j, y⟩ := And.intro (h.pow a) (h.pow b)
  rw [x, y, zpow_lt_zpow_iff_right_of_lt_one₀ (norm_reducedNorm_pos π) h.lt] at l
  rw [x, y, ← zpow_one_add₀ (norm_reducedNorm_pos π).ne', zpow_le_zpow_iff_right_of_lt_one₀ (norm_reducedNorm_pos π) h.lt]; omega

structure Fits (ξ : (Alg D K)ˣ →ₜ* Circle) (π : (Alg D K)ˣ) (ε : ℂ) (h : Alg D K → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  support {y} : h y ≠ 0 → ‖reducedNorm₂ y‖ ≤ 1
  period (x) {y} : ‖reducedNorm₂ y‖ ≤ r * ‖reducedNorm₂ π.1‖ → h (x + y) = h x
  direct (a : (Alg D K)ˣ) : (h a - ε * h (a * π⁻¹.1)) * ξ a = if ‖reducedNorm₂ a.1‖ = 1 then 1 else 0
  dual : ε = 1 ∧ 1 ≤ r * ‖reducedNorm₂ π.1‖ ∨ ε = 0 ∧ ∃ u : (Alg D K)ˣ, ‖reducedNorm₂ u.1‖ = 1 ∧ ‖reducedNorm₂ (u.1 - 1)‖ ≤ r ∧ ξ u ≠ 1 ∧ ∀ y, h (y * u) * ξ u = h y

set_option maxHeartbeats 600000 in
theorem exists_fits (r : Ramified D v) {π} (p : IsPrime π) {ξ : (Alg D K)ˣ →ₜ* Circle} (near : ∀ᶠ a in 𝓝 1, ‖reducedNorm₂ a.1‖ = 1 → ξ a = 1) :
    ∃ h t, Fits ξ π (if ∀ a, ‖reducedNorm₂ a.1‖ = 1 → ξ a = 1 then 1 else 0) h t := by
  have ball {t x} {y : Alg D K} (l : ‖reducedNorm₂ y‖ ≤ t) : ‖reducedNorm₂ (x + y)‖ ≤ t ↔ ‖reducedNorm₂ x‖ ≤ t := by
    refine ⟨fun k => ?_, fun k => (norm_reducedNorm_add_le_max_of_ramified r ..).trans (max_le k l)⟩
    simpa using (norm_reducedNorm_add_le_max_of_ramified r (x + y) ((-1 : K) • y)).trans (max_le k (by rw [reducedNorm_smul₂]; simpa using l))
  have pos := norm_reducedNorm_pos π
  split_ifs with k
  · refine ⟨fun y => if ‖reducedNorm₂ y‖ ≤ 1 then 1 else 0, _, inv_pos.2 pos, (ite_ne_right_iff.1 · |>.1), fun x y l => ?_, fun a => ?_, .inl ⟨rfl, (inv_mul_cancel₀ pos.ne').ge⟩⟩
    · simp only [ball (l.trans (inv_mul_cancel₀ pos.ne').le)]
    have x := p.le (a := a) (b := 1); have y := p.lt; have z := Circle.coe_eq_one.2 ∘ k a
    simp only [norm_reducedNorm_mul_inv, div_le_one pos, Units.val_one, map_one, norm_one] at x ⊢
    clear * - x y z; grind
  have : IsCompact {a : (Alg D K)ˣ | ‖reducedNorm₂ a.1‖ = 1 ∧ ξ a ≠ 1} := by
    have c : IsCompact {a : (Alg D K)ˣ | ‖reducedNorm₂ a.1‖ = 1} := IsOpenUnits.isOpenEmbedding_unitsVal.isCompact_preimage'
      (r.isCompact_norm_reducedNorm_le_one.of_isClosed_subset (isClosed_eq continuous_reducedNorm₃.norm continuous_const) fun _ => Eq.le)
      fun _ h => isUnit_reducedNorm₂.1 (norm_ne_zero_iff.1 (ne_zero_of_eq_one h)).isUnit
    refine c.of_isClosed_subset (isClosed_iff_frequently.2 fun a h => ?_) fun _ => And.left
    have one : ‖reducedNorm₂ a.1‖ = 1 := (h.mono fun _ => And.left).mem_of_closed c.isClosed
    obtain ⟨b, x, y⟩ := (h.and_eventually (((continuous_mul_const a⁻¹).tendsto' a 1 (by simp)).eventually near)).exists
    exact ⟨one, fun e => x.2 (by simpa [e] using y (by rw [Units.val_mul, norm_reducedNorm_mul_inv, x.1, one, div_one]))⟩
  obtain ⟨u, ⟨one, ne⟩, min⟩ := this.exists_isMinOn (f := fun a => ‖reducedNorm₂ (a.1 - 1)‖) (by push Not at k; exact k) (continuous_reducedNorm₃.comp (by fun_prop)).norm.continuousOn
  have big : 0 < ‖reducedNorm₂ (u.1 - 1)‖ := norm_pos_iff.2 fun z => ne (by rw [Units.val_eq_one.1 (sub_eq_zero.1 (r.eq_zero z)), map_one])
  have le : ‖reducedNorm₂ (u.1 - 1)‖ ≤ 1 := (ball (y := 1) (by simp)).1 (by rw [sub_add_cancel, one])
  obtain ⟨h, zero, val⟩ : ∃ h : Alg D K → ℂ, h 0 = 0 ∧ ∀ a : (Alg D K)ˣ, h a = if ‖reducedNorm₂ a.1‖ = 1 then (ξ a : ℂ)⁻¹ else 0 :=
    ⟨Function.extend Units.val _ 0, Function.extend_apply' _ _ _ fun ⟨a, e⟩ => (norm_reducedNorm_pos a).ne' (by simp [e]), Units.val_injective.extend_apply _ _⟩
  have supp {y} (n : h y ≠ 0) : ∃ a : (Alg D K)ˣ, a = y ∧ ‖reducedNorm₂ a.1‖ = 1 :=
    Exists.imp (p := fun a : (Alg D K)ˣ => a.1 = y) (fun a e => ⟨e, (ite_ne_right_iff.1 (val a ▸ e ▸ n)).1⟩) (isUnit_reducedNorm₂.1 (Ne.isUnit fun z => n (by rw [r.eq_zero z, zero])))
  have mul (y) {u : (Alg D K)ˣ} (one : ‖reducedNorm₂ u.1‖ = 1) : h (y * u) * ξ u = h y := by
    obtain rfl | n := eq_or_ne y 0; simp [zero]
    obtain ⟨a, rfl⟩ := isUnit_reducedNorm₂.1 (Ne.isUnit (mt r.eq_zero n))
    rw [← Units.val_mul, val, val, Units.val_mul, map_mul, norm_mul, one, mul_one]; split <;> simp [mul_right_comm]
  have step {x y} (l : ‖reducedNorm₂ y‖ < ‖reducedNorm₂ (u.1 - 1)‖) (n : h x ≠ 0) : h (x + y) = h x := by
    obtain ⟨a, rfl, e⟩ := supp n
    have k : ‖reducedNorm₂ (a.1 + y)‖ = 1 := ((ball (l.le.trans le)).2 e.le).antisymm <|
      (le_max_iff.1 (e.ge.trans ((ball (le_max_right ..)).1 (le_max_left ..)))).resolve_right (l.trans_le le).not_ge
    obtain ⟨b, eq⟩ := (mul_left_surjective a).exists.1 (isUnit_reducedNorm₂.1 (norm_ne_zero_iff.1 (ne_zero_of_eq_one k)).isUnit)
    rw [Units.val_mul] at eq
    rw [← eq, map_mul, norm_mul, e, one_mul] at k
    rw [← sub_eq_of_eq_add' eq, ← mul_sub_one, map_mul, norm_mul, e, one_mul] at l
    rw [← eq, ← mul a k, not_not.1 fun n => l.not_ge (min ⟨k, n⟩)]; simp
  refine ⟨h, _, big, fun n => have ⟨_, e, l⟩ := supp n; e ▸ l.le, fun x y l => ?_, fun a => by rw [val]; split <;> simp, .inr ⟨rfl, u, one, le_rfl, ne, (mul · one)⟩⟩
  replace l := l.trans_lt (mul_lt_of_lt_one_right big p.lt)
  have a := step (x := x) l; have b := step (x := x + y) (y := (-1 : K) • y) (by rw [reducedNorm_smul₂]; simpa using l)
  rw [neg_one_smul, add_neg_cancel_right] at b
  clear * - a b; grind

theorem mul_localExtendByZero (x : AlgebraAdeles) (a) : x * localExtendByZero v a = localExtendByZero v (part v x * a) := by rw [← part_singleAt a, ← map_mul (part v), singleAt_part, singleAt_part, mul_smul_comm]

theorem localExtendByZero_mul (x : AlgebraAdeles) (a) : localExtendByZero v a * x = localExtendByZero v (a * part v x) := by rw [← part_singleAt a, ← map_mul (part v), singleAt_part, singleAt_part, smul_mul_assoc]

variable (f : Frame) (N : ℕ) (a : F) (γ : Inf → ℝ) (h : Alg D (v.adicCompletion F) → ℂ)

def mixed (y : AlgebraAdeles) : ℂ := test f N a γ (y + localExtendByZero v (1 - part v y)) * h (part v y)

def Dual (η : AlgebraAdeles) : Prop := ∀ y ∈ lattice f N, comp arch y = 0 → psi (trd (y * (η - withArch 0 (algebraMap F (Adele F) a) • 1))) = 1

variable (v) in
def Kills (t : ℝ) : Prop := ∀ y, ‖reducedNorm₂ y‖ ≤ t → psi (trd (localExtendByZero v y)) = 1

variable {f N a γ h} {ξ : (Alg D (v.adicCompletion F))ˣ →ₜ* Circle} {π : (Alg D (v.adicCompletion F))ˣ} {ε : ℂ} {r : ℝ} {η : AlgebraAdeles}

theorem mixed_add_singleAt (y b) : mixed f N a γ h (y + localExtendByZero v b) = test f N a γ (y + localExtendByZero v (1 - part v y)) * h (part v y + b) := by
  rw [mixed, map_add, part_singleAt, add_assoc, ← map_add]; congr 4; abel

theorem mixed_mul (y : AlgebraAdeles) (b) : mixed f N a γ h (y * atPrime v b) = test f N a γ (y + localExtendByZero v (1 - part v y)) * h (part v y * b) := by
  rw [mul_atPrime, mixed_add_singleAt, mul_sub_one, add_sub_cancel]

theorem mixed_add (x) {y} (e : part v y = 0) (l : y ∈ lattice f N) (z : comp arch y = 0) :
    mixed f N a γ h (x + y) = mixed f N a γ h x * psi (-(trd y * withArch 0 (algebraMap F _ a))) := by
  rw [mixed, mixed, map_add, e, add_zero, add_right_comm, test, test, add_sub_right_comm, base_add l z, map_add, add_mul, neg_add, coe_psi_add]; ring

theorem isUsual_mixed (s : v ∈ f.S) (u : IsUsual f (test f N a γ)) : IsUsual f (mixed f N a γ h) where
  support k := (add_mem_cancel_right (singleAt_mem_order s _)).1 (u.support (left_ne_zero_of_mul k))
  period {w o b} x i := by
    rw [mixed, map_add, show part v (emb _ b) = 0 from Alg.ext_coord fun i => by simp [coords_emb, ev_adeleAt_ne (ne_of_mem_of_not_mem s o)], add_zero, add_right_comm,
      u.period _ i, mixed]

theorem dual_of_transform (s : v ∈ f.S) (n : transform (mixed f N a γ h) η ≠ 0) {b} (e : part v (η + localExtendByZero v b - withArch 0 (algebraMap F (Adele F) a) • 1) = 0) :
    Dual f N a (η + localExtendByZero v b) := fun y l z => by
  wlog k : part v y = 0 generalizing y
  · simpa only [sub_mul y, localExtendByZero_mul, e, mul_zero, map_zero, sub_zero] using this (y - localExtendByZero v (part v y))
      (sub_mem l (singleAt_mem_lattice s (Alg.norm_coords_le.2 fun i => coords_part y i ▸ l.2 v s i))) (by simp [z, archimedean_singleAt_eq_zero]) (by simp)
  refine Circle.ext ((mul_eq_left₀ n).1 ?_)
  conv_rhs => rw [transform, ← integral_add_right_eq_self _ y]
  rw [transform, ← integral_mul_const]
  refine congrArg _ (funext fun x => ?_)
  simp only [mixed_add x k l z, mul_assoc, ← coe_psi_add, add_mul, mul_sub, mul_add, mul_localExtendByZero, k, zero_mul, map_zero, mul_smul_one, map_add, map_sub, map_smul, smul_eq_mul]
  congr 3; ring

namespace Fits
variable (k : Fits ξ π ε h r)
include k

theorem bruhat (ram : Ramified D v) (s : v ∈ f.S) (z : N ≠ 0) (smooth : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (mixed f N a γ h) := by
  obtain ⟨A, zA, p⟩ := exists_denominator f
  obtain ⟨B, zB, q⟩ := exists_multiple f
  obtain ⟨g, e⟩ := smooth
  have cont : Continuous (localExtendByZero v) := continuous_full_symm.comp (Addr.continuous_single _)
  have cpart : Continuous (part v) := Alg.continuous_map (continuous_ev v)
  obtain ⟨C, zC, int⟩ := Automorphic.Tate.exists_denominator_compact <| isCompact_iUnion fun i => ram.isCompact_norm_reducedNorm_le_one.image
    (f := fun y => Alg.coords (1 - localExtendByZero v (1 - y)) i) ((continuous_apply i).comp (Alg.coords.continuous.comp (by fun_prop)))
  obtain ⟨T, zT, cond⟩ := Automorphic.Tate.exists_denominator_compact (Set.finite_range fun i =>
    trd (Alg.basis D (Adele F) i) * (1 - adeleAt v 1) * algebraMap F _ a).isCompact
  obtain ⟨δ, pos, ball⟩ := Metric.eventually_nhds_iff.1 <| ((continuous_reducedNorm₃.comp (Alg.coords (B := D) (R := K)).symm.continuous).norm.tendsto' 0 0 (by simp)).eventually_le_const
    (mul_pos k.pos (norm_reducedNorm_pos π))
  obtain ⟨E, zE, tiny⟩ := exists_nat_small {v} fun _ => pos
  have mem {u : AlgebraAdeles} (h : Divides (B * N) u) : u ∈ lattice f N := by
    refine ⟨mem_order.2 fun v s => q v s _ fun i => ?_, fun v _ i => ?_⟩ <;> exact multiples_le (by simp) (h i) v
  refine Automorphic.Tate.Bruhat.of_slices (N := B * N * (T * E) * (A * C)) (by positivity) (fun y n i => ?_) (fun y u i => ?_) fun y => ?_
  · obtain ⟨y, rfl⟩ := (Alg.coords (B := D)).surjective y
    rw [ContinuousLinearEquiv.symm_apply_apply] at n
    have l := mem_of_test (left_ne_zero_of_mul n)
    rw [show y = (y + localExtendByZero v (1 - part v y) - 1) + (1 - localExtendByZero v (1 - part v y)) by abel, map_add, Pi.add_apply, mul_add]
    refine add_mem (Automorphic.Tate.integral_of_dvd (N := A) (fun w => ?_) (.mul_left (by simp) _))
      (Automorphic.Tate.integral_of_dvd (int _ (Set.mem_iUnion_of_mem i ⟨_, k.support (right_ne_zero_of_mul n), rfl⟩)) (.mul_left (by simp) _))
    by_cases s : w ∈ f.S
    · grw [map_mul, norm_mul, l.2 w s, map_natCast, norm_nat_le, one_mul, norm_nat_le]
    · exact p w s _ (mem_order.1 l.1 w s) i
  · obtain ⟨u, rfl⟩ := (Alg.coords (B := D)).surjective u
    have d {M} (d : M ∣ B * N * (T * E)) : Divides M u := fun j => multiples_le (d.mul_right _) (i j).2
    have l := mem (d (dvd_mul_right ..))
    have zero : comp arch u = 0 := funext fun j => norm_le_zero_iff.1 (i j).1
    rw [map_add, ContinuousLinearEquiv.symm_apply_apply, ← add_sub_cancel (localExtendByZero v (part v u)) u, ← add_assoc,
      mixed_add _ (by simp) (sub_mem l (singleAt_mem_lattice s (Alg.norm_coords_le.2 fun i => coords_part u i ▸ l.2 v s i))) (by simp [zero, archimedean_singleAt_eq_zero]),
      mixed_add_singleAt, k.period, ← mixed, AddChar.map_neg_eq_inv, show psi _ = 1 from ?_]
    · simp
    · rw [singleAt_part, map_sub, map_smul, smul_eq_mul, mul_comm (adeleAt v 1), ← mul_one_sub, ← (Alg.basis D _).sum_repr u, map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_induction _ (psi · = 1) (by simp +contextual [AddChar.map_add_eq_mul]) (by simp) fun j _ => Automorphic.Tate.psi_finite (by simp) fun w => ?_
      have a := cond _ ⟨j, rfl⟩ w
      simp only [map_smul, smul_eq_mul, map_mul, norm_mul, ev_withArch, mul_assoc, map_natCast, Nat.cast_one, norm_one] at a ⊢
      exact a.trans' (mul_le_mul_of_nonneg_right (d (.mul_left (by simp) _) j w) (by positivity))
    · simpa only [Function.comp, ContinuousLinearEquiv.symm_apply_apply] using ball (y := Alg.coords (part v u)) ((dist_zero_right _).trans_lt
        ((Alg.norm_coords_le.2 fun j => coords_part u j ▸ d (.mul_left (by simp) _) j v).trans_lt (tiny v (by simp))))
  · obtain ⟨y, rfl⟩ := (Alg.coords (B := D)).surjective y
    refine ⟨mixed f N a 1 h y • g.compSubConstCLM ℂ (comp arch 1), fun u => ?_⟩
    obtain ⟨t, eq⟩ := add_left_surjective y (Alg.coords.symm fun i => withArch (u i) (Alg.coords y i))
    have fin (w) : part w t = 0 := Alg.ext_coord fun i => by simpa using congr(ev w (Alg.coords $eq i))
    have real : comp arch (y + t) = u := funext fun i => by simpa [comp_apply] using congr(arch (Alg.coords $eq i))
    have l : t ∈ lattice f N := mem fun i w => by rw [← coords_part, fin]; simp; positivity
    have tr : trd t * withArch 0 (algebraMap F _ a) = 0 := Adele.ext (by simp) fun w => by
      rw [map_mul, show ev w (trd t) = trd (part w t) from (reducedTrace_map₂ (⟨ev w, by simp⟩ : Adele F →ₐ[F] _) _).symm, fin]; simp
    rw [← eq, mixed, map_add, fin, add_zero, add_right_comm, test, add_sub_right_comm, map_add, add_mul, tr, add_zero]
    simp only [mixed, test, base, add_mem_cancel_right l, e, ← real]
    simp only [map_sub (comp arch), map_add (comp arch), archimedean_singleAt_eq_zero, add_zero, sub_add_eq_add_sub]
    generalize (psi (F := F) _ : ℂ) = c
    split
    exacts [show _ = (1 : ℝ) * c * _ * g (_ - _) by rw [Complex.ofReal_one]; ring, by simp]

theorem kills {g : AlgebraAdelesˣ} {b : (Alg D K)ˣ} (e : part v g = b) (n : transform (mixed f N a γ h) g ≠ 0) : Kills v (r * ‖reducedNorm₂ π.1‖ * ‖reducedNorm₂ b.1‖) := fun y l => by
  simpa only [localExtendByZero_mul, e, Units.inv_mul_cancel_right] using psi_period (y := localExtendByZero v (y * b⁻¹.1)) (fun x => by rw [mixed_add_singleAt, k.period _ (by rwa [norm_reducedNorm_mul_inv, div_le_iff₀ (norm_reducedNorm_pos b)]), mixed]) n

theorem transform_mixed_add_singleAt {b t} (u : Kills v t) (l : ‖reducedNorm₂ b‖ ≤ t) : transform (mixed f N a γ h) (η + localExtendByZero v b) = transform (mixed f N a γ h) η :=
  integral_congr_ae <| .of_forall fun x => mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun z => by
    rw [mul_add, map_add, mul_localExtendByZero, AddChar.map_add_eq_mul, u _ (by grw [map_mul, norm_mul, k.support (right_ne_zero_of_mul z), one_mul, l]), mul_one]

theorem edge (ram : Ramified D v) (p : IsPrime π) {g : AlgebraAdelesˣ} {b : (Alg D K)ˣ} (e : part v g = b)
    (n : transform (mixed f N a γ h) g ≠ ε * transform (mixed f N a γ h) (g * atPrime v π⁻¹)) : Kills v (r * ‖reducedNorm₂ π.1‖ * ‖reducedNorm₂ b.1‖) ∧ ¬Kills v (r * ‖reducedNorm₂ b.1‖) := by
  have pos := k.pos
  refine ⟨by_contra fun no => n ?_, fun u => n ?_⟩
  · rw [not_not.1 (mt (k.kills e) no), ← Units.val_mul, not_not.1 fun z => no fun y l => k.kills (g := g * atPrime v π⁻¹) (b := b * π⁻¹) ?_ z y (l.trans ?_), mul_zero]
    · simp [e, val_atPrime, -map_inv]
    · rw [Units.val_mul, norm_reducedNorm_mul_inv]; gcongr; exact le_div_self (norm_nonneg _) (norm_reducedNorm_pos π) p.lt.le
  obtain ⟨rfl, l⟩ | ⟨rfl, c, one, l, ne, mul⟩ := k.dual
  · rw [mul_atPrime, k.transform_mixed_add_singleAt u, one_mul]
    rw [e, map_mul, norm_mul, mul_comm, show π⁻¹.1 - 1 = (1 + (-1 : K) • π.1) * π⁻¹.1 by simp [add_mul, sub_eq_add_neg], norm_reducedNorm_mul_inv]
    gcongr; rw [div_le_iff₀ (norm_reducedNorm_pos π)]
    exact ((norm_reducedNorm_add_le_max_of_ramified ram ..).trans (max_le (by simp) (by rw [reducedNorm_smul₂]; simpa using p.lt.le))).trans l
  have := congrArg (· * (ξ c : ℂ)) (transform_mul (mixed f N a γ h) 1 (atPrime v c) (atPrime v c * g))
  rw [transform, ← integral_mul_const] at this
  simp only [Units.val_one, one_mul, mixed_mul, size_atPrime, one, inv_one, mul_one, Units.inv_mul_cancel_left] at this
  replace this : transform (mixed f N a γ h) (atPrime v c * g) = _ := .trans (integral_congr_ae (.of_forall fun y => by beta_reduce; rw [mixed, ← mul (part v y)]; ring)) this
  rw [val_atPrime, one_add_mul, localExtendByZero_mul, k.transform_mixed_add_singleAt u (by grw [e, map_mul, norm_mul, l])] at this
  exact (eq_zero_of_mul_eq_self_right (mt Circle.coe_eq_one.1 ne) (by simpa using this.symm)).trans (zero_mul _).symm

end Fits
end SteinbergForms.Actual.Sign
