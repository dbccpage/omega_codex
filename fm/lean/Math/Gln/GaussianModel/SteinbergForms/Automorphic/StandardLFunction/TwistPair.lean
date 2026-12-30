import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Growth
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Entire
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Defs

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles ComplexConjugate
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical

variable [Datum] {f : Frame} {Φ : AlgebraAdeles → ℂ} {φ φ' : AlgebraAdelesˣ → ℂ} {α α' : Place F → Fin n → ℂ}

theorem isMirrored (h : IsForm f α φ) (k : IsForm f α' φ') (b : IsBalanced Φ) (p : IsSteep Φ) (q : IsSteep (transform Φ)) (u : IsUsual f Φ)
    (w : IsUsual f (transform Φ)) {x c} (z : c ≠ 0) (ne : ∫ g in core f, term Φ (fun g => φ (x * g)) (n + 2) g ≠ 0)
    (direct : ∀ g ∈ core f, Φ g ≠ 0 → φ' (x * g) = c * φ (x * g)) (dual : ∀ g ∈ core f, transform Φ g ≠ 0 → φ' (x * g⁻¹) = c * φ (x * g⁻¹)) :
    IsMirrored (traces f.S α - traces f.S α') := by
  have same {Φ φ φ'} (e : ∀ g ∈ core f, Φ g.1 ≠ 0 → φ' g = c * φ g) (s) : ∫ g in core f, term Φ φ' s g = c * ∫ g in core f, term Φ φ s g :=
    .trans (setIntegral_congr_fun (isOpen_core f).measurableSet fun g i => by
      by_cases z : Φ g = 0
      exacts [by simp [term, z], by simp only [term, e g i z]; ring]) (integral_const_mul ..)
  have A := orderOne_zeta h.1 b p q x c
  have B := orderOne_zeta k.1 b p q x 1
  have d {Z : ℂ → ℂ} (d : Differentiable ℂ Z) : Differentiable ℂ fun s => conj (Z (1 - conj s)) := fun s =>
    (differentiableAt_conj_conj_iff (f := fun s => Z (1 - s))).2 (by fun_prop)
  refine ⟨_, _, A, B, Function.ne_iff.2 ⟨n + 2, ?_⟩, ⟨n + 1, fun s l => ?_⟩, 0, 0,
    eq_of_large (A.1.fun_mul (d B.1)) ((Differentiable.fun_mul (by fun_prop) B.1).fun_mul (d A.1)) (σ := n + 1) fun s l => ?_⟩
  · have l : n + 1 < (n + 2 : ℂ).re := by simp
    rw [zeta_eq k.1 b x l, k.euler_direct l x b.1 u, same direct, one_mul]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero z ne)
  all_goals beta_reduce; rw [zeta_eq h.1 b x l, zeta_eq k.1 b x l, h.euler_direct l x b.1 u, k.euler_direct l x b.1 u, same direct]
  · have l : 1 < s.re := (le_add_of_nonneg_left n.cast_nonneg).trans_lt l
    simp only [Pi.sub_apply, sub_div, (summable_traces h.norm l).tsum_sub (summable_traces k.norm l), Complex.exp_sub, euler]; field_simp
  · have l : n + 1 < (conj s).re := l
    rw [zeta_one_sub h.1 b x l, zeta_one_sub k.1 b x l, h.euler_dual l x b.1 w, k.euler_dual l x b.1 w, same dual, euler_inv h.norm, euler_inv k.norm]
    simp only [map_mul conj, Complex.conj_conj, zero_mul, add_zero, Complex.exp_zero, one_mul]; ring

theorem exists_dual : ∃ c : ℕ, c ≠ 0 ∧ ∀ N Φ, (∀ y, Divides N y → comp arch y = 0 → ∀ x, Φ (x + y) = Φ x) →
    ∀ ξ, transform Φ ξ ≠ 0 → ∀ i, c * (N * Alg.coords ξ i) ∈ integral F := by
  choose d e using Alg.exists_repr_eq (B := D)
  obtain ⟨A, a, p⟩ := Automorphic.Tate.exists_conductor F
  obtain ⟨B, b, q⟩ := Automorphic.Tate.exists_denominator_compact (Set.finite_range fun i : _ × _ => Alg.coords (Alg.of (Adele F) (d i.1)) i.2).isCompact
  refine ⟨A * B, mul_ne_zero a b, fun N Φ h ξ z i => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  refine p _ fun u o => .trans (congrArg psi ?_) (psi_period (h ((N * u * B) • Alg.of _ (d i)) (fun j v => ?_) ?_) z)
  · rw [smul_mul_assoc, map_smul, reducedTrace_mul_comm, ← e, Alg.coords_apply, smul_eq_mul]; ring
  · grw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, map_mul, norm_mul, mul_mem o.2 (q _ ⟨(i, j), rfl⟩) v, mul_one, map_natCast]
  · simp only [comp_smul, map_mul, norm_le_zero_iff.1 o.1, mul_zero, zero_mul, zero_smul]

theorem norm_eq_one {v : Place F} {a : v.adicCompletion F} (l : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  rw [← sub_add_cancel a 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (l.ne.trans_eq norm_one.symm), norm_one, max_eq_right l.le]

structure Frame.IsLarge (f : Frame) : Prop where
  whole : ∀ v h x, mat (f.ι v h) x ∈ whole n v ↔ ∀ i, ‖ev v (Alg.coords x i)‖ ≤ 1
  different : ∀ v ∉ f.S, ‖ev v (Automorphic.Tate.different F).1‖ = 1

theorem exists_mirrored : ∃ C : ℕ, C ≠ 0 ∧ ∀ {f α φ x}, IsForm f α φ → φ x ≠ 0 → f.IsLarge → ∃ δ > 0, ∀ Q : ℕ, 1 < Q →
    (∀ v ∈ f.S, ‖(Q : v.adicCompletion F)‖ < δ) → (∀ v ∉ f.S, (pnorm v).Coprime (C * Q)) → ∀ χ χ', (∀ v ∉ f.S, charAt v χ ≠ 0) → (∀ v ∉ f.S, charAt v χ' ≠ 0) →
      IsDeep (C * Q) χ → IsShallow Q χ' →
        IsMirrored (traces f.S (fun v i => charAt v χ * α v i) - traces f.S fun v i => charAt v χ' * (charAt v χ * α v i)) := by
  obtain ⟨c, zc, taylor⟩ := exists_taylor
  obtain ⟨d, zd, dual⟩ := exists_dual
  refine ⟨2 * d * c * c, by positivity, fun {f α φ x} h ne big => ?_⟩
  obtain ⟨δ, pos, narrow⟩ := h.exists_ne ne (n + 2)
  refine ⟨_, lt_min pos one_pos, fun Q one small cop χ χ' u u' deep shallow => ?_⟩
  generalize eP : 2 * d * c * c * Q = P at cop deep
  have zP : P ≠ 0 := eP ▸ by positivity
  have QP : Q ∣ P := Dvd.intro_left _ eP
  have zN := mul_ne_zero zc zP
  have units {z : Idele F} (a : ∀ v ∉ f.S, ‖ev v z.1‖ = 1) (b : z.1 - 1 ∈ multiples F Q) (v) : ‖ev v z.1‖ = 1 :=
    (em (v ∈ f.S)).elim (fun s => norm_eq_one (by simpa only [map_sub, map_one] using (b v).trans_lt (lt_min_iff.1 (small v s)).2)) (a v)
  obtain ⟨a, ea⟩ : IsUnit (2 / P ^ 2 : F) := by simpa
  have unit (v) (s : v ∉ f.S) : ‖algebraMap F (v.adicCompletion F) a‖ = 1 := by
    rw [ea, map_div₀, map_pow, map_natCast, map_ofNat, norm_div, norm_pow, norm_nat_eq_one.2 (cop v s), one_pow, div_one]
    exact_mod_cast norm_nat_eq_one.2 ((cop v s).coprime_dvd_right (n := 2) ⟨d * c * c * Q, by rw [← eP]; ring⟩)
  have near {y} (l : y ∈ lattice f (c * P)) : Divides (c * P) y := fun i v => (em (v ∈ f.S)).elim (l.2 v · i) fun s =>
    ((big.whole v s y).1 (mem_order.1 l.1 v s) i).trans (norm_nat_eq_one.2 (((cop v s).coprime_dvd_right ⟨2 * d * c * Q, by rw [← eP]; ring⟩).mul_right (cop v s))).ge
  have far {γ ξ} (z : transform (test f (c * P) a γ) ξ ≠ 0) : reducedNorm₂ ((diag a⁻¹).1 • ξ) - 1 ∈ multiples F Q := by
    rw [transform_test] at z
    refine (taylor Q one.ne_bot _ fun i v => le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (dual (c * P) _ (fun y l => base_add
      ⟨mem_order.2 fun v s => (big.whole v s y).2 fun i => integral_of_multiple (l i) v, fun v _ i => l i v⟩) _ (left_ne_zero_of_mul z) i v))).1
    rw [← norm_mul]; refine (congrArg norm ?_).le
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, diag_val, ev_withArch, ev_algebraMap, Units.val_inv_eq_inv_val, ea, inv_div,
      map_div₀, map_pow, map_natCast, map_ofNat, ← eP]
    have : (Q : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 one.ne_bot
    push_cast; field_simp
  have zero : reducedNorm₂ (0 : AlgebraAdeles) - 1 ∉ multiples F Q := fun k => by
    have := Fact.mk one
    simpa using norm_congr (Ideal.mem_span_singleton.2 (exists_nat_mul (F := F) (a := 0 - 1) one.ne_bot (by simpa using k)))
  have k := h.twist u
  have conv := k.direct (isBruhat_test (f := f) (a := a) zN (exists_schwartz one_pos)) x
  obtain ⟨t, p, ne⟩ := narrow (c * P) a (gauss 1) _ (pull χ (det x)) (fun v s => (norm_nat_le_of_dvd v (QP.mul_left c)).trans (lt_min_iff.1 (small v s)).1.le)
    (fun _ => (Real.exp_pos _).le) (by simp [gauss]) (Circle.coe_ne_zero _) conv (conv.integrable (by simp)).integrableOn fun g o l => by
      obtain ⟨p, q⟩ := taylor P zP _ (near l)
      rw [map_mul det, map_mul, Circle.coe_mul, deep (det g) _ (units (fun _ => norm_core o) (multiples_le QP p)) p q, ea]; ring
  rw [show (fun u : Inf => gauss t u * gauss 1 u) = gauss (t + 1) by ext; simp only [gauss, neg_add, add_mul, Real.exp_add]] at ne
  replace p := add_pos p one_pos
  have usual := isUsual_test (N := c * P) (γ := gauss (t + 1)) fun v s => (unit v s).le
  refine isMirrored k (k.twist u') ⟨isBruhat_test zN (exists_schwartz p), not_not.1 fun z => zero (multiples_le QP (taylor P zP _ (near (mem_of_test z))).1),
    not_not.1 fun z => zero (by simpa only [smul_zero] using far z)⟩ ((isSteep_base p).shift _ _) ?_ usual (usual.transform big.different)
      (pull χ' (det x)).coe_ne_zero ne (fun g o z => ?_) fun g o z => ?_
  · rw [funext (f := transform (test f (c * P) a (gauss (t + 1)))) fun _ => transform_test]; exact (isSteep_transform p).shift _ _
  · have := multiples_le QP (taylor P zP _ (near (mem_of_test z))).1
    rw [mul_comm, map_mul det, map_mul (pull χ'), Circle.coe_mul, shallow (det g) (units (fun _ => norm_core o) this) this, mul_one]
  · have l : (diag a⁻¹ ^ n * det g).1 - 1 ∈ multiples F Q := by simpa only [reducedNorm_smul₂, Units.val_mul, Units.val_pow_eq_pow_val, val_unitNrd] using far z
    have := shallow _ (units (fun v s => by
      rw [Units.val_mul, map_mul, norm_mul, val_unitNrd, norm_core o s, Units.val_pow_eq_pow_val, map_pow, norm_pow, diag_val, ev_algebraMap,
        Units.val_inv_eq_inv_val, map_inv₀, norm_inv, unit v s]; simp) l) l
    rw [map_mul, map_pow, GaussianFoundations.HeckeCharacters₂.pull_diag, one_pow, one_mul, Circle.coe_eq_one] at this
    rw [mul_comm, map_mul det, map_mul (pull χ'), map_inv, map_inv, this, inv_one, mul_one]

theorem exists_ramified (θ) (v : Place F) : ∃ δ > 0, ∀ P Q : ℕ, P ≠ 0 → Q ∣ P → ‖(Q : v.adicCompletion F)‖ < δ →
    ∀ χ χ', IsDeep P χ → IsShallow Q χ' → charAt v (χ' * (χ * θ)) = 0 := by
  obtain ⟨x, ne : psi (adeleAt v x) ≠ 1⟩ := Automorphic.Tate.exists_psi_adeleAt_ne v
  obtain ⟨r, p, k⟩ := exists_radius (pull θ) v
  obtain ⟨δ, q, b⟩ := exists_pos_mul_lt one_pos ‖x / 2‖
  refine ⟨_, lt_min (lt_min p one_pos) q, fun P Q z d l χ χ' deep shallow => ?_⟩
  replace l := lt_min_iff.1 ((norm_nat_le_of_dvd v d).trans_lt l)
  have s : ‖x / 2 * P * P‖ ≤ ‖(P : v.adicCompletion F)‖ := by
    rw [norm_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by grw [l.2.le, b.le])
  have t := lt_min_iff.1 (s.trans_lt l.1)
  obtain ⟨u, e⟩ := (norm_ne_zero_iff.1 (ne_zero_of_eq_one (norm_eq_one (v := v) (a := x / 2 * P * P + 1) (by simpa only [add_sub_cancel_right] using t.2)))).isUnit
  obtain ⟨o, one⟩ := k u (by simpa only [e, add_sub_cancel_right] using t.1)
  have i : (atFin v u).1 - 1 = adeleAt v (x / 2 * P * P) := Adele.ext (by rw [map_sub, arch_atFin]; simp) fun w => by
    obtain rfl | n := eq_or_ne w v
    exacts [by rw [map_sub, ev_atFin]; simp [e], by rw [map_sub, ev_atFin_ne n, ev_adeleAt_ne n]; simp]
  have unit (w) : ‖ev w (atFin v u).1‖ = 1 := by
    obtain rfl | n := eq_or_ne w v
    exacts [by rwa [ev_atFin], by rw [ev_atFin_ne n, norm_one]]
  have near : (atFin v u).1 - 1 ∈ multiples F P := i ▸ fun w => by
    obtain rfl | n := eq_or_ne w v
    exacts [by rwa [ev_adeleAt], by simp only [ev_adeleAt_ne n, norm_zero, norm_nonneg]]
  refine SteinbergRankThree.Analysis.charAt_ramified (u := u) (by rw [GaussianFoundations.HeckeCharacters₂.valued_eq, GaussianFoundations.HeckeCharacters₂.ord_eq_zero one]; rfl) ?_
  rw [Ne, ← Circle.coe_eq_one, pull_mul, pull_mul, o, shallow _ unit (multiples_le d near), deep _ _ unit near (by rw [sub_self]; exact zero_mem _), i, adeleAt_mul,
    ev_withArch, ev_algebraMap, map_div₀, map_pow, map_natCast, map_ofNat, show x / 2 * P * P * (2 / P ^ 2) = x by field_simp]
  simpa only [one_mul, Circle.coe_one, mul_one, Circle.coe_eq_one]

end SteinbergForms.Analysis.Standard
