import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.Twist

noncomputable section
namespace SteinbergForms.Actual
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open SteinbergRankThree.Statement (charAt)
open scoped Classical

section
variable [Datum] {v : Place F} {f : Frame} {α : Place F → Fin n → ℂ} {φ : AlgebraAdelesˣ → ℂ} {x : AlgebraAdelesˣ} {N : ℕ} {γ : Inf → ℝ}
local notation "K" => v.adicCompletion F

theorem archimedean_singleAt_eq_zero (a) : comp arch (localExtendByZero v a) = 0 := funext fun i => by simp [comp_apply, coords_singleAt]

theorem singleAt_mem_order (s : v ∈ f.S) (a) : localExtendByZero v a ∈ order f := mem_order.2 fun w h => by
  rw [mat_apply, part_singleAt_of_ne (ne_of_mem_of_not_mem s h).symm, map_zero]; exact zero_mem _

theorem atPrime_mem (s : v ∈ f.S) (a) : atPrime v a ∈ core f :=
  have k (a) : (atPrime v a).1 ∈ order f := val_atPrime a ▸ add_mem (one_mem _) (singleAt_mem_order s _)
  ⟨k a, show (atPrime v a)⁻¹.1 ∈ order f from map_inv (atPrime v) a ▸ k _⟩

theorem singleAt_mem_lattice (s : v ∈ f.S) {a} (l : ‖Alg.coords a‖ ≤ ‖(N : K)‖) : localExtendByZero v a ∈ lattice f N := ⟨singleAt_mem_order s a, fun w _ i => by
  rw [coords_singleAt]
  obtain rfl | n := eq_or_ne w v
  · rw [ev_adeleAt]; exact Alg.norm_coords_le.1 l i
  · rw [ev_adeleAt_ne n, norm_zero]; exact norm_nonneg _⟩

theorem test_zero (y) : test f N 0 γ y = base f N γ (y - 1) := by simp [test, show withArch 0 (0 : Adele F) = 0 from Adele.ext (by simp) (by simp)]

theorem test_mul (s : v ∈ f.S) {y} (e : part v y = 1) (a) :
    test f N 0 γ (y * atPrime v a + localExtendByZero v 1) = if ‖Alg.coords a.1‖ ≤ ‖(N : K)‖ then base f N γ (y - 1) else 0 := by
  rw [test_zero, mul_atPrime, e, one_mul, add_assoc, ← map_add, sub_add_cancel, add_sub_right_comm]
  split_ifs with l
  · exact base_add (singleAt_mem_lattice s l) (archimedean_singleAt_eq_zero _) _
  refine ite_eq_right fun k => l (Alg.norm_coords_le.2 fun i => le_of_eq_of_le ?_ (k.2 v s i))
  rw [← coords_part, map_add, map_sub, e, map_one, sub_self, zero_add, part_singleAt]

theorem exists_mul_atPrime (v) (g : AlgebraAdelesˣ) : ∃ (y : AlgebraAdelesˣ) (a : _), part v y = 1 ∧ y * atPrime v a = g :=
  ⟨g * atPrime v (g.map (part v).toMonoidHom)⁻¹, g.map (part v).toMonoidHom, by
    rw [Units.val_mul, map_mul, val_atPrime, map_add, part_singleAt, map_one, add_sub_cancel]; exact (g.map (part v).toMonoidHom).mul_inv, by simp⟩

theorem exists_le_norm_reducedNorm_of_ramified (r : Ramified D v) {a : ℝ} (p : 0 < a) (b) : ∃ c > 0, ∀ y : Alg D K, ‖Alg.coords y‖ ∈ Set.Icc a b → c ≤ ‖reducedNorm₂ y‖ :=
  ((Alg.coords (B := D) (R := K)).toHomeomorph.isCompact_preimage.2 ((isCompact_closedBall 0 b).of_isClosed_subset ((isClosed_Icc (a := a) (b := b)).preimage continuous_norm)
    fun _ h => mem_closedBall_zero_iff.2 h.2)).exists_forall_le' continuous_reducedNorm₃.norm.continuousOn fun y h => norm_pos_iff.2 fun z =>
      p.not_ge (h.1.trans (by rw [r.eq_zero z]; simp))

set_option maxHeartbeats 600000 in
theorem trivial_zero (h : IsForm f α φ) (ne : φ x ≠ 0) (r : Ramified D v) (bad : v ∈ f.S) {z : ℂ} (le : z.re ≤ 1)
    (inv : ∀ g a, φ (g * atPrime v a) * (size (atPrime v a) : ℂ) ^ (z + m / 2) = φ g) {L : ℂ → ℂ} (d : Differentiable ℂ L)
    (eq : ∀ s : ℂ, 1 < s.re → L s = euler f.S α s) : L z = 0 := by
  have pow (g k) (s : ℂ) : (size (g * k) : ℂ) ^ s = (size g : ℂ) ^ s * (size k : ℂ) ^ s := by
    rw [map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos _).le (size_pos _).le]
  let w (g) := φ (x * g) * (size g : ℂ) ^ (z + m / 2) / φ x
  have one : w 1 = 1 := by simp [w, ne]
  have : Continuous fun g => (w g).re := Complex.continuous_re.comp <| .div_const ((h.continuous.comp (continuous_const_mul x)).mul <|
    (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)) _
  obtain ⟨δ, p, narrow⟩ := exists_narrow (f := f) (((this.tendsto 1).eventually_const_le (u := 0) (by simp [one])).and
    ((continuous_size.tendsto 1).eventually_const_le (u := 1 / 2) (by norm_num))) fun v o g k c => by
      have := (h.satake v o (x * g)).right 1 k c
      simp only [one_mul, map_one, mul_one] at this
      simp only [w, ← mul_assoc, this, map_mul size, size_gl _ c, mul_one, imp_self]
  obtain ⟨N, pos, small⟩ := exists_nat_small f.S fun _ => p
  have o : 0 < ‖comp arch (0 - 1)‖ := norm_pos_iff.2 fun e => one_ne_zero <| (basisD D).ext_elem fun i => mixedEmbedding_injective F <| by
    have := congrFun e i
    rwa [zero_sub, map_neg, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, comp_apply, ← map_one (Alg.of (B := D) _), Alg.coords_apply, Alg.repr_of, arch_algebraMap,
      ← show mixedEmbedding F ((basisD D).repr 0 i) = 0 by simp] at this
  let γ : ContDiffBump (0 : Inf) := ⟨_, _, half_pos (lt_min p o), half_lt_self (lt_min p o)⟩
  obtain ⟨Φ, B, zero, usual, val⟩ : ∃ Φ, IsBruhat Φ ∧ Φ 0 = 0 ∧ IsUsual f Φ ∧
      ∀ {y : AlgebraAdelesˣ}, part v y = 1 → ∀ a, Φ (y * atPrime v a).1 = if ‖Alg.coords a.1‖ ≤ ‖(N : K)‖ then base f N γ (y - 1) else 0 := by
    have b : IsBruhat (test f N 0 γ) := isBruhat_test pos
      ⟨(γ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp γ.contDiff), fun _ => rfl⟩
    have u : IsUsual f (test f N 0 γ) := isUsual_test (by simp)
    refine ⟨fun y => test f N 0 γ (y + localExtendByZero v 1), isBruhat_iff.2 ⟨by simpa using b.rapid.shift (-localExtendByZero v 1) (continuous_const (y := 0)), ?_⟩, ?_,
      ⟨fun k => (add_mem_cancel_right (singleAt_mem_order bad 1)).1 (u.support k), fun y k => by rw [add_right_comm, u.period _ k]⟩, fun e => test_mul bad e⟩
    · convert (isBruhat_iff.1 b).2.shift 0 (continuous_reducedTrace₂.comp (continuous_const_mul (-localExtendByZero v 1))) with ξ
      rw [transform, transform, ← integral_add_right_eq_self _ (-localExtendByZero v 1), ← integral_mul_const]
      simp only [neg_add_cancel_right, sub_zero, add_mul, map_add, Automorphic.Tate.coe_psi_add, mul_assoc, Function.comp]
    · beta_reduce
      rw [test_zero, base, γ.zero_of_le_dist (by rw [dist_zero_right, add_sub_right_comm, map_add, archimedean_singleAt_eq_zero, add_zero]; exact min_le_right ..)]; simp
  obtain ⟨ϖ, lt, u⟩ := NormedField.exists_norm_lt_one K
  lift ϖ to Kˣ using (norm_pos_iff.1 lt).isUnit
  have scale (a : (Alg D K)ˣ) (c : Kˣ) : ‖Alg.coords (a * central c).1‖ = ‖c.1‖ * ‖Alg.coords a.1‖ := by
    rw [Units.val_mul, val_central, ← Algebra.commutes, ← Algebra.smul_def, map_smul, norm_smul]
  let b := atPrime v (central ϖ)
  have C := h.direct B x
  have C' := h.direct (B.mul 1 b⁻¹) x
  let T (s g) := term Φ (fun g => φ (x * g)) s g - term (fun y => Φ ((1 : AlgebraAdelesˣ) * y * b⁻¹.1)) (fun g => φ (x * g)) s g
  have shell (s) {y : AlgebraAdelesˣ} (e : part v y = 1) (a) : T s (y * atPrime v a) = if ‖Alg.coords a.1‖ ∈ Set.Ioc (‖ϖ.1‖ * ‖(N : K)‖) ‖(N : K)‖ then
      base f N γ (y - 1) * (φ (x * (y * atPrime v a)) * (size (y * atPrime v a) : ℂ) ^ (s + m / 2)) else 0 := by
    simp only [T, term, ← Units.val_mul, one_mul, b, ← map_inv, mul_assoc y, ← map_mul (atPrime v), val e]
    rw [scale, Units.val_inv_eq_inv_val, norm_inv]; simp only [inv_mul_le_iff₀ lt]
    have := mul_le_of_le_one_left (norm_nonneg (N : K)) u.le
    clear * - this; grind
  obtain ⟨c, pc, big⟩ := exists_le_norm_reducedNorm_of_ramified r (mul_pos lt (norm_pos_iff.2 (Nat.cast_ne_zero (R := K).2 pos))) ‖(N : K)‖
  have value {y : AlgebraAdelesˣ} (e : part v y = 1) {a} (i : ‖Alg.coords (Units.val a)‖ ∈ Set.Ioc (‖ϖ.1‖ * ‖(N : K)‖) ‖(N : K)‖) :
      T z (y * atPrime v a) / φ x = base f N γ (y - 1) * w y := by
    simp only [shell z e, ite_eq_left i, w, ← inv (x * y) a, pow, mul_assoc x]; ring
  have support {s g} (i : g ∈ core f) (n : T s g ≠ 0) : 1 / 2 * c ≤ size g ∧ 0 ≤ (T z g / φ x).re := by
    obtain ⟨y, a, e, rfl⟩ := exists_mul_atPrime v g
    rw [shell s e, ite_ne_right_iff, mul_ne_zero_iff, base, ite_ne_right_iff, Complex.ofReal_ne_zero] at n
    obtain ⟨j, ⟨l, n⟩, -⟩ := n
    obtain ⟨re, half⟩ := narrow y ((mul_mem_cancel_right (atPrime_mem bad a)).1 i)
      (not_lt.1 fun l => n (γ.zero_of_le_dist (by rw [dist_zero_right]; exact min_le_of_left_le l.le)))
      fun v s => (pi_norm_le_iff_of_nonneg p.le).2 fun i => (l.2 v s i).trans (small v s).le
    rw [value e j, base, ite_eq_left l, Complex.re_ofReal_mul, map_mul, size_atPrime]
    exact ⟨mul_le_mul half (big _ (Set.Ioc_subset_Icc_self j)) pc.le (size_pos _).le, mul_nonneg γ.nonneg re⟩
  have meas := (isOpen_core f).measurableSet
  have part := meas.inter (continuous_size.measurable (measurableSet_Ici (a := 1 / 2 * c)))
  have out (s) : ∀ g ∈ (core f : Set AlgebraAdelesˣ) \ (core f ∩ size ⁻¹' .Ici (1 / 2 * c)), T s g = 0 := fun g i => not_not.1 fun n => i.2 ⟨i.1, (support i.1 n).1⟩
  have tail {Φ φ} (C : Converges Φ φ) := C.tail part (by positivity) fun _ => And.right
  have entire {Φ φ} (C : Converges Φ φ) := C.entire part (by positivity) fun _ => And.right
  replace entire : Differentiable ℂ fun s => ∫ g in core f, T s g := by
    refine (congrArg (Differentiable ℂ) (funext fun s => ?_)).mpr ((entire C).fun_sub (entire C'))
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero meas Set.inter_subset_left (out s)).trans (integral_sub (tail C s) (tail C' s))
  obtain ⟨Z, J, dZ, dJ, nJ, e⟩ := h.exists_zeta B zero x
  have : NeZero (size b : ℂ) := ⟨mod_cast (size_pos b).ne'⟩
  have key := eq_of_large ((dJ.fun_mul entire).fun_mul d) (b := fun s => (1 - (size b : ℂ) ^ (s - z)) * Z s) (by fun_prop) (σ := n + 1) (fun s l => ?_) z
  · rw [sub_self, Complex.cpow_zero, sub_self, zero_mul] at key
    refine (mul_eq_zero.1 key).resolve_left (mul_ne_zero (nJ z le) fun e => ?_)
    have int : IntegrableOn (T z · / φ x) (core f) := (((tail C z).sub (tail C' z)).of_forall_sdiff_eq_zero meas (out z)).div_const _
    have all := Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae (f := fun g => (T z g / φ x).re) (ae_restrict_of_forall_mem meas fun g i =>
      (eq_or_ne (T z g) 0).elim (by simp +contextual) (support i · |>.2)) int.re).1 ((integral_re int).trans (by rw [integral_div, e]; simp))) (isOpen_core f)
      (Complex.continuous_re.comp (((C.continuous_term z).sub (C'.continuous_term z)).div_const _)).continuousOn continuousOn_const
    have := (Alg.basis D K).repr.toEquiv.nontrivial
    have unit : 0 < ‖Alg.coords (1 : (Alg D K)ˣ).1‖ := norm_pos_iff.2 (Alg.coords.map_ne_zero_iff.2 one_ne_zero)
    obtain ⟨k, i⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.2 (Nat.cast_ne_zero (R := K).2 pos)) unit) ((one_lt_inv₀ lt).2 u)
    replace all := all (mul_mem (one_mem (core f)) (atPrime_mem bad (1 * central (ϖ⁻¹ ^ k))))
    beta_reduce at all
    rw [value (map_one _), one, Units.val_one, sub_self, base, ite_eq_left (zero_mem _), map_zero, γ.one_of_mem_closedBall (Metric.mem_closedBall_self γ.rIn_pos.le)] at all
    · simp at all
    rw [scale, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, norm_zpow, norm_inv]
    rw [Set.mem_Ico, le_div_iff₀ unit, div_lt_iff₀ unit, add_comm, zpow_one_add₀ (by positivity), mul_assoc, lt_inv_mul_iff₀ lt] at i
    exact i.symm
  have move : ∫ g in core f, term (fun y => Φ ((1 : AlgebraAdelesˣ) * y * b⁻¹.1)) (fun g => φ (x * g)) s g =
      (size b : ℂ) ^ (s - z) * ∫ g in core f, term Φ (fun g => φ (x * g)) s g := by
    rw [← integral_const_mul, ← (measurePreserving_mul_right volume b).setIntegral_preimage_emb (measurableEmbedding_mulRight b),
      show (· * b) ⁻¹' (core f : Set AlgebraAdelesˣ) = core f from Set.ext fun _ => mul_mem_cancel_right (atPrime_mem bad _)]
    refine congrArg _ (funext fun g => ?_)
    simp only [term, ← Units.val_mul, one_mul, mul_inv_cancel_right, pow, ← inv (x * g) (central ϖ), mul_assoc x]
    rw [show (size b : ℂ) ^ (s + m / 2) = _ from .trans (by rw [sub_add_add_cancel]) (Complex.cpow_add (s - z) (m / 2 + z) this.out), add_comm _ z]; ring
  simp only [T]
  rw [integral_sub (C.integrable l).integrableOn (C'.integrable l).integrableOn, move, e s l, h.euler_direct l x B usual, eq s ((le_add_of_nonneg_left n.cast_nonneg).trans_lt l)]
  ring

theorem exists_frame {S} (f : Statement.Eigenform n F D) (l : f.S ⊆ S) (one : ∀ v ∉ S, ∀ i, ‖f.α v i‖ = 1) : ∃ g, IsForm g f.α f.φ ∧ g.S = S := by
  let φ : AlgebraAdelesˣ → ℂ := f.φ
  have c : Continuous φ := f.continuous
  have left (δ g) : φ (rational δ * g) = φ g := f.left δ g
  have central (z g) : φ (scalar z * g) = f.ω z * φ g := f.central z g
  have satake (v h g) : Satake (fun a => φ (g * gl (f.ι v h) a)) (f.α v) := by
    have u (g a k) (c : k ∈ RamanujanBound.Statement.maximalCompact n v) : φ (g * gl (f.ι v h) (a * k)) = φ (g * gl (f.ι v h) a) := by
      rw [map_mul, ← mul_assoc]; exact f.unramified v h (g * gl (f.ι v h) a : AlgebraAdelesˣ) k c
    refine ⟨u g, fun j a => ?_⟩
    simp only [map_mul, ← mul_assoc]
    generalize g * gl (f.ι v h) a = g
    obtain rfl | p := j.eq_zero_or_pos
    · simpa using apply_rep (J := fun a => φ (g * gl (f.ι v h) a)) (u g) (one_smul ..)
    obtain q | q := lt_or_ge n j
    · simp [RamanujanBound.Lat.down_of_lt q, RamanujanBound.heckeValue_of_lt q]
    obtain ⟨ϖ, e⟩ := RamanujanBound.Cusp.exists_uniformiser v
    exact (hecke_eq (J := fun a => φ (g * gl (f.ι v h) a)) (u g) e q).symm.trans (f.eigen v h ϖ e j p q g)
  refine ⟨⟨S, fun v h => f.ι v (mt (@l v) h), fun d => (f.integral d).mono fun v k s => ?_⟩,
    show IsForm _ _ φ from ⟨⟨c, bounded_of_periodic (fun _ k => (k.image c.norm).bddAbove) (by simp only [left, implies_true]) (by simp [central]), left⟩,
      fun z => ⟨_, central z⟩, fun v _ => satake v _, one⟩, rfl⟩
  have h := mt (@l v) s
  obtain ⟨a, l, e : emb (f.ι v h) a = adeleAt v 1 • Alg.of (Adele F) d⟩ := k h
  have := congrArg (mat (f.ι v h)) e
  rw [mat_emb, mat_smul, ev_adeleAt, one_smul] at this
  exact this ▸ l

end

theorem exists_zeros {n : ℕ} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] (a : Statement.Admissible n F D) :
    ∀ f : Statement.Eigenform n F D, f.IsSteinberg → f.Ramanujan → ∃ χ, ∀ᶠ S : Finset (Place F) in atTop, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * f.α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s)) ∧
        ∃ᶠ t : ℝ in cofinite, L ((-(n - 1 : ℕ) / 2 : ℝ) + t * Complex.I) = 0 := by
  refine a.induction fun f st r => ?_
  obtain ⟨v, mem⟩ := Hasse.exists_over SteinbergForms.F ℓ
  have empty := isEmpty_splitting mem
  obtain ⟨x, ne⟩ : ∃ x : AlgebraAdelesˣ, f.φ x ≠ 0 := Function.ne_iff.1 f.ne_zero
  have form := ((eventually_ge_atTop f.S).and (eventually_ge_atTop (eventually_cofinite.1 r).toFinset)).mono fun S l =>
    exists_frame f l.1 fun v => not_imp_comm.1 fun n => l.2 ((Set.Finite.mem_toFinset _).2 n)
  obtain ⟨_, _, h, -⟩ := form.exists
  obtain ⟨θ, e⟩ := exists_local (v := v) h.1 ne fun a => st.character v empty (atPrime v a) <| show adeleAt v 1 • ((atPrime v a).1 - 1 : AlgebraAdeles) = ((atPrime v a).1 - 1 : AlgebraAdeles) by
    rw [val_atPrime, add_sub_cancel_left, ← singleAt_part, part_singleAt]
  obtain ⟨χ, inv⟩ := exists_invariant (ramified_D mem) θ
  refine ⟨χ, ?_⟩
  filter_upwards [form, eventually_ge_atTop (eventually_cofinite.1 (eventually_charAt χ)).toFinset]
  rintro _ ⟨g, h, rfl⟩ l
  replace h := h.twist (χ := χ) fun v => not_imp_comm.1 fun n => l ((Set.Finite.mem_toFinset _).2 n)
  replace ne := mul_ne_zero ne (GaussianFoundations.HeckeCharacters₂.pull χ (det x)).coe_ne_zero
  obtain ⟨L, d, eq⟩ := h.entire ne
  refine ⟨L, d, fun s l => eq s l ▸ (hasProd_euler h.norm l :), inv.mono fun t inv => trivial_zero h ne (ramified_D mem) (not_not.1 fun s => empty.1 (g.ι v s))
    (by simp; linarith [m.cast_nonneg (α := ℝ)]) (fun g a => ?_) d eq⟩
  rw [show ((-(SteinbergForms.n - 1 : ℕ) / 2 : ℝ) + t * Complex.I + m / 2 : ℂ) = t * Complex.I by simp; ring, map_mul det, map_mul, Circle.coe_mul]
  erw [e]
  linear_combination f.φ g * GaussianFoundations.HeckeCharacters₂.pull χ (det g) * inv a

end SteinbergForms.Actual
