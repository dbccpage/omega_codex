import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.ChainDecomposition
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Theta

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology
variable {n : ℕ} {c : Chain n} {φ : Test (Fin n) ℝ} {s : ℝ} {x : Fin n → 𝔸}

theorem period_act (c : Chain n) (g : GL (Fin n) 𝔸) (φ : Test (Fin n) ℝ) : period (g • c) φ = period c (g⁻¹ • φ) - φ 0 * c.G (g⁻¹ • origin n) := by
  rw [period, period, tail_smul, integral_map_mulVec, edge_smul, sub_right_comm, ← (c.carries_smul g).upto_eq]; rfl

theorem IsProper.period_shrink (h : IsProper c) {k : ℚ} (z : k ≠ 0) (φ : Test (Fin n) ℝ) : period c (shrink k φ) = period c φ + φ 0 * c.anomaly k := by
  conv_rhs => rw [← h.period_same (same_scalar c z), period_act]
  simp [scalarGL_smul, Chain.anomaly]

theorem independent_real {H : AddSubgroup (Fin n → 𝔸)} (h : IsClosedWithoutLine H) {ι : Type} [Fintype ι] {x : ι → Fin n → 𝔸} (m : ∀ i, x i ∈ H)
    (l : LinearIndependent ℤ fun i => real (x i)) : LinearIndependent ℝ fun i => real (x i) := by
  obtain ⟨N, k⟩ := (eventually_all.2 fun i => eventually_mem_lattice (finite (x i))).exists
  obtain ⟨ε, p, g⟩ := exists_real_gap h.closed h.no_line (N : ℚ)⁻¹
  have s : Submodule.span ℤ (range fun i => real (x i)) ≤ ((H ⊓ (lattice (Fin n) (N : ℚ)⁻¹).comap finite.toAddMonoidHom).map real.toAddMonoidHom).toIntSubmodule :=
    Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨x i, ⟨m i, k i⟩, rfl⟩)
  rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete, Set.finrank, finrank_span_eq_card l]
  refine .of_forall_le_norm p fun u z => le_of_not_gt fun b => z (Subtype.ext ?_)
  obtain ⟨y, a, e⟩ := s u.2
  exact e.symm.trans (g y a.1 a.2 (lt_of_eq_of_lt (congrArg norm e) b))

theorem anomaly_nat_eq_zero (z : c.anomaly c.leg = 0) {N : ℕ} (o : N ≠ 0) : c.anomaly N = 0 := by
  induction N using induction_on_primes with
  | zero => exact (o rfl).elim
  | one => simp
  | prime_mul p N k i =>
    have s : c.z = 0 := by
      obtain b | ⟨j, b, k⟩ := c.sharp_or_blurred
      · exact b.z_eq_zero
      have := c.anomaly_nat c.leg_prime.ne_zero
      simpa [zp, z, (Real.log_pos (Nat.one_lt_cast.2 c.leg_prime.one_lt)).ne', -Real.log_eq_zero] using this
    rw [Nat.cast_mul, c.anomaly_mul (mod_cast k.ne_zero) (mod_cast right_ne_zero_of_mul o), i (right_ne_zero_of_mul o), add_zero]
    by_cases d : c.leg ∣ p
    · rwa [← (Nat.prime_dvd_prime_iff_eq c.leg_prime k).1 d]
    · exact (c.beginsSharp s).anomaly_eq_zero d

namespace IsProper
variable (h : IsProper c) (z : c.anomaly c.leg = 0)
include h z

theorem ae_eq_zero : ∀ᵐ x ∂c.fwd.early (edge c), real x = 0 → x = 0 := by
  have m : MeasurableSet {x : Fin n → 𝔸 | real x = 0} := (isClosed_singleton.preimage continuous_real).measurableSet
  have (N : ℕ) (o : N ≠ 0) : ∀ᵐ x ∂c.fwd.early (edge c), real x = 0 → finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ → finite x ∈ lattice (Fin n) N := by
    classical
    have q : (N : ℚ) ≠ 0 := mod_cast o
    set φ := shrink N (bell n) - shrink (N : ℚ)⁻¹ (bell n) with d
    have v {x} (r : real x = 0) : φ x = (if finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ then 1 else 0) - if finite x ∈ lattice (Fin n) N then 1 else 0 := by
      simp only [d, Test.sub_apply, shrink_apply q, shrink_apply (inv_ne_zero q), bell_apply, map_smul, r, smul_mem_lattice_iff q, smul_mem_lattice_iff (inv_ne_zero q)]; simp
    have e : period c φ = 0 := by rw [h.period_sub, h.period_shrink q, h.period_shrink (inv_ne_zero q), anomaly_inv, anomaly_nat_eq_zero z o]; simp
    rw [period_of_zero c (by simp [v]), integral_eq_zero_iff_of_nonneg_ae _ (c.fwd.integrable_early (by simp [v]) _).restrict] at e
    · filter_upwards [(ae_restrict_iff' m).1 e] with x e r a
      by_contra b; simpa [v r, a, b] using e r
    refine ae_restrict_of_forall_mem m fun x r => ?_
    simp only [v r, Pi.zero_apply]; split_ifs with a b b <;> try simp
    exact a (one_le_lattice o (lattice_le_one b)) |>.elim
  filter_upwards [ae_all_iff.2 fun N => eventually_imp_distrib_left.2 (this N)] with x k r
  refine ext_parts r (funext fun i => eq_zero_of_multiples fun M o => ?_)
  obtain ⟨N, a, b, d⟩ := (divisible_ne_zero.and ((eventually_mem_lattice (finite x)).and (divisible_dvd o))).exists
  exact mem_lattice.1 (lattice_le_of_dvd d (k N a r b)) i

theorem period_eq (φ : Test (Fin n) ℝ) : period c φ = omega c * φ 0 := by
  have := period_of_zero c (φ := φ - φ 0 • origin n) (by simp)
  rw [h.period_sub, h.period_smul, setIntegral_eq_zero_of_ae_eq_zero ((h.ae_eq_zero z).mono fun x k r => by simp [k r])] at this
  rw [omega]; linarith

theorem ae_green (A : c.Atomic s) (a) : ∀ᵐ x ∂c.fwd.green a s, real x = 0 → x = 0 := ae_mono (c.fwd.green_le_early (h.atomic_iff.1 A).le) (h.ae_eq_zero z)

theorem eq_zero (A : c.Atomic s) (m : x ∈ c.fwd.stab s) (r : real x = 0) : x = 0 := by
  obtain ⟨b, l, B⟩ := A.exists_gt
  have k := h.ae_green z B s
  obtain ⟨y, o, p, q⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ((c.beginsSharp h.sharp).box_ne_zero B l one_ne_zero)
    (ae_restrict_of_ae (k.and (ae_of_ae_map (measurable_const_add x).aemeasurable ((m s b le_rfl).symm ▸ k))))
  simpa [p (mem_box_zero.1 o).1, r] using q

theorem smul_mem (A : c.Atomic s) (m : x ∈ c.fwd.stab s) (k : ℚ) : k • x ∈ c.fwd.stab s := by
  have : NeZero (k.den * 1) := ⟨by simp⟩
  have e : c.time (k.den * 1) s = c.time 1 s := by
    obtain ⟨a, p⟩ := (c.beginsSharp h.sharp).exists_time_eq (k.den * 1)
    obtain ⟨b, q⟩ := (c.beginsSharp h.sharp).exists_time_eq 1
    rw [p (min (min a b) s) (by simp) s (by simp) A, q (min (min a b) s) (by simp) s (by simp) A]; congr 1
    refine measureReal_congr ((h.ae_green z A _).mono fun y k => propext ?_)
    change y ∈ box _ _ ↔ y ∈ box _ _
    simp only [mem_box_zero]; exact and_congr_right fun r => by simp [k r]
  have i := c.smul_mem_group_mul 1 (x := k • x) (t := c.time 1 s) k.den_ne_zero
  rw [anomaly_nat_eq_zero z k.den_ne_zero, add_zero, A.group_time 1, ← e, A.group_time (k.den * 1), smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul] at i
  exact i.1 (zsmul_mem m _)

theorem exists_first : ∃ s, c.Atomic s ∧ ∀ x ∈ c.fwd.stab s, x = 0 := by
  let V (s : {s // c.Atomic s}) : Submodule ℚ (Fin n → 𝔸) := ⟨(c.fwd.stab s).toAddSubmonoid, fun k _ m => h.smul_mem z s.2 m k⟩
  have f (s) : Module.Finite ℚ (V s) := by
    refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := n) fun t l => ?_).trans_lt Cardinal.natCast_lt_aleph0)
    have l := l.map' (real ∘ₗ (V s).subtype) (LinearMap.ker_eq_bot'.2 fun x r => Subtype.ext (h.eq_zero z s.2 x.2 r))
    simpa using (independent_real s.2.lineless (x := fun i : t => i.1.1) (·.1.2) (l.restrict_scalars' ℤ)).fintype_card_le_finrank
  have : Nonempty {s // c.Atomic s} := nonempty_subtype.2 c.exists_atomic
  set s := Function.argmin fun s => Module.finrank ℚ (V s)
  refine ⟨s, s.2, fun x m => c.eq_zero_of_mem_stab fun t => (le_total s.1 t).elim (c.stab_mono · m) fun l => ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le (S₁ := V ⟨t, s.2.mono l⟩) (S₂ := V s) (c.stab_mono l) (Function.argmin_le (fun s => Module.finrank ℚ (V s)) _)).ge m

theorem exists_tail_le : ∃ s, tail c ≤ c.fwd.green s (edge c) := by
  obtain ⟨s, A, e⟩ := h.exists_first z
  refine ⟨s, ?_⟩
  rw [tail, ← c.fwd.early_add (h.atomic_iff.1 A).le, Measure.restrict_add,
    Measure.restrict_eq_zero.2 (ae_iff.1 ((ae_early h.sharp A).mono fun x m => show real x = 0 by simp [e x m])), zero_add]
  exact Measure.restrict_le_self

end IsProper

namespace IsGeneric
variable [HasField n] (h : IsGeneric c)
include h

theorem proper : IsProper c := ⟨by simp [Chain.z, h.anomaly], by simp [Chain.z, h.anomaly'], h.outside⟩

theorem G_shrink {k : ℚ} (φ) : c.G (shrink k φ) = c.G φ := by
  obtain rfl | z := eq_or_ne k 0
  · simp [shrink]
  simp [c.G_shrink z, h.anomaly, h.anomaly']

omit [HasField n] h in
theorem _root_.FormsAsCovers.Blur.Hodge.anomaly_mirror_smul (c : Chain n) (g : GL (Fin n) 𝔸) {k : ℚ} (z : k ≠ 0) :
    (g • c).mirror.anomaly k = (absDet g)⁻¹ * c.mirror.anomaly k := by
  have e (φ : Test (Fin n) ℝ) : g⁻¹ • shrink k φ = shrink k (g⁻¹ • φ) := by ext x; simp only [Test.act_apply, shrink_apply z, Matrix.mulVec_smul]
  have a := (g • c).G_shrink z (bell n)
  rw [smul_G, smul_G, e, c.G_shrink z, Chain.integral_shrink z, Test.integral_act] at a
  simp [shrink_apply z] at a; linarith

protected theorem smul {g} (m : g ∈ linearGL n) : IsGeneric (g • c) := ⟨h.fixed.smul m, by simp [h.anomaly], fun k => by
  obtain rfl | z := eq_or_ne k 0
  · simp [Chain.anomaly, shrink]
  simp [anomaly_mirror_smul c g z, h.anomaly'], (h.proper.smul g).outside⟩

protected theorem isGeneric_fmirror : IsGeneric c.fieldMirror := ⟨h.fixed.isFixed_fieldMirror, by simp [h.anomaly'], by simp [h.anomaly], h.proper.isProper_fmirror.outside⟩

theorem same {c' : Chain n} (e : c'.val = c.val) : IsGeneric c' :=
  have s : Same c c' := ⟨G_eq_of_val e.symm⟩
  ⟨h.fixed.of_val e, s.anomaly ▸ h.anomaly, s.mirror.anomaly ▸ h.anomaly', (h.proper.same s).outside⟩

theorem G_eq (φ : Test (Fin n) ℝ) : c.G φ = omega c * φ 0 + omega c.mirror * (∫ x, φ x) + divisor c φ := by
  rw [h.proper.G_eq, h.proper.period_eq (h.anomaly _), h.proper.mirror.period_eq (h.anomaly' _), Test.mirror_apply_zero]

theorem val_eq (φ : Exponent n) : c.val φ = divisor c φ.val := by simp [h.G_eq, φ.apply_zero, φ.integral_eq]

theorem omega_smul (g : GL (Fin n) 𝔸) : omega (g • c) = omega c - c.G (g⁻¹ • origin n - origin n) := by
  rw [omega, period_act, h.proper.period_eq (h.anomaly _)]; simp

end IsGeneric
end FormsAsCovers.Blur.Hodge
