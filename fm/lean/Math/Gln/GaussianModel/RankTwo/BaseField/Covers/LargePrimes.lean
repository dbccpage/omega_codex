import Gln.GaussianModel.MaassForms.Reduction.Primes.LargePrimes
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

noncomputable section
namespace RayClassTheory.LongOrbit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Maass Maass.Reduction.Primes
open GaussianFoundations.Moduli (SpecZ)
open GaussianFoundations.Flow (line)
open Legs (CoverPoint)
variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {X Y : L.Sub ι} {x : CoverPoint N Ω}
  {p : ℕ} {ε : ℝ}

variable (x p) in
structure IsOver : Prop where
  moved : ∃ t, ∀ z ∈ x.periods, Z.pos z ≠ t
  period : ∃ z ∈ x.periods, Z.pos z = Real.log p

theorem IsOver.translate (h : IsOver x p) (u) : IsOver (translate x u) p := by
  obtain ⟨⟨t, ne⟩, z, m, e⟩ := h
  refine ⟨⟨t, fun z m e => ne (u⁻¹ * z * u) (fun _ _ X k => ?_) (by simpa)⟩, u * z * u⁻¹,
    fun _ _ X k => by simpa [Reduction.Primes.translate_apply, k] using m _ _ (N.act.mem u k), by simpa⟩
  simpa [Reduction.Primes.translate_apply, k] using m _ _ (N.act.mem u⁻¹ k)

variable [HasCopies L]

theorem IsOver.base (h : IsOver x p) : IsOver x.base p :=
  ⟨h.moved.imp fun _ h _ m e => let ⟨z, m, k⟩ := x.mem_periods_base.1 m; h z m (k.trans e), line.real _, x.mem_periods_base.2 h.period, rfl⟩

theorem exists_place {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : SpecZ L' Θ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ v : R.curve.Periodic,
    line.pos v.period = Real.log p ∧ ∀ {Ω : Lin} [Tensor Ω] (x : CoverPoint Θ.cover Ω), IsOver x p → ∃ s, ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι},
      Θ.field X → Θ.field Y → exc (x X) (x Y) = exc (val v.place (R.curve.tr s (R.ext X))) (val v.place (R.curve.tr s (R.ext Y))) := by
  filter_upwards [eventually_prime (exists_of_likely (R.likely_periodic line.lie R.zeros))] with p h prime
  obtain ⟨_, v, -, len : _ = Real.log p⟩ := h prime
  refine ⟨v, len, fun x ⟨⟨t, ne⟩, z, m, e⟩ => ?_⟩
  obtain ⟨E, y, -, same, const⟩ := SpecZ.exists_values (c := R.smooth) ⟨(R.extend x).const, fun g _ k => (R.extend x).map_perm g (R.curve.alg_of_const k)⟩ v.place
  have per : R.curve.periods (R.smooth.extend E.j (R.extend x)) = x.periods :=
    (R.smooth.sameType_extend ..).periods.trans (Subgroup.ext fun _ => R.mem_periods_extend x)
  obtain ⟨ℓ, l⟩ := ((Legs.length_cases x.isClosed_periods).resolve_left fun h => by linarith [h z m, v.pos]).resolve_right fun h => by
    obtain ⟨u, m, e⟩ := h t
    exact ne u m e
  obtain ⟨q, hq, rfl⟩ := R.zeros.prime _ (per ▸ l)
  obtain rfl : p = q := by
    obtain ⟨n, d⟩ := l.dvd z m
    lift n to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (d ▸ e ▸ len ▸ v.pos.le) l.pos)
    have : (p : ℝ) = q ^ n := Real.log_injOn_pos (by simp [prime.pos]) (by simp [hq.pos]) (by simp [← e, d])
    exact (Nat.prime_dvd_prime_iff_eq prime hq).1 (prime.dvd_of_dvd_pow (n := n) (dvd_of_eq (mod_cast this)))
  obtain ⟨a, b, meet⟩ := R.zeros.meet (R.smooth.extend E.j (R.extend x)) y (fun _ _ _ k => (const k).symm) (per ▸ l)
    (same.periods.trans v.stab_eq ▸ len ▸ Flow.hasLength_zpowers v.pos)
  have k {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) : y (R.curve.tr (a⁻¹ * b) (R.ext X)) = E.j (udiag R.net _ (x X)) := by
    rw [← R.curve.tr_tr, ← meet _ (R.curve.alg_tr _ (R.alg m)), R.curve.tr_tr, inv_mul_cancel, R.curve.tr_one, ← R.lift_ext x m]; rfl
  exact ⟨a⁻¹ * b, fun m n => .trans (by simp [k m, k n]) (same (R.curve.alg_tr _ (R.alg m)) (R.curve.alg_tr _ (R.alg n)))⟩

variable (N)

theorem eventually_top (e : expr Θ X) (n : Neutral Y) (top : X ⊔ Y = ⊤) (pos : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω), IsOver x p → exc ⊤ (x X ⊔ x Y) ≤ ε := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Moduli.exists_specZ Θ
  have le : expr Θ ≤ R.curve.Expr.preimage R.ext.toHom := Class.adjoin_le.2 ⟨fun _ _ _ n => Constants.expr_const (R.const n),
    fun ⟨g, t⟩ => by simpa [R.code_eq, R.ext.map_perm] using R.curve.expr_copy g (line.real t)⟩
  filter_upwards [exists_place R, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_fills R.curve (X := R.ext X) (le e) (R.const n) (by rw [← Hom.map_sup, top]; simp) pos)] with p h fills prime Ω _ x o
  obtain ⟨v, len, h⟩ := h prime
  obtain ⟨s, h⟩ := h _ o.base
  replace h : exc (x X) (x Y) = _ := h (expr_le e) (Θ.constants_le n)
  specialize fills v len s
  rw [R.curve.tr_const (R.const n), exc, exc, x.rk_const n, Spec.rk_eq, Emb.rk_eq] at h
  rw [Orbits.excess_top₂] at fills ⊢
  linarith

theorem eventually_excess_le_excess_coverPoint (a : N.field X) (b : N.field Y) (pos : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω), IsOver x p → exc X Y ≤ exc (x X) (x Y) + ε := by
  by_contra bad
  obtain ⟨p, t, bad⟩ := exists_seq_forall_of_frequently (not_eventually.1 bad)
  push Not at bad
  choose prime Ω _ x o drop using bad
  have s {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : HasLim (K := Ω) fun n => x n X := inferInstance
  let z := PPoint.ulim (hyperfilter ℕ) fun n => (x n).toPPoint
  let y : CoverPoint N (FieldUltraproduct (hyperfilter ℕ) Ω) := ⟨fun X => ulim _ fun n => x n X, N.act.constants_le, z.rk_eq, z.le_comap, z.map_perm,
    fun f _ n => by simp [GaussianFoundations.PPoint.map_map _ f n]⟩
  have fills : Fills y := fun ι _ X Y e n top => by
    refine (ultralimit_sup _ _).symm.trans (top_unique (ultralimit_top₂.ge.trans (excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) (exc_nonneg ..)))))
    exact excess_ultralimit_le (((t.mono_left Nat.hyperfilter_le_atTop).eventually (eventually_top N e n top pos)).mono fun i h => h (prime i) _ (o i))
  have : exc (y X) (y Y) ≤ exc X Y - ε := excess_ultralimit_le (.of_forall fun n => by linarith [drop n])
  linarith [fills.exc_value_eq a b]

theorem eventually_orbit (a : N.field X) (b : N.field Y) (pos : 0 < ε) : ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ {Ω : Lin} [Tensor Ω] (x : CoverPoint N Ω), IsOver x p → ∀ u, exc X Y ≤ exc (x (N.act u X)) (x (N.act u Y)) + ε :=
  (eventually_excess_le_excess_coverPoint N a b pos).mono fun _ h prime _ _ x o u => by simpa only [Reduction.Primes.translate_apply] using h prime _ (o.translate u)

end RayClassTheory.LongOrbit
