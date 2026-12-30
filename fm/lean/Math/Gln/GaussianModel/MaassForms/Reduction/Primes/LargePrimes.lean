import Gln.GaussianModel.Foundations.Moduli.Integers.Smooth
import Gln.GaussianModel.Foundations.Moduli.Integers.CurvesMeet
import Gln.GaussianModel.MaassForms.Reduction.Primes.PointExtension
import Gln.GaussianModel.MaassForms.Reduction.Primes.ClosedOrbits
import Gln.GaussianModel.MaassForms.Reduction.Primes.TwoReductions
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace Maass.Reduction.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology
open GaussianFoundations.Moduli (SpecZ)
open GaussianFoundations.Flow (line)
open Legs (CoverPoint)
variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {X Y : L.Sub ι} {x : CoverPoint N Ω}
  {p : ℕ} {ε : ℝ}

variable (x p) in
structure IsOver : Prop where
  moved : ∃ s t, x (Θ.A s) ≠ x (Θ.A t)
  period : ∃ z ∈ x.periods, Z.pos z = Real.log p

variable (x) in
def base : CoverPoint Θ.cover Ω := x.restrict Θ.constants_le le_rfl N.le

theorem IsOver.base (h : IsOver x p) : IsOver (base x) p :=
  let ⟨_, m, e⟩ := h.period
  ⟨h.moved, line.real _, fun _ _ X k => (congrArg (x ·) (Θ.cover.apply_eq N.toAbove e.symm k)).trans (m _ X (N.le k)), rfl⟩

variable (x) in
def translate (u : Z) : CoverPoint N Ω :=
  x.comp (.ofPEmb (N.act u).toPartialRankEmbedding N.act.constants_le (N.act u).map_perm) (fun _ _ _ n => (congrArg Neutral.Mem (N.act.const u n)).mpr n) fun _ _ _ => N.act.mem u

theorem translate_apply (u) : translate x u X = x (N.act u X) := rfl

theorem IsOver.translate (h : IsOver x p) (u) : IsOver (translate x u) p := by
  obtain ⟨⟨s, t, ne⟩, z, m, e⟩ := h
  exact ⟨⟨s - Z.pos u, t - Z.pos u, by simpa [translate_apply, N.act_theta]⟩, u * z * u⁻¹,
    fun _ _ X k => by simpa [translate_apply, k] using m _ _ (N.act.mem u k), by simpa⟩

variable [HasCopies L]

theorem exists_place {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : SpecZ L' Θ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ v : R.curve.Periodic,
    line.pos v.period = Real.log p ∧ ∀ {Ω : Lin} [Tensor Ω] (x : CoverPoint Θ.cover Ω), IsOver x p → ∃ s, ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι},
      Θ.field X → Θ.field Y → exc (x X) (x Y) = exc (val v.place (R.curve.tr s (R.ext X))) (val v.place (R.curve.tr s (R.ext Y))) := by
  filter_upwards [eventually_prime (exists_of_likely (R.likely_periodic line.lie R.zeros))] with p h prime
  obtain ⟨_, v, -, len : _ = Real.log p⟩ := h prime
  refine ⟨v, len, fun x ⟨⟨s, t, ne⟩, z, m, e⟩ => ?_⟩
  obtain ⟨E, y, -, same, const⟩ := SpecZ.exists_values (c := R.smooth) ⟨(R.extend x).const, fun g _ k => (R.extend x).map_perm g (R.curve.alg_of_const k)⟩ v.place
  have per : R.curve.periods (R.smooth.extend E.j (R.extend x)) = x.periods :=
    (R.smooth.sameType_extend ..).periods.trans (Subgroup.ext fun _ => R.mem_periods_extend x)
  obtain ⟨ℓ, l⟩ := ((Legs.length_cases x.isClosed_periods).resolve_left fun h => by linarith [h z m, v.pos]).resolve_right fun h => by
    obtain ⟨u, m, e⟩ := h (s - t)
    exact ne (by simpa [Θ.cover.act_theta, e] using m _ _ (Θ.mem t))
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

theorem eventually_exc_le_exc_value_add (a : N.field X) (b : N.field Y) (pos : 0 < ε) :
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
  (eventually_exc_le_exc_value_add N a b pos).mono fun _ h prime _ _ x o u => by simpa only [translate_apply] using h prime _ (o.translate u)

variable [Sheaves L] [Places L]

theorem eventually_place (a : N.field X) (b : N.field Y) (pos : 0 < ε) : ∀ᶠ p : Nat.Primes in cofinite, ∀ v : L.Place,
    (∃ s t, val v (Θ.A s) ≠ val v (Θ.A t)) → ∀ z ∈ N.act.periods v, Z.pos z = Real.log p → ∀ u, exc X Y ≤ exc (val v (N.act u X)) (val v (N.act u Y)) + ε :=
  ((Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually (eventually_orbit N a b pos)).mono
    fun p h v ne z m e => h p.2 (.place N v) ⟨ne, z, m, e⟩

variable (Θ) in
theorem likely_moved : ∀ᶠ x in likely Θ.primes, ∃ s t, val x.2 (Θ.A s) ≠ val x.2 (Θ.A t) :=
  let ⟨s, t, ne⟩ := Θ.exists_ne
  ((ThetaPeriods.unramified Θ (Θ.mem s) (Θ.mem t)).eventually_const_lt (dist_pos.2 ne)).mono fun _ h => ⟨s, t, dist_pos.1 h⟩

theorem likely_orbit (a : N.field X) (b : N.field Y) (pos : 0 < ε) :
    ∀ᶠ x in likely Θ.primes, ∀ u, exc X Y ≤ exc (val x.2 (N.act u X)) (val x.2 (N.act u Y)) + ε := by
  filter_upwards [tendsto_fst_likely.eventually (eventually_place N a b pos), likely_moved Θ, N.exists_period] with x h ne ⟨z, m, e⟩ using h _ ne z m e

end Maass.Reduction.Primes
