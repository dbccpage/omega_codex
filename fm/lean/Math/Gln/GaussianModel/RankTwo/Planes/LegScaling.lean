import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.RankTwo.Lattices.Mertens

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Finset Filter Topology
open GaussianFoundations.Theta (ratPrimes)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {P : Problem} {s w : Leg} {h ε θ l : ℝ}

theorem tendsto_prime : Tendsto (fun p : RayPrime => (p : ℝ)) cofinite atTop := tendsto_natCast_atTop_atTop.comp RayPrime.tendsto_val

export _root_.RankTwoForms (tendsto_log_prime)

theorem eventually_near_frob {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, Q p) (k : 0 < h) : ∀ᶠ x : ℝ in atTop, ∀ z : Posn, x ≤ z.1 → ∃ p, Q p ∧ dist p.frob z ≤ h := by
  obtain ⟨b, l⟩ := (Set.Finite.image (fun p : RayPrime => log p) H).bddAbove
  obtain ⟨T, e⟩ := RayPrime.exists_near k
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (b + h)] with x a big z le
  obtain ⟨p, d⟩ := e z (a.trans le)
  exact ⟨p, by_contra fun n => by linarith [l ⟨p, n, rfl⟩, (abs_lt.1 (show |log p - z.1| < h from (le_max_left ..).trans_lt d)).1], d.le⟩

theorem eventually_near_prime {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, Q p) (k : 0 < h) : ∀ᶠ x : ℝ in atTop, ∃ p, Q p ∧ |x - log p| ≤ h :=
  (eventually_near_frob H k).mono fun x e => (e (x, 0) le_rfl).imp fun _ => And.imp_right fun d => (abs_sub_comm ..).trans_le ((le_max_left ..).trans d)

theorem _root_.RankTwoForms.Leg.le_mul_left (l : (1 : ℝ) ≤ s) : (w : ℝ) ≤ (s * w : Leg) := (le_mul_of_one_le_left w.pos.le l).trans (Leg.coe_mul ..).ge

theorem tendsto_log_leg : Tendsto (fun t : Leg => t.log.1) (atTop.comap Leg.toReal) atTop := tendsto_exp_comp_atTop.1 tendsto_comap

theorem tendsto_real_leg : Tendsto Leg.real atTop (atTop.comap Leg.toReal) := tendsto_comap_iff.2 (tendsto_exp_atTop.comp tendsto_log_atTop)
instance largeLegs_neBot : (atTop.comap Leg.toReal).NeBot := tendsto_real_leg.neBot

theorem eventually_near_leg {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, Q p) (k : 0 < h) :
    ∀ᶠ t : Leg in atTop.comap Leg.toReal, ∃ p, Q p ∧ dist p.frob (posn t.log) ≤ h :=
  (tendsto_log_leg.eventually (eventually_near_frob H k)).mono fun _ e => e _ le_rfl

theorem eventually_beside {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, Q p) (k : 0 < h) : ∀ᶠ t : Leg in atTop.comap Leg.toReal, ∃ p, Q p ∧ Beside h p.leg t :=
  (eventually_near_leg H (lt_min k (show (0 : ℝ) < 8⁻¹ by simp))).mono fun _ ⟨p, q, d⟩ => ⟨p, q, (exists_unit_near d (by norm_num)).imp fun _ l => l.trans inf_le_left⟩

theorem rayClass_of_dist {x y : Posn} (d : dist x y ≤ 8⁻¹) : x.2.2 = y.2.2 := by_contra fun n => by
  have : dist x.2.2 y.2.2 ≤ 8⁻¹ := le_sup_right.trans (le_sup_right.trans d)
  norm_num [dist_eq_norm, RayClass.norm_eq, sub_eq_zero, n] at this

theorem eventually_principal {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, p.Principal → Q p) (k : 0 < h) :
    ∀ᶠ t : Leg in atTop.comap Leg.toReal, t.cls = 0 → ∃ p, Q p ∧ Beside h p.leg t := by
  filter_upwards [eventually_near_leg H (lt_min k (show (0 : ℝ) < 8⁻¹ by simp))] with t ⟨p, q, d⟩ z
  refine ⟨p, q ⟨funext fun i => ?_⟩, (exists_unit_near d (by norm_num)).imp fun _ l => l.trans inf_le_left⟩
  have e : rayClass p.cls = rayClass t.cls := rayClass_of_dist (d.trans inf_le_right)
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt (Int.natCast_nonneg _) (Nat.cast_lt.2 (p.natCls_lt i)) (by simpa using! rayClass_eq_iff.1 (z ▸ e.symm) i)

theorem frequently_cls (c : Cls) : ∃ᶠ p : RayPrime in cofinite, ∃ t : Leg, t.cls = c ∧ posn t.log = p.frob := fun H => by
  obtain ⟨x, h⟩ := (eventually_near_frob H (show (0 : ℝ) < 8⁻¹ by simp)).exists
  obtain ⟨p, q, d⟩ := h (x, 0, rayClass c) le_rfl
  exact q ⟨.exp (p.leg.log.1, p.leg.log.2.1, c), rfl, Prod.ext rfl (Prod.ext rfl (rayClass_of_dist d).symm)⟩

def OfClass (r : Leg) (c : Cls) : Prop := ∃ u, (r / Leg.unit u ^ 2).cls = c

theorem exists_classes : ∃ S : Finset Cls, ∀ r, ∃ c ∈ S, OfClass r c := by
  refine ⟨Icc 0 fun i => 2 * datum.ord i, fun r => ⟨fun i => r.cls i % (2 * datum.ord i), ?_, (0, fun i => r.cls i / (2 * datum.ord i)), ?_⟩⟩
  · have p i : (0 : ℤ) < 2 * datum.ord i := by simp [datum.ord_pos]
    exact mem_Icc.2 ⟨fun i => Int.emod_nonneg _ (p i).ne', fun i => (Int.emod_lt_of_pos _ (p i)).le⟩
  · ext i; simp [Leg.cls, Leg.unit, Int.emod_def, mul_assoc]

theorem eventually_of_classes {F : Filter Leg} {Q : Leg → Prop} (H : ∀ c, ∀ᶠ r in F, OfClass r c → Q r) : ∀ᶠ r in F, Q r :=
  let ⟨S, h⟩ := exists_classes
  (S.eventually_all.2 fun c _ => H c).mono fun r H => let ⟨c, m, o⟩ := h r; H c m o

theorem exists_unit_class : ∃ S : Finset _, ∀ u, ∃ k ∈ S, ∃ v, Leg.unit u = .unit v ^ 2 * .unit k := by
  refine ⟨Icc 0 1, fun u => ⟨((u.1 · % 2), (u.2 · % 2)), ?_, ((u.1 · / 2), (u.2 · / 2)), ?_⟩⟩
  · refine mem_Icc.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro i <;> simp <;> omega
  · rw [sq, ← Leg.unit_add, ← Leg.unit_add]; congr 1; ext i <;> simp <;> omega

theorem exists_primes {M : ℝ} (k : 0 ≤ M) :
    ∀ᶠ a : ℝ in atTop, ∃ S : Finset RayPrime, (∀ p ∈ S, a < log p ∧ log p ≤ a + (2 * M + 1)) ∧ M ≤ ∑ p ∈ S, log p / p := by
  filter_upwards [((RayPrime.tendsto_window (c := exp (2 * M + 1)) (one_le_exp (by positivity))).comp tendsto_exp_atTop).eventually_const_le
    (u := M) (by rw [log_exp]; linarith)] with a H
  refine ⟨_, fun p m => ?_, H⟩
  rw [lt_log_iff_exp_lt (prime_pos p), log_le_iff_le_exp (prime_pos p), add_comm a, exp_add _ a]
  simpa [and_comm] using m

theorem exists_principal_primes : ∀ᶠ a : ℝ in atTop, ∃ S : Finset RayPrime, (∀ p ∈ S, a < log p ∧ log p ≤ a + 3) ∧ (∀ p ∈ S, p.Principal) ∧
    1 / Fintype.card RayClass ≤ ∑ p ∈ S, log p / p := by
  filter_upwards [((RayPrime.tendsto_window_principal (c := exp 3) (one_le_exp (by positivity))).comp tendsto_exp_atTop).eventually_const_le
    (u := (1 : ℝ) / Fintype.card RayClass) (by rw [log_exp]; gcongr; simp)] with a H
  refine ⟨_, fun p m => ?_, fun _ m => (mem_filter.1 m).2, H⟩
  rw [lt_log_iff_exp_lt (prime_pos p), log_le_iff_le_exp (prime_pos p), add_comm a, exp_add _ a]
  simpa [and_comm] using (mem_filter.1 m).1

theorem exists_le_of_sum {J : Type*} {S : Finset J} {d e : J → ℝ} (p : ∀ j ∈ S, 0 < d j) (n : 0 < ∑ j ∈ S, d j)
    (l : ∑ j ∈ S, d j * e j ≤ ε * ∑ j ∈ S, d j) : ∃ j ∈ S, e j ≤ ε := by
  rw [mul_comm, sum_mul] at l
  obtain ⟨j, m, l⟩ := exists_le_of_sum_le (nonempty_of_sum_ne_zero n.ne') l
  exact ⟨j, m, le_of_mul_le_mul_left l (p j m)⟩

theorem Problem.Bound.scale (k : P.Bound l) (t : Leg) : (P.scale t t).Bound (t * l) := by
  obtain ⟨β, ℓ, a, b, c⟩ := k
  refine ⟨β, ℓ, ⟨a.1, a.2, a.3, by simpa only [scale_s, scale_w, scale_α, Leg.coe_mul, mul_div_mul_left _ _ t.pos.ne'] using a.4⟩, b, ?_⟩
  simp only [scale_s, scale_w, scale_B, Leg.coe_mul, mul_div_mul_left _ _ t.pos.ne', mul_assoc, ← mul_add]; gcongr

theorem Problem.Size.scale (k : P.Size l) (t : Leg) : (P.scale t t).Size (t * l) :=
  let ⟨_, n, b, z⟩ := k; ⟨_, n.scale t, (b.scale t).mono (mul_left_comm ..).le, z⟩

theorem tendsto_divisorDegree_power (W : AllFields τ L) (k : 0 < θ) : Tendsto (fun p => ddeg (power W p θ)) cofinite atTop := by
  simpa only [divisorDegree_power] using (tendsto_log_prime.const_mul_atTop k).atTop_div_const (Nat.cast_pos.2 fldDeg_pos)

theorem exists_weight_bound₂ (W : AllFields τ L) {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, Q p) (k : 0 < θ) (M : ℝ) :
    ∃ S : Finset RayPrime, S.Nonempty ∧ (∀ p ∈ S, Q p) ∧ M ≤ ∑ p ∈ S, ddeg (power W p (θ / p)) := by
  obtain ⟨b, l⟩ := (Set.Finite.image (fun p : RayPrime => log p) H).bddAbove
  have := fldDeg_pos
  obtain ⟨a, ⟨S, m, le⟩, big⟩ := ((exists_primes (M := max M 1 * fldDeg / θ) (by positivity)).and (eventually_ge_atTop b)).exists
  refine ⟨S, nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) le).ne', fun p i => by_contra fun n => by linarith [l ⟨p, n, rfl⟩, (m p i).1], ?_⟩
  calc M ≤ θ / fldDeg * ∑ p ∈ S, log p / p := by grw [← le]; exact (le_max_left M 1).trans_eq (by field)
    _ = _ := by simp only [mul_sum, divisorDegree_power]; exact sum_congr rfl fun _ _ => by ring

namespace Rules
variable (Y : Rules W)

theorem eventually_defect (k : 0 < θ) (e : 0 < ε) (o : P.α = 0 ∨ IsBoundedSheet P.sheet := by simp [*]) :
    ∀ᶠ p in cofinite, ∀ t : Leg, Y.defect (power W p (t * θ)) (P.scale t t) ≤ ε := by
  obtain ⟨l, z⟩ := P.exists_size o
  filter_upwards [((tendsto_divisorDegree_power W k).atTop_mul_const e).eventually_ge_atTop (Y.C * l)] with p big t
  have m := modulus_power (W := W) (p := p) (mul_pos t.pos k)
  exact le_of_mul_le_mul_left ((Y.mul_defect_le m (z.scale t)).trans (by rw [← smul_power, map_smul, smul_eq_mul]; nlinarith [t.pos])) m.pos

theorem frequently_defect (k : 0 < θ) (e : 0 < ε) (b : ℝ) (o : P.α = 0 ∨ IsBoundedSheet P.sheet := by simp [*]) :
    ∃ p : RayPrime, b ≤ p ∧ Y.defect (power W p (θ / p)) P ≤ ε := by
  obtain ⟨l, z⟩ := P.exists_size o
  obtain ⟨S, n, m, le⟩ := exists_weight_bound₂ W (tendsto_prime.eventually_ge_atTop b) k (Y.C * l / ε)
  have d p := div_pos k (prime_pos p)
  have o p (_ : p ∈ S) := (modulus_power (W := W) (p := p) (d p)).pos
  obtain ⟨p, i, h⟩ := exists_le_of_sum o (sum_pos o n)
    ((Y.sum_defect S _ z (fun p _ => modulus_power (d p)) fun p _ q _ => power_inf (d p).le (d q).le).trans ((div_le_iff₀' e).1 le))
  exact ⟨p, m p i, h⟩

theorem ex_stretch {i : DefaultSheet} (B) (k : 0 < h) :
    ∀ᶠ t : Leg in atTop.comap Leg.toReal, ∀ u, Y.ex ⟨B, t * (u * s), t * (u * w), 0⟩ ≤ Y.ex ⟨B, u * s, u * w, 0⟩ + (2 * Y.C + 1) * h := by
  filter_upwards [eventually_beside (Y.eventually_defect (P := ⟨B, s, w, 0⟩) (mul_pos k (lt_min s.pos w.pos)) k) k] with t ⟨r, d, n⟩ u
  have a := Y.local_le (modulus_power (by positivity)) (P := ⟨B, _, _, 0⟩) (Q := ⟨B, _, _, 0⟩) (.both_on W B r (s := u * s) (w := u * w) k.le i.1)
  rw [Leg.coe_mul, Leg.coe_mul, ← mul_min_of_nonneg _ _ u.pos.le, mul_left_comm h] at a
  have b := Y.ex_near (.scale_of_beside (P := ⟨B, u * s, u * w, 0⟩) n)
  simp only [Problem.scale_mk] at b d
  linarith [(abs_le.1 b).1, (le_add_of_nonneg_right (Y.defect_nonneg ..)).trans a, d u]

theorem ex_scale_le {i : DefaultSheet} (B s w t) : Y.ex ⟨B, t * s, t * w, 0⟩ ≤ Y.ex ⟨B, s, w, 0⟩ := by
  have := Y.C_pos
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨h, k, rfl⟩ : ∃ h > 0, ε = (3 * Y.C + 2) * h := ⟨ε / (3 * Y.C + 2), by positivity, by field⟩
  obtain ⟨T, -, H⟩ := (atTop_basis.comap _).eventually_iff.1 (Y.ex_stretch (i := i) (s := s) (w := w) B k)
  obtain ⟨r, big, d⟩ := Y.frequently_defect (P := ⟨B, s, w, 0⟩) (mul_pos k (lt_min s.pos w.pos)) k (T / t)
  have a := Y.local_le (modulus_power (by positivity)) (P := ⟨B, _, _, 0⟩) (Q := ⟨B, _, _, 0⟩) (Congruent.both_on W B r (s := r.leg⁻¹ * s) (w := r.leg⁻¹ * w) k.le i.1).symm
  have b := @H (t * r.leg) (show T ≤ (t * r.leg : Leg) by rwa [Leg.coe_mul, r.coe_leg, ← div_le_iff₀' t.pos]) r.leg⁻¹
  rw [Leg.coe_mul, Leg.coe_mul, ← mul_min_of_nonneg _ _ (Leg.pos _).le, mul_left_comm h, Leg.coe_inv, r.coe_leg, inv_mul_eq_div _ (h * _)] at a
  simp only [mul_assoc t, mul_inv_cancel_left] at a b
  linarith [(le_add_of_nonneg_right (Y.defect_nonneg ..)).trans a]

theorem ex_scale_on (z : P.α = 0) (t) : Y.ex (P.scale t t) = Y.ex P := by
  obtain @⟨B, s, w, _, i⟩ := P
  subst z
  exact (Y.ex_scale_le B s w t).antisymm (by simpa using! Y.ex_scale_le (i := i) B (t * s) (t * w) t⁻¹)

@[simps toRules] def coordinate : Coordinate W := ⟨Y, fun B s w => Y.ex_scale_on (P := ⟨B, s, w, 0⟩) rfl⟩

end Rules
end RankTwoForms.Planes
