import Gln.GaussianModel.RankTwo.Points.Levels.Frobenius
import Gln.GaussianModel.RankTwo.Points.Levels.Statement
import Gln.GaussianModel.RankTwo.Planes.LegScaling
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Lin.Sub Filter Topology Real
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar)
open scoped NumberField

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {l ε : ℝ} {t t' : Posn}

variable (W) in
structure Scales (X : Posn → L.Sub ι) : Prop where
  bdl (t : Posn) : Bdl (X t)
  ht_le : ∃ C, ∀ t, ht (X t) ≤ C * exp t.1
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : RayPrime in cofinite, ∀ t : Posn, distAt (power W p (h * exp t.1)) (X t) (X (t + p.frob)) ≤ C * h

theorem exp_add_frob (t : Posn) (p : RayPrime) : exp (t + p.frob).1 = p * exp t.1 := by simp [exp_add, exp_log (prime_pos p), mul_comm]

namespace Scales
variable {X Y : Posn → L.Sub ι}

theorem const {X : L.Sub ι} (n : Neutral X) : Scales W fun _ => X := ⟨fun _ => n.1, ⟨0, by simp [n.2]⟩, 0, fun _ h =>
  .of_forall fun _ _ => by simp [distAt_self (modulus_power (mul_pos h (exp_pos _))).1]⟩

theorem prod {Y : Posn → L.Sub κ} : Scales W X → Scales W Y → Scales W fun l => (X l).prod (Y l)
  | ⟨b, ⟨C, h⟩, D, k⟩, ⟨b', ⟨C', h'⟩, D', k'⟩ => ⟨fun l => Bdl.prod (b l) (b' l), ⟨C + C', fun l => by grw [ht_prod (b l) (b' l), h l, h' l, add_mul]⟩,
    D + D', fun h o => ((k h o).and (k' h o)).mono fun _ k l => by grw [distAt_prod (modulus_power (mul_pos o (exp_pos _))).1, k.1 l, k.2 l, add_mul]⟩

theorem pi {X : α → Posn → L.Sub ι} (s : ∀ a, Scales W (X a)) : Scales W fun l => .pi (X · l) := by
  have := Fintype.ofFinite α
  choose C h using fun a => (s a).ht_le
  choose D k using fun a => (s a).congruent
  refine ⟨fun l => Bdl.pi fun a => (s a).bdl l, ⟨∑ a, C a, fun l => ?_⟩, ∑ a, D a, fun h o => (eventually_all.2 (k · h o)).mono fun _ k l => ?_⟩
  · rw [ht_pi fun a => (s a).bdl l, Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => h a l
  · rw [distAt_pi (modulus_power (mul_pos o (exp_pos _))).1, Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => k a l

theorem reindex (e : ι ≃ κ) : Scales W X → Scales W fun l => (X l).reindex e
  | ⟨b, h, D, k⟩ => ⟨fun l => Bdl.reindex (b l), by simpa [ht_reindex, b] using h, D, fun h o => (k h o).mono fun _ k l =>
    (distAt_reindex (modulus_power (mul_pos o (exp_pos _))).1 ..).trans_le (k l)⟩

theorem code {Θ : Integers.Theta L} (same : ∀ p, Θ.primes.div p = W.primes.div p) (g t) : Scales W fun s => perm g (Θ.A (t + s)) := by
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro Θ.ht_le Θ.congruent
  have := fldDeg_pos
  refine ⟨fun _ => Invariant.bdl_perm g (h _).1, ⟨C * exp t.1, fun l => ?_⟩, D / exp t.1 / fldDeg, fun h o => (k (h / exp t.1 / fldDeg) (by positivity)).mono fun q k l => ?_⟩
  · grw [Invariant.ht_perm g (h _).1, (h _).2, Prod.fst_add, exp_add, mul_assoc]
  · rw [distAt_perm, distAt_comm (modulus_power (mul_pos o (exp_pos _))).1, power_eq]
    have := k (t + l) 1 le_rfl
    rw [Prod.fst_add, exp_add, same, one_smul, add_assoc] at this
    convert this using 1
    · congr 2; field_simp
    · ring

theorem exists_dist_le (x : Scales W X) (y : Scales W Y) (t : Posn) (e : 0 < ε) (u : Posn) {η} (o : 0 < η) : ∃ q q' : RayPrime,
    dist (t - q.frob + q'.frob) u ≤ η ∧ dist (X t) (Y t) ≤ dist (X (t - q.frob + q'.frob)) (Y (t - q.frob + q'.frob)) + 4 * ε := by
  obtain ⟨⟨b, ⟨C, c⟩, D, k⟩, b', ⟨C', c'⟩, D', k'⟩ := And.intro x y
  obtain ⟨h, hp, small⟩ := exists_pos_mul_lt e (D + D')
  have m p (t : Posn) := (modulus_power (W := W) (p := p) (mul_pos hp (exp_pos t.1))).1
  have close : ∀ᶠ p : RayPrime in cofinite, ∀ t : Posn,
      |distAt (power W p (h * exp t.1)) (X t) (Y t) - distAt (power W p (h * exp t.1)) (X (t + p.frob)) (Y (t + p.frob))| ≤ ε := by
    filter_upwards [k h hp, k' h hp] with p k k' t
    replace k := k t; replace k' := k' t
    simp only [distAt_eq (m p t)] at *
    exact (dist_dist_dist_le ..).trans (by linarith)
  have up : ∀ᶠ p : RayPrime in cofinite, ∀ t, dist (X t) (Y t) ≤ dist (X (t + p.frob)) (Y (t + p.frob)) + 2 * ε := by
    filter_upwards [close, (tendsto_divisorDegree_power W hp).eventually_ge_atTop (2 * (C + C') / ε)] with p close large t
    rw [div_le_iff₀ e, divisorDegree_power] at large
    have : _ ≤ ε := le_of_mul_le_mul_left ((distAt_liouville (m p t).1 (b t) (b' t)).trans (by
      grw [divisorDegree_power, c t, c' t]; linear_combination exp t.1 * large)) (m p t).2
    linarith [(abs_le.1 (close t)).2, distAt_le_dist (m p t) (X (t + p.frob)) (Y (t + p.frob))]
  obtain ⟨a, near⟩ := (eventually_near_frob up o).exists
  obtain ⟨S, ne, large, total⟩ := exists_weight_bound₂ W (close.and (tendsto_log_prime.eventually_ge_atTop (a + t.1 - u.1))) (mul_pos hp (exp_pos t.1)) (2 * (ht (X t) + ht (Y t)) / ε)
  have eq (p : RayPrime) : h * exp t.1 / p = h * exp (t - p.frob).1 := by simp [exp_sub, exp_log (prime_pos p), mul_div_assoc]
  simp only [eq] at total
  have := Reduction.liouville W.primes (s := S) (Δ := fun p => ddeg (power W p (h * exp (t - p.frob).1))) (fun p _ => (m ..).2.le) (b t) (b' t)
  rw [div_le_iff₀ e] at total
  obtain ⟨q, mem, loss⟩ := exists_le_of_sum (ε := ε) (fun p _ => (m p (t - p.frob)).2) (Finset.sum_pos (fun _ _ => (m ..).2) ne) (this.trans (by linarith))
  obtain ⟨q', up, near⟩ := near (u - (t - q.frob)) (by simp; linarith [(large q mem).2])
  have close := (large q mem).1 (t - q.frob)
  rw [sub_add_cancel] at close
  rw [divisorDegree_power, ← power_eq] at loss
  exact ⟨q, q', by rwa [← dist_add_left (t - q.frob), add_sub_cancel] at near,
    by linarith [up (t - q.frob), (abs_le.1 close).1, distAt_le_dist (m q (t - q.frob)) (X (t - q.frob)) (Y (t - q.frob))]⟩

end Scales

variable (Λ : Planes.Levels W)

theorem bdl_explicit_kernel (l s y) : Bdl (explicit Λ l s y) := Frame.bdl_frame_kernel _

theorem on_explicit (l s y) : On Λ.sites (explicit Λ l s y) := Λ.on_kernel

theorem scales_explicit (s) (y : 𝓞 ClassFld) : Scales W fun t => explicit Λ (exp t.1) s (datum.datumEmbedding y) :=
  ⟨fun _ => bdl_explicit_kernel .., ⟨s.ε * s.v * ddeg (taylorSize W (datum.datumEmbedding y)), fun t =>
    (Frame.ht_kernel_le _ (s.nonneg.trans s.le) s.nonneg).trans_eq (by rw [Λ.scale_width (exp_pos _)]; ring)⟩, 2, fun _ o => .of_forall fun p t =>
      exp_add_frob t p ▸ (distAt_explicit_le Λ p (exp_pos _) (mul_pos o (exp_pos _)) s y).trans_eq (by field_simp)⟩

variable {Θ : Integers.Theta L} (same : ∀ p, Θ.primes.div p = W.primes.div p) (s : ι → Shape) (y : ι → 𝓞 ClassFld) {X : L.Sub ι}

def kernels (l : ℝ) : L.Sub ι := coords fun i => explicit Λ l (s i) (datum.datumEmbedding (y i))

theorem rk_kernels (l l') : rk (kernels Λ s y l) = rk (kernels Λ s y l') := by have := Fintype.ofFinite ι; simp [kernels, coords]

theorem scales_kernels : Scales W fun t => kernels Λ s y (exp t.1) := (Scales.pi fun _ => scales_explicit ..).reindex _

include same

theorem exists_rk_le (m : Θ.field X) (l : Posn) (e : 0 < ε) (u : Posn) {η} (o : 0 < η) : ∃ (q q' : RayPrime) (t : Posn), q * exp t.1 = q' * exp l.1 ∧ dist t u ≤ η ∧
    rk (kernels Λ s y (exp t.1) ⊓ Θ.tr t X) ≤ rk (kernels Λ s y (exp l.1) ⊓ Θ.tr l X) + 4 * ε := by
  obtain ⟨n, g, t, R, r, d⟩ := (constants L).exists_expr_pi (A := Θ.A) m e
  let A (l) := pi fun a => perm (g a) (Θ.A (t a + l))
  have mem (t) : Θ.field (Θ.A t) := (constants L).adjoin_self Θ.A t
  have a := Θ.field.pi fun a => Θ.field.perm_mem (g a) (mem (t a))
  have r' := Θ.neutral_mem r
  have tr (l) : Θ.tr l (pi fun a => perm (g a) (Θ.A (t a))) = A l := by simp [A, mem, Galois.PartialFieldEmb.map_perm]
  have key (l) (E : L.Sub ι) : |rk (E ⊓ Θ.tr l X) - (rk ((A l).prod E ⊓ R) - rk ((pi fun a => perm (g a) (Θ.A (t a))).prod ⊥ ⊓ R))| ≤ ε := by
    rw [← (Θ.tr l).dist_eq m (Θ.field.relImage r' a), PHom.map_relImage _ r' a] at d
    rw [← (Θ.tr l).rk_eq (X := _ ⊓ R) (Θ.field.inf (Θ.field.prod a Θ.field.bot) r')]
    simp only [PHom.map_inf, PHom.map_prod, PHom.map_bot, r', a, Θ.field.prod a Θ.field.bot, Θ.field.bot, tr, Θ.tr_neutral _ r] at d ⊢
    convert (abs_rk_sub_le _ _).trans ((dist_inf_inf E _ E _).trans (by simpa using d.le)) using 3
    rw [← rk_exact .snd ((A l).prod E ⊓ R), sub_eq_iff_eq_add']
    refine congrArg₂ _ (congrArg _ (Lin.Sub.ext fun x => ?_)) (congrArg _ (Lin.Sub.ext fun x => ?_))
    · simp +contextual [iff_def]
    · simp only [mem_inf, mem_relImage, Lin.Sub.mem_map, Lin.Sub.mem_prod, Mat.pull_app]
      refine ⟨?_, fun ⟨a, z, b, c⟩ => ⟨Sum.elim z x, ⟨⟨b, a⟩, c⟩, rfl⟩⟩
      rintro ⟨z, ⟨⟨a, b⟩, c⟩, rfl⟩; exact ⟨b, _, a, show Sum.elim (z ∘ .inl) (z ∘ .inr) ∈ R by simpa⟩
  obtain ⟨q, q', near, h⟩ := ((Scales.pi fun a => .code same (g a) (t a)).prod (scales_kernels Λ s y)).exists_dist_le (.const r) l e u o
  refine ⟨q, q', _, by rw [← exp_add_frob, ← exp_add_frob, add_right_comm, sub_add_cancel], near, ?_⟩
  generalize l - q.frob + q'.frob = l' at h
  change dist ((A l).prod _) _ ≤ dist ((A l').prod _) _ + _ at h
  have (l : Posn) : rk (A l) = _ := tr l ▸ (Θ.tr l).rk_eq a
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, rk_prod, this, rk_kernels Λ s y (exp l.1) (exp l'.1)] at h
  linarith [abs_le.1 (key l (kernels Λ s y (exp l.1))), abs_le.1 (key l' (kernels Λ s y (exp l'.1)))]

theorem rk_level_le (m : Θ.field X) (off : On Λ.sitesᶜ X) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a * exp t.1 = b * exp t'.1) :
    rk (kernels Λ s y (exp t'.1) ⊓ Θ.tr t' X) ≤ rk (kernels Λ s y (exp t.1) ⊓ Θ.tr t X) := le_of_forall_pos_le_add fun δ o => by
  obtain ⟨ε, o, small⟩ := exists_pos_mul_lt o (5 + 4 * Nat.card ι)
  obtain ⟨r, hr, cont⟩ := Metric.uniformContinuous_iff.1 (Θ.uniformContinuous_tr m) ε o
  obtain ⟨η, o', lt⟩ := exists_between (lt_min o (half_pos hr))
  obtain ⟨q, q', u, eq, near, h⟩ := exists_rk_le Λ same s y m t o (t'.1 + η, t'.2) o'
  have := prime_pos q; have := prime_pos q'
  replace eq : (q' * b : ℕ) * exp t'.1 = (q * a : ℕ) * exp u.1 := by push_cast; linear_combination -q' * e - a * eq
  rw [Prod.dist_eq, max_le_iff, dist_eq, abs_le] at near; rw [lt_min_iff] at lt
  have pos : (0 : ℝ) < (q' * b : ℕ) := mod_cast Nat.mul_pos q'.2.pos hb
  have ratio : ((q * a : ℕ) / (q' * b : ℕ) : ℝ) = exp (t'.1 - u.1) := by rw [exp_sub, div_eq_div_iff pos.ne' (exp_ne_zero _), ← eq, mul_comm]
  have k := rk_inf_le_level Λ (exp_pos _) (Nat.mul_pos q.2.pos ha) (Nat.cast_le.1 ((div_le_one pos).1 (ratio.trans_le (exp_le_one_iff.2 (by linarith))))) eq
    (Θ.on_tr t' m off) s (datum.datumEmbedding <| y ·)
  grw [ratio, show 1 - exp (t'.1 - u.1) ≤ 2 * ε by linarith [add_one_le_exp (t'.1 - u.1)]] at k
  have d := @cont t' u (by rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq, abs_lt]; and_intros <;> linarith)
  have d' := (le_abs_self _).trans <| (abs_rk_sub_le _ _).trans <| dist_inf_inf (kernels Λ s y (exp u.1)) (Θ.tr t' X) (kernels Λ s y (exp u.1)) (Θ.tr u X)
  simp only [kernels, dist_self] at *; linarith

theorem rk_level (m : Θ.field X) (off : On Λ.sitesᶜ X) (pos : 0 < l) {n : ℕ} (o : 0 < n) (e : t.1 = log n) :
    rk (kernels Λ s y (n * l) ⊓ Θ.tr t X) = rk (kernels Λ s y l ⊓ X) := by
  obtain ⟨u, rfl⟩ : ∃ u : Posn, exp u.1 = l := ⟨(_, 0), exp_log pos⟩
  replace e : exp (u + t).1 = n * exp u.1 := by rw [Prod.fst_add, exp_add, e, exp_log (mod_cast o), mul_comm]
  have m' := Θ.tr_mem (-u) m
  have off := Θ.on_tr (-u) m off
  simpa [Θ.tr_tr _ _ m, Θ.tr_zero m, e, -Prod.fst_add] using (rk_level_le Λ same s y (t := u) (t' := u + t) m' off o one_pos (by rw [e]; simp)).antisymm
    (rk_level_le Λ same s y m' off one_pos o (by rw [e]; simp))

theorem levelConstantPair_kernels [Sheaves L] [Places L] {C : L.Sub κ} (n : Neutral C) (off : On Λ.sitesᶜ C) (pos : 0 < l) {H : ℝ} (one : 2 / l ≤ H)
    (size : ∀ i, ht (explicit Λ l (s i) (datum.datumEmbedding (y i))) ≤ H) :
    LevelConstantPair W Θ Λ.sites (Nat.card ι * H) (C.prod (kernels Λ s y l)) fun p => C.prod (kernels Λ s y (p * l)) := by
  have := Fintype.ofFinite ι
  have b l : Bdl (kernels Λ s y l) := Bdl.reindex (Bdl.pi fun _ => bdl_explicit_kernel ..)
  refine ⟨Λ.finite.countable, Bdl.prod n.1 (b _), fun _ => Bdl.prod n.1 (b _), ?_, fun p θ o => ?_, fun p ν _ X m o => ?_⟩
  · rw [ht_prod n.1 (b _), n.2, kernels, coords, ht_reindex _ (Bdl.pi fun _ => bdl_explicit_kernel ..), ht_pi fun _ => bdl_explicit_kernel ..]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => size i
  · have v := (modulus_power (W := W) (p := p) o).1
    rw [distAt_prod v, distAt_self v, kernels, kernels, coords, coords, distAt_reindex v, distAt_pi v]
    grw [Finset.sum_le_sum fun i _ => distAt_explicit_le Λ p pos o (s i) (y i), ← one]
    apply le_of_eq; simp; ring
  · have n' := Neutral.right (κ := ν) (Neutral.prod n (Neutral.top (ι := ι)))
    have e (l) : (C.prod (kernels Λ s y l)).right ν = kernels Λ (fun i : ν × (κ ⊕ ι) => i.2.elim (fun _ => ⟨1, 0, le_rfl, zero_le_one, le_rfl⟩) s)
        (fun i => i.2.elim 0 y) l ⊓ (C.prod ⊤).right ν := by
      have (y : Qbar) : explicit Λ l ⟨1, 0, le_rfl, zero_le_one, le_rfl⟩ y = ⊤ := eq_of_le_of_rk_le le_top (by simp)
      ext; simp [kernels, this, forall_and, and_comm]
    rw [e, e, inf_assoc, inf_assoc, ← rk_level (t := p.frob) Λ same _ _ (Θ.field.inf (Θ.neutral_mem n') m) (by in_class) pos p.2.pos rfl,
      PHom.map_inf _ (Θ.neutral_mem n') m, Θ.tr_neutral _ n']

end RankTwoForms.Points.Levels
