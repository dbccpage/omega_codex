import Gln.GaussianModel.RankTwo.Points.Levels.RatioDependence
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality

namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points.Levels Lin.Sub Filter Topology Real
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ : Type} [Finite ι] [Finite κ] {l θ ε : ℝ}

theorem distAt_kernels_le (Λ : Levels W) (s : ι → Shape) (y) (p : RayPrime) (pos : 0 < l) (o : 0 < θ) (j : ℕ) :
    distAt (power W p θ) (kernels Λ s y l) (kernels Λ s y (p ^ j * l)) ≤ 4 * Nat.card ι * (θ / l) := by
  have := Fintype.ofFinite ι
  have v := (modulus_power (W := W) (p := p) o).1
  induction j generalizing l with
  | zero => simp [distAt_self v]; positivity
  | succ j h =>
    have a : distAt (power W p θ) (kernels Λ s y l) (kernels Λ s y (p * l)) ≤ Nat.card ι * (2 * (θ / l)) := by
      rw [kernels, kernels, coords, coords, distAt_reindex v, distAt_pi v]
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => distAt_explicit_le Λ p pos o (s i) (y i)
    have b := h (mul_pos (prime_pos p) pos)
    grw [show θ / (p * l) ≤ θ / (2 * l) by gcongr; exact mod_cast p.2.two_le] at b
    simp only [distAt_eq v, pow_succ, mul_assoc _ _ l] at a b ⊢
    exact (dist_triangle ..).trans ((add_le_add a b).trans_eq (by ring))

section
variable {K : Lin} [Ranked K] (φ : Spec L K) {X X' Y Y' : L.Sub ι}

theorem dist_inf_le (a : rk (φ X') = rk (φ X)) (b : rk (φ Y') = rk (φ Y)) (c : rk (φ (X' ⊓ Y')) = rk (φ (X ⊓ Y))) : dist (φ (X ⊓ Y)) (φ (X' ⊓ Y')) ≤
    dist (φ X) (φ X') + dist (φ Y) (φ Y') + (exc X Y - exc (φ X) (φ Y) + (exc X Y - exc (φ X) (φ Y))) := by
  have : exc (φ (X' ⊓ Y')) (φ (X ⊓ Y)) ≤ exc (φ X') (φ X) + exc (φ Y') (φ Y) + (rk (φ X ⊓ φ Y) - rk (φ (X ⊓ Y))) := by
    grw [φ.inf_le X' Y', excess_triangle₄ _ (φ X ⊓ φ Y), excess_inf_inf, excess_of_ge₂ (φ.inf_le X Y)]
  rw [dist_comm, dist_comm (φ X), dist_comm (φ Y), excess_eq_rank_sub_rank_inf₂ X, excess_eq_rank_sub_rank_inf₂ (φ X)]; simp only [dist_eq_two_mul_excess, φ.rk_eq] at *; linarith

theorem dist_image_le (f : Mat ι κ) (k : φ (ker f) = ker f) (a : rk (φ X') = rk (φ X)) (c : rk (φ (X'.map f)) = rk (φ (X.map f))) : dist (φ (X.map f)) (φ (X'.map f)) ≤
    dist (φ X) (φ X') + (exc X (ker f) - exc (φ X) (φ (ker f)) + (exc X (ker f) - exc (φ X) (φ (ker f)))) := by
  have : exc (φ (X.map f)) (φ (X'.map f)) ≤ rk (φ (X.map f)) - rk ((φ X).map f) + exc (φ X) (φ X') := by
    grw [← φ.map_le X' f, excess_triangle₄ _ ((φ X).map f), excess_map_le₃, excess_of_ge₂ (φ.map_le X f)]
  have u := rk_exact f X; have w := rk_exact f (φ X)
  rw [k, excess_eq_rank_sub_rank_inf₂ X, excess_eq_rank_sub_rank_inf₂ (φ X)]; simp only [dist_eq_two_mul_excess, φ.rk_eq] at *; linarith

end

variable (Θ : Integers.Theta L) {X : L.Sub ι}

theorem exists_subbundle_mem_field_dist_lt (x : Θ.field X) (e : 0 < ε) : ∃ B, (Θ.field B ∧ Bdl B) ∧ dist X B < ε := by
  obtain ⟨n, g, t, R, r, d⟩ := (constants L).exists_expr_pi (A := Θ.A) x e
  exact ⟨_, (Θ.field.toClass ⊓ Bdl).relImage ⟨Θ.neutral_mem r, r.1⟩ (Class.pi _ fun a =>
    ⟨Θ.field.perm_mem _ ((constants L).adjoin_self Θ.A _), Invariant.bdl_perm _ (Θ.ht_le.choose_spec _).1⟩), d⟩

variable [Sheaves L] [Places L] [HasCopies L]

theorem eventually_distAt_tr (x : Θ.field X) : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ p : RayPrime in cofinite, ∀ t : Posn, ∀ j ≥ (1 : ℕ),
    distAt ((h * exp t.1 * log p) • Θ.primes.div p) (Θ.tr t X) (Θ.tr (t + j • p.frob) X) ≤ ε := by
  let F : Filter (ℝ × RayPrime × Posn × ℕ) := (𝓝[>] 0).curry (cofinite.curry (𝓟 {x | 1 ≤ x.2}))
  let V (i : ℝ × RayPrime × Posn × ℕ) := (i.1 * exp i.2.2.1.1 * log i.2.1) • Θ.primes.div i.2.1
  let d {ι : Type} [Finite ι] (X : L.Sub ι) (i) := distAt (V i) (Θ.tr i.2.2.1 X) (Θ.tr (i.2.2.1 + i.2.2.2 • i.2.1.frob) X)
  let Small (f : _ → ℝ) := ∀ ε > 0, ∀ᶠ i in F, f i ≤ ε
  have ev {P : _ → Prop} (H : ∀ h > 0, ∀ᶠ p in cofinite, ∀ x, P (h, p, x)) : ∀ᶠ i in F, P i :=
    eventually_nhdsWithin_of_forall fun h o => (H h o).mono fun _ H x _ => H x
  have law {h} (o : 0 < h) (p t) := (placeLaw Θ.primes p).smul (mul_pos (mul_pos o (exp_pos t)) (log_prime_pos p))
  have pos : ∀ᶠ i in F, PosDiv (V i) := ev fun h o => .of_forall fun p x => (law o p _).1
  have add {f g} (a : Small f) (b : Small g) : Small fun i => f i + g i := fun ε e =>
    ((a _ (half_pos e)).and (b _ (half_pos e))).mono fun _ h => by linarith [h.1, h.2]
  have mono {f g} (a : Small f) (l : ∀ i, PosDiv (V i) → g i ≤ f i) : Small g := fun ε e => ((a ε e).and pos).mono fun i h => (l i h.2).trans h.1
  have loss {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) :
      Small fun i => exc (Θ.tr i.2.2.1 X) (Θ.tr i.2.2.1 Y) - exc (red (V i) (Θ.tr i.2.2.1 X)) (red (V i) (Θ.tr i.2.2.1 Y)) := fun ε e => ev fun h o => by
    have e : 0 < ε / 3 := by positivity
    obtain ⟨A, a, k⟩ := exists_subbundle_mem_field_dist_lt Θ x e; obtain ⟨B, b, k'⟩ := exists_subbundle_mem_field_dist_lt Θ y e
    filter_upwards [(tendsto_log_prime.const_mul_atTop (mul_pos o e)).eventually_ge_atTop (ht A + ht B)] with p large ⟨t, j⟩
    have m := (law o p t.1).1
    have : _ ≤ 2 * (ε / 3) := le_of_mul_le_mul_left ((distAt_liouville m.1 (Θ.bundle_transport t a.1 a.2) (Θ.bundle_transport t b.1 b.2)).trans <| by
      simp only [Θ.ht_tr t a.1 a.2, Θ.ht_tr t b.1 b.2, map_smul, Θ.primes.divisorDegree_div, smul_eq_mul]; nlinarith [exp_pos t.1]) m.2
    rw [distAt_eq m] at this; rw [← (Θ.tr t).dist_eq x a.1] at k; rw [← (Θ.tr t).dist_eq y b.1] at k'
    dsimp only [V]; set V := (h * exp t.1 * log p) • Θ.primes.div p
    generalize Θ.tr t X = X, Θ.tr t Y = Y, Θ.tr t A = A, Θ.tr t B = B at k k' this
    have u := (abs_le.1 (dist_dist_dist_le X Y A B)).2
    have w := (abs_le.1 ((dist_dist_dist_le ..).trans (add_le_add ((red V).dist_le X A) ((red V).dist_le Y B)))).1
    linarith [dist_eq_two_mul_excess X Y, dist_eq_two_mul_excess (red V X) (red V Y), (red V).rk_eq X, (red V).rk_eq Y]
  have const {ι : Type} [Finite ι] (X : L.Sub ι) (n : Neutral X) : Small (d X) := fun ε e => pos.mono fun i v => by simp [d, Θ.tr_neutral _ n, distAt_self v, e.le]
  have eq {ι : Type} [Finite ι] {X : L.Sub ι} (x : Θ.field X) (V s t) : rk (red V (Θ.tr s X)) = rk (red V (Θ.tr t X)) := by simp [x]
  have inf {ι : Type} [Finite ι] (X Y : L.Sub ι) (x : Θ.field X) (y : Θ.field Y) (a : Small (d X)) (b : Small (d Y)) : Small (d (X ⊓ Y)) :=
    mono (add (add a b) (add (loss x y) (loss x y))) fun i v => by
      simp only [d, distAt_eq v]; have c := eq (Θ.field.inf x y)
      simp only [PHom.map_inf _ x y] at c ⊢; exact dist_inf_le _ (eq x ..) (eq y ..) (c ..)
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) (x : Θ.field X) (a : Small (d X)) : Small (d (X.map f)) :=
    have l := loss x (Y := ker f) (by in_class)
    mono (add a (add l l)) fun i v => by
      simp only [d, distAt_eq v]; have c := eq (Θ.field.map (f := f) x)
      simp only [PHom.map_map _ _ x, Θ.tr_neutral _ (X := ker f) (by in_class)] at c ⊢; exact dist_image_le _ f ((red_comap f (Class.bot _)).trans (by simp)) (eq x ..) (c ..)
  suffices Small (d X) from fun ε e => (eventually_curry_iff.1 (this ε e)).mono fun _ h => (eventually_curry_iff.1 h).mono fun _ h t j => @h (t, j)
  refine (constants L).adjoin_induction (A := Θ.A) (p := fun X => Small (d X)) x const (fun g s ε e => ?_) inf map (fun {ι κ} _ _ f X x a => ?_) fun Y y a t ε e => ?_
  · obtain ⟨C, c⟩ := Θ.congruent
    have small : Tendsto (fun h => C * (h / exp s.1)) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine eventually_curry_iff.2 ?_
    filter_upwards [small.eventually_lt_const e, self_mem_nhdsWithin] with h l (o : 0 < h)
    refine (c (h / exp s.1) (by positivity)).mono fun p c ⟨t, j⟩ m => le_trans ?_ ((c (s + t) j m).trans l.le)
    rw [Prod.fst_add, exp_add, ← mul_assoc, div_mul_cancel₀ _ (exp_ne_zero s.1), distAt_comm (law o p t.1).1]
    simp [d, V, PartialFieldEmb.map_perm (Θ.tr _) g ((constants L).adjoin_self Θ.A s), add_assoc]
  · have x : Θ.field X := x
    have n : Neutral (ker (f.comp .fst + .snd) : L.Sub (ι ⊕ κ)) := by in_class
    have m := Θ.field.prod (Θ.field.top (ι := ι)) x
    simpa only [map_fst_fibre, top_inf_eq] using map .fst _ (Θ.field.inf m (Θ.neutral_mem n))
      (inf _ _ m (Θ.neutral_mem n) (mono a fun i v => by simp [d, distAt_eq v, x]) (const _ n))
  · obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 t (ε / 3) (by positivity)).exists
    filter_upwards [a n (ε / 3) (by positivity), pos] with i a v
    have k (t) := (((red (V i)).dist_le ..).trans_eq ((Θ.tr t).dist_eq (y n) x)).trans l.le
    simp only [d, distAt_eq v] at a ⊢
    grw [dist_triangle4 _ (red _ (Θ.tr _ (Y n))) (red _ (Θ.tr _ (Y n))), k, a, dist_comm, k]; linarith

end RankTwoForms.Integers.Pascal.Matching
