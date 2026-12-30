import Gln.GaussianModel.RankTwo.GenericSurface.Degree.ExpressionCongruences
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.RankModuloDivisor
import Gln.GaussianModel.RankTwo.Planes.Degree.CongruentDirections

noncomputable section
namespace RankTwoForms.Degree.Family
open GaussianFoundations Maass Planes Lattices Filter Topology Real Finset
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι] {Y : Rules W} (f : Family Y ι) {ε : ℝ}

def frame : Frame W (.N τ) := (Frame.exists_fresh (W := W) (Q := .N τ) f.exists_sites.choose_spec.1).choose

theorem clear (P) : Clear f.frame (f.val P) :=
  ⟨f.val_mem_class P, On.mono (f.exists_sites.choose_spec.2 P) (Frame.exists_fresh (W := W) (Q := .N τ) f.exists_sites.choose_spec.1).choose_spec.subset_compl_right⟩

abbrev along (B : G) (r w : Leg) (z : ℤ) : L.Sub ι := f.val ⟨B * upper (z : Adele), r * w, w, 0⟩

structure Shows (δ : ℝ) (B : G) (r w : Leg) (v n ρ : ℝ) (Z : Finset ℤ) : Prop where
  good : ∀ z ∈ Z, f.Good δ ⟨B * upper (z : Adele), r * w, w, 0⟩
  le : w * ρ ≤ (admissibleAction f.frame).rank (w * v) (w * n) Z (f.along B r w)

theorem Shows.mono {f : Family Y ι} {δ B r w v n ρ Z} (h : f.Shows δ B r w v n ρ Z) (l : δ ≤ ε) : f.Shows ε B r w v n ρ Z := ⟨fun z i => (h.1 z i).mono l, h.2⟩

theorem step (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ B r v n (Z : Finset ℤ), 0 ≤ v → 0 ≤ n → ∀ᶠ x in mostly W, ∀ ρ (C : ℤ → G) s w,
    f.Shows δ B r x.t v n ρ Z → (∀ z ∈ Z, f.Cong x.V δ ⟨B * upper (z : Adele), r * x.t, x.t, 0⟩ ⟨C z, s, w, 0⟩) → (∀ z ∈ Z, f.Good ε ⟨C z, s, w, 0⟩) ∧
    x.t * (ρ - ε * (1 + #Z * n)) ≤ (residues f.frame x.modulus).rank (x.t * v) (x.t * n) Z fun z => red x.V (f.val ⟨C z, s, w, 0⟩) := by
  filter_upwards [f.transfer o] with δ H B r v n Z v0 n0
  have h (z : ℤ) : ∃ C : ℝ, ∀ t, ht (f.along B r t z) ≤ C * t := by
    choose l h using fun a => exists_size (f.x a) (B * upper (z : Adele)) r
    exact ⟨∑ a, Y.C * l a, fun t => (ht_relImage_le f.neutral.1 (f.block_mem_class _)).trans (by simpa [f.neutral.2, sum_mul, mul_assoc] using f.ht_block (h · t))⟩
  filter_upwards [Z.eventually_all.2 fun (z : ℤ) _ => H (B * upper (z : Adele)) r, rank_le_mod (Z := Z) (δ := ε) (fun _ _ => f.clear _) h v0 n0 o] with x H h ρ C s w g c
  replace H z i := H z i _ s w (g.1 z i) (c z i)
  exact ⟨fun z i => (H z i).1, by linarith [h _ (fun _ => f.clear _) fun z i => (H z i).2, g.2]⟩

theorem scale (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃B⦄ ⦃r w w' : Leg⦄ ⦃v n ρ Z⦄, (1 : ℝ) ≤ r → 0 ≤ v → 0 < n → n ≤ δ → f.Shows δ B r w v n ρ Z →
    f.Shows ε B r w' ((1 + ε) * v) (18 * n) (ρ - ε * (2 + 4 * (#Z * n))) Z := by
  obtain ⟨η, up, η0, le⟩ := ((f.step o).and (Ioc_mem_nhdsGT o)).exists
  obtain ⟨ξ, down, ξ0⟩ := ((f.step η0).and self_mem_nhdsWithin).exists
  obtain ⟨h, c, c', small, two, (h0 : 0 < h)⟩ := ((eventually_all.2 fun a => congruent_scale W (f.x a) ξ0).and <|
    (eventually_all.2 fun a => congruent_scale W (f.x a) η0).and <| (eventually_small (f := exp) (c := 1 + ε)).and <|
    (eventually_small (f := exp) (c := 2)).and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT ξ0, Ioc_mem_nhdsGT (div_pos h0 three_pos)] with δ d d' B r w w' v n ρ Z r1 v0 n0 thin g
  obtain ⟨T, -, H⟩ := (atTop_basis.comap _).eventually_iff.1 <|
    eventually_near_leg (eventually_prime (θ := 3 * n) (up B r v (3 * n) Z v0 (by positivity)) (by positivity)) (half_pos h0)
  obtain ⟨q, big, down⟩ := exists_prime (down B r v n Z v0 n0.le) w n0 (T / (.exp (h / 2, 0) * (w' / w) : Leg))
  obtain ⟨u, rfl⟩ := mul_left_surjective q.leg w
  obtain ⟨p, up, near⟩ := @H (.exp (h / 2, 0) * (w' / u)) (show T ≤ _ by
    rwa [div_le_iff₀' (Leg.pos _), ← q.coe_leg, ← Leg.coe_mul, mul_assoc, div_mul_eq_div_div_swap, div_mul_cancel] at big)
  have p0 := prime_pos p
  have q0 := prime_pos q
  have u0 := u.pos
  have w1 := w'.pos
  have e : ((q.leg * u : Leg) : ℝ) / q = u := by rw [Leg.coe_mul, q.coe_leg, mul_div_cancel_left₀ _ q0.ne']
  obtain ⟨good, rank⟩ := down ρ (fun z => B * upper (z : Adele)) (r * u) u (g.mono d.2) fun z _ a =>
    (c a _ r u (q.leg * u) q r1 (by rw [mul_div_cancel_right]; exact (dist_self _).trans_le h0.le)).symm.of_le (power_mono (by rw [e]; nlinarith [d'.2]))
  have shrink := (kills_prime f.frame q (θ := (q.leg * u : Leg) / q * n) (by positivity)).rank_le_mul (v := u * v) (n := u * n) (m := u * (3 * n)) (Z := Z)
    (fun z : ℤ => (f.clear ⟨B * upper (z : Adele), r * u, u, 0⟩).stable_mod _) q.2 (by positivity) (by positivity) (by rw [e]; nlinarith)
  have mul (x : ℝ) : (q : ℝ) * (u * x) = (q.leg * u : Leg) * x := by rw [Leg.coe_mul, q.coe_leg, mul_assoc]
  grw [mod_le_rank (A := f.along B r u) (v := u * v) fun _ => f.clear _, mul, mul, ← rank, ← mul] at shrink
  obtain ⟨t, e⟩ : ∃ t, t = p.leg.log.1 + u.log.1 - w'.log.1 := ⟨_, rfl⟩
  obtain ⟨t0, t1⟩ : 0 ≤ t ∧ t ≤ h := by
    have := abs_le.1 (show |p.leg.log.1 - (h / 2 + (w'.log.1 - u.log.1))| ≤ _ from (le_max_left ..).trans near)
    constructor <;> linarith
  obtain ⟨good, rank⟩ := up u _ (fun z => B * upper (z : Adele)) (r * w') w' ⟨good, le_of_mul_le_mul_left shrink q0⟩ fun z _ a =>
    (c' a _ r u _ p r1 ((dist_triangle ..).trans ((add_le_add near (by simp [Prod.dist_eq, add_assoc, abs_of_pos h0, (half_pos h0).le])).trans_eq (add_halves h)))).of_le
      (power_mono (by nlinarith [d'.2]))
  replace e : w' * exp t = p * u := by rw [← p.coe_leg, ← exp_add, ← exp_add, e, add_sub_cancel]
  rename' w' => w
  replace small := (exp_le_exp.2 t1).trans small
  replace two := (exp_le_exp.2 t1).trans two
  have stretch := (kills_prime f.frame p (θ := u * (3 * n)) (by positivity)).mul_rank_le (v := u * v) (n := u * (3 * n)) (m := w * (18 * n)) (Z := Z)
    (fun z : ℤ => (f.clear ⟨B * upper (z : Adele), r * w, w, 0⟩).stable_mod _) p.2 (by positivity) (by positivity) (by positivity)
    (by linear_combination 6 * n * (w : ℝ) * two - 6 * n * e + 6 * mul_pos n0 w1)
  grw [← rank, mod_le_rank (A := f.along B r w) fun _ => f.clear _,
    Act.rank_mono _ (v' := w * ((1 + ε) * v)) (fun _ => (f.clear _).stable) (by linear_combination v * (w : ℝ) * small - v * e) le_rfl] at stretch
  refine ⟨good, (le_total _ _).elim (fun l => (mul_nonpos_of_nonneg_of_nonpos w1.le l).trans (exc_nonneg ..)) fun l => le_trans ?_ stretch⟩
  dsimp only
  rw [← mul_assoc _ (u : ℝ), ← e]
  exact mul_le_mul (le_mul_of_one_le_right w1.le (one_le_exp t0)) (by linear_combination (1 + #Z * n) * le) l (by positivity)

theorem bubble (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop.comap Leg.toReal, ∀ (B B' : G) v n Z, 0 ≤ v → ∀ n0 : 0 < n, n ≤ δ → ∀ j, ∀ᶠ p : RayPrime in cofinite,
    ∀ (w t R : Leg) (k) (ρ : ℝ) (b : ℤ) (u : G), ‖t‖ ≤ δ → R = .unit k ^ 2 * (t * (.unit j * p.leg * r)) → move u ≤ δ →
    u • (B : Lattices.Lat) = (B' * upper (b : Adele) * hop (.unit j * p.leg) : G) → f.Shows δ B r w v n ρ Z →
    ∃ T : Finset ℤ, #T ≤ #Z ∧ (∀ z ∈ T, f.Good ε ⟨B' * upper ((b + p * z : ℤ) : Adele), R * w, w, 0⟩) ∧ w * (ρ - ε * (1 + #Z * n)) ≤
      (residues f.frame (modulus_power (p := p) (mul_pos w.pos n0))).rank (w * v) (w * (3 * n)) T fun z => red _ (f.along B' R w (b + p * z)) := by
  obtain ⟨η, H, (η0 : 0 < η)⟩ := ((f.step o).and self_mem_nhdsWithin).exists
  have k := div_pos η0 four_pos
  filter_upwards [Ioc_mem_nhdsGT η0, eventually_all.2 fun a => near_basis (f.x a) k, eventually_all.2 fun a => congruent_node W (f.x a) k,
    eventually_all.2 fun a => near_leg (f.x a) k] with δ d c₁ c₂ c₃
  filter_upwards [eventually_all.2 c₂] with r c₂ B B' v n Z v0 n0 thin j
  obtain ⟨M, short⟩ := (Z.eventually_all.2 fun (z : ℤ) _ => eventually_ge_atTop (size B'⁻¹ * ((2 + δ) * size (B * upper (z : Adele))))).exists
  filter_upwards [eventually_prime (H B r v n Z v0 n0.le) n0, eventually_all.2 c₂, eventually_bubble W j M] with p H c₂ root w t R' k ρ b u near leg m e g
  obtain ⟨γ, e⟩ := (mk_eq_mk (h := u * B)).1 e.symm
  obtain ⟨A', c0, root⟩ := root γ
  have small : size u ≤ 2 + δ := by simpa [← size_one] using! (nrm_add_le 1 (u.1 - 1)).trans (add_le_add le_rfl m)
  choose! φ node con using fun z (i : z ∈ Z) => root b z (by
    grw [← short z i, ← small, ← size_mul_le, ← size_mul_le, ← mul_assoc u, ← e] <;> simp [mul_assoc, (size_pos _).le])
  have l : w * n ≤ δ * w := by nlinarith [w.pos]
  let A (i k : Fin 2) : ℤ := (A' i k).cast
  obtain ⟨Δ, det⟩ : ∃ Δ, A 0 0 * A 1 1 - A 0 1 * A 1 0 = Δ := ⟨_, rfl⟩
  have unit := Distinct.of_residue (x := Δ) (y := 0) (power_nonneg (W := W) (p := p) (mul_pos w.pos n0).le) le_rfl (by rw [map_intCast]; simpa [← det, A] using c0)
  rw [map_intCast, map_zero] at unit
  refine (H w ρ (fun z => B' * upper ((b + p * φ z : ℤ) : Adele)) (R' * w) w (g.mono d.2) fun z i a => ?_).elim fun good rank =>
    ⟨Z.image φ, card_image_le, forall_mem_image.2 good, rank.trans ((kills_prime f.frame p (mul_pos w.pos n0)).rank_le_image
      (A := fun z => red _ (f.along B' R' w (b + p * z))) (fun _ => (f.clear _).stable_mod _) A det (mod_cast unit.1) (fun _ s => by simpa only [sub_zero] using! unit.2 s)
      (fun z i => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp [A]; linear_combination node z i)) (by positivity) (by positivity) (by positivity) (by nlinarith [w.pos]))⟩
  specialize c₂ a (con z i) B' w
  simp only [← mul_assoc B', ← mul_assoc, e] at c₂
  rw [mul_assoc u] at c₂
  have := (((Planes.Congruent.near (c₁ a _ u _ w m)).trans (c₂.of_le (power_mono l))).trans (.near (c₃ a _ _ _ t k near))).mono (h' := η) (by linarith)
  simpa only [leg, mul_assoc] using this

end RankTwoForms.Degree.Family
