import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.RoofDegreeBound

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W G N : ℕ → Sys Ω} {X L : ℕ → ℕ → Sys Ω} {c d θ Λ : ℝ} {B I i m t : ℕ}

theorem slow_le_hull' (x : ∀ᶠ j in atTop, 𝓕.Sourced (X j)) (l : 0 ≤ Λ) : ∀ᶠ k in 𝓕.slow, ∃ c ≤ (𝓕.scale k).hull (fun n => X (k n) n) Λ,
    Tendsto (fun n => 𝓕.hull (X (k n)) (Λ * k n ^ 2) / k n ^ 2) 𝓕.𝒰 (𝓝 c) := by
  have (i : ℕ) (w : 0 < (i : ℝ)⁻¹) : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads ((i : ℝ)⁻¹ * j * 𝓕.unit n),
      𝓕.hull (X j) (Λ * j ^ 2) - (i : ℝ)⁻¹ * j ^ 2 < 𝓕.term (X j) (Λ * j ^ 2) (n, p) := by
    filter_upwards [x, eventually_gt_atTop 0] with j x z using eventually_lt_term x (by positivity) (by positivity) (sub_lt_self _ (by positivity))
  filter_upwards [eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 fun w => slow_of_eventually (this i w), slow_of_eventually x,
    slow_pos, slow_tendsto] with k h y z t
  have lim := 𝓕.tendsto_lim (f := fun n => 𝓕.hull (X (k n)) (Λ * k n ^ 2) / k n ^ 2) (a := 0) (b := Λ) ((t.eventually x).mono fun n x =>
    ⟨div_nonneg ((isHull_hull x).nonneg (by positivity)) (sq_nonneg _), div_le_of_le_mul₀ (sq_nonneg _) l ((isHull_hull x).le (by positivity))⟩)
  obtain ⟨a, b⟩ := tendsto_nhdsWithin_iff.1 tendsto_inv_nat
  generalize 𝓕.lim _ = c at lim
  refine ⟨c, le_trans (by simp) (le_of_tendsto_of_tendsto ((a.const_mul 2).const_sub c)
    ((tendsto_hullAt (𝓕 := 𝓕.scale k) y l).comp tendsto_inv_nat) (b.mono fun i w => le_hullAt_of_eventually (𝓕 := 𝓕.scale k) y w l ?_)), lim⟩
  filter_upwards [h i w, lim.eventually_const_le (sub_lt_self c w)] with n h lim
  have := z n
  simp only [term, unit_scale _ z, show (i : ℝ)⁻¹ * (𝓕.unit n * k n) = (i : ℝ)⁻¹ * k n * 𝓕.unit n by ring] at h ⊢
  rw [le_div_iff₀ (by positivity)] at lim
  refine h.mono fun p h => ((le_div_iff₀ (c := (k n : ℝ) ^ 2) (by positivity)).2 (le_trans (by linarith) h.le)).trans_eq ?_
  rw [div_div]
  congr 1 <;> ring_nf

theorem eventually_of_refined (w : Pencil 𝓕 W) (x : ∀ᶠ j in atTop, 𝓕.Over (L j)) (l : 0 ≤ Λ) (d0 : 0 < d)
    (h : ∀ᶠ k in 𝓕.slow, ∀ O S σ, (𝓕.scale k).Null O → Cuts (𝓕.scale k) W k m (O * fun n => L (k n) n) S σ → 0 < σ →
      σ * ((𝓕.scale k).hull (S * (fun n => W n ^ k n) ^ t) Λ - c) < d) :
    ∀ᶠ j : ℕ in atTop, ∀ O S σ, 𝓕.Null O → Cuts 𝓕 W 1 (m * j) (O * L j) S σ → σ * (𝓕.hull (S * W ^ (t * j)) (Λ * j ^ 2) / j ^ 2 - c) ≤ d := by
  let P (j : ℕ) (S : ℕ → Sys Ω) (σ : ℝ) := σ * (𝓕.hull (S * W ^ (t * j)) (Λ * j ^ 2) / j ^ 2 - c) ≤ d
  obtain ⟨O, S, σ, o, s, worst⟩ : ∃ (O S : ℕ → ℕ → Sys Ω) (σ : ℕ → ℝ), (∀ᶠ j in atTop, 𝓕.Null (O j)) ∧
      (∀ᶠ j in atTop, Cuts 𝓕 W 1 (m * j) (O j * L j) (S j) (σ j)) ∧
        ∀ᶠ j in atTop, P j (S j) (σ j) → ∀ O S σ, 𝓕.Null O → Cuts 𝓕 W 1 (m * j) (O * L j) S σ → P j S σ := by
    suffices ∀ᶠ j in atTop, ∃ O S σ, 𝓕.Null O ∧ Cuts 𝓕 W 1 (m * j) (O * L j) S σ ∧
      (P j S σ → ∀ O S σ, 𝓕.Null O → Cuts 𝓕 W 1 (m * j) (O * L j) S σ → P j S σ) by simpa only [Filter.skolem, eventually_and] using this
    refine x.mono fun j x => by_contra fun bad => ?_
    obtain ⟨S, s⟩ := w.exists_zero 1 (m * j) (Over.one.mul x)
    exact bad ⟨1, S, 0, .one, s, fun _ O S σ o s => by_contra fun n => bad ⟨O, S, σ, o, s, n.elim⟩⟩
  refine (eventually_of_slow (𝒰 := 𝓕.𝒰) (p := fun j _ => P j (S j) (σ j)) ?_).mp (worst.mono fun _ h e => h (eventually_const.1 e))
  filter_upwards [h, Null.diagonal o, slow_cuts s, slow_le_hull' (s.mono fun j s => s.sourced.mul (w.over.pow (t * j)).sourced) l, slow_tendsto]
    with k h o s' ⟨u, le, b⟩ large
  have a := 𝓕.tendsto_lim ((large.eventually s).mono fun _ c => ⟨c.nonneg, c.le_one⟩)
  replace s' := s' _ a
  refine (a.mul (b.sub_const c)).eventually_le_const ?_
  obtain z | p := s'.nonneg.eq_or_lt
  · simpa [← z]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right (le.trans_eq ?_) c) p.le) (h _ _ _ (o.scale k) s' p)
  simp only [pow_mul']
  rfl

theorem eventually_has (le : i ≤ I) : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (𝓕 : Family V) N W G B (L : ℕ → ℕ → Sys Ω), Blade 𝓕 N W G B θ → Pencil 𝓕 W →
    (∀ᶠ j : ℕ in atTop, Good 𝓕 N (L j) (I * B * j)) → (∀ᶠ k in 𝓕.slow, Divides (𝓕.scale k) (fun n => N n ^ k n) W (fun n => G n ^ k n) k B θ ∧
      Good (𝓕.scale k) (fun n => N n ^ k n) (fun n => L (k n) n) (I * B)) →
        ∀ᶠ j in atTop, Has 𝓕 W 1 (i * B * j) (L j) (1 - (2 * I + 2) / (I - i + 1) ^ 2) := by
  obtain ⟨T, big⟩ := exists_nat_gt (2 * I ^ 2 : ℝ)
  have t0 : (0 : ℝ) < T := big.trans_le' (by positivity)
  have small (i : ℕ) : ∀ᶠ θ : ℝ in 𝓝 0, 2 * (I + T) * (I - i + (2 * i + 1 + T) * θ) + (1 - θ) * (I + T) * ((2 * i + 1) * θ) <
      (1 - θ) * (T * (2 * (I - i) + 1)) :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith [show (0 : ℝ) ≤ I * i by positivity])
  filter_upwards [(eventually_all_finset (.range I)).2 fun i _ => small i, eventually_lt_nhds one_pos,
    ContinuousAt.eventually_lt (f := fun θ : ℝ => (2 * i + 1) * θ * (I + T) ^ 2) (x₀ := 0) (g := 1) (by fun_prop) (by fun_prop) (by simp)]
    with θ small θ1 small' 𝓕 N W G B L b w good h
  have b0 : (0 : ℝ) < B := B.cast_nonneg.lt_of_ne' fun z => by linarith [z ▸ b.long]
  have x := good.mono fun _ g => g.rational.over
  have count (i : ℕ) (le : i ≤ I) : ∀ᶠ j : ℕ in atTop, ∃ S σ, Stage 𝓕 W (((I + T) * B) ^ 2 * j ^ 2) (i * B * j) (L j) S σ ∧
      ((I - i) ^ 2 - 2 * i) * (B * j) ^ 2 ≤ σ * 𝓕.hull S (((I + T) * B) ^ 2 * j ^ 2) := by
    induction i with
    | zero =>
      filter_upwards [good] with j g
      have : 𝓕.vol (L j) ≤ ((I + T) * B) ^ 2 * j ^ 2 := by rw [g.vol b.left b.vol, ← mul_pow]; gcongr; linarith
      refine ⟨L j, 1, by simpa using .zero (g.pure b.left b.vol) w this, ?_⟩
      rw [(g.pure b.left b.vol).hull_eq (by positivity), min_eq_left this, g.vol b.left b.vol]
      push_cast
      linarith
    | succ i ih =>
      have le' : (i : ℝ) ≤ I := Nat.cast_le.2 (by omega)
      have loss := eventually_of_refined (Λ := ((I + T) * B) ^ 2) (m := i * B) (t := T * B) (c := 0) (d := T * (2 * (I - i) + 1) * B ^ 2) w x (sq_nonneg _)
        (by have := sub_nonneg.2 le'; positivity) (h.mono fun k ⟨d, g⟩ O S σ o s p => by
          have := d.hull_mul_le g o s p (by gcongr) θ1 (sq_nonneg ((I + T) * B : ℝ)) (T * B)
          push_cast at this
          exact lt_of_mul_lt_mul_left (a := (1 - θ) * ((I + T) * B)) (by linear_combination this + ((I + T) * B ^ 3 : ℝ) * small i (Finset.mem_range.2 le))
            (mul_nonneg (by linarith) (by positivity)))
      filter_upwards [ih (by omega), loss, good, eventually_gt_atTop 0] with j ⟨S, σ, s, f⟩ loss g j0
      obtain ⟨S', σ', s', f', -⟩ := s.next (t := T * B * j) (g.pure b.left b.vol) w b.right (by positivity) (by rify; positivity)
        (fun t l => (g.mul b.left b.vol t).boundedBy b.left b.vol ((b.within.pow b.left.over t).mul_left g.rational.over) (by simp)
          (by rw [← mul_pow]; gcongr; rify at l; linarith)) (B * j)
      obtain ⟨O, o, c⟩ := s.1
      replace loss := loss O S σ o c
      rw [sub_zero, ← mul_div_assoc, div_le_iff₀ (by positivity)] at loss
      push_cast at f' ⊢
      exact ⟨S', σ', by convert s' using 1; ring, le_of_mul_le_mul_left (a := (T * B * j : ℝ)) (by linear_combination f' + (B * j : ℝ) * (loss + (T : ℝ) * f)) (by positivity)⟩
  have le' : (0 : ℝ) ≤ I - i := by simpa
  have bound := eventually_of_refined (Λ := ((I + T) * B) ^ 2) (m := i * B) (t := 0) (c := ((I - i + 1) * B) ^ 2) (d := B ^ 2) w x (sq_nonneg _)
    (by positivity) (h.mono fun k ⟨d, g⟩ O S σ o s p => by
      rw [pow_zero, mul_one]
      rw [Pi.one_apply] at small'
      linear_combination d.hull_le g o s p (by gcongr) (sq_nonneg ((I + T) * B : ℝ)) + (B ^ 2 : ℝ) * small')
  filter_upwards [count i le, bound, eventually_gt_atTop 0] with j ⟨S, σ, ⟨⟨O, o, c⟩, _⟩, f⟩ bound j0
  refine ⟨O, S, σ, o, c, sub_le_comm.1 ((le_div_iff₀ (by positivity)).2 (le_of_mul_le_mul_left (a := (B * j : ℝ) ^ 2) ?_ (by positivity)))⟩
  replace bound := bound O S σ o c
  rw [zero_mul, pow_zero, mul_one] at bound
  generalize 𝓕.hull S _ = u at f bound
  field_simp at bound
  linarith

end SteinbergRankThree.Hodge.Pads
