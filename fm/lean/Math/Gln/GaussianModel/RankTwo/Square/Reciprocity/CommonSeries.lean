import Gln.GaussianModel.RankTwo.Square.Reciprocity.TaylorLengths

noncomputable section
namespace RankTwoForms.Square.Mirror.Setting
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ α : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  (S : Setting Q) {P P' : Class L} {x : PrimePlace L} {σ : PrimePlace L → PartialRankEmbedding P L} {ξ : Posn} {c c' e e' : ℝ} {t : PrimePlace L → Posn} {J : L.Sub ι}
  {A B : PrimePlace L → L.Sub ι}

theorem depth_le (p : 0 ≤ ξ.1) : S.δ ≤ S.θ * exp ξ.1 := by nlinarith [S.shallow, S.scales.two_le, S.pos, one_le_exp p]

theorem near_le (r : Q.Regular x) {s t : Posn} (n : ℤ) (e : t = s + n • x.1.frob) (min : min s.1 t.1 = ξ.1) (p : 0 ≤ ξ.1) (J U A : L.Sub ι) :
    Q.reductionRankModulo x (S.θ * exp ξ.1) J (A ⊔ (S.K t S.h).pow ι) ≤
      (S.F.jets (strip t S.ℓ S.h) U A + Nat.card ι * S.ε) * S.m + (exc (J ⊔ U) ((S.K s S.θ).pow ι) - Q.reductionRankModulo x S.δ U ((S.K s S.θ).pow ι)) := by
  have := S.scales.thick; have := S.scales.long; have thin := S.scales.pos; have := S.F.width_pos; have := S.m_pos
  have le : S.h ≤ S.θ := by linarith [S.scales.two_le]
  have h₁ : Q.reductionRankModulo x (S.θ * exp ξ.1) (S.K s S.θ) (S.K t S.h) ≤ S.ε * S.m := by
    have z := S.F.reductionRankModulo_strips (ℓ := S.ℓ) r.pos e .zero thin.le le
    rw [min, zero_add, zero_add] at z
    grw [Q.reductionRankModulo_le_add_depth _ _ (θ := (S.θ - S.h) * exp ξ.1) (mul_nonneg (by linarith) (exp_nonneg _)) (by positivity), z, excess_mono₃ le_top le_rfl]
    rw [excess_of_ge₂ le_top, rk_kernel_eq_one_sub, ← sub_mul, sub_sub_cancel, abs_of_pos (by positivity)]; simp; field_simp; linarith [S.scales.thin]
  have h₂ : S.F.jets (strip t S.ℓ S.h) U A * S.m = exc U (A ⊔ (S.K t S.h).pow ι) := by rw [Factor.jets, m, mass_strip S.scales.long.le]; field_simp
  grw [Q.reductionRankModulo_le_add _ _ _ _ (U ⊔ (S.K s S.θ).pow ι) (A ⊔ (S.K t S.h).pow ι), Q.reductionRankModulo_sup_le, Q.reductionRankModulo_le_excess _ _ U, Q.reductionRankModulo_mono _ _ le_rfl le_sup_right,
    Q.loss_anti _ _ (S.depth_le p), reductionRankModulo_pow, h₁]
  rw [add_mul, h₂, loss, excess_self₃]; simp only [exc, sup_assoc]; linarith

namespace Carries
variable {S}

theorem mono (j : S.Carries σ ξ t c e J A) (l : c ≤ c') (k : e ≤ e') : S.Carries σ ξ t c' e' J A :=
  have := S.m_pos
  ⟨j.1.mono (by gcongr), j.2, j.3, fun x => by linarith [j.4 x], j.5.trans (by gcongr)⟩

theorem congr (j : S.Carries σ ξ t c e J A) {σ' : PrimePlace L → PartialRankEmbedding P' L} (m : P' J) (h : ∀ x, σ' x J = σ x J) : S.Carries σ' ξ t c e J A :=
  ⟨j.1.congr m h, j.2, j.3, j.4, by simpa only [h] using j.5⟩

theorem prod {J' : L.Sub κ} {A'} (j : S.Carries σ ξ t c e J A) (k : S.Carries σ ξ t c' e' J' A') :
    S.Carries σ ξ t (c + c') (e + e') (J.prod J') fun x => (A x).prod (A' x) where
  small := add_mul c c' _ ▸ j.1.prod k.1
  le := by rw [Lin.Sub.pow_sum]; gcongr; exacts [j.2, k.2]
  off x := Class.prod _ (j.3 x) (k.3 x)
  rk_le x := by rw [jets, ← Lin.Sub.prod_bot, Factor.jets_prod, rk_prod]; linarith [j.4 x, k.4 x]
  near := by simpa [Lin.Sub.pow_sum, ← Lin.Sub.prod_sup, j.1.1, k.1.1, add_mul] using add_le_add j.5 k.5

theorem pi [Finite α] {J : α → L.Sub ι} {A : α → PrimePlace L → L.Sub ι} (j : ∀ a, S.Carries σ ξ t c e (J a) (A a)) :
    S.Carries σ ξ t (Nat.card α * c) (Nat.card α * e) (.pi J) fun x => .pi (A · x) := by
  have := Fintype.ofFinite α
  have h (K : L.Sub Unit) : K.pow (α × ι) = .pi fun _ => K.pow ι := by ext; simp
  refine ⟨(Random.Small.pi fun a => (j a).1).mono (mul_assoc ..).ge, h _ ▸ Lin.Sub.pi_mono fun a => (j a).2, fun x => Class.pi _ fun a => (j a).3 x, fun x => ?_, ?_⟩
  · simpa [jets_eq, h, Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_le_sum (s := .univ) fun a _ => (j a).4 x
  refine (S.mono (g := fun x => ∑ a, Q.reductionRankModulo x (S.θ * exp ξ.1) (σ x (J a)) (A a x ⊔ (S.K (t x) S.h).pow ι)) fun x r => ?_).trans ?_
  · simp [r.reductionRankModulo_eq (mul_pos S.scales.thick (exp_pos ξ.1)), h, ← pi_sup, fun a => (j a).1.1]
  · simpa [mul_assoc] using Finset.sum_le_sum (s := .univ) fun a _ => (j a).5

end Carries

variable {S} in
theorem Side.const (s : S.Side σ ξ t c) {Z : L.Sub ι} (z : S.Small σ (c * S.h / S.θ) Z) (o : On S.F.sitesᶜ Z) (o' : ∀ x, On S.F.sitesᶜ (σ x Z)) :
    S.Carries σ ξ t ((Nat.card ι + 1) * c) (Nat.card ι * S.ε) (Z ⊔ (S.K ξ S.θ).pow ι) (σ · Z) := by
  have thick := S.scales.thick; have long := S.scales.long; have := S.F.width_pos; have := S.scales.ε_pos
  have k := (s.small _ ⟨thick.le, le_rfl⟩).pow ι
  have wide : mass (strip ξ S.ℓ S.θ) ≤ S.F.width := by simpa using S.scales.wide_strip
  have cork : (1 - rk (S.K ξ S.θ)) * (c * S.h / S.θ) = c * S.m := by rw [S.F.corank_kernel_eq_mass_div_width (by profile) wide, mass_strip long.le, m]; field_simp
  have pos := sub_nonneg.2 (rk_le_one (S.K ξ S.θ))
  have exact {x y Z} (r : Q.Regular x) (o : On S.F.sitesᶜ Z) : Q.loss x S.δ Z ((S.K y S.θ).pow ι) = 0 := by
    rw [loss, r.reductionRankModulo_eq S.pos, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Lax.map_pow, ← Motives.redAt_inf_pow (S.F.indep_K o _)]; simp
  refine ⟨⟨P.sup z.1 k.1, Bdl.sup z.2 k.2, ?_, ?_⟩, le_sup_right, o', fun x => ?_, ?_⟩
  · have b := (s.small _ ⟨thick.le, le_rfl⟩).2
    have := k.3
    rw [ht_sup_pow z.2 b (S.F.indep_K o _)]; rw [ht_pow b] at this
    linarith [mul_le_mul_of_nonneg_left z.3 pos, mul_nonneg S.nonneg (mul_nonneg (rk_nonneg Z) (ht_nonneg b))]
  · refine (S.mono (g := fun x => (1 - rk (S.K ξ S.θ)) * Q.reductionRankModulo x S.δ Z (σ x Z) + Q.reductionRankModulo x S.δ ((S.K ξ S.θ).pow ι) (σ x ((S.K ξ S.θ).pow ι))) fun x r => ?_).trans ?_
    · rw [(σ x).map_sup z.1 k.1, ← Q.reductionRankModulo_sup_pow x _ o (o' x) (S.F.on_K _)]
      have h := exact (y := ξ) r (o' x)
      generalize (S.K ξ S.θ).pow ι = K, σ x Z = Z' at h ⊢; generalize σ x K = K'
      linear_combination Q.reductionRankModulo_triangle x S.δ (Z ⊔ K) (Z' ⊔ K) (Z' ⊔ K') + Q.reductionRankModulo_sup_le x S.δ Z' K (Z' ⊔ K') + h +
        Q.reductionRankModulo_of_le x S.δ (le_sup_left (a := Z') (b := K')) + Q.reductionRankModulo_mono x S.δ (le_refl K) (le_sup_right (a := Z') (b := K'))
    · expand_mean; linarith [mul_le_mul_of_nonneg_left z.4 pos, k.4]
  · rw [jets, Factor.sup_K_jets, S.F.jets_off_bot (by profile) (by rw [mass_strip long.le]; positivity) wide o, (σ x).rk_eq z.1]
    exact le_add_of_nonneg_right (by positivity)
  · refine (S.mono (g := fun _ => Nat.card ι * S.ε * S.m) fun x r => ?_).trans (by simp)
    obtain ⟨y, n, -, cross, min, move⟩ := s.moves x
    grw [S.near_le r n cross min s.nonneg _ (σ x Z), (σ x).map_sup z.1 k.1, (σ x).map_pow (s.mem _), move _ thick.le]
    simpa [loss, exc] using (exact (y := y) r (o' x)).le

variable (σ ξ c e J A B) in
structure Series : Prop where
  second : S.Carries (fun _ => .id P) ξ (fun x => ξ + x.1.frob) c e J A
  first : S.Carries σ ξ (fun _ => ξ) c e J B

variable (σ c) in
structure Moves : Prop where
  mem (φ) : P (S.F.K φ)
  eq (x : _) (φ) : σ x (S.F.K φ) = Θ.tr x.1.frob (S.F.K φ)
  small : ∀ ξ : Posn, ξ.1 ∈ Icc 0 1 → ∀ τ ∈ Icc 0 S.θ, S.Small (frob Θ) (c * S.m) (S.K ξ τ)

variable {S}

theorem Moves.first (s : S.Moves σ c) (m : ξ.1 ∈ Icc 0 1) : S.Side σ ξ (fun _ => ξ) c :=
  ⟨m.1, fun x => ⟨ξ + x.1.frob, -1, by simp, by simp, by simp [(log_prime_pos _).le], fun τ p => by rw [s.eq, S.F.tr_K (profile_strip p), shift_strip]⟩,
    fun _ => s.mem _, fun τ p => (s.small ξ m τ p).congr (s.mem _) (s.eq · _)⟩

theorem Moves.second (s : S.Moves σ c) (m : ξ.1 ∈ Icc 0 1) : S.Side (fun _ => .id P) ξ (fun x => ξ + x.1.frob) c :=
  ⟨m.1, fun x => ⟨ξ, 1, by simp, by simp, by simp [(log_prime_pos _).le], by simp⟩, fun _ => s.mem _, fun τ p => ((s.first m).small τ p).id⟩

theorem Series.lenIn (j : S.Series σ ξ c e J A B) (s : S.Moves σ c) (m : ξ.1 ∈ Icc 0 1) (f : Mat ι κ) {t : κ → ℝ} (p : ∀ k, t k ∈ Icc 0 (S.θ - S.h)) :
    S.w (fun x => |lenIn Q x t f (A x) - lenIn Q x t f (B x)|) ≤ 6 * S.θ * (2 * e + (Nat.card ι + Nat.card κ + 1) * (9 * S.ε + (28 * S.N + 2) * c)) := by
  have := S.scales.thick
  have q k : t k / exp ξ.1 ∈ Icc 0 (S.θ - S.h) := ⟨div_nonneg (p k).1 (exp_nonneg _), (div_le_self (p k).1 (one_le_exp m.1)).trans (p k).2⟩
  have h := add_le_add (j.second.length (s.second m) f q) (j.first.length (s.first m) f q)
  simp only [div_mul_cancel₀ _ (exp_ne_zero ξ.1)] at h
  replace h := mul_le_mul_of_nonneg_left h (show 0 ≤ S.θ * 3 by positivity)
  rw [← Weight.map_add, ← Weight.const_mul] at h
  refine ((S.w.mono (fun x => ?_) (by fun_prop) (by fun_prop)).trans h).trans_eq (by ring)
  grw [← abs_sub, ← show exp ξ.1 ≤ 3 by grw [m.2, exp_one_lt_three]]
  rw [add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos (a := S.θ * exp ξ.1) (by positivity), mul_div_cancel₀ _ (by positivity)]

end RankTwoForms.Square.Mirror.Setting
