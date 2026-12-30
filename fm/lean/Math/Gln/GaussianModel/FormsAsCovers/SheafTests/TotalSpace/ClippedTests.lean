import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.RapidDecay

namespace FormsAsCovers.Tests.Box
open Grand Grand.Limit Global FormsAsCovers.Boundary.Good NumberField Filter
open FormsAsCovers.Tube (view)

theorem exists_isTest_test_eq {P Λ ι L : Type} [PseudoMetricSpace Λ] {k m : ℕ} {Y : Space P} {A : Atlas Y k Λ ι L} (N : A.Net) {H : P → ℝ} (h : N.Bounded H m) (C : ℕ) :
    ∃ d : ℕ, ∃ E ≥ 0, ∀ {S B D c f K ε}, A.Admits S B c → Y.ConvexOn {p | 0 < B p} (-B) → N.Rapid S f →
    0 < K → N.Decays f (2 * d) (K ^ 2) → 0 < ε → D ∈ Y.Div → (∀ i p, 0 < D p → 0 < (A.patch i).e p → |f (A.point i p)| ≤ ε ^ 2) →
    ∀ᶠ T in Y.rich, T.C = C → ∀ (R a : ℝ) χ, 1 ≤ R → R • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn B) a χ →
      ∃ s, T.IsTest (T.LiesOn B) (E * R ^ d * (ε * K) * a) s ∧ ∀ M, T.LiesOn B M → T.LiesOn D M → N.test T f B χ M = s M := by
  obtain ⟨d, E, bound⟩ := N.exists_bound h C
  refine ⟨d, |E|, abs_nonneg _, fun {S B D c f K ε} admits cv rapid hK decays hε div small => ?_⟩
  have pos := pow_pos hε 2
  set g : L → ℝ := fun x => max (-ε ^ 2) (min (ε ^ 2) (f x))
  have le (x) : |g x| ≤ ε ^ 2 ∧ |g x| ≤ |f x| ∧ |f x - g x| ≤ |f x| := by grind
  have smooth : g ∈ A.smooth := fun i => have ⟨w, e⟩ := rapid.smooth i
    ⟨.mk _ ((w.lipschitz.const_min (ε ^ 2)).const_max (-ε ^ 2)), fun p q => by simp [g, e p q]⟩
  have part {g} (s : g ∈ A.smooth) (l : ∀ x, |g x| ≤ |f x|) : N.Rapid S g := ⟨s, fun x ne => rapid.support (abs_pos.1 ((abs_pos.2 ne).trans_le (l x))),
    fun d => (rapid.decays d).imp fun _ h => ⟨h.1, fun j x m => (l x).trans (h.2 j x m)⟩⟩
  have a := part smooth (le · |>.2.1)
  have b := part (sub_mem rapid.smooth smooth) (le · |>.2.2)
  have quick : N.Decays g d (ε * K) := ⟨by positivity, fun j x m => le_of_sq_le_sq (by
    rw [sq]; exact (mul_le_mul (le x).1 ((le x).2.1.trans (decays.2 j x m)) (abs_nonneg _) pos.le).trans_eq (by rw [pow_mul']; field_simp)) (by positivity)⟩
  filter_upwards [bound admits cv smooth a.support quick, N.linear h admits cv a b 1 1,
    N.vanishes admits b.smooth b.support div le_rfl fun i p x y _ ne => (ne (by have := small i p x y; rw [Pi.sub_apply]; grind)).elim]
    with T bound linear zero const R a χ one nef test
  have := test.nonneg
  refine ⟨_, (bound const R a χ one nef test).2.of_le (by grw [← le_abs_self E]), fun M on lies => ?_⟩
  have := linear a χ test M on
  rwa [one_smul, one_smul, add_sub_cancel, zero a χ test M on lies, mul_zero, add_zero, one_mul] at this

variable {n N : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  (K : Charts S c τ N) {b : ℝ} {f : ℤ → Lattices n N → ℝ} {B : S → ℝ}

theorem exists_clips (hb : 1 < b) (rapid : IsRapid b f) (small : ∀ j, K.net.Rapid (f j).support (f j)) (admits : ∀ j, ∃ a, K.atlas.Admits (f j).support B a)
    (cv : (space S).ConvexOn {p | 0 < B p} (-B)) {𝒮 : Set (S → ℝ)} (countable : 𝒮.Countable) (div : 𝒮 ⊆ (space S).Div) :
    ∀ᶠ T in (space S).rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∃ a ≥ 1, ∀ k : ℕ, ∃ C ≥ 0, ∀ j (J : ℕ), ∀ D ∈ 𝒮,
      (∀ p : S, InTube (view (c p) 1) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D p ≤ 0) →
      ∃ s, T.IsTest (T.LiesOn B) (C * a ^ j.natAbs / (b ^ J) ^ k) s ∧ ∀ M, T.LiesOn B M → T.LiesOn D M → K.net.test T (f j) B χ M = s M := by
  obtain ⟨H, m, bounded⟩ := K.net_bounded
  choose d E hE bound using exists_isTest_test_eq K.net bounded
  choose a' ha' C' hC' decays using fun i => rapid.decays K hb (d i)
  obtain ⟨a, ha, rapid⟩ := rapid
  choose C hC rapid using fun k => rapid (2 * k)
  have := NeZero.pos n
  have := countable.to_subtype
  have all (i k : ℕ) (j : ℤ) (J : ℕ) (D : 𝒮) (misses : ∀ p : S, InTube (view (c p) 1) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D.1 p ≤ 0) :=
    bound i (ε := C k * a ^ j.natAbs * (n / b ^ J) ^ k) (admits j).choose_spec cv (small j) (by have := hC' i; have := ha' i; positivity) (decays i j)
      (by have := hC k; positivity) (div D.2) fun i p pos q => by
      by_cases ne : f j (K.atlas.point i p) = 0
      · rw [ne, abs_zero]; positivity
      obtain ⟨x, -, e, r, hr, round, le⟩ := rapid k j _ ne
      have high : b ^ J ≤ n * r := le_of_not_gt fun l => pos.not_ge (misses p (zpow_neg b j ▸
        round.inTube (same_tube e.symm ((K.isChart i).stays q) ((K.isChart i).accurate q)).1 (zpow_pos (by positivity) j) (pow_pos (by positivity) J) l))
      grw [mul_pow, ← le, high]
      exact le_of_eq (by rw [div_mul_cancel_left₀ (by positivity), inv_pow]; field_simp; ring)
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ × ℤ × ℕ × 𝒮 => eventually_imp_distrib_left.2 (all x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2),
    Space.eventually_div (Space.mem_div bounded.convex)] with T all div A χ test
  obtain ⟨R, one, -, nef⟩ := T.exists_dom div
  refine ⟨a * a' T.C, one_le_mul_of_one_le_of_one_le ha (ha' _), fun k => ⟨E T.C * R ^ d T.C * C k * n ^ k * C' T.C * A, ?_,
    fun j J D m misses => (all (T.C, k, j, J, ⟨D, m⟩) misses rfl R A χ one nef test).imp fun s h => ⟨h.1.of_le (le_of_eq (by simp only [div_pow]; ring)), h.2⟩⟩⟩
  have := hE T.C; have := hC k; have := hC' T.C; have := test.nonneg
  positivity

end FormsAsCovers.Tests.Box
