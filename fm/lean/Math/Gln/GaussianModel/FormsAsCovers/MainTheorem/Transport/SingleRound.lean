import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafDescent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Defs
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.CodePigeonhole

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g : Deg H} {c x K ε : ℝ} {E : Y.Cx H}

theorem thin_le_thinAt (n : h ∈ (Y.all.rich H).nef) (m : g ∈ (Y.all.rich H).nef) (l : x • h - g ∈ (Y.all.rich H).nef) (q : x ≤ 1) :
    thin (injective Y H) h g E ≤ (1 + cost d 1) * thinAt h x E := by
  obtain ⟨z, mem, u⟩ := Y.exists_central (U := (x • h - g : Deg H).1) (by exact l)
  have i : Y.all.of (x • h - g) z ∈ injective Y H := ⟨_, _, mem, u, rfl⟩
  exact thin_mono n (.of_le n (Dom.of_nef l (by rwa [sub_sub_cancel])) q) (Tests.Filtration.of_mem ..)
    (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (add_sub_cancel ..) E

theorem pow_mem_injective {s} (m : s ∈ injective Y H) : ∀ n : ℕ, s ^ n ∈ injective Y H
  | 0 => ⟨0, 1, Y.all.one le_rfl, isUnit_one, Tests.Filtration.of_one.trans (pow_zero s).symm⟩
  | n + 1 => pow_succ s n ▸ mul_mem_injective (pow_mem_injective m n) m

variable (X) in
def OnFibres (t : Test H) (D : Set (P → ℝ)) (h f : Deg H) (c : ℝ) (n : ℕ) (B : ℝ) (e : ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ) : Prop :=
  ∀ Y : X.Over, ∃ (σ : Stability (Y.Cx H)) (L : (Y.all.axes H).Line), Rounds h 1 c σ ∧ L.deg = f ∧
    (HasSlopes t h L B ∨ L.x.1 ∈ injective Y H ∧ AtPoint t D h σ L n fun E => B * size h E + e E)

variable (X) in
def HasRound (c K ε : ℝ) (C T n e C' : ℕ) : Prop := ∀ ⦃H : (convex P).Convex⦄, X.IsBig H → ∀ ℓ ≥ (2 : ℕ), ∀ ⦃w : ℝ⦄ ⦃h f Z : Deg H⦄ ⦃M : ℕ⦄, Polar X n e w h (M • f) Z →
  0 < M → M ≤ 2 ^ ℓ ^ e → K * w ≤ (2 ^ ℓ)⁻¹ → IsAmple (X.self.all.rich H) h → IsConvex f.1 → IsConvex (h - C • f).1 → Dom (X.self.all.rich H) (K⁻¹ • h) Z →
  ∀ ⦃q : ℕ⦄, ∀ x ∈ Set.Ioc (0 : ℝ) 1, 2 ^ ℓ ^ C' ≤ x * q → ∀ ⦃h'⦄, h' = h + q • M • f →
  ∀ ⦃t : Test H⦄ ⦃D⦄ ⦃ι : Type⦄ [Fintype ι] ⦃b θ : ι → ℝ⦄ ⦃a B : ℝ⦄, AreSmall X.self D (c⁻¹ • h) → Weighs b θ (1 / 4) → 0 ≤ a → 0 ≤ B →
    Bounded X t D h (fun _ E => a * size h E + gauges h b θ E) → OnFibres X t D h f c (2 ^ ℓ ^ C') B (fun _ => gauges h b (2 * θ ·)) →
    Bounded X t D (K • h') fun _ E => (swell d c * B + ε * a) * (size h' E + C * along h' Z E + T * thinAt h' (2 ^ ℓ)⁻¹ E + ℓ ^ C' * gauge h' x E) +
      ℓ ^ C' * gauges h' b (4 * θ ·) E

set_option maxHeartbeats 800000 in
theorem exists_round (d : ℕ) (c1 : 1 ≤ c) (K1 : 1 ≤ K) (ε0 : 0 < ε) : ∃ η > 0, ∀ δ > 0, ∀ᶠ C : ℕ in atTop, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄,
    HasRoofs X K η δ → ∃ T, ∀ n e, ∀ᶠ C' : ℕ in atTop, HasRound X c K ε C T n e C' := by
  obtain ⟨C₀, C0, main⟩ := ((eventually_gt_atTop 0).and (eventually_descends d c1 ε0)).exists
  have big (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have κ0 := cost_twist_constant_pos d 1
  refine ⟨(C₀ : ℝ)⁻¹, by positivity, fun δ δ0 => ?_⟩
  filter_upwards [eventually_ge_atTop C₀, big δ⁻¹] with C h₀ h₁ P _ X ⟨T, T0, roofs⟩
  refine ⟨T, fun n e => ?_⟩
  obtain ⟨C₁, C1, roofs⟩ := roofs n e
  obtain ⟨A, A0, A1⟩ := ((eventually_ge_atTop (C₀ + 1)).and (big (C₀ * ((1 + cost d 1) * (2 * K))))).exists
  obtain ⟨C₂, poly⟩ : Rate.Match.Poly fun ℓ => A * (ℓ ^ C₁ + ℓ ^ e + 1) := by fun_prop
  filter_upwards [eventually_ge_atTop C₂] with C' h₃
  intro H isBig ℓ two w h f Z M polar M0 M1 narrow ample nef slight dom q x ⟨x0, x1⟩ long h' hh t D ι _ b θ a B small wt a0 B0 next fib Y E fine
  replace poly := (poly ℓ two).trans (Nat.pow_le_pow_right (by omega) h₃)
  have twists : 2 ^ ℓ ^ C₁ * M ≤ 2 ^ (ℓ ^ C₁ + ℓ ^ e) := by grw [M1, pow_add]
  dsimp only at poly
  generalize ℓ ^ C₁ + ℓ ^ e = J at poly twists
  have all : 2 * (C₀ * (J + 1) * 2 ^ J) ≤ 2 ^ ℓ ^ C' := by
    grw [← poly, ← A0, (Nat.lt_two_pow_self (n := C₀ * (J + 1))).le] <;> first | omega | exact le_of_eq (by ring)
  have fewer : C₀ * 2 ^ J ≤ C₀ * (J + 1) * 2 ^ J := by gcongr; exact Nat.le_mul_of_pos_right _ J.succ_pos
  have hq : 2 ^ ℓ ^ C' ≤ q := mod_cast long.trans (mul_le_of_le_one_left q.cast_nonneg x1)
  have many {y : ℕ} {s : ℝ} (l : y ≤ s * q) (p : 0 ≤ s) : s • (h' - h) - y • f ∈ (Y.all.rich H).nef := by
    convert (Y.all.rich H).nef.smul_mem (sub_nonneg.2 (l.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 M0)))) (x := f) nef using 1
    rw [hh]; module
  have g0 : 0 ≤ gauge h' x E := gauge_nonneg x0.le
  have p₁ := size_nonneg h' E
  have p₂ : 0 ≤ along h' Z E := loss_nonneg ..
  have p₃ : 0 ≤ thinAt h' (2 ^ ℓ)⁻¹ E := thin_nonneg ..
  have p : 0 ≤ C * along h' Z E ∧ 0 ≤ T * thinAt h' (2 ^ ℓ)⁻¹ E ∧ 0 ≤ ℓ ^ C' * gauge h' x E := by and_intros <;> positivity
  refine le_of_forall_pos_le_add fun r r0 => ?_
  obtain ⟨s, s0, lt⟩ := exists_pos_mul_lt r0 (swell d c * B + ε * a)
  obtain ⟨m, hm⟩ : ∃ m, m = size h' E + C * along h' Z E + T * thinAt h' (2 ^ ℓ)⁻¹ E + ℓ ^ C' * gauge h' x E + s := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have roof := roofs isBig ℓ two polar narrow ample (dom.mono (by rw [add_sub_cancel_left]; exact nsmul_mem (by exact nef) M)) q
    (by nlinarith only [twists, all, fewer, hq, M0, Nat.le_mul_of_pos_left (2 ^ J) C0]) (Y := Y) (D := D) (E := E)
  rw [← hh] at roof
  obtain ⟨Y', F, fine', chi, same, thin', k, hk, O, u, roof⟩ := roof fine m m0 (by linarith only [hm, p, s0])
    (by rw [le_div_iff₀' (by positivity)]; linarith only [hm, p, p₁, s0]) (by rw [← inv_mul_le_iff₀ δ0]; grw [h₁]; linarith only [hm, p, p₁, s0])
    fun Z m => (small Z m).1
  obtain ⟨σ, L, rounds, rfl, either⟩ := fib Y'
  have steps : Steps Y' h h' L.deg C₀ J := ⟨ample, nef, by
    obtain ⟨j, rfl⟩ := h₀.dest
    convert add_mem (show h - (C₀ + j) • L.deg ∈ (Y'.all.rich H).nef from slight) (nsmul_mem (show L.deg ∈ (Y'.all.rich H).nef from nef) j) using 1; module,
    one_smul ℝ (h' - h) ▸ many (by rw [one_mul]; norm_cast; omega) zero_le_one⟩
  have cost' : C₀ * ((1 + cost d 1) * (2 * K)) * (J + 1) ≤ ℓ ^ C' := by grw [A1]; exact mod_cast poly
  have bound := main (u := u) rounds small steps wt.mono a0 B0 m0 next fine' (by linarith only [same, hm, p, s0])
    (by rwa [smul_smul, inv_mul_eq_div] at roof) (by grw [hk, twists]) <| either.imp_right fun ⟨inj, point⟩ =>
      ⟨fun _ _ i j l k le => point i j l k (by omega), fun y le => by
        have n : h' ∈ (Y'.all.rich H).nef := by simpa using steps.new.nef
        have l : (x / 2) • h' - y • L.deg ∈ (Y'.all.rich H).nef := by
          have : 2 * y ≤ 2 ^ ℓ ^ C' := by omega
          rify at this
          convert (Y'.all.rich H).nef.add_mem (many (y := y) (s := x / 2) (by linarith only [this, long]) (by positivity))
            ((Y'.all.rich H).nef.smul_mem (half_pos x0).le steps.ample.nef) using 1
          module
        grw [loss_le_thin (pow_mem_injective inj y) (SetLike.pow_mem_graded y L.x_mem), thin_le_thinAt n (nsmul_mem steps.nef y) l (by linarith only [x1]),
          thin' x ⟨x0, x1⟩, le_div_iff₀ (by positivity)]
        change _ * (_ * (_ * gauge h' x E)) * _ ≤ _
        linarith only [mul_le_mul_of_nonneg_right cost' g0, hm, p, p₁, s0]⟩
  have wt' := wt.mul (x := 1) four_pos (by norm_num)
  have g : gauges h' b (2 * θ ·) F ≤ 2 * K * gauges h' b (4 * θ ·) E := gauges_le (wt.mul two_pos le_rfl) fun i => by
    have l := thin' (4 * θ i) ⟨wt'.pos i, wt'.le i⟩
    rw [show 4 * θ i / 2 = 2 * θ i by ring] at l
    rw [gauge, gauge, same]
    nlinarith only [l, K1, mul_nonneg (wt.pos i).le p₁, show 0 ≤ thinAt h' (4 * θ i) E from thin_nonneg ..]
  have g1 : 0 ≤ gauges h' b (4 * θ ·) E := wt'.gauges_nonneg
  grw [value, ← funext chi, ← value, bound, g]
  dsimp only
  rw [hm]
  linarith only [lt, mul_le_mul_of_nonneg_right cost' g1, show 0 ≤ C₀ * cost d 1 * K * (J + 1) * gauges h' b (4 * θ ·) E by positivity]

end FormsAsCovers.Summit.Transport
