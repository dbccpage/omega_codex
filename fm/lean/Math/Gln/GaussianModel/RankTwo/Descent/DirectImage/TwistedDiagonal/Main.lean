import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.ModuleRelations
import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.Section
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Image Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {T₀ R : Set Site} {𝒜 : Finset (Ω.Sub Unit)} {t : Finset (Sys Ω)} {τ a' ε c θ β d μ x : ℝ}

theorem exists_hasRels (d0 : 0 ≤ d) (p : 0 < β) (l : β ≤ 1) : ∃ η > 0, ∀ X : Sys Ω, X.Over S.const ⊤ → (∀ z ≥ 1, ∀ i, (S.height i).tilt X z ≤ η * z) →
    ∀ (k : Lin) [Tensor k] (f : SitedFieldEmbedding S.const.lin k) (Y : Presented k S), Y.HasDegree f d → HasRels f Y d β η X := by
  obtain ⟨x, x0, rfl⟩ : ∃ x > 0, 20 * x = β := ⟨β / 20, by positivity, by ring⟩
  obtain ⟨η, η0, h⟩ := exists_embeds x0 (lt_add_of_pos_right 1 x0)
  refine ⟨η, η0, fun X o tilt k _ f Y deg z V N A z1 ⟨a, B, la, box, e⟩ n oA s => ?_⟩
  obtain ⟨t, ε, ε0, pad⟩ := S.variety.eventually_pads.1 (h S.variety (by linarith) le_rfl la box o (tilt z z1))
  obtain ⟨i, κ, q, err, corank⟩ := deg ((1 + x) * z) (by nlinarith) t _ (lt_min ε0 x0)
  replace pad := pad _ κ ⟨q.box.imp fun _ b => ⟨b.1.mono (min_le_left ..) (min_le_left ..), b.2⟩, q.pos, fun p m o l => (q.hull p m o l).trans (min_le_left ..)⟩
  rw [e, s] at pad
  have u := Y.pos; have r := (Y.sys i).rank_nonneg
  grw [min_le_right ε x] at err corank
  rw [s, Sys.rank_sys]
  refine (rels_base corank err).embeds pad (Y.off i).1 (Y.off i).2 n oA (by positivity) p.le ?_ ?_ <;> rw [← Sys.rank_sys, ← Shape.sys]
  · have a : ((1 + x) * z + d) ^ 2 ≤ ((1 + x) * (z + d)) ^ 2 := by gcongr; nlinarith only [x0, d0]
    have b : 1 ≤ (z + d) ^ 2 := one_le_pow₀ (by linarith)
    have c : (1 + x) ^ 2 + x ≤ (1 + 20 * x) * (1 - 2 * x) := by nlinarith only [x0, l]
    linear_combination Y.unit * (Y.sys i).rank * (a + x * b + (z + d) ^ 2 * c)
  · gcongr; nlinarith only [x0, l]

theorem exists_absorbs (e : 0 < ε) : ∃ η > 0, ∀ r > 0, ∀ X : Sys Ω, X.Over S.const ⊤ → (∀ i, (S.height i).tilt X r ≤ η * r) →
    ∀ᶠ p in S.variety.pads r, (p.1 * X).hull S.const (2 * (r ^ 2 * p.2)) ≤ (1 + ε) * (r ^ 2 * p.2) := by
  obtain ⟨η, η0, h⟩ := exists_hull_box (half_pos e) one_pos zero_le_two
  refine ⟨η, η0, fun r r0 X o tilt => ?_⟩
  have even (i) := (S.height i).even_one (mul_pos η0 r0).le η0.le
  have q := (abs_le.1 (h S.variety (a := 0) (B := 1) r0 (by simpa using r0.le) ⟨fun _ => .one, even, fun _ => even _⟩ o tilt)).2
  simp only [Pi.one_apply, Pi.zero_apply, add_zero, one_mul, Fin.prod_const, one_pow] at q
  filter_upwards [(S.variety.tendsto_pads r o (by positivity : 0 ≤ 2 * r ^ 2)).eventually_le_const (u := (1 + ε) * r ^ 2)
    (by linarith [min_le_left (r ^ 2) (2 * r ^ 2), mul_pos e (pow_pos r0 2)]), S.variety.pads_over r] with p a b
  rwa [div_le_iff₀ b.2, mul_assoc, mul_assoc] at a

variable {S}

theorem exists_data (O : Base S T₀ t τ ε) {K X} (s : T₀.Countable) (o : ∀ B ∈ 𝒜, On T₀ B) (e : 0 < ε) (k : On O.T K) (j : 0 < exc O.N K) (μ0 : 0 < μ) (x0 : 0 < x)
    (x1 : 20 * x ≤ 1) (oX : Sys.Over X S.const ⊤) (flat : (1 - x ^ 2) * μ ≤ X.hull S.const μ) (small : (X * sys O.N K).hull S.const (2 * μ) ≤ (1 + x ^ 2) * μ)
    (later : ∀ l, ∃ (O' : Base S (T₀ ∪ O.T ∪ ∅) l a' ε) (K' : _), O.Extends 𝒜 c θ K O' K' ∧ (X * sys (O.N ⊓ O'.N) K').hull S.const (2 * μ) ≤ (1 + x ^ 2) * μ) :
    ∃ D : Data S T₀ 𝒜 t τ a' ε c θ (20 * x), sys D.P D.A = X := by
  obtain ⟨T', t', d', room⟩ := exists_room (s.union O.countable)
  replace later (l) : ∃ (O' : Base S ∅ l a' ε) (K' : _), O'.T = T' ∧ O.Extends 𝒜 c θ K O' K' ∧ (X * sys (O.N ⊓ O'.N) K').hull S.const (2 * μ) ≤ (1 + x ^ 2) * μ := by
    obtain ⟨O', K', h, q⟩ := later l
    obtain ⟨g, x, l⟩ := room _ O'.countable (by simpa using O'.off)
    obtain ⟨P, B, a, b, c⟩ := exists_copy h o k x l t'
    exact ⟨P, B, a, b, c ▸ q⟩
  choose O' K' eT ext small' using later
  have all := (s.union O.countable).union t'
  obtain ⟨P, A, R, r, d, p, a, rfl⟩ := X.exists_off all
  have ⟨kp, _, ρ⟩ := Sys.over_sys.1 oX
  have kn := (Sys.over_sys.1 O.over).1
  have n := O.on_N
  have absorbs {N K} (c : S.const N) (n : On Rᶜ N) (k : On Rᶜ K) (h : (sys P A * sys N K).hull S.const (2 * μ) ≤ (1 + x ^ 2) * μ) : Absorbs S.const R μ x P A N K := by
    refine ⟨S.rich, μ0, kp, c, p, a, n, k, by rwa [Sys.hull_sys, le_div_iff₀ ρ] at flat, ?_⟩
    rw [← Sys.raw_sys_eq_unnormalisedHull, ← Sys.rank_mul_hull (by simpa using S.const.inf kp c) (by positivity), ← sys_mul p a n k, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, mul_comm]
    exact mul_le_mul_of_nonneg_right h (mul_nonneg ρ.le (exc_nonneg ..))
  obtain ⟨M, m, on⟩ : ∃ M, IsMinimiser S.const (2 * μ) (P ⊓ O.N) (A ⊔ K) M ∧ On (R ∪ O.T) M :=
    ⟨_, isMinimiser (S.const.inf kp kn) (by positivity) _, on_minimiser (by positivity) (by sites) (by sites)⟩
  obtain ⟨g, kg, og, inj, rank, span⟩ := (absorbs kn (by sites) (by sites) small).exists_section (S.rich.swaps_iff_le_exchangeable.1 S.swaps) m r O.countable n on x0 j ρ all d
  obtain ⟨G, cg, og'⟩ := Site.exists_large (eventually_on g)
  replace rank : (1 - 4 * x) * exc P A ≤ rk g := le_trans (by gcongr ?_ * _; nlinarith only [x0, x1]) rank
  have half : exc P A ≤ 2 * rk g := by nlinarith only [rank, x1, ρ]
  refine ⟨⟨O, T', R ∪ G \ (T₀ ∪ O.T ∪ T'), K, P, A, g, M, O', K', e, j, ⟨t', r.union (cg.mono Set.sdiff_subset)⟩, ⟨d', by sites⟩, eT, ext,
    ⟨by sites, by sites, by sites, by sites⟩, ⟨kp, kg, m.mem⟩, m.le.trans inf_le_right, inj, by linarith, half, fun Z c d => ?_, fun l => ?_⟩, rfl⟩
  · obtain ⟨U, ku, l, o, r, s⟩ := span Z c d
    have : 1 + 2 * x ≤ (1 + 20 * x) * (1 - 4 * x) := by nlinarith only [x0, x1]
    exact ⟨U, ku, l, o, by linear_combination exc P A * r + exc O.N K * exc P A * this + (1 + 20 * x) * exc O.N K * rank, s⟩
  have n' := (O' l).on_N; have k' := (ext l).on; have c := (Sys.over_sys.1 (O' l).over).1
  rw [eT] at n' k'
  exact ((absorbs (S.const.inf kn c) (by sites) (by sites) (small' l)).share_le m (ext l).le c (by sites) (by sites) on (by sites)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [x0, x1]) (mul_nonneg ρ.le (exc_nonneg ..)))

theorem hasFats (H : HasDiagonals S) : HasFats S := by
  intro d d0
  let β (n : ℕ) : ℝ := 1 / (n + 1)
  have β0 (n) : 0 < β n := by positivity
  have β1 (n) : β n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  choose η η0 rels using fun n => exists_hasRels S d0 (β0 n) (β1 n)
  let n (δ : ℝ) := ⌈4 * (1 + d) ^ 2 / δ⌉₊
  refine ⟨fun δ => η (n δ), fun _ _ => η0 _, fun θ θ0 => ?_⟩
  obtain ⟨x, x0, ex⟩ : ∃ x > 0, 20 * x = β (n θ) := ⟨β (n θ) / 20, by positivity, by ring⟩
  obtain ⟨r, low, r0, r1⟩ := (((Finset.Iic (n θ)).eventually_all.2 fun m _ => Ioc_mem_nhdsGT (div_pos (η0 m) (by norm_num : (0 : ℝ) < 12))).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨e, e0, absorbs⟩ := exists_absorbs S (ε := x ^ 2 / 2) (by positivity)
  obtain ⟨c, c0, H⟩ := H _ (half_pos θ0)
  obtain ⟨τ, H, τ0, τ1⟩ := ((H _ (mul_pos e0 r0)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨b, (b0 : 0 < b), H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (H (x ^ 2 / 4) (by positivity))
  refine ⟨τ, ⟨τ0, τ1⟩, min b (min c (θ / 2 * (c * τ ^ 2 / 2))), by positivity, fun a' a T₀ 𝒜 t s o ε ε0 => ?_⟩
  obtain ⟨ε', ε0', l, l'⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ε' ≤ c * τ ^ 2 / 2 / (1 + τ ^ 2) := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  classical
  obtain ⟨O, K, J, k, j, oJ, tilt, later⟩ := H ⟨a.1, a.2.trans (min_le_left ..)⟩ T₀ 𝒜 (insert 1 t) s o ε' ε0' r r0.le
  obtain ⟨⟨X, κ⟩, ⟨oX, (κ0 : 0 < κ)⟩, pad, flat, small, small'⟩ := (S.variety.pads_neBot r0).nonempty_of_mem ((S.variety.pads_over r).and ((S.variety.pads_isPad ∅ r r0).and
    (((S.variety.tendsto_pads_one r0 (sq_nonneg r)).eventually_const_le (u := (1 - x ^ 2) * r ^ 2) (by rw [min_self]; linarith [(by positivity : 0 < x ^ 2 * r ^ 2)])).and
    ((absorbs r r0 _ (Sys.over_sys.2 ⟨(Sys.over_sys.1 O.over).1, trivial, j⟩) (tilt · |>.1)).and (absorbs r r0 J oJ (tilt · |>.2))))))
  dsimp only at oX pad flat small small'
  have pos : 0 < x ^ 2 * (r ^ 2 * κ) := by positivity
  obtain ⟨D, rfl⟩ := exists_data (μ := r ^ 2 * κ) O s o ε0' k j (by positivity) x0 (ex ▸ β1 _) oX (by rwa [le_div_iff₀ κ0, mul_assoc] at flat) (by linarith)
    fun l => (later ∅ l Set.countable_empty).imp fun O' => .imp fun K' h => ⟨h.1, by
      have := h.2 X oX (2 * (r ^ 2 * κ)) (by positivity)
      rw [mul_comm _ X, mul_comm J] at this
      linarith⟩
  refine ⟨weaken D.fat (Finset.subset_insert ..) l, ?_, fun B m => D.pure m (o B m) s (by simp) (half_le_self θ0.le), fun k _ _ _ f Y sub deg δ lδ => ?_⟩
  · convert (D.nearlyGeneratesRight_of_twisted (by simp) τ0 c0 (by positivity) ((le_div_iff₀ (by positivity)).1 l') (min_le_of_right_le (min_le_right c _)) :
      (weaken D.fat (Finset.subset_insert ..) l).NearlyGeneratesRight (min b _) _) using 0
    rw [mul_div_cancel₀ _ two_ne_zero]; rfl
  have le : n δ ≤ n θ := Nat.ceil_mono (by gcongr)
  refine D.relates sub (rels _ _ oX (fun z z1 i => (tilt_box pad.box r0.le r0.le le_rfl r1 z1 i).trans ?_) k f Y deg) (by positivity)
    (by rw [ex]; dsimp only [β]; gcongr) (β1 _) d0 ?_
  · gcongr; linarith [(low _ (Finset.mem_Iic.2 le)).2]
  · rw [mul_one_div, div_le_comm₀ (by positivity) (θ0.trans_le lδ)]
    exact (Nat.le_ceil _).trans (lt_add_one _).le

end RankTwoForms.Descent.Twist
