import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.BlurComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {slack : ℝ}

theorem exists_tuple {α : Type} {G : Finset α} {J : ℕ} (l : G.card ≤ J) (a : α) : ∃ f : Fin J → α, (∀ g ∈ G, ∃ k, f k = g) ∧ ∀ k, f k = a ∨ f k ∈ G := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := G) (β := Fin J) (by simpa)
  refine ⟨Function.extend e (↑) fun _ => a, fun g m => ⟨_, e.injective.extend_apply _ _ ⟨g, m⟩⟩, fun k => ?_⟩
  obtain ⟨g, rfl⟩ | no := em (∃ g, e g = k)
  exacts [.inr (by rw [e.injective.extend_apply]; exact g.2), .inl (Function.extend_apply' _ _ _ no)]

theorem exists_heights {N : ℕ} {b : Numbers} {𝓛 : Finset ℚ} (pos : 0 < N) (sub : ↑𝓛 ⊆ Icc (1 / 16 : ℚ) N) (lo : b.T ≤ 1 / 16) (hi : N + 1 ≤ b.K) :
    ∃ B : Heights N b, ∀ x ∈ 𝓛, ((x : ℝ), (x : ℝ)) ∈ B.𝓑 := by
  classical
  refine ⟨⟨(𝓛 ∪ (Finset.Icc 1 N).image Nat.cast).image fun x : ℚ => (x, x), pos,
    fun t m => Finset.mem_image.2 ⟨t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ m), rfl⟩, Finset.forall_mem_image.2 fun x m => ?_⟩,
    fun _ m => Finset.mem_image_of_mem _ (Finset.mem_union_left _ m)⟩
  have k : x ∈ Icc (1 / 16 : ℚ) N := (Finset.mem_union.1 m).elim (sub ·) fun m => by
    obtain ⟨t, i, rfl⟩ := Finset.mem_image.1 m
    exact ⟨le_trans (by norm_num) (Nat.one_le_cast.2 (Finset.mem_Icc.1 i).1), Nat.cast_le.2 (Finset.mem_Icc.1 i).2⟩
  have := k.imp (Rat.cast_le (K := ℝ)).2 (Rat.cast_le (K := ℝ)).2
  push_cast at this
  exact ⟨rfl, lo.trans this.1, by linarith only [this.2, lo, hi]⟩

set_option maxHeartbeats 1600000 in
theorem Data.Reads.isStableModuleTest_slowFactor (reads : D.Reads slack) : (D.factor slack).HasStableTests (D.slowFactor slack) (D.turn '' D.labels) := by
  classical
  let := D.hosts.consts
  obtain ⟨N, K, C, N0, wide, reads⟩ := reads
  obtain ⟨C', links⟩ := D.exists_links N0 wide
  obtain ⟨s, links, ⟨s0, s₁⟩, -, s₂⟩ := (links.and ((eventually_mul 1 one_pos).and (eventually_mul (Summit.Transport.cost d 1) one_pos))).exists
  have d0 := d.cast_nonneg (α := ℝ); have K0 := K.cast_nonneg (α := ℝ)
  obtain ⟨K₁, covers, lo, hi⟩ := ((exists_presented X (K := K + d + 4) (by positivity)).and
    ((eventually_ge_atTop (K + d + 4 : ℝ)).and (eventually_ge_atTop ((d + 2) * (K + d + 4 + 8) : ℝ)))).exists
  obtain ⟨k, pair, large⟩ := (tendsto_natCast_atTop_atTop.eventually ((D.exists_pair (K := K₁) (by linarith only [lo, d0, K0])).and (eventually_ge_atTop K₁))).exists
  have k1 : (1 : ℝ) ≤ k := by linarith only [lo, large, d0, K0]
  have k0 := one_pos.trans_le k1
  refine ⟨k, mod_cast k0, _, div_pos s0 (Summit.Transport.cost_twist_constant_pos d 1), fun m a α α0 => ?_⟩
  obtain ⟨B, B0, reads⟩ := reads m a
  obtain ⟨ε, ε0, small⟩ := (eventually_mul (B * (2 * (C * C') + 1)) (half_pos α0)).exists
  obtain ⟨δ₀, mem, u, u0, ε₀, ε₀0, reads⟩ := reads ε ε0
  refine ⟨ε₀, ε₀0, fun β near => ?_⟩
  obtain ⟨cell, near, reads⟩ := reads β near
  obtain ⟨x, x0, links⟩ := links near u0 ε0 mem ε0
  obtain ⟨ξ, ξ0, reads⟩ := reads x x0
  obtain ⟨T, l, 𝓣, J, δ, ⟨δ0, δT⟩, low, short, one, rows, links⟩ := links ξ ξ0
  have half : (T : ℝ) ≤ 1 / 2 := by linarith only [short]
  obtain ⟨κ, reads, plan⟩ := (reads.and D.exists_polarisationData).exists
  have T0 := δ0.trans_le δT
  have inside {t} (m : t ∈ 𝓣) : (t - T : ℝ) ∈ Icc 0 K₁ := by constructor <;> linarith only [rows t m, T0, lo, d0]
  refine ⟨J, 𝓣.image fun t => (t - T) / k, Finset.forall_mem_image.2 fun t m => by
    push_cast; exact ⟨div_nonneg (inside m).1 k0.le, (div_le_one k0).2 ((inside m).2.trans large)⟩, δ, δ0, ?_⟩
  filter_upwards [reads, plan, links] with j reads plan links
  obtain ⟨r, reads, plan⟩ := (reads.and plan).exists
  filter_upwards [reads, D.eventually_wide] with H reads degrees Q h Z₀ big major stable eQ am isLarge bound least
  filter_upwards [reads big major (forall_mem_image.1 stable) am isLarge bound, plan degrees big am bound.1 least.1] with y ⟨Δ, Δ0, reads⟩ ⟨p₀, e₁, e₂, e₃, e₄, e₅⟩
  refine ⟨Δ, Δ0, fun Z base more => ?_⟩
  obtain ⟨p, spec⟩ : ∃ p : PolarisationData D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = y • h ∧ p.Z = Z :=
    ⟨{ p₀ with Z, base := base.1, le := ⟨p₀.le.1, p₀.le.2.trans (add_le_add le_rfl (e₅ ▸ more))⟩ }, e₁, e₂, e₃, e₄, rfl⟩
  have read := reads base p spec
  obtain ⟨rfl, -, -, eh, rfl⟩ := spec
  obtain rfl : Q = p.Q := Subtype.ext eQ
  rw [← eh]
  intro I S good z ez tiny ω lim
  obtain ⟨ω', lim, pair⟩ := pair s0 lim
  obtain ⟨η, reads, η0, ηT⟩ := ((read S good z ez).and (Ioc_mem_nhdsGT T0)).exists
  obtain ⟨b, eK, eT, eη, es, covers⟩ := covers s lim ⟨T0, by linarith only [half]⟩ η0
  obtain ⟨U, V, Φ, tolerates, reads⟩ := reads b eK (eT ▸ low) eη (by linarith only [es, s₁]) (es ▸ s₂)
  have third : Tendsto (3⁻¹ * · : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (inv_pos.2 three_pos) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [third.eventually (links _ base.1 b eK eT (eη ▸ ηT) es 1 Φ tolerates), Ioc_mem_nhdsGT one_pos] with θ ⟨𝓛, heights, G, card, keys, links⟩ θ₀
  obtain ⟨𝓑, has⟩ := exists_heights (b := b) N0 heights (eT ▸ short) (by linarith only [eK, d0, show (N + 3 : ℝ) ≤ K from mod_cast wide])
  have θ0 : 0 < 3⁻¹ * θ := by linarith only [θ₀.1]
  obtain ⟨g, onto, among⟩ := exists_tuple card (1, 1, 1)
  replace keys (o) : (g o).1 ∈ 𝓣 ∧ (g o).2.1 ∈ 𝓣 ∧ ∀ᶠ i in late, IsKey X p.Q p.Z (3⁻¹ * θ) ((g o).2.1 - (g o).1) (D.hosts.hom ((g o).2.2 i)) :=
    (among o).elim (fun e => e ▸ ⟨one, one, .of_forall fun _ => (map_one D.hosts.hom).symm ▸ IsKey.one (D.hosts.holds.nonneg _) θ0.le (sub_self _).ge⟩) (keys _)
  have := S.countable
  suffices main : ∀ᶠ i in late, ∀ᶠ v in S.l, 2 ≤ S.N v → Summit.Transport.AreSmall X.self (S.𝒵 v) (δ • S.N v • p.Z) → letI Z := (k : ℝ) • S.N v • p.Z
      Decide (fun e => (D.factor slack).near (e • Z.1)) ((k : ℝ) • (p.Q + p.h + S.N v • p.Z)) ((k : ℝ) • p.Q) Z (S.𝒵 v) (S.t v) δ θ α ω (𝓣.image fun t => (t - T) / k)
        (fun o => (((g o).1 - T) / k, ((g o).2.1 - T) / k)) (fun o => D.hosts.hom ((g o).2.2 i)) (s / Summit.Transport.cost d 1) by
    obtain ⟨i, main, key⟩ := (main.and (eventually_all.2 (keys · |>.2.2))).exists
    refine ⟨_, _, fun o => ⟨Finset.mk_mem_product (Finset.mem_image_of_mem _ (keys o).1) (Finset.mem_image_of_mem _ (keys o).2.1), ⟨_, rfl⟩, ?_⟩,
      tiny.mp ((S.top.eventually_ge_atTop 2).mp main)⟩
    obtain ⟨M, M0, ratio⟩ := ((eventually_ge_atTop 0).and ((key o).eventually p.cQ p.cZ θ0)).exists
    have cv := (p.cQ.add (cvx p.ample)).add (p.cZ.smul M0)
    obtain ⟨e, σ, q, ratio⟩ := ratio ((k : ℝ) • (p.Q + p.h + M • p.Z)) ((cv.smul (sub_nonneg.2 k1)).add (cvx p.ample)).congr
    refine ⟨M, e, σ, q, ratio.1, ((Cvx.of ratio.2).add ((cv.smul k0.le).smul (mul_pos two_pos θ0).le)).congr (b := θ • _ - e), ratio.3,
      X.self.sec_le (le_of_eq ?_) ratio.4, by linarith only [ratio.5, θ0], ratio.6.trans (by linarith only [θ0])⟩
    rw [smul_smul]; congr 3; push_cast; field_simp; ring
  refine eventually_term fun term v same top => ?_
  by_contra! bad
  simp only [Decide, not_forall, not_le] at bad
  choose two tiny Y E R sites taken apart fine alike respects far using bad
  obtain ⟨J', L', off, new, moves⟩ := exists_sites
  have cZ (q) := p.cZ.smul (zero_le_two.trans (two q))
  choose Y' M R' deep alike letters using fun q => pair (𝓣 := (fun t : ℚ => t - b.T) '' 𝓣) (𝓢 := ((↑) : ℚ → ℝ) '' 𝓣.image fun t => (t - T) / k) big
    (ample_of p.ample one_pos (p.cQ.add (cZ q)).congr _) p.cQ
    ⟨cZ q, smul_nonneg (zero_le_two.trans (two q)) (Data.nonneg base.1)⟩ (cvx p.ample).congr
    (forall_mem_image.2 fun t m => ⟨eT ▸ inside m, _, Finset.mem_image_of_mem _ m, by simp [eT]⟩) (apart q) new (fine q) (alike q)
  let scales : Scales := ⟨(S.N <| v ·), two, fun i => S.top.comp (top i)⟩
  let W : Covering p scales b T 1 𝓣 δ := ⟨eT.symm, eT ▸ half, by linarith only [eK, K0, d0], Y', fun _ q => z (v q), fun _ q => by
      obtain ⟨pos, o, e, dom⟩ := tiny q _ ((ez _).ge rfl)
      exact ⟨pos, In.mono (Subtype.ext e ▸ dom) (cZ q) (eT ▸ δT)⟩, M, R',
    fun q => (covers ((p.geometry scales (eT ▸ half)).degrees q) (R' q) (b.step_spec d).1 fun j => by rw [range_const, ← ez]; exact (deep q j).1).some,
    fun t m => ⟨eT ▸ (rows t m).1, by linarith only [rows t m, eK, d0]⟩, J', off, fun q =>
      have sub : Icc 0 b.K ⊆ Icc 0 K₁ := Icc_subset_Icc_right (eK.trans_le lo)
      ⟨fun t m _ x => (alike q).graph t m _ (sub x), fun t m _ x _ y => (alike q).base t m _ (sub x) _ (sub y)⟩, l⟩
  have kept : ∀ o ∈ G, (W.setting 𝓑 U V).Keeps (3⁻¹ * θ) o.1 o.2.1 fun i => D.hosts.hom (QuaternionForms.move sharing (o.2.2 i)) := fun _ m => by
    obtain ⟨o, rfl⟩ := onto _ m
    refine (W.isRun 𝓑 U V).keeps θ0 (keys o).1 (keys o).2.1 ((keys o).2.2.mono fun _ => (isKey_move D).2) (same.mono fun q e t m => ?_)
    have := letters q (θ := 3⁻¹ * θ) (f := (g o).2.2 (term q.1.1)) (by rwa [mul_inv_cancel_left₀ three_ne_zero]) _ ⟨_, (keys o).1, rfl⟩ _ ⟨_, (keys o).2.1, rfl⟩
      (fun t m => by simpa only [mul_inv_cancel_left₀ (three_ne_zero' ℝ), eT, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast] using respects q o t m) t ⟨m.1, m.2.trans (eK.trans_le lo)⟩
    rwa [e, moves, ← Summit.Transport.hom_move] at this
  replace reads := reads 𝓑 W v E top fun q => ⟨rfl, fun _ => rfl, fun j o m => (deep q j).2 o (m.mono ((p.cQ.add (cvx p.ample)).add (cZ q)) (by rwa [Numbers.range, eK]))⟩
  obtain ⟨γ, w, lim, weighs⟩ := reads ⟨k, k1, _, fun j q => ⟨(fine q j).1.thick, (fine q j).2.1⟩⟩
  have near := links (W.isRun 𝓑 U V) γ rfl rfl kept fun a t m => weighs a t m.1 (has · <| m.2 ·)
  have := ge_of_tendsto ((lim true).sub (lim false)).abs (.of_forall (far · |>.le))
  rw [← mul_sub, abs_mul, abs_of_pos B0] at this
  linarith only [this, mul_le_mul_of_nonneg_left near B0.le, small, α0]

end FormsAsCovers.Summit.Robustness.Whole
