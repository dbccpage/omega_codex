import Gln.GaussianModel.RankTwo.Square.ModerateSize.Pointwise.ShortStrips
import Gln.GaussianModel.RankTwo.Square.ModerateSize.JetMeans

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor}
  {ℓ ε η δ H G : ℝ} {A B : Posn → L.Sub ι} {U X : L.Sub ι}

structure Spanning (F : Q.Factor) (ℓ H G ε : ℝ) (A : Posn → L.Sub ι) (U : L.Sub ι) : Prop where
  off (t : Posn) : On F.sitesᶜ (A t)
  bdl : Bdl U
  follows : F.Follows ε U A
  drop_le : drop F (strip 0 ℓ (H + 1)) U ≤ Nat.card ι * G * ℓ
  fills : ∀ θ ∈ Icc H⁻¹ H, grk A - ε ≤ F.jets (strip 0 ℓ θ) U ⊥

structure Spanned (F : Q.Factor) (ℓ H G ε : ℝ) (A : Posn → L.Sub ι) : Prop where
  isFn : Q.IsFn ⊤ A
  out (g) : (∀ t, On F.sitesᶜ (perm g (A t))) → ∃ U, Spanning F ℓ H G ε (fun t => perm g (A t)) U

variable (F) in
theorem exists_off (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) : ∃ g, (∀ t, On F.sitesᶜ (perm g (A t))) ∧ ∀ t, On F.sitesᶜ (perm g (B t)) := by
  obtain ⟨S, s, a⟩ := a.sites; obtain ⟨T, t, b⟩ := b.sites
  exact (Site.exists_disjoint (s.union t) F.countable).imp fun g d =>
    ⟨fun t => On.mono (On.image (On.mono (a t) subset_union_left) g) d.subset_compl_left,
      fun t => On.mono (On.image (On.mono (b t) subset_union_right) g) d.subset_compl_left⟩

theorem Spanning.spanned {g} (u : Spanning F ℓ H G ε (fun t => perm g (A t)) U) (b : Bdl (F.K (strip 0 ℓ (H + 1)))) (a : Q.IsFn ⊤ A) :
    Spanned F ℓ H G ε A := by
  refine ⟨a, fun g' o => ?_⟩
  obtain ⟨S, s, on⟩ := a.sites
  obtain ⟨k, fix, e⟩ := Site.exists_glue₂ F.countable ((s.mono (s₁ := S ∩ g ⁻¹' F.sitesᶜ ∩ g' ⁻¹' F.sitesᶜ) fun _ h => h.1.1).image g) 1 (g' * g⁻¹)
    (disjoint_right.2 fun _ ⟨x, m, e⟩ => e ▸ m.1.2) (by
      rw [Equiv.Perm.coe_one, image_id, image_image]; exact disjoint_right.2 fun _ ⟨x, m, e⟩ => e ▸ by simpa using m.2)
  replace e (t) : perm g' (A t) = perm k (perm g (A t)) := by
    rw [← perm_mul]; exact On.congr (On.inter (On.inter (on t) (on_perm.1 (u.off t))) (on_perm.1 (o t))) fun x m => by simpa using (e _ ⟨x, m, rfl⟩).symm
  refine ⟨perm k U, o, Invariant.bdl_perm k u.bdl, by simpa only [Factor.Follows, e, F.jets_perm fix] using u.follows, le_trans (le_of_eq ?_) u.drop_le, fun θ m => ?_⟩
  · rw [drop, drop, Invariant.ht_perm k u.bdl, ← Invariant.ht_perm k (Bdl.inf u.bdl (Bdl.pow b)), Hom.map_inf, Lax.map_pow, On.fixed (F.on_K _) fix]
  · have := u.fills θ m; rw [← F.jets_perm fix] at this; simpa [grk, Emb.rk_eq] using this

namespace Spanned

theorem mono (a : Spanned F ℓ H G ε A) (l : ε ≤ η) : Spanned F ℓ H G η A := ⟨a.isFn, fun g o => (a.out g o).imp fun _ u =>
  { u with follows := u.follows.weaken l, fills := fun θ m => by linarith [u.fills θ m] }⟩

theorem copy (a : Spanned F ℓ H G ε A) (k) : Spanned F ℓ H G ε fun t => perm k (A t) :=
  ⟨a.isFn.perm k, fun g => by simpa only [perm_mul] using a.out (g * k)⟩

variable (k : Bdl (F.K (strip 0 ℓ (H + 1))))
include k

theorem prod {B : Posn → L.Sub κ} (a : Spanned F ℓ H G ε A) (b : Spanned F ℓ H G η B) : Spanned F ℓ H G (ε + η) fun t => (A t).prod (B t) := by
  refine ⟨a.isFn.prod b.isFn, fun g o => ?_⟩
  simp only [Lax.map_prod] at o ⊢
  obtain ⟨U, u⟩ := a.out g fun t => by simpa using (On _).map (f := .fst) (o t)
  obtain ⟨V, v⟩ := b.out g fun t => by simpa using (On _).map (f := .snd) (o t)
  refine ⟨U.prod V, o, Bdl.prod u.bdl v.bdl, u.follows.prod v.follows, ?_, fun θ m => ?_⟩
  · have := add_le_add u.drop_le v.drop_le; unfold drop at this ⊢
    have e (K : L.Sub Unit) : K.pow (ι ⊕ κ) = (K.pow ι).prod (K.pow κ) := by ext; simp
    rw [e, ← Lin.Sub.prod_inf, Degrees.ht_prod u.bdl v.bdl, Degrees.ht_prod (Bdl.inf u.bdl (Bdl.pow k)) (Bdl.inf v.bdl (Bdl.pow k)), Nat.card_sum]
    push_cast; linarith
  · have a := a.isFn.perm g; have b := b.isFn.perm g
    rw [tendsto_nhds_unique (a.prod b).tendsto_rk (by simpa only [rk_prod] using a.tendsto_rk.add b.tendsto_rk),
      show (⊥ : L.Sub (ι ⊕ κ)) = Lin.Sub.prod ⊥ ⊥ by simp, F.jets_prod]
    linarith [u.fills θ m, v.fills θ m]

theorem reindex (a : Spanned F ℓ H G ε A) (e : ι ≃ κ) : Spanned F ℓ H G ε fun t => (A t).reindex e := by
  refine ⟨a.isFn.reindex e, fun g o => ?_⟩
  simp only [Lax.map_reindex] at o ⊢
  obtain ⟨U, u⟩ := a.out g fun t => by simpa using (On _).reindex (e := e.symm) (o t)
  have j (φ X) : F.jets φ (U.reindex e) (Lin.Sub.reindex e X) = F.jets φ U X := by rw [Factor.jets, ← pow_reindex _ e, ← reindex_sup, excess_reindex]; rfl
  refine ⟨U.reindex e, o, Bdl.reindex u.bdl, by simpa only [Factor.Follows, j] using u.follows, ?_, fun θ m => ?_⟩
  · rw [drop, ← pow_reindex _ e, ← reindex_inf, ht_reindex e u.bdl, ht_reindex e (Bdl.inf u.bdl (Bdl.pow k)), ← Nat.card_congr e]; exact u.drop_le
  · have := u.fills θ m; rw [← j] at this; simpa [grk] using this

theorem near (a : Spanned F ℓ H G ε A) (b : Q.IsFn ⊤ B) (d : ∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ δ) : Spanned F ℓ H G (ε + δ) B := by
  obtain ⟨g, o, o'⟩ := exists_off F a.isFn b
  obtain ⟨U, u⟩ := a.out g o
  have r := abs_le.1 (le_of_tendsto (a.isFn.tendsto_rk.sub b.tendsto_rk).abs (d.mono fun _ => (abs_rk_sub_le ..).trans))
  refine Spanning.spanned (g := g) ⟨o', u.bdl, u.follows.of_eventually_exc_le o o' (d.mono fun _ d => by simpa using (excess_le_dist₂ ..).trans d), u.drop_le, fun θ m => ?_⟩ k b
  have := u.fills θ m; simp only [grk, Emb.rk_eq] at this r ⊢; linarith

end Spanned

theorem Tiny.bundle_of_tiny [Q.Kernels] (s : Tiny F ℓ H G) (ξ : Posn := 0) : Bdl (F.K (strip ξ ℓ (H + 1))) :=
  let ⟨_, _, t⟩ := Kernels.strips (Q := Q); F.bundle_K (t _ _ _ s.pos.le (by linarith [s.half]) (by linarith [s.two_le])).1

theorem Tiny.corank_strip_le (s : Tiny F ℓ H G) (ξ) : 1 - rk (F.K (strip ξ ℓ (H + 1))) ≤ ℓ := le_of_mul_le_mul_left
  ((F.width_mul_corank_kernel_le (profile_strip (by linarith [s.two_le]))).trans (by rw [mass_strip s.pos.le]; nlinarith [s.wide, s.pos])) F.width_pos

theorem Tiny.const [Q.Kernels] (s : Tiny F ℓ H G) (b : Bdl X) (h : ht X ≤ Nat.card ι * G) : Spanned F ℓ H G 0 fun _ => X := by
  refine ⟨isFn_const X, fun g o => ?_⟩
  rw [← Invariant.ht_perm g b] at h; replace b := Invariant.bdl_perm g b
  refine ⟨_, o, b, F.follows_const _ le_rfl, ?_, fun θ m => ?_⟩
  · rw [drop, ht_inf_pow b s.bundle_of_tiny (F.indep_K (o 0) _)]
    nlinarith [s.corank_strip_le 0, s.pos, ht_nonneg b, mul_nonneg (rk_nonneg (perm g X)) (ht_nonneg s.bundle_of_tiny)]
  · have := s.two_le; have := s.pos; have : 0 < θ := lt_of_lt_of_le (by positivity) m.1
    rw [F.jets_off_bot (by profile) (by rw [mass_strip s.pos.le]; positivity) (by grw [mass_strip s.pos.le, s.half]; linarith [m.2, s.wide]) (o 0),
      grk, tendsto_const_nhds.limUnder_eq, sub_zero]

variable (Q) [Q.Kernels] [Q.Crossings] [Q.Taylor]

theorem save_spanning : ∃ C D : ℕ, ∀ {ι κ : Type} [Finite ι] [Finite κ] {F : Q.Factor} {A : Posn → L.Sub ι} {U} {ℓ θ H G ε : ℝ} (f : Mat ι κ), Tiny F ℓ H G →
    ℓ ≤ (H ^ C)⁻¹ → Q.IsFn ⊤ A → Spanning F ℓ H G ε A U → Nat.card ι + 2 ≤ H → H⁻¹ ≤ ε → (∀ s t : Posn, H ≤ exp t.1 → ‖s - t‖ ≤ sideOf ℓ → dist (A s) (A t) ≤ ε) →
    θ ∈ Icc H⁻¹ H → Q.Save ((H * G) ^ D) fun x => H ≤ x.1 →
      |Q.reductionRankModulo x θ (A x.1.frob) (ker f) - Q.taylor θ 0 A fun _ => ker f| ≤ 25 * ε + 2 * Q.drift H⁻¹ A x.1.frob := by
  obtain ⟨C, huge⟩ := jets_mean Q
  obtain ⟨D, sharp⟩ := sharp_tiny Q
  refine ⟨C, D, fun {ι κ _ _ F A U ℓ θ H G ε} f s short a u card small near t => ?_⟩
  have ⟨two, l, _, _, w, w'⟩ := s; have half := s.half
  have pG : 0 < G := by linarith
  have e : 0 < H⁻¹ := by positivity
  have p : 0 < (H ^ 5)⁻¹ := by positivity
  have pθ := e.trans_le t.1
  have far : ∀ᶠ t in Posn.atTop, H ≤ exp t.1 := (tendsto_exp_atTop.comp Posn.tendsto_fst_atTop).eventually_ge_atTop H
  have o : On F.sitesᶜ (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  refine (sharp (s.mono (G' := H * G) (by nlinarith)) (by linarith) t u.bdl (u.drop_le.trans (by gcongr; linarith)) (Class.comap _ (Class.bot _)) o).mono le_rfl
    fun x r k late => ?_
  replace late : H ≤ exp x.1.frob.1 := late.trans x.1.coe_leg.ge
  generalize x.1.frob = τ at k late
  have drift (σ) (m : σ ∈ nearBox τ ℓ) : Q.drift (H ^ 5)⁻¹ A σ ≤ Q.drift H⁻¹ A τ + 2 * ε := by
    have q : 0 < (H ^ 5)⁻¹ * exp (σ.1 - τ.1) := by positivity
    have lim := lim_drift a q τ; rw [mul_assoc, ← exp_add, sub_add_cancel] at lim
    grw [← drift_mono a q (k := H⁻¹) (by
      grw [show σ.1 - τ.1 ≤ 1 by linarith [fst_le_of_nearBox m, sideOf_le_one s.mem.2], exp_one_lt_three]; field_simp; grw [← two]; norm_num)]
    refine le_of_tendsto_of_tendsto (lim_drift a p σ) (lim.add_const _) (((lim_leg Q τ).eventually far).mono fun y h => ?_)
    dsimp only
    grw [dist_triangle4 _ (Q.red y _ (A (τ + y.1.frob))) (Q.red y _ (A τ)), Spec.dist_le _ (A (σ + _)), Spec.dist_le _ (A τ),
      near _ _ h (by simpa only [add_sub_add_right_eq_sub] using m.2), dist_comm (A τ), near _ _ late m.2]
    linarith
  have probe : F.jets (strip τ ℓ (H ^ 5)⁻¹) U (A τ) ≤ 5 * ε + Q.drift H⁻¹ A τ := by
    obtain ⟨n, j, z⟩ := (((tendsto_piece l).eventually (jets_le_drift a u.off u.follows p e)).and (eventually_gt_atTop 0)).exists
    refine (F.jets_le_avg ⟨s.pos, one_div (2 : ℝ) ▸ s.short.trans s.inv_le⟩ p z (u.off τ)).trans ((avg_mono fun σ m => ?_).trans (avg_const z).le)
    grw [F.jets_le_add_excess (by profile) U (u.off σ) (u.off τ), j, drift σ m, excess_le_dist₂, near _ _ late m.2]
    linarith
  have pos : 0 < mass (strip τ ℓ (H ^ 5)⁻¹) := by rw [mass_strip l.le]; positivity
  have fits : mass (strip τ ℓ (H ^ 5)⁻¹) ≤ F.width := by grw [mass_strip l.le, half, s.inv_le (n := 5)]; linarith
  have i := k.image.trans (r.far_le F pθ (by profile) pos fits (u.off τ) o)
  have j := k.kernel.trans (r.kernel_le F pθ (by profile) pos fits (u.off τ) o)
  have m := huge 0 a u.off o u.follows card ⟨l, short⟩ pθ (by nlinarith [t.2])
  have c := abs_mean_sub (ξ := 0) (c := Q.taylor θ 0 A fun _ => ker f) (ε := ε) l (continuous_taylor a (isFn_const (ker f)) pθ) fun σ m =>
    abs_taylor_sub a (isFn_const _) a (isFn_const _) pθ <| far.mono fun y h => by simpa using near (σ + y) y h (by simpa using m.2)
  have g := abs_grk_sub_rk_le_drift a e τ
  simp only [Prod.fst_zero, exp_zero, mul_one, mem_Icc, abs_le, div_eq_mul_inv] at i j m c g ⊢
  constructor <;> linarith [u.fills θ t]

end RankTwoForms.Square.Moderate
